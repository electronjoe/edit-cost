#!/usr/bin/env python3
"""Execute upstream membership cases against single edits and published versions."""
import argparse
import ast
import copy
import csv
import hashlib
import importlib.abc
import importlib.util
import io
import json
from pathlib import Path
import sys
import tarfile
import urllib.request

HERE = Path(__file__).resolve().parents[2] / "datasets" / "compatibility"
BASE = "25.0"
RELEASES = json.loads((HERE / "releases.json").read_text())
PKG = "_compat_isolated"


def archive(version, cache):
    data = RELEASES[version]
    url = data["url"]
    path = cache / url.split("/")[-1] if cache else None
    if path and path.exists():
        raw = path.read_bytes()
    else:
        with urllib.request.urlopen(url, timeout=40) as response:
            raw = response.read()
    if hashlib.sha256(raw).hexdigest() != data["sha256"]:
        raise ValueError(f"Unexpected SHA256 for packaging {version}")
    if path and not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    files = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        for member in tar:
            name = member.name.split("/", 1)[-1]
            if not member.isfile():
                continue
            if name == "tests/test_specifiers.py":
                files["test_cases"] = tar.extractfile(member).read().decode("utf8")
            if name.startswith(("src/packaging/", "packaging/")) and name.endswith(".py"):
                stem = name.split("packaging/")[-1][:-3]
                if "/" not in stem:
                    files[stem] = tar.extractfile(member).read().decode("utf8")
    return files


def upstream_cases(files):
    """Use the literal data in TestSpecifier.test_specifiers, preserving first order."""
    tree = ast.parse(files["test_cases"])
    cl, = (n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == "TestSpecifier")
    test, = (n for n in cl.body if isinstance(n, ast.FunctionDef) and n.name == "test_specifiers")
    dec, = test.decorator_list
    expr = dec.args[1]
    if not isinstance(expr, ast.BinOp) or not isinstance(expr.op, ast.Add):
        raise ValueError("unexpected parameterization")
    data = {}
    for comp in (expr.left, expr.right):
        label = ast.literal_eval(comp.elt.elts[2])
        if not isinstance(comp, ast.ListComp) or type(label) is not bool:
            raise ValueError("unexpected case")
        gen, = comp.generators
        for v, s in ast.literal_eval(gen.iter):
            if data.setdefault((v, s), label) != label:
                raise ValueError("conflicting case")
    return [(v, s, label) for (v, s), label in data.items()]


class MemoryPackage(importlib.abc.MetaPathFinder, importlib.abc.Loader):
    """Fresh, in-memory import of only the pinned release modules. No installation."""
    def __init__(self, sources):
        self.sources = sources

    def find_spec(self, fullname, path, target=None):
        if fullname == PKG or fullname.startswith(PKG + "."):
            return importlib.util.spec_from_loader(fullname, self, is_package=fullname == PKG)
        return None

    def create_module(self, spec):
        return None

    def exec_module(self, module):
        name = module.__name__.split(".", 1)[-1] if module.__name__ != PKG else "__init__"
        module.__file__ = name + ".py"
        exec(self.sources[name], module.__dict__)

    def __enter__(self):
        sys.meta_path.insert(0, self)

    def __exit__(self, *_):
        sys.meta_path.remove(self)
        for name in list(sys.modules):
            if name == PKG or name.startswith(PKG + "."):
                del sys.modules[name]


def run(sources, cases):
    """0 correct, 1 Boolean disagreement, 2 exception or non-Boolean."""
    with MemoryPackage(sources):
        cls = importlib.import_module(PKG + ".specifiers").Specifier
        row = []
        for version, spec, label in cases:
            try:
                result = cls(spec, prereleases=True).contains(version)
                row.append(2 if type(result) is not bool else int(result != label))
            except Exception:
                row.append(2)
        return row


NEGATE = {a: b for pair in [(ast.Eq, ast.NotEq), (ast.Lt, ast.GtE),
                           (ast.Gt, ast.LtE), (ast.In, ast.NotIn), (ast.Is, ast.IsNot)]
          for a, b in (pair, pair[::-1])}
STRICT = {ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE, ast.GtE: ast.Gt}


def changes(node):
    """Yield alternate AST nodes with a single mutation, confined to function bodies."""
    if isinstance(node, ast.Compare):
        for j, op in enumerate(node.ops):
            for label, mapping in [("reverse", NEGATE), ("strict", STRICT)]:
                if type(op) in mapping:
                    new = copy.copy(node)
                    new.ops = node.ops.copy()
                    new.ops[j] = mapping[type(op)]()
                    yield label, j, new
    if isinstance(node, (ast.If, ast.IfExp)):
        new = copy.copy(node)
        new.test = ast.UnaryOp(op=ast.Not(), operand=node.test)
        yield "branch", 0, new
    if isinstance(node, ast.BoolOp):
        new = copy.copy(node)
        new.op = ast.And() if isinstance(node.op, ast.Or) else ast.Or()
        yield "connective", 0, new
    if isinstance(node, ast.Constant) and type(node.value) is bool:
        yield "boolean", 0, ast.Constant(value=not node.value)
    if isinstance(node, ast.Constant) and type(node.value) is int:
        yield "increment", 0, ast.Constant(value=node.value + 1)
    if isinstance(node, ast.Return) and isinstance(node.value, ast.Tuple):
        values = node.value.elts
        for j in range(len(values)):
            yield "tuple", j, ast.Return(value=ast.Tuple(
                elts=values[:j]+values[j+1:], ctx=ast.Load()))


def mutants(src, module):
    tree = ast.parse(src)
    parents = {}
    for n in ast.walk(tree):
        for name, value in ast.iter_fields(n):
            if isinstance(value, ast.AST):
                parents[value] = (n, name, None)
            elif isinstance(value, list):
                for j, child in enumerate(value):
                    if isinstance(child, ast.AST):
                        parents[child] = (n, name, j)
    sites = []
    for fn in ast.walk(tree):
        if isinstance(fn, ast.FunctionDef):
            for stmt in fn.body:
                for node in ast.walk(stmt):
                    for family, index, new in changes(node):
                        sites.append(((node.lineno, node.col_offset, family, index),
                                      node, ast.fix_missing_locations(ast.copy_location(new, node))))
    if len(set(key for key, *_ in sites)) != len(sites):
        raise ValueError("mutation key collision")
    for (line, column, family, j), node, new in sorted(sites, key=lambda x: x[0]):
        parent, field, index = parents[node]
        if index is None:
            setattr(parent, field, new)
        else:
            getattr(parent, field)[index] = new
        try:
            yield (module, line, column, family, j), compile(tree, module + ".py", "exec")
        finally:
            if index is None:
                setattr(parent, field, node)
            else:
                getattr(parent, field)[index] = node


def write(path, header, rows):
    with path.open("w", newline="", encoding="utf8") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, help="optional external directory of pinned .tar.gz files")
    parser.add_argument("--output", type=Path, default=HERE)
    parser.add_argument("--show", type=int, nargs="+", help="print specified baseline probe IDs and exit")
    args = parser.parse_args()
    out = args.output
    out.mkdir(exist_ok=True, parents=True)
    sources = archive(BASE, args.cache)
    cases = upstream_cases(sources)
    if any(run(sources, cases)):
        raise ValueError("pinned baseline failed upstream cases")
    print("Unique cases", len(cases), flush=True)
    if args.show:
        for i in args.show:
            print(i, cases[i])
        return
    probes = list(range(len(cases)))
    write(out / "probes.csv", ["probe", "operator", "expected"],
          [(i, next(o for o in ("==", "!=", ">=", "<=", ">", "<", "~=") if s.startswith(o)),
            int(label)) for i, (_, s, label) in enumerate(cases)])
    rows, sites = [], []
    for module in ["specifiers", "version"]:
        for key, code in mutants(sources[module], module):
            row = run({**sources, module: code}, cases)
            sites.append([len(rows), *key, row.count(1), row.count(2)])
            rows.append([len(rows), *row])
    write(out / "mutants.csv", ["id", "module", "line", "col", "family", "index",
                               "differences", "nonboolean"], sites)
    write(out / "matrix.csv", ["id", *probes], rows)
    print("single edits", len(rows), flush=True)
    published = []
    for name in RELEASES:
        src = sources if name == BASE else archive(name, args.cache)
        row = run(src, cases)
        print("published", name, row.count(1), row.count(2), flush=True)
        published.append([name, *row])
    write(out / "published.csv", ["version", *probes], published)


if __name__ == "__main__":
    main()
