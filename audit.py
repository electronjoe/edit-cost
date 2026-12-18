"""Build the project and audit the public theorem inventory with Lean 4."""
import argparse
from collections import Counter
import csv
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
HERE = ROOT / 'verification'
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def require(predicate, message):
    if not predicate:
        raise SystemExit(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true',
                        help='refresh the audited inventory after reviewing changed declarations')
    args = parser.parse_args()
    with (HERE / 'modules.tsv').open() as stream:
        files = list(csv.DictReader(stream, delimiter='\t'))
    all_paths = sorted(str(p.relative_to(ROOT)) for p in (ROOT / 'EditCost').rglob('*.lean'))
    require(sorted(row['path'] for row in files) == all_paths, 'Update verification/modules.tsv')
    umbrella = ROOT / 'EditCost.lean'
    expected = sorted(p[:-5].replace('/', '.') for p in all_paths)
    require(sorted(re.findall(r'^import (\S+)', umbrella.read_text(), re.M)) == expected,
            'EditCost.lean must import each module exactly once')
    # All research files follow the single-namespace convention. Private helper
    # lemmas are checked by the build but do not enter the public inventory.
    decls = {}
    counts = Counter()
    for row in files:
        path = row['path']
        source = (ROOT / path).read_text()
        clean = re.sub(r'/\-.*?\-/|--[^\n]*', '', source, flags=re.S)
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', clean),
                f'Unexpected placeholder or unchecked declaration in {path}')
        ns = re.findall(r'^namespace (\w+)', clean, re.M)
        require(len(ns) == 1, f'Expected one namespace in {path}')
        names = re.findall(r'^(?:@\[[^\]]+\]\s+)?theorem\s+(\S+)', clean, re.M)
        require(names, f'No public theorems in {path}')
        for name in names:
            full = ns[0] + '.' + name
            require(full not in decls, f'Duplicate theorem {full}')
            decls[full] = row
            counts[row['round']] += 1

    subprocess.run(['lake', 'env', 'lean', '--version'], check=True, cwd=ROOT)
    subprocess.run(['lake', 'build'], check=True, cwd=ROOT)
    with tempfile.TemporaryDirectory() as loc:
        f = Path(loc) / 'Audit.lean'
        f.write_text('import EditCost\n' + ''.join('#print axioms '+n+'\n' for n in decls))
        out = subprocess.check_output(['lake', 'env', 'lean', '-DwarningAsError=true', str(f)],
                                      cwd=ROOT, text=True)
    records = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out)
    require(sorted(n for n, _ in records) == sorted(decls), 'Incomplete Lean axiom report')
    report = ['round\tpath\ttheorem\taxioms']
    used = set()
    for name, deps in records:
        axioms = {x.strip() for x in deps.split(',') if x.strip()}
        require(axioms <= ALLOWED, f'{name} uses {axioms - ALLOWED}')
        used.update(axioms)
        row = decls[name]
        report.append('\t'.join([row['round'], row['path'], name, ','.join(sorted(axioms))]))
    snapshot = HERE / 'theorems.tsv'
    content = '\n'.join(report) + '\n'
    if args.write:
        snapshot.write_text(content)
    else:
        require(snapshot.read_text() == content, 'The theorem inventory or axiom dependencies changed')
    print(f'{len(files)} modules, {len(records)} public theorems, by round {dict(counts)}')
    print('Axioms used:', ', '.join(sorted(used)))


if __name__ == '__main__':
    main()
