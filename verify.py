"""Recheck the proofs, published files and study outputs from a checkout, offline."""
import argparse
import csv
import hashlib
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MANIFEST = ROOT / 'verification' / 'datasets.tsv'
STUDIES = {
    'growth': ['simulations/growth.py'],
    'chain': ['simulations/chain.py'],
    'reliability': ['simulations/reliability.py'],
    'compatibility': [
        'analyze', 'generate_lean --check', 'rotation', 'write_lean_rotation --check',
        'choose_suite 18 0', 'choose_suite 18 1', 'choose_suite 19 0 --historical',
    ],
    'repositories': ['panel', 'features', 'index_summary', 'connectivity'],
    'landscapes': ['solve', 'check', 'order', 'priority', 'holdout'],
    'repairs': ['analyze', 'staging', 'check', 'order'],
    'oracle': ['analyze'],
    'traces': ['analyze'],
}


def run(cmd, folder, verbose):
    print('  ' + ' '.join(cmd), flush=True)
    result = subprocess.run(cmd, cwd=folder, text=True,
                            stdout=None if verbose else subprocess.PIPE,
                            stderr=None if verbose else subprocess.STDOUT)
    if result.returncode:
        if result.stdout:
            print(result.stdout, file=sys.stderr)
        raise SystemExit(f"Failed ({result.returncode}): {' '.join(cmd)}")


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_publications():
    with (ROOT / 'verification' / 'publications.tsv').open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    paths = [str(p.relative_to(ROOT)) for folder in ['papers', 'literature', 'interactive']
             for p in (ROOT / folder).iterdir() if p.suffix in {'.pdf', '.html'}]
    if sorted(paths) != sorted(row['path'] for row in rows):
        raise SystemExit('Publication manifest and files differ')
    if {row['round'] for row in rows} != {'1', '2', '3'}:
        raise SystemExit('Expected publications for three research rounds')
    for row in rows:
        if digest(ROOT / row['path']) != row['sha256']:
            raise SystemExit('Changed publication: ' + row['path'])
    print(f'Checked {len(rows)} published PDF and HTML files.')


def read_manifest():
    with MANIFEST.open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    data = ROOT / 'datasets'
    paths = [str(p.relative_to(data)) for p in data.rglob('*') if p.suffix in {'.csv', '.json', '.gz'}]
    if sorted(paths) != sorted(row['path'] for row in rows):
        raise SystemExit('Dataset manifest and files differ')
    for row in rows:
        if row['role'] not in {'input', 'output'} or row['path'].split('/')[0] not in STUDIES:
            raise SystemExit(f'Invalid manifest row {row}')
        if digest(data / row['path']) != row['sha256']:
            raise SystemExit('Changed archived bytes: ' + row['path'])
    return rows


def approx(actual, expected):
    # Exact strings for labels and integer counts. Only floating-point fields
    # may differ in the last digits on another BLAS or runtime.
    if actual == expected:
        return True
    if not any(mark in expected.lower() for mark in ('.', 'e')):
        return False
    try:
        a, b = float(actual), float(expected)
    except ValueError:
        return False
    return math.isfinite(a) and math.isfinite(b) and math.isclose(a, b, rel_tol=1e-9, abs_tol=1e-10)


def compare(path, result, strict):
    frozen = ROOT / 'datasets' / path
    if not result.is_file():
        raise SystemExit(f'Output missing from clean replay: {path}')
    if result.read_bytes() == frozen.read_bytes():
        return 0
    if strict or frozen.suffix != '.csv':
        raise SystemExit(f'Byte mismatch: {path}')
    with result.open(newline='') as a, frozen.open(newline='') as b:
        for i, (x, y) in enumerate(zip(csv.reader(a), csv.reader(b), strict=True), 1):
            if len(x) != len(y) or not all(approx(u, v) for u, v in zip(x, y)):
                raise SystemExit(f'Different data in {path} row {i}')
    print('  Within numeric tolerance or different CSV serialization:', path)
    return 1


def replay(keys, strict, verbose):
    rows = read_manifest()
    print(f'Checked {len(rows)} dataset file hashes.')
    with tempfile.TemporaryDirectory(prefix='edit-cost-') as tmp:
        work = Path(tmp)
        for name in ['EditCost', 'experiments', 'simulations']:
            shutil.copytree(ROOT / name, work / name,
                            ignore=shutil.ignore_patterns('__pycache__', 'cache', 'raw', '*.pyc'))
        data = work / 'datasets'
        # Only inputs are copied. No solver can pass by reading an old answer.
        for row in rows:
            dest = data / row['path']
            dest.parent.mkdir(parents=True, exist_ok=True)
            if row['role'] == 'input':
                shutil.copyfile(ROOT / 'datasets' / row['path'], dest)
        for study in keys:
            print('Replaying', study, flush=True)
            for task in STUDIES[study]:
                script, *args = task.split()
                if not script.endswith('.py'):
                    script = f'experiments/{study}/{script}.py'
                run([sys.executable, script, *args], work, verbose)
        regenerated = different = 0
        for row in rows:
            path = row['path']
            if row['role'] == 'input':
                if digest(data / path) != row['sha256']:
                    raise SystemExit(f'An input was modified during replay: {path}')
            elif path.split('/')[0] in keys:
                different += compare(path, data / path, strict)
                regenerated += 1
        print(f'{regenerated} files regenerated, {regenerated - different} byte-identical, '
              f'{different} CSVs matched with tolerance.')


def main():
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    choices = ['publications', 'lean', 'calculator', *STUDIES]
    parser.add_argument('--only', nargs='+', choices=choices, help='run just these checks')
    parser.add_argument('--strict', action='store_true', help='require byte equality even for CSV floats')
    parser.add_argument('--verbose', action='store_true', help='show all study output')
    args = parser.parse_args()
    selected = args.only or choices
    if 'publications' in selected:
        check_publications()
    if 'lean' in selected:
        run([sys.executable, 'audit.py'], ROOT, True)
        run(['lake', 'env', 'lean', '-DwarningAsError=true', '--run',
             'verification/Replay.lean'], ROOT, True)
    if 'calculator' in selected:
        run(['node', 'interactive/check-calculator.js'], ROOT, True)
    keys = [study for study in STUDIES if study in selected]
    if keys:
        replay(keys, args.strict, args.verbose)
    print('All selected checks passed.')


if __name__ == '__main__':
    main()
