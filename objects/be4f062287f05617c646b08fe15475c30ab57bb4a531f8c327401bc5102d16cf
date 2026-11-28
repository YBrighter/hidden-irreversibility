#!/usr/bin/env python3
"""Replay unchanged historical checks in isolated working directories; compare byte outputs."""
import json, os, shutil, subprocess, sys, tempfile
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]

def main():
    report = {}
    for name in ('C01-r1','D01'):
        with tempfile.TemporaryDirectory(prefix='r03-replay-') as td:
            d = Path(td)
            shutil.copyfile(ROOT/'reproduce'/name/'check.py',d/'check.py')
            env = {'PATH':os.environ.get('PATH',''), 'HOME':td, 'PYTHONNOUSERSITE':'1', 'OPENBLAS_NUM_THREADS':'1'}
            out = subprocess.run([sys.executable,'check.py'], cwd=d, env=env, capture_output=True, check=True)
            # Historical scripts write JSON locally and print the log to stdout.
            files = {'check.log':out.stdout,'check_results.json':(d/'check_results.json').read_bytes()}
            report[name] = {f: b==(ROOT/'evidence'/'original'/name/f).read_bytes() for f,b in files.items()}
            if not all(report[name].values()):
                print('Byte difference: compare JSON values and floating diagnostics on this platform.',file=sys.stderr)
    print(json.dumps(report, indent=2))
    return 0 if all(all(v.values()) for v in report.values()) else 1

if __name__ == '__main__': raise SystemExit(main())
