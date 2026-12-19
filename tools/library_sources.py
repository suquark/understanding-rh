"""Optional comparison of library sources. The compiled libraries remain trusted inputs."""
from hashlib import sha256
from pathlib import Path
import json
import os
import sys

root = Path(__file__).resolve().parents[1]
packages = root/'.lake/packages'
mathlib = Path(os.environ.get('RH_MATHLIB', packages/'mathlib')).resolve()
manifest = json.loads((root/'lake-manifest.json').read_text())
record = root/'inventory/libraries.tsv'


def sources(base):
    for here, children, files in os.walk(base):
        children[:] = [d for d in children if d not in {'.lake', '.git', 'build'}]
        for name in files:
            path = Path(here)/name
            if name.endswith('.lean') or (path.parent == base and name in {
                    'lean-toolchain', 'lakefile.toml', 'lake-manifest.json'}):
                yield path.relative_to(base).as_posix()


def main():
    rows = ['package\trevision\tfiles\tsha256']
    total = 0
    for package in manifest['packages']:
        name = package['name']
        if name == 'mathlib':
            base = mathlib
        else:
            base = mathlib/'.lake/packages'/name
            if not base.is_dir():
                base = packages/name
        paths = sorted(sources(base))
        if not paths:
            raise SystemExit(f'Missing source directory for {name}')
        h = sha256()
        for path in paths:
            h.update(path.encode('utf-8') + b'\0')
            h.update(sha256((base/path).read_bytes()).digest())
        rows.append('\t'.join((name, package['rev'], str(len(paths)), h.hexdigest())))
        total += len(paths)
    text = '\n'.join(rows)+'\n'
    if sys.argv[1:] == ['--print']:
        print(text, end='')
    elif sys.argv[1:]:
        raise SystemExit('Usage: python3 tools/library_sources.py [--print]')
    elif record.read_bytes() != text.encode('utf-8'):
        raise SystemExit('Library sources differ. Use --print to compare individual packages.')
    else:
        print(f'Library sources matched {len(rows)-1} packages and {total} files.')


if __name__ == '__main__':
    main()
