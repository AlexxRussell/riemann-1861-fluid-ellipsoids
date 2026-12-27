"""Reconstruct both proof modules and byte-compare them with the frozen files."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
main_roots = ['RefereeIndependentCheck', 'MapCheck', 'Series', 'Quantitative']
other_roots = ['ComplexRoute', 'LiteralEquations', 'Monodromy', 'Dimensional',
               'TopologyCheck', 'SphereBounds', 'GlobalRay']


def build():
    with tempfile.TemporaryDirectory(prefix='ellipsoids-assembly-') as d:
        out = Path(d) / 'Proof.lean'

        def join(roots):
            index = subprocess.check_output([sys.executable,'-B',here/'assemble.py',out,*roots],
                                            text=True)
            return out.read_bytes(), index

        principal, idx = join(main_roots)
        alltext, index = join(main_roots+other_roots)
        if not alltext.startswith(principal) or not index.startswith(idx):
            raise ValueError('Module prefix changed')
        supplement = b'import Riemann\n' + alltext[len(principal):]
        offset = principal.count(b'\n') - 1
        positions = []
        for row in index[len(idx):].splitlines():
            n, module = row.split()
            positions.append(f'{int(n)-offset:5}  {module}')
        return {'Riemann.lean': principal, 'Supplement.lean': supplement,
                'modules.txt': idx.encode(), 'supplement-modules.txt': ('\n'.join(positions)+'\n').encode()}


def check(directory=here):
    for name, expected in build().items():
        if (directory/name).read_bytes() != expected:
            raise ValueError(f'{name} differs from the assembled source')
        print('Reproduced', name, len(expected), 'bytes')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, help='Write the reconstructed sources into this separate directory')
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True,exist_ok=True)
        for name, data in build().items():
            p = args.out / name
            if p.exists() and p.read_bytes() != data:
                raise ValueError(f'Refusing to replace {p}')
            p.write_bytes(data)
    else:
        check()
