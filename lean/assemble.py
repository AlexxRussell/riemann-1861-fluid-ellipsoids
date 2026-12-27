"""Construct a single Lean file with no local imports, preserving the order of dependencies."""
from pathlib import Path
import re
import sys

base = Path(__file__).resolve().parent
done = set()
text = [(base/'Imports.lean').read_text().rstrip()+'\n']
sources = {}

def include(module):
    if module in done or module == 'Mathlib':
        return
    if not re.fullmatch('[A-Za-z0-9_]+',module):
        raise ValueError(module)
    raw = (base/'src'/f'{module}.lean').read_text()
    for imp in re.findall(r'^import (\S+)\s*$',raw,re.M):
        include(imp)
    done.add(module)
    body = re.sub(r'^import .*\n','',raw,flags=re.M).strip()
    if not body.count('noncomputable section') == 1:
        raise ValueError(f'{module} must have one top-level noncomputable section')
    text.append(f'\n/-! ## {module} -/\n\n')
    sources[module] = sum(s.count('\n') for s in text) + 1
    text.append(body+'\n\nend\n')

for m in sys.argv[2:] or ['RefereeIndependentCheck','MapCheck','Series','Quantitative']:
    include(m)
out = Path(sys.argv[1])
out.write_text(''.join(text),encoding='utf8')
print('\n'.join(f'{n:5}  {module}' for module,n in sources.items()))
