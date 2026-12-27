"""Rebuild a single Lean source in an empty directory, then replay it.

Python 3.10+. No network access, elaborator patch, source rewriting or
project-local olean files are needed. See versions.json for dependency commits.
"""
from argparse import ArgumentParser
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

here = Path(__file__).resolve().parent
defaults = Path.home()/'.local/share/left-to-solve'
pins = json.loads((here/'versions.json').read_text())
allowed = {'propext', 'Quot.sound', 'Classical.choice'}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(f):
    h = hashlib.sha256()
    with Path(f).open('rb') as g:
        for block in iter(lambda:g.read(1024*1024), b''):
            h.update(block)
    return h.hexdigest()


def output(command, *, env=None, cwd=None, timeout=90):
    run = subprocess.run(command,cwd=cwd,env=env,stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT,text=True,timeout=timeout)
    require(run.returncode==0, f'{Path(command[0]).name} exited {run.returncode}\n{run.stdout}')
    return run.stdout.strip()


def inspect_source(code):
    # This is a hygiene check, supplemental to the kernel and axiom audits.
    forbidden = (r'\b(?:sorry|admit|axiom|axioms?_\w+|unsafe|native_decide|opaque|'
                 r'extern|implemented_by|run_tac|run_elab|initialize|elab|macro|'
                 r'partial|irreducible_def|sorryAx|ofReduceBool|ofReduceNat)\b|'
                 r'^\s*#(?!print axioms )\w+|^\s*set_option (?!maxHeartbeats [1-9]\d* in\s*$)')
    matches = list(re.finditer(forbidden, code, re.M))
    require(not matches, f'Check flagged tokens {[m.group() for m in matches]}')
    imports = re.findall(r'^import (.*)$', code, re.M)
    require(imports and all(re.fullmatch(r'Mathlib(?:\.\w+)+',m) for m in imports),
            'Unexpected import')
    checks = re.findall(r'^#print axioms ([^\s]+)$',code, re.M)
    require(len(checks) == len(set(checks)) and checks,'Missing or duplicate axiom query')
    return checks


def parse_axioms(log,expected):
    seen = {}
    for name,body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
        seen[name]=set(t.strip() for t in body.split(',') if t.strip())
    for name in re.findall(r"'([^']+)' does not depend on any axioms",log):
        seen[name]=set()
    require(set(seen)==set(expected),f'Axiom report mismatch\n{log}')
    for name,used in seen.items():
        require(used<=allowed,f'Unexpected dependencies of {name}: {used-allowed}')
    return seen


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--source',type=Path,default=here/'Riemann.lean')
    parser.add_argument('--bin',type=Path,default=os.environ.get('LEAN_BIN',
        defaults/'elan/toolchains/leanprover--lean4---v4.33.1/bin'))
    parser.add_argument('--packages',type=Path,default=os.environ.get('MATHLIB_PACKAGES',
        defaults/'formal-conjectures/.lake/packages'))
    parser.add_argument('--skip-fresh',action='store_true',
                        help='Skip the second replay of all imported constants.')
    parser.add_argument('--check-only',action='store_true',
                        help='Check dependencies and source before compiling separately.')
    args = parser.parse_args()
    root=args.packages.expanduser().resolve()
    binaries=args.bin.expanduser().resolve()
    source=args.source.expanduser().resolve()
    name=source.stem
    require(source.suffix=='.lean' and re.fullmatch('[A-Z][A-Za-z0-9_]*', name),
            'Expected one top-level Lean module')
    code=source.read_text()
    checks=inspect_source(code)
    print('Verification started', datetime.now(timezone.utc).isoformat(),flush=True)
    print(source.name,sha(source),'bytes',source.stat().st_size)
    print('Axiom queries',len(checks))
    paths=[]
    for pkg,commit in pins['packages'].items():
        p=root/pkg
        dest=p/'.lake/build/lib/lean'
        require(dest.is_dir(),f'Missing build of {pkg}')
        revision=output(['git','--no-optional-locks','-C',p,'rev-parse','HEAD'])
        require(revision==commit,f'{pkg} does not match {commit}')
        dirty=output(['git','--no-optional-locks','-C',p,'status','--porcelain','-uno'])
        require(not dirty,f'Modified tracked dependency files in {pkg}')
        paths.append(dest)
        print(pkg,commit)
    lean=binaries/'lean'
    checker=binaries/'leanchecker'
    require(lean.is_file() and checker.is_file(),'Point --bin to the stock Lean bin directory')
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_', 'ELAN_', 'DYLD_'))}
    env['PATH']=str(binaries)+os.pathsep+env.get('PATH','')
    version=output([lean,'--version'],env=env)
    print(version)
    require(f'version {pins["lean"]},' in version and
            output([lean,'--githash'],env=env)==pins['commit'],'Unexpected compiler')
    print('Binary SHA-256',sha(lean),sha(checker),flush=True)
    if args.check_only:
        print('Dependency and source inspection only. Proof checking skipped.')
        return
    with tempfile.TemporaryDirectory(prefix='ellipsoids-stock-') as d:
        work=Path(d)
        env['LEAN_PATH']=os.pathsep.join(str(p) for p in [work,*paths])
        src=work/source.name
        shutil.copyfile(source,src)
        require(sha(src)==sha(source),'Source changed during copy')
        commands=[[lean,'-t0','-j2','-DwarningAsError=true','-o',name+'.olean',src.name],
                  [checker,'--verbose',name]]
        if not args.skip_fresh:
            commands.append([checker,'--fresh','--verbose',name])
        for i,command in enumerate(commands):
            print('$',command[0].name,*command[1:],flush=True)
            start=time.monotonic()
            result=output(command,env=env,cwd=work,timeout=21600 if '--fresh' in command else 7200)
            print(result,flush=True)
            if i==0:
                require('warning:' not in result and 'error:' not in result,'Lean diagnostic')
                parse_axioms(result,checks)
                print('Rebuilt olean SHA-256',sha(work/(name+'.olean')))
            else:
                require(f'replaying {name}' in result,'No replay confirmation')
                if i==2:
                    require('with --fresh' in result,'Missing fresh replay confirmation')
            print('Exit 0, seconds',round(time.monotonic()-start,3),flush=True)
        require(sha(src)==sha(source),'Source changed during verification')
    print('PASS',name,'stock compilation, axiom audit, module replay' +
          ('' if args.skip_fresh else ', fresh environment replay'))


if __name__=='__main__':
    main()

