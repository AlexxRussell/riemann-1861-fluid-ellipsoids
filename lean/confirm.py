"""Rebuild and replay both Lean modules, then inspect their dependency graph.

Use verify.py for the self-contained principal file, including a replay of all
imported constants. The optional --fresh flag below extends that last replay
to the joint environment of both files.
"""
import argparse
from datetime import datetime, timezone
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

import assemble_all
import graph
from verify import here, defaults, inspect_source, output, parse_axioms, pins, require, sha

modules = ['Riemann','Supplement']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bin',type=Path,default=os.environ.get('LEAN_BIN',
        defaults/'elan/toolchains/leanprover--lean4---v4.33.1/bin'))
    parser.add_argument('--packages',type=Path,default=os.environ.get('MATHLIB_PACKAGES',
        defaults/'formal-conjectures/.lake/packages'))
    parser.add_argument('--graph',type=Path,help='Write the complete local graph as TSV')
    parser.add_argument('--fresh',action='store_true',help='Additionally replay all imported constants')
    args = parser.parse_args()
    start = time.monotonic()
    binaries = args.bin.expanduser().resolve()
    packages = args.packages.expanduser().resolve()
    print('Joint verification started',datetime.now(timezone.utc).isoformat(),flush=True)
    assemble_all.check()
    subprocess.run([sys.executable,'-B',here/'verify.py','--bin',binaries,
                    '--packages',packages,'--check-only'],check=True,timeout=600)
    paths = [packages/pkg/'.lake/build/lib/lean' for pkg in pins['packages']]
    env = {k:v for k,v in os.environ.items() if not k.startswith(('LEAN_', 'LAKE_', 'ELAN_', 'DYLD_'))}
    env['PATH'] = str(binaries)+os.pathsep+env.get('PATH','')
    files = [m+'.lean' for m in modules]+['Audit.lean']
    hashes = {f:sha(here/f) for f in files}
    for f,digest in hashes.items():
        print(f,digest)
    with tempfile.TemporaryDirectory(prefix='ellipsoids-joint-') as d:
        work = Path(d)
        env['LEAN_PATH'] = os.pathsep.join(str(p) for p in [work,*paths])
        for f in files:
            shutil.copyfile(here/f,work/f)
            require(sha(work/f)==hashes[f],'Source changed during copy')
        main_code = (work/'Riemann.lean').read_text()
        extra_code = (work/'Supplement.lean').read_text()
        require(extra_code.startswith('import Riemann\n') and
                re.findall('^import (.*)$',extra_code,re.M)==['Riemann'],'Unexpected supplement import')
        # Inspect all proof text as one unit, independently of the two actual compiler calls.
        all_queries = inspect_source(main_code + extra_code.removeprefix('import Riemann\n'))
        queries = {m:re.findall(r'^#print axioms ([^\s]+)$',(work/(m+'.lean')).read_text(),re.M)
                   for m in modules}
        require(all_queries == sum(queries.values(),[]),'Inconsistent axiom query lists')

        def run(tool, *argv, capture=False):
            print('$',tool,*argv,flush=True)
            t = time.monotonic()
            log = output([binaries/tool,*argv],env=env,cwd=work,timeout=21600 if '--fresh' in argv else 7200)
            if not capture:
                print(log)
            require('warning:' not in log and 'error:' not in log,'Lean diagnostic')
            print('Exit 0, seconds',round(time.monotonic()-t,3),flush=True)
            return log

        for name in modules:
            log = run('lean','-t0','-j2','-DwarningAsError=true','-o',name+'.olean',name+'.lean')
            parse_axioms(log,queries[name])
            print('Rebuilt',name,'olean SHA-256',sha(work/(name+'.olean')))
            replay = run('leanchecker','--verbose',name)
            require(replay.splitlines()==['replaying '+name],'Unexpected replay report')
        if args.fresh:
            replay = run('leanchecker','--fresh','--verbose','Supplement')
            require(replay.splitlines()==['replaying Supplement with --fresh'],'No fresh replay confirmation')
        raw = run('lean','-t0','-j2','-DwarningAsError=true','--run','Audit.lean',*modules,capture=True)
        graph.check(raw,all_queries)
        if args.graph:
            with args.graph.open('x',encoding='utf-8') as out:
                out.write(raw+'\n')
            print('TSV SHA-256',sha(args.graph))
        for f in files:
            require(sha(work/f)==sha(here/f)==hashes[f],'Source changed during verification')
    print('PASS',len(all_queries),'axiom reports, both modules and both routes in',
          round(time.monotonic()-start,3),'seconds')


if __name__=='__main__':
    main()
