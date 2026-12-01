#!/usr/bin/env python3
"""Build a proof-checked NPN4 lower-bound extension (not an unchecked import).
Requires a baseline build with SYNSAT_ENABLE_CHECKED_NPN4_BOUNDS=OFF and a real
DRAT checker. No peer-race cutoff; each class/check gets its own time budget.
Run from the source directory. A timeout retains only the consecutive checked
prefix. Retain the entire output directory with CNFs, proofs, logs and hashes.
"""
import argparse, hashlib, json, pathlib, subprocess, sys, time
from build_npn4_library import classes, simulate

def sha(p):
    h=hashlib.sha256()
    with open(p,'rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()

def run(cmd,seconds):
    try:
        p=subprocess.run(cmd,capture_output=True,text=True,timeout=seconds)
        return p.returncode,p.stdout,p.stderr
    except subprocess.TimeoutExpired as e:
        def text(x):return x.decode(errors='replace') if isinstance(x,bytes) else (x or '')
        return None,text(e.stdout),text(e.stderr)

def main():
    p=argparse.ArgumentParser();p.add_argument('exe');p.add_argument('checker',help='path to independent drat-trim executable');p.add_argument('--outdir',default='npn4-proof-run');p.add_argument('--header',default='proof_checked_bounds4.hpp');p.add_argument('--seconds',type=float,default=120);p.add_argument('--check-seconds',type=float,default=180);p.add_argument('--target',action='append',type=lambda x:int(x,0));p.add_argument('--limit',type=int,default=0,help='process at most N unresolved classes');a=p.parse_args()
    exe=str(pathlib.Path(a.exe).resolve());checker=str(pathlib.Path(a.checker).resolve());assert pathlib.Path(exe).is_file() and pathlib.Path(checker).is_file()
    root=pathlib.Path(a.outdir).resolve();root.mkdir(parents=True,exist_ok=False)
    source=pathlib.Path(__file__).resolve().parent.parent;records={r['tt']:r for r in map(json.loads,(source/'completed_witnesses.jsonl').read_text().splitlines())}
    meta={'schema':'synsat-npn4-proof-prefix/1','solver_sha256':sha(exe),'checker_sha256':sha(checker),'seconds':a.seconds,'check_seconds':a.check_seconds,'basis':'free-NOT two-input AND/OR AIG','encoding':'minimum-search SSV, complete truth table; no additional mathematical pruning or no-reapplication extension','source_sha256':{x:sha(source/x) for x in ['synthesis.cpp','synsat.cpp','complexity_bounds.cpp','enumerated_bounds4.hpp','completed_witnesses.jsonl']}}
    (root/'manifest.json').write_text(json.dumps(meta,indent=2)+'\n');promoted=[];attempted=0
    with (root/'results.jsonl').open('w') as output:
        for f in classes():
            if a.target and f not in a.target:continue
            bound=json.loads(subprocess.check_output([exe,'--n','4','--tt',hex(f),'--bound-only'],text=True))
            if bound.get('archived_bounds_enabled') or bound.get('proof_checked_bounds_enabled') is not False:raise RuntimeError('Use fresh baseline build with proof-checked extensions OFF')
            # No witness means no upper bound. It used to default to lb, which
            # wrote exact=True for a class with no witness at all.
            lb=bound['lower_bound'];ub=records[f]['size'] if f in records else None
            if f in records:assert simulate(4,records[f]['gates'],records[f]['out'])==f
            record={'tt':f,'initial_lower':lb,'verified_lower':lb,'upper':ub,'checks':[]}
            if ub is not None and lb>ub:raise RuntimeError('contradiction between witness and bound')
            if ub is not None and lb<ub and (not a.limit or attempted<a.limit):
                attempted+=1;stem=root/f'{f:04x}'
                cmd=[exe,'--n','4','--tt',hex(f),'--start',str(lb),'--max',str(ub-1),'--no-cegar','--truth-table-ops','--prefix-colex','--blocking-literals','--proof-prefix',str(stem)]
                rc,stdout,stderr=run(cmd,a.seconds);record.update(command=cmd,returncode=rc)
                (root/f'{f:04x}.stdout.jsonl').write_text(stdout);(root/f'{f:04x}.stderr.log').write_text(stderr)
                for line in stdout.splitlines():
                    try:r=json.loads(line)
                    except json.JSONDecodeError:continue
                    if r.get('final')=='SAT':
                        assert simulate(4,r['gates'],r['out'])==f and r['steps']==len(r['gates']);record['upper']=min(record['upper'],r['steps']);record['better_witness']=r
                    if r.get('status')!='UNSAT' or r.get('k')!=record['verified_lower']:continue
                    k=r['k'];cnf=pathlib.Path(str(stem)+f'.k{k}.cnf');proof=pathlib.Path(str(stem)+f'.k{k}.drup')
                    if not cnf.is_file() or not proof.is_file():break
                    cr,co,ce=run([checker,str(cnf),str(proof)],a.check_seconds);log=root/f'{f:04x}.k{k}.check.log';log.write_text(co+'\n'+ce)
                    verified=cr==0 and any(l.strip()=='s VERIFIED' for l in co.splitlines())
                    record['checks'].append({'k':k,'verified':verified,'checker_returncode':cr,'cnf':cnf.name,'cnf_sha256':sha(cnf),'proof':proof.name,'proof_sha256':sha(proof),'log':log.name,'log_sha256':sha(log)})
                    if not verified:break
                    record['verified_lower']=k+1
                if record['verified_lower']>lb:promoted.append((f,record['verified_lower']))
            if record['upper'] is not None and record['verified_lower']>record['upper']:raise RuntimeError('checked exclusion contradicts valid witness')
            record['exact']=record['upper'] is not None and record['verified_lower']==record['upper'];output.write(json.dumps(record)+'\n');output.flush();print(hex(f),record['verified_lower'],record['upper'],flush=True)
    # Header is opt-in at compile time, and contains ONLY improvements backed by
    # a consecutive prefix of independent checks from the mathematical bound.
    with open(a.header,'w') as h:
        h.write('// Generated by tools/certify_npn4.py; see retained proof run.\n#pragma once\n#include <array>\n#include <cstdint>\nnamespace synsat { namespace detail {\nstruct CheckedBound { std::uint16_t tt; int lower; };\n')
        h.write(f'inline constexpr std::array<CheckedBound,{len(promoted)}> checked_bounds{{{{\n')
        for f,lb in promoted:h.write(f'  {{0x{f:04x}, {lb}}},\n')
        h.write('}};\n}}\n')
    print(f'{len(promoted)} additional proof-checked lower bounds written; retain evidence in {root}')
if __name__=='__main__':main()
