"""Usage: python3 -I -S -B compare_slabs.py RC2_DIR FILE [FILE...]
Pass raw replay logs ending in slab_N or slab_N.log. Compare with RC2 references.
"""
import re,sys,json,hashlib
from pathlib import Path
root=Path(sys.argv[1])
L=root/'logs_sub955'
prov=json.loads((L/'RUN_PROVENANCE.json').read_text())
def req(ok,msg):
    if not ok: raise ValueError(msg)
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
for k in ('cert_source','cert_header','cert_json'):req(sha(root/prov[k])==prov[k+'_sha256'],k)
def parse(p):
    s=p.read_text()
    req(s.count('SOUNDNESS AUDIT PASS')==1 and s.count('-> PASS')==1 and '-> FAIL' not in s,p)
    def take(regex):
        matches=re.findall(regex,s,re.M)
        req(len(matches)==1, (p,regex))
        return matches[0]
    endpoints=take(r'^COVERED_(R|TAU)_HEX=\[([^,]+), ([^\]]+)\]')
    row=take(r'^(SLAB|TAIL_TAU) .*\(576/576 roots, shard 0/1, \d+ threads\): [^\n]*?nodes=(\d+) \([^)]*\) maxD=(\d+) \| neg=(\d+) ov=(\d+) skip=(\d+) dom=(\d+) uncert=0 -> PASS$')
    kind,*vals=row
    n,d,neg,ov,skip,dom=map(int,vals)
    req(d<=56 and n+dom==2*(neg+ov+dom)-2304 and skip<=n-neg-ov,p)
    hashes=take(r'^PROVENANCE: header=cert_102c_turbo_sub955.h hdr_sha256=(\w{64}) src_sha256=(\w{64})$')
    req(hashes==(prov['cert_header_sha256'],prov['cert_source_sha256']),p)
    return n,endpoints,row
seen=set()
total=0
for name in sys.argv[2:]:
    p=Path(name); i=int(re.search(r'slab_(\d)(?:\.log)?$',p.name)[1])
    req(i not in seen,p);seen.add(i)
    ref=L/f'slab_{i}.log'
    req(sha(ref)==prov['slabs'][ref.name]['sha256'],ref)
    got=parse(p); req(got==parse(ref),p)
    print('MATCH',p.name,got);total+=got[0]
req(seen,'No logs provided')
print('Matched',len(seen),'logs,',total,'nodes')
