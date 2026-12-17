"""python3 -I -S -B audit_fma.py ./certify_102c_tm3 [objdump]
Run on the actual executable. This is a mnemonic check, not an IEEE proof.
"""
import hashlib, re, subprocess, sys
from pathlib import Path
if not __debug__: sys.exit('Run without -O')
def inspect(text):
    ops=re.findall(r'^\s*(?:0x)?[0-9a-f]+:\s+([a-z][a-z0-9_.]*)\b',text.lower(),re.M)
    fused=[op for op in ops if re.match(r'^(?:v?fn?m(?:add|sub)|v?fn?m[l](?:a|s)|fma|fms)',op)]
    mul=[op for op in ops if re.fullmatch(r'(?:v?mul[ps][dsh]|fmulx?|fmul\.[0-9]+[dsh])',op)]
    print('instructions',len(ops),'FP mul',len(mul),'FMA candidates',len(fused),sorted(set(fused)))
    if not ops or not mul or fused: raise ValueError('Missing FP multiplications / fused instructions / unsupported syntax')
if sys.argv[1:]==['--test']:
    for op in ['mulss','vmulpd','fmul','fmul.2d']:inspect('  1b: '+op+' v0')
    for s in ['', '3: add rax', *('b: fmul x\n2: '+s for s in ('vfmadd132pd','vfnmsub231ss','fmadd','fnmsub','fmla.2d','fmls'))]:
        try: inspect(s)
        except ValueError: continue
        raise RuntimeError('Negative control was accepted')
    print('Controls OK')
else:
    p=Path(sys.argv[1]).resolve(strict=True)
    print('sha256',hashlib.sha256(p.read_bytes()).hexdigest())
    out=subprocess.run([sys.argv[2] if len(sys.argv)>2 else 'objdump','-d','--no-show-raw-insn',str(p)],text=True,stdout=subprocess.PIPE,check=True)
    inspect(out.stdout)
