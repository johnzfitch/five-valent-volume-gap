from ver import *
import sys,os
D='R:/five-valent-volume-gap/lean/SharpHalfGap/'
LIM=int(sys.argv[1]); base={1:(10844,10461149473071299),0:(10843,10461045648609544)}
for side in (1,0):
    m,l=base[side]; k=0; files=[]; cur=[];tot=0;st=(m,l); nm='Up' if side else 'Dn'
    L=[tuple(map(int,x.split())) for x in open('up.txt' if side else 'dn.txt')]
    def flush():
        global cur,tot,st,k
        body=''; line='  ['
        for q,(w,c) in enumerate(cur):
            t=f'({w}, {c})'+(', ' if q<len(cur)-1 else ']')
            if len(line)+len(t)>98: body+=line.rstrip()+'\n';line='   '
            line+=t
        body+=line
        rng=f'`{st[0]} ≤ M < {m}`' if side else f'`{m} < M ≤ {st[0]}`'
        open(D+f'Cross{nm}{k}.lean','w',encoding='utf-8',newline='\n').write(f'''import SharpHalfGap.CrossCode

/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels {rng}:
{len(cur)} blocks, {tot} steps of the program, evaluated by the kernel.
-/

namespace SharpHalfGap

set_option maxHeartbeats 800000 in
theorem cross{nm}{k} : {nm.lower()}Run {m} {l}
{body}
    {st[0]} {st[1]} = true := by
  decide +kernel

end SharpHalfGap
''')
        print(nm,k,st,(m,l),len(cur),tot); k+=1;cur=[];tot=0;st=(m,l)
    for w,c in L:
        ok,n=fup(m,m+w,c,l) if side else fdn(m-w,m,c,l); assert ok
        if tot and tot+n>LIM: flush()
        cur.append((w,c));tot+=n
        m2=m+w+1 if side else m-w-1; q=2*S0*(w+1)//(m+m2); l+=q if side else -q; m=m2
    flush()
