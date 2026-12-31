from shells_cdat import *
import sys,os
N,p=72,14
ZK=[20,26,32,38,44,50,58,66,76,90,108,135,243,405,729,1215,2187,3645,6561]
Nc=[int(min(N,max(24,2*U/b))) for a,b in zip(ZK,ZK[1:])]
D='R:/five-valent-volume-gap/lean/SquareRootGrowth/'
if __name__=="__main__":
    if os.path.exists('cert.pkl') and len(sys.argv)<2: tab=pickle.load(open('cert.pkl','rb'))
    else:
        s=solve_(N,ZK,p,Nc)
        for b in (54,55):
            tab=rnd(s,N,ZK,p,b,Nc);q,o=check(ZK,tab);print(b,q,flush=True)
            if q<3.1366: break
        pickle.dump(tab,open('cert.pkl','wb'))
    print(Nc,sum(Nc))
    q,o=check(ZK,tab);L=lcm(*range(1,47))
    li=lambda a:f'p {a}' if a>=0 else f'm {-a-1}'
    parts=[[] for _ in range(4)]
    sz=0
    for c,cell in enumerate(tab):
        w=f'/-- the cell {c}, `{ZK[c]} ≤ Z ≤ {ZK[c+1]}` -/\ndef tab{c} : List (List Int) := [\n'
        rows=[]
        for l in cell:
            line='  [';out=[]
            for i,a in enumerate(l):
                q_=li(a)+(', ' if i<len(l)-1 else '')
                if len(line)+len(q_)>116: out.append(line.rstrip());line='    '
                line+=q_
            rows.append('\n'.join(out+[line+']']))
        w+=',\n'.join(rows)+']\n'
        parts[c*4//len(tab)].append(w)
    for k,P_ in enumerate(parts):
        open(D+f'CertTab{k+1}.lean','w',encoding='utf8').write(f'''/-
"Square-root growth in the five-spin crossover", Section 9: the trial function, part {k+1} of 4 (generated). One list of
coefficients in the local variable for each of the modes `sin (n + 1/2) t`.
-/
namespace SquareRootGrowth.Cert

local notation "p" => Int.ofNat
local notation "m" => Int.negSucc

'''+'\n'.join(P_)+'\nend SquareRootGrowth.Cert\n')
    B=[]
    for c,(mm,kk) in enumerate(o):
        h=ZK[c+1]-ZK[c];a=mm/h*L;b=kk*64*U**4*h*L;assert a.denominator==1==b.denominator
        B.append((int(a),int(b)))
    pickle.dump(B,open('certB.pkl','wb'))
