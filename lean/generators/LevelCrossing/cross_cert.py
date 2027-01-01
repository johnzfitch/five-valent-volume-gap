# Writes the certificate files LevelCrossing/Run*.lean and LevelCrossing/Data.lean, and tests every inequality with exact rational numbers.
import sys,os
from cross_run import *
P=360;W=2**P;M0,N,M=240,74,130
R7,S20,H=7,20,56
QB=130;TB=64
CE=[round(t1*W),round(t2*W)];CI=round(sig/4*W);CR=round(p/10**5*W)
dE=2**(P-R7-H);dR=2**(P-S20-H)
eps=[[100,88],[100,100]]           # errors 2^-eps
Mb=[[10,1200],[33,150]]
C=lambda re,im: B(re,im,0)
rnd=lambda v,s: (2*v+(1<<s))//(1<<(s+1))   # nearest integer to v/2^s
vals={}
for i in (0,1):
    for nm,a,b in (("0",0,0),("x",dE,0),("y",0,dR)):
        g=ev(W,M0,N,M,C(CE[i]+a,CI),C(CR+b,0))
        v=[]
        for j in (0,1):
            r,s=rnd(g[j].re,P-QB),rnd(g[j].im,P-QB)
            tol=2**(P-eps[i][j]); d=sub(g[j],C(r<<(P-QB),s<<(P-QB)))
            assert sz(d)<=tol,(i,nm,j,sz(d)/tol)
            v.append((r,s))
        vals[i,nm]=v
WW=2**60;sh=P-60
for i in (0,1):
    g=ev(WW,26,0,44,B(CE[i]>>sh,CI>>sh,2**(60-R7)+2),B(CR>>sh,0,2**(60-S20)+2))
    for j in (0,1): assert sz(g[j])<=Mb[i][j]*WW
# slopes, rounded to 2^-TB
a,b,c={}, {}, {}
for i in (0,1):
    for j in (0,1):
        q=lambda nm: tuple(rnd((vals[i,nm][j][k]-vals[i,"0"][j][k])<<H,QB-TB) for k in (0,1))
        a[i,j],b[i,j],c[i,j]=q("x"),q("y"),vals[i,"0"][j]
        for nm,w in (("x",a[i,j]),("y",b[i,j])):
            for k in (0,1): assert abs(Fr(vals[i,nm][j][k]-c[i,j][k],2**QB)-Fr(w[k],2**(TB+H)))<=Fr(1,2**(TB+H))
eta={}
for i in (0,1):
    for j in (0,1):
        m=Fr(200*Mb[i][j],2**55)+2**56*(Fr(2,2**eps[i][j])+Fr(2,2**(TB+H)))
        k=0
        while Fr(1,2**(k+1))>=m: k+=1
        eta[i,j]=k
f=lambda v: Fr(v,2**TB)
J=[[f(a[0,0][0]),-f(a[0,0][1]),0,f(b[0,0][0])],[f(a[0,1][0]),-f(a[0,1][1]),0,f(b[0,1][0])],
   [0,-f(a[1,0][1]),f(a[1,0][0]),f(b[1,0][0])],[0,-f(a[1,1][1]),f(a[1,1][0]),f(b[1,1][0])]]
def inv(m):
    n=len(m);m=[list(map(Fr,r))+[Fr(int(i==j)) for j in range(n)] for i,r in enumerate(m)]
    for i in range(n):
        k=next(r for r in range(i,n) if m[r][i]!=0);m[i],m[k]=m[k],m[i]
        m[i]=[x/m[i][i] for x in m[i]]
        for r in range(n):
            if r!=i and m[r][i]!=0: m[r]=[x-m[r][i]*y for x,y in zip(m[r],m[i])]
    return [r[n:] for r in m]
A=inv(J)
keys=[(0,0),(0,1),(1,0),(1,1)]
for r in A:
    e1=sum(abs(x)*Fr(1,2**eta[k]) for x,k in zip(r,keys)); e2=sum(abs(x)*(abs(Fr(c[k][0],2**QB))+Fr(1,2**eps[k[0]][k[1]])) for x,k in zip(r,keys))
    print("e1 %.3g <= .1667   e2/2^-57 %.3g <= 1"%(e1,e2*2**57)); 
    assert e1<=Fr(1,6) and e2<=Fr(1,2**57)
import math
for i in (0,1):
    p1,q1,r1=f(a[i,0][0]),-f(a[i,0][1]),f(b[i,0][0]);p2,q2,r2=f(a[i,1][0]),-f(a[i,1][1]),f(b[i,1][0])
    d=p1*q2-q1*p2; k=((abs(p1)+abs(q1))*Fr(1,2**eta[i,1])+(abs(p2)+abs(q2))*Fr(1,2**eta[i,0]))/abs(d); V=(abs(p1*r2-p2*r1)+abs(q2*r1-q1*r2))/abs(d)
    v1=-(p1*r2-p2*r1)/d
    print("branch",i+1,"d",float(d),"kappa",float(k),"V",float(V),"v.im",float(v1),"dsigma/dL",float(-4*v1/2**R7*p/10**5*2**S20))
print("eta",eta)
print({k:(float(f(a[k][0])),float(f(a[k][1])),float(f(b[k][0]))) for k in a})
if len(sys.argv)>1:
    out=sys.argv[1]
    HD='/-\n"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 5: %s\nThe numbers were computed with exact integers by a script; the kernel repeats the whole computation.\n-/\nimport LevelCrossing.%s\n\nnamespace LevelCrossing.Loc\n\nopen Ball ThreeSpin.Sh%s\n\n'
    TL='\nend LevelCrossing.Loc\n'
    S=P-QB
    def tst(i,nm):
        (r1,i1),(r2,i2)=vals[i,nm]
        return "(tst (%d) (%d) (%d) (%d) %d %d)"%(r1<<S,i1<<S,r2<<S,i2<<S,2**(P-eps[i][0]),2**(P-eps[i][1]))
    for i in (0,1):
        for nm,da,db,txt in (("0",0,0,"the values at the centre"),("x",dE,0,"the values after a small step in `E`"),("y",0,dR,"the values after a small step in `ρ`")):
            name="Run%d%s"%(i+1,{"0":"c"}.get(nm,nm))
            with open(os.path.join(out,name+".lean"),"w",encoding="utf8",newline="\n") as fh:
                fh.write(HD%("branch %d, %s."%(i+1,txt),"Param","")+"set_option maxRecDepth 100000 in\ntheorem r%s : fN (2 ^ 360) (fun W => quotE W 240 74 130\n    ⟨%d, %d, 0⟩\n    ⟨%d, 0, 0⟩\n    %s) = true := by\n  decide +kernel\n"%(name[1:],CE[i]+da,CI,CR+db,tst(i,nm))+TL)
    with open(os.path.join(out,"Wide.lean"),"w",encoding="utf8",newline="\n") as fh:
        fh.write(HD%("the runs with the whole bidisc of parameters.","Param",""))
        for i in (0,1):
            fh.write("set_option maxRecDepth 100000 in\ntheorem wide%d : fN (2 ^ 60) (fun W => quotE W 26 0 44 ⟨%d, %d, 9007199254740994⟩ ⟨%d, 0, 1099511627778⟩\n    (tst 0 0 0 0 (%d * 2 ^ 60) (%d * 2 ^ 60))) = true := by\n  decide +kernel\n\n"%(i+1,CE[i]>>sh,CI>>sh,CR>>sh,*Mb[i]))
        fh.write(TL[1:])
    q=lambda n,d: "%d / 2 ^ %d"%(n,d)
    with open(os.path.join(out,"Data.lean"),"w",encoding="utf8",newline="\n") as fh:
        fh.write(HD%("the values and slopes of the four functions at the approximate crossing.","Wide\nimport LevelCrossing.Run1c\nimport LevelCrossing.Run1x\nimport LevelCrossing.Run1y\nimport LevelCrossing.Run2c\nimport LevelCrossing.Run2x\nimport LevelCrossing.Run2y"," Bi Complex\n\nset_option exponentiation.threshold 400"))
        fh.write("/-- the centre: `E` for the two branches, and `ρ` -/\n")
        for i in (0,1): fh.write("noncomputable def e%d : ℝ × ℝ :=\n  (%s,\n    %s)\n"%(i+1,q(CE[i],P),q(CI,P)))
        fh.write("noncomputable def rc : ℝ × ℝ :=\n  (%s, 0)\n\n"%q(CR,P))
        for i in (0,1):
            for j in (0,1):
                t="%d%d"%(i+1,j+1)
                fh.write("noncomputable def c%s : ℂ :=\n  ⟨(%d : ℤ) / 2 ^ 360,\n    (%d : ℤ) / 2 ^ 360⟩\n"%(t,vals[i,"0"][j][0]<<S,vals[i,"0"][j][1]<<S))
                for L,w in (("a",a[i,j]),("b",b[i,j])): fh.write("noncomputable def %s%s : ℂ := ⟨%s, %s⟩\n"%(L,t,q(w[0],TB),q(w[1],TB)))
        fh.write("\ntheorem hr1 : 0.00001 ≤ rc.1 := by norm_num [rc]\n")
        for i in (0,1):
            n=i+1
            fh.write(("""
theorem h@ : 0.031 ≤ e@.1 := by norm_num [e@]
theorem w@ : (∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → Ok ((e@.1 + e@.2 * I) + x / 2 ^ 7) (rc.1 + y / 2 ^ 20)) ∧ Sep (sc g1 e@ rc) (%d : ℕ) ∧ Sep (sc g2 e@ rc) (%d : ℕ) :=
  wide h@ hr1 (by norm_num [e@, abs_le]) (by norm_num [e@, abs_le]) (by norm_num [rc, abs_le]) wide@
"""%(Mb[i][0],Mb[i][1])).replace("@",str(n)))
            for j in (0,1):
                t="%d%d"%(n,j+1)
                fh.write(("""
theorem k%s : Cert (sc g%d e%d rc) %d (1 / 2 ^ %d) (1 / 2 ^ %d) c%s a%s b%s := by
  have h0 := (point (x := 0) (y := 0) h@ hr1 (by norm_num) (by norm_num) (by norm_num [e@]) (by norm_num [e@]) (by norm_num [rc]) run%dc).%d
  have hx := (point (x := 1 / 2 ^ 56) (y := 0) h@ hr1 (by norm_num [abs_le]) (by norm_num) (by norm_num [e@]) (by norm_num [e@]) (by norm_num [rc]) run%dx).%d
  have hy := (point (x := 0) (y := 1 / 2 ^ 56) h@ hr1 (by norm_num) (by norm_num [abs_le]) (by norm_num [e@]) (by norm_num [e@]) (by norm_num [rc]) run%dy).%d
  push_cast at h0 hx hy
  refine cert_of (ε := 1 / 2 ^ %d) (τ := 2 / 2 ^ %d) (by simpa using w%d.2.%d) (by rw [c%s]; push_cast; refine h0.trans ?_; norm_num) (by refine hx.trans ?_; norm_num)
    (by refine hy.trans ?_; norm_num) (slope_le ?_) (slope_le ?_)
    (by norm_num)
  · norm_num [abs_le, abs_of_nonneg, abs_of_nonpos]
  · norm_num [abs_le, abs_of_nonneg, abs_of_nonpos]
"""%(t,j+1,n,Mb[i][j],eps[i][j],eta[i,j],t,t,t,n,j+1,n,j+1,n,j+1,eps[i][j],TB+H,n,j+1,t)).replace("@",str(n)))
        fh.write(TL)
    with open(os.path.join(out,"Inverse.lean"),"w",encoding="utf8",newline="\n") as fh:
        fh.write(HD%("the approximate derivative of the four real equations and its exact inverse.","Data"," Bi Matrix\n\nset_option exponentiation.threshold 400"))
        s=lambda w: q(w,TB)
        ent=lambda x: "%d / %d"%(x.numerator,x.denominator)
        fh.write("noncomputable def Jm : Matrix (Fin 4) (Fin 4) ℝ :=\n  !![%s]\n"%(";\n    ".join(", ".join(r) for r in (
          (s(a[0,0][0]),"-(%s)"%s(a[0,0][1]),"0",s(b[0,0][0])),(s(a[0,1][0]),"-(%s)"%s(a[0,1][1]),"0",s(b[0,1][0])),
          ("0","-(%s)"%s(a[1,0][1]),s(a[1,0][0]),s(b[1,0][0])),("0","-(%s)"%s(a[1,1][1]),s(a[1,1][0]),s(b[1,1][0]))))))
        fh.write("noncomputable def Am : Matrix (Fin 4) (Fin 4) ℝ :=\n  !![%s]\n"%(";\n    ".join(", ".join(ent(x) for x in r) for r in A)))
        fh.write("""
theorem jm_eq : jac a11 b11 a12 b12 a21 b21 a22 b22 = Jm := rfl

theorem jm_am : Jm * Am = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Jm, Am, Matrix.mul_apply, Fin.sum_univ_four]

theorem am_1 (i : Fin 4) : |Am i 0| * (1 / 2 ^ %d) + |Am i 1| * (1 / 2 ^ %d) + |Am i 2| * (1 / 2 ^ %d) + |Am i 3| * (1 / 2 ^ %d) ≤ 1 / 6 := by
  fin_cases i <;> norm_num [Am, abs_div]

theorem am_2 (i : Fin 4) : |Am i 0| * (|c11.re| + 1 / 2 ^ %d) + |Am i 1| * (|c12.re| + 1 / 2 ^ %d) + |Am i 2| * (|c21.re| + 1 / 2 ^ %d) +
    |Am i 3| * (|c22.re| + 1 / 2 ^ %d) ≤ 1 / 2 ^ 57 := by
  fin_cases i <;> norm_num [Am, c11, c12, c21, c22, abs_div]
"""%(eta[0,0],eta[0,1],eta[1,0],eta[1,1],eps[0][0],eps[0][1],eps[1][0],eps[1][1]))
        fh.write(TL)
