"""Rigorous interval checks for the polynomial extension in slope.tex.

Run with python -I -B certificate.py and python-flint installed.
No floating-point sample can close a box. All tests deciding positivity
and exclusion use Arb. Splits are dyadic and use both closed children.
"""
if __name__ == "__main__":
    import flint
    from flint import arb as R
    flint.ctx.prec = 80


def initial(lo, hi):
    # t = s^(-1/4), so no extraction of a fourth root at zero is needed.
    t = R(lo).union(R(hi))
    h = t**4
    q = (3 - 9*h/4).sqrt()
    d = t*t*q
    r = (1-d)/(1+d)
    c = R(3)/20
    price = c*R(2).sqrt()+t*((1+2*h)/3 + d+h)
    prob = R(1)
    for i in range(1, 9):
        prob *= r*(2-(i+1)*h)/(2+i*h)
        b = 2*(i+1)/R((2*i+1)*(2*i+3))
        step = (c/((i+1)*(R(i+2).sqrt()+R(i+1).sqrt()))
                + t/2*(b+(i+1)*h*(R(3)/2-1/R(2*(2*i+1)*(2*i+3)))+2*d+(i+2)*h))
        price += prob*step
    # For the tail, q = d/t^2 including its continuous value at zero.
    tail = (c/3 + (1-d)/(8*(8*q).sqrt())
            + t/2*(1-d)*(1 + (56*d+3*(1+d))/(4*q*q)))
    return (1-h/2)*(price+prob*tail)/(1+d)


def initial_proof():
    # 46/100 > (2/45)^(1/4), and 579/1000 is below the target.
    if not (45*46**4 > 2*100**4 and 4**4*108*579**4 < 5**5*1000**4):
        raise ArithmeticError("endpoint or constant")
    stack = [(0, 0.4609375)]
    steps = 0
    while stack:
        lo, hi = stack.pop()
        z = initial(lo, hi)
        if 1000*z < 579:
            steps += 1
            continue
        mid = (lo+hi)/2
        if hi-lo <= 2**-40:
            raise ArithmeticError((lo, hi, z))
        stack.extend([(lo, mid), (mid, hi)])
    print("Initial sum certified on [0, 59/128], boxes", steps, flush=True)


def check(n,x,z):
    # 0 for a pass, -1 for a box outside the domain, and a positive
    # index for an inconclusive coefficient. A, Z are divided by x.
    a=n*x
    w=x*x*z**4
    if 3*w>2 or w*(2+43*n)>2:
        return -1
    y=z*z
    h=1+a
    d=(1-n*w/2)/(2+a)
    dm=(1-n*w/2)/(2-a)
    l=(1-n*w).sqrt()/(1-n).sqrt()
    L=(1-w)/((1-n)*(1+l))
    b=(1-n).sqrt().sqrt()
    e=(1-n*w).sqrt().sqrt()
    Q=(w*(1+e+e*e)/((1+e)*(1+e*e))+
        (1+b+b*b+b**3+b**4+b**5+b**6)/((1+b)*(1+b*b)*b**7))/e**3
    A=(y*y*h+2-n-w*(1-n))/(2+a)
    Z=y*(2+n-(1+n/2)**2*w).sqrt()
    v=(A+Z)/2
    V=x*v
    g=((3-a*a/2)*y*y-2+n+w*(1-n))/(4-a*a)
    p=v*(Q*(v-n)-2)-(1-a)*g*(1+n*Q*(1+2*V-a*x*g)/2)
    dp=Q*(2*v-n)-2-(1-a)*g*a*Q
    l0=l/(1-a*d)
    G=l0/h.sqrt()*(1/(1+h.sqrt())-(dm-d)/(1-a*dm))
    J=l0*d
    F=L+x*J
    C=20*z/(3*h.sqrt())
    K=Q*h
    W=C*K
    r=C*p-G
    r1=C*dp
    r2=C*Q
    vm=v-n*d
    D0=(1+V)**2*J+(1-V)*vm*F+(1+V)*W*v*vm
    D1=2*x*(1+V)*J+(1-2*V+a*d)*F+W*(x*v*vm+(1+V)*(v+vm))
    D2=-x*L+W*(x*(v+vm)+(1+V))
    F0=vm*F+(1-V)*J
    S0=v*v*(1+V)
    S1=v*(2+3*V)
    S2=1+3*V
    N0=r*D0+4*v*F*J+W*S0*F0

    N1=r*D1+r1*D0+4*F*J+W*(S1*F0+S0*L)
    if not N1>0:return 2
    if not N0>0:
        # Retain the difference of the two arguments in E^2.
        aa=x*A
        JJ=G+C*(2*v+n*Q*v*(1+V)+(1-a)*g*(1+n*Q*(1+2*V-a*x*g)/2))
        p0=JJ*(F0+W*v*vm)
        if not JJ>0 or not p0>0:return 1
        if not N0+p0*(20*(aa-V)-(1-V))/100>0:return 1
        if not N1>p0*19*x/100:return 1
    # N2 stores (coefficient 2 - x*L*G)/C. The fallback checks the full coefficient.
    N2=p*D2-G*K*(x*(v+vm)+(1+V))+dp*D1+Q*D0+K*(S2*F0+S1*L)
    if not N2>0 and not r*D2+r1*D1+r2*D0+W*(S2*F0+S1*L)>0:return 3
    # Coefficient 3 is C*N3. Coefficient 4 is C**2*K*N4+C*(K-Q)*x*L.
    N3=r*K*x+dp*D2+Q*D1+K*(x*F0+S2*L)
    if not N3>0:return 4
    N4=dp*x+Q*(x*(v+vm)+(1+V))
    if not N4>0:return 5
    return 0

def run(label,nbox):
    # Every bisected endpoint is dyadic. The fixed 1/k input is already a ball.
    count=[0]*7
    depth=0
    stack=[((nbox,(0,1),(0,2.5)),0)]
    while stack:
        box,level=stack.pop()
        depth=max(depth,level)
        c=check(*(R(l).union(R(r)) for l,r in box))
        count[c]+=1
        if c>0:
            # Splitting order affects speed only.
            axes = (1,2) if isinstance(nbox[0], R) else (0,1,2)
            j=max(axes,key=lambda i:(box[i][1]-box[i][0])*(2,.5,2)[i])
            l,r=box[j]
            if r-l<1e-9 or level>=100:
                raise ArithmeticError((box,c))
            m=(l+r)/2
            if not l < m < r:
                raise ArithmeticError("unsplit interval")
            stack.append((box[:j]+((m,r),)+box[j+1:],level+1))
            stack.append((box[:j]+((l,m),)+box[j+1:],level+1))
    if sum(count[1:6])+1!=count[0]+count[6]:
        raise ArithmeticError("Incomplete bisection tree")
    print(label,count[0],count[6],sum(count[1:6]),depth,flush=True)
    return count

if __name__=='__main__':
    print("python-flint",flint.__version__,"precision",flint.ctx.prec)
    initial_proof()
    print("k certified excluded bisected max_depth")
    totals=[]
    for j in range(2,64):
        n=1/R(j)
        totals.append(run(j,(n,n)))
    totals.append(run(">=64",(0,1/64)))
    print("PASS. Totals [certified, bisections by coefficient 0..4, excluded]")
    print([sum(column) for column in zip(*totals)])
