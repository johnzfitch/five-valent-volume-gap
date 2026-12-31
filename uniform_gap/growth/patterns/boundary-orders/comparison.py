"""The certificate for Lemma 8.1 of Which Frequencies Can the Mean See?, in rational arithmetic.

Bernstein coefficients of the two polynomials P and S on 32 equal subintervals
of [0,1], see (8.5). All are positive. Standard library only.
"""
from fractions import Fraction as Q
from math import comb

def certify(poly, N):
    """Verify strictly positive Bernstein coefficients on N equal subintervals."""
    d = len(poly)-1
    low = []
    for j in range(N):
        p = [sum(poly[i]*comb(i,k)*j**(i-k)/N**i for i in range(k,d+1))
             for k in range(d+1)]
        low.extend(sum(p[k]*Q(comb(i,k),comb(d,k)) for k in range(i+1))
                   for i in range(d+1))
    print('degree',d,'least coefficient',min(low),float(min(low)))
    assert min(low)>0

def main():
    p = [Q(1),Q(-2832383,10**6),Q(2797277,10**6),Q(-964088,10**6)]
    h = [Q(1)]
    for i in range(5):
        h.append(h[-1]*Q((2*i-3)*(2*i+5),4*(i+1)*(i+3)))
    h.append(Q(98,1000)-sum(h))
    def I(k):
        return sum(a*sum(Q((-1)**i*comb(j,i),k+2+2*i) for i in range(j+1))
                   for j,a in enumerate(h))
    r = [Q(0)]*(len(p)+2)
    for k,c in enumerate(p):
        u = I(k)
        v = Q(1,k+4)-I(k+2)
        r[k]   += c*(Q(15,4)-Q(4+k,2)-Q(105,16)*u)
        r[k+1] += c*(Q(15,4)-(4+k)-Q(105,32)*(u+v))
        r[k+2] -= c*Q(4+k,2)
    certify(p,32)
    certify(r,32)
if __name__ == '__main__':
    main()
