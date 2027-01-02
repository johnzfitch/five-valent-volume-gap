"""Section 6.5 of "The Sharp Gap with a Repeated Outer Spin".
Rational upper bounds for the middle difference three. h is the number i of the paper, b is 2B."""
from math import isqrt
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

def majorant():
    # On x=0,...,1/2 compare the two nonnegative bounds after
    # squaring, clearing denominators, then translating each subinterval.
    # Substitute x=(j+y)/(2*M), 0<=y<=1.  Lower bound by the
    # constant plus every negative coefficient. Both tests include x=0.
    from math import comb
    M=512
    for p in [[1,95,-273,240,-64],[39,-492,2092,-3264,1600]]:
        # The first polynomial is divided by x, the second multiplied by 25.
        for j in range(M):
            q=[sum(p[i]*comb(i,k)*j**(i-k)*(2*M)**(4-i) for i in range(k,5)) for k in range(5)]
            assert q[0]+sum(min(c,0) for c in q[1:])>0
    print("Both polynomial envelopes verified on",M,"intervals.")

def sums():
    scale=10**12
    # Prefixes of sum H^{-1/2}/sqrt(40) and its first moment.
    base=[0]
    moment=[0]
    for h in range(1,2049):
        H=(h+1)*(h+2)*(h+3)
        t=1+isqrt(scale**2//(40*H))
        base.append(base[-1]+t)
        moment.append(moment[-1]+(h+2)*t)
    largest=F(0)
    for b in range(2,4096):
        s=(b-1)//2
        i=min(s,max(0,(3*(b+4))//40-2))
        q=(base[i]+F(8*moment[i],b+4)+F(8,5)*(base[s]-base[i]))/scale
        if q>largest:
            largest,b0=q,b
    assert largest<F(232,1000)
    print("Finite envelope below .232, worst doubled b",b0)
    # For larger b, sum the constant part to infinity and the linear part
    # to b/2, using the decreasing functions h^(-3/2) and h^(-1/2).
    assert (F(203,1000)-F(base[-1],scale))>0
    assert (F(203,1000)-F(base[-1],scale))**2 > F(4,40*2048)
    assert F(29,1000)**2 > F(16**2,80*4096)
    print("Infinite envelope below .203 + .029 = .232.")
    assert F(11,7)*F(232,1000)+(F(1,2)+F(91,100))/20<F(25,57)
    assert F(22,7)**2 < 12*F(91,100)**2
    print("Total inverse bound below 25/57.")

if __name__=="__main__":
    majorant()
    sums()
