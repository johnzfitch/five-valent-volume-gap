"""Check the disk witnesses again with scaled integers only.

There are no ball operations or floating-point calculations. Polynomial
multiplication uses FLINT integer polynomials and each inequality below
is an integer comparison. The paper supplies the two infinite tails.
"""
from pathlib import Path
from flint import fmpz_poly

if not __debug__:
    raise RuntimeError("Assertions required")

S = 2**72


def witness(name, n):
    v = [int(a)*(S//2**48) for a in Path(__file__).with_name(
        name+".txt").read_text(encoding="ascii").split()]
    assert len(v) == n+1
    return v


def scaled_coefficients(N):
    # d_i=(2i+1) binom(2i,i)/4**i.
    u, a = 1, []
    for i in range(N+1):
        a.append((S*(2*i+1)*u) >> (2*i))
        u, r = divmod(u*(4*i+2), i+1)
        assert r == 0
    return a


D = scaled_coefficients(8192)


def lower():
    b, I = 192, 8192
    y = witness('lower', b)
    assert min(y) >= 0
    rev = fmpz_poly(y[::-1])
    # All terms to be subtracted are nonnegative. Round upwards.
    value = 2*sum(y)*S**3
    for i in range(I+1):
        denom = 2*(i+1)*(i+2)*S
        row = [((D[j]+1)*(D[i-j]+1)+denom-1)//denom
               for j in range(min(i,b)+1)]
        p = fmpz_poly(row)*rev
        value -= (2*i+3)*sum(int(p[k])**2 for k in range(b+1))
    p = fmpz_poly([a+1 for a in D[:b+1]])*rev
    denom = 3*(I+2)
    value -= (2*sum(int(p[k])**2 for k in range(b+1))+denom-1)//denom
    print("lower floor at 1e-9", value*10**9//S**4, flush=True)
    assert 1000*value > 2471*S**4


def reference(i, l):
    # Compute from the four recurrence terms directly, in units of S.
    # Each entry differs from S*X by at most four.
    def term(u, v, num, den):
        if u<=0 or v<0:
            return 0
        return 2*S*u**3*num//((u+v)**2*den)
    return (S*(l==0) + term(i,l,1,1) + term(i,l-1,1,1)
            - term(i-1,l,2*i+4,2*i+1) - term(i+1,l-1,2*i+2,2*i+5))


def upper():
    H = 1280
    rev = fmpz_poly(witness("upper",H)[::-1])
    charge, err = 0, 0
    residual = fmpz_poly([])
    for i in range(H+1):
        denom = 2*(i+1)*(i+2)*S
        row = [D[j]*D[i-j]//denom for j in range(i+1)]
        # Each true S*B_ij lies in [row_j, row_j + 2].
        assert all((D[j]+1)*(D[i-j]+1) <= (row[j]+2)*denom
                   for j in range(i+1))
        P = fmpz_poly(row)
        trial = rev*P
        y = [(2*i+3)*int(trial[H-l])//S for l in range(H-i+1)]
        charge += (sum(a*a for a in y)+2*i+2)//(2*i+3)
        diff = [reference(i,l)-c for l,c in enumerate(y)]
        residual += P*fmpz_poly(diff)
        # l1 norm of convolution is at most the product of l1 norms.
        err += 2*(i+1)*(sum(map(abs,diff))+4*len(diff)) + sum(row)*4*len(diff)
    # charge/S**2 bounds the finite cost and eps/S**2 bounds ||e||_1.
    eps = err + sum(abs(int(a)) for a in residual)
    # The norm of the correction is at most 4*eps/S**2. Use
    # sqrt(charge/S**2) <= 2 to bound the cross term.
    assert charge < 4*S*S
    total = (charge+16*eps)*S*S+16*eps**2
    value, denom = H*total+5*S**4, H*S**4
    print("upper ceiling at 1e-9", (value*10**9+denom-1)//denom)
    assert value*1000 < 2485*denom


if __name__ == "__main__":
    lower()
    upper()
    print("PASS by integer inequalities. 2.471 < E_1 (disk) < 2.485.")
