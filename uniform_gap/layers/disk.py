"""Certificate for the gap-one disk constant. Needs python-flint, no NumPy.

Arb operations enclose the exact values. All inputs are integers or dyadic
rationals. Each finite upper array is completed by its exact residual on
horizontal index zero. The paper proves the estimates beyond each cutoff.
"""
from pathlib import Path
from flint import arb, arb_poly, ctx

if not __debug__:
    raise RuntimeError("Assertions required")

ctx.prec = 128
D = [arb(1)]
for j in range(1, 8193):
    D.append(D[-1]*(2*j+1)/(2*j))


def witness(name, n):
    values = Path(__file__).with_name(name+".txt").read_text(encoding="ascii").split()
    assert len(values) == n+1
    return [arb(int(x))/2**48 for x in values]


def row(i, b):
    return arb_poly([D[j]*D[i-j] for j in range(min(i,b)+1)])*(arb(1)/(2*(i+1)*(i+2)))


def lower():
    b, I = 192, 8192
    y = witness("lower", b)
    rev = arb_poly(y[::-1])
    val = 2*sum(y)
    for i in range(I+1):
        p = rev*row(i, b)
        val -= (2*i+3)*sum(p[j]**2 for j in range(b+1))
    tail_poly = arb_poly([abs(x) for x in reversed(y)]) * arb_poly(D[:b+1])
    tail = 2*sum(tail_poly[j]**2 for j in range(b+1))/(3*(I+2))
    print("lower finite dual", val, "penalty", tail, flush=True)
    assert val-tail > arb(2471)/1000


def reference(i, last):
    if not i:
        return arb_poly([1]+[-arb(4)/(5*l*l) for l in range(1,last+1)])
    s = -arb(18)*(i*i+3*i-1)/((2*i+1)*(2*i+5))
    v = arb(3*i**3+6*i*i-10*i+4)/(2*i+1)
    return arb_poly([arb(9)/(2*i+1)] +
                    [2*(s+v*(2*h-1)/((h-1)**2))/(h*h)
                     for h in range(i+1,i+last+1)])


def upper():
    H = 1280
    t = arb_poly(witness("upper", H)[::-1])
    diff = arb_poly([])
    val = arb(0)
    for i in range(H+1):
        p = row(i,H)
        rev = p*t
        x = arb_poly([(2*i+3)*rev[H-l] for l in range(H-i+1)])
        diff += p*(reference(i,H-i)-x)
        val += sum(u**2 for u in x)/(2*i+3)
    assert diff.degree() <= H
    correction = 4*sum(u**2 for u in diff).sqrt()/arb(3).sqrt()
    bound = (val.sqrt()+correction)**2 + arb(5)/H
    print("upper finite norm squared", val, "correction norm", correction)
    print("upper with tail", bound)
    assert bound < arb(2485)/1000


if __name__ == "__main__":
    lower()
    upper()
    print("PASS. 2471/1000 < disk minimum at m=1 < 2485/1000.")
