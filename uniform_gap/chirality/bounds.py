"""Exact checks on the numerical slack in Sections 3--7 and negative controls."""
from fractions import Fraction as F
from math import factorial
import shells


def exp_lower(x):
    return sum(x**j/factorial(j) for j in range(18))


def run():
    pi = F(22, 7)  # upper bound
    t = F(51, 100)
    d = 3*t
    assert (10-d)**2 < 72 and (F(5, 4))**2 > d
    assert 1+t/4*(2/(1-t)+F(1, 2)) < F(17, 10)
    assert 1+F(4, 9)/(1/t-1) < F(17, 10)
    assert (F(1, 2)+t/10)*F(17, 10) < 1
    assert 48-(16+8*d)*2+(8-d)*(4-d) > 0 and 48 > 16+8*d
    assert pi**2/12 < F(91, 100)**2 < F(5, 6)
    assert F(5, 6)*F(3, 2) < F(16, 25)*2 and F(1, 4) < F(16, 25)

    # In (4.4) fourth powers remove all radicals in the final comparison.
    def interpolation(a, b, denominator, delta):
        assert a**3 * b**2 < (F(16, 25)*denominator)**4*delta

    assert exp_lower(F(21, 5)) > 64 and exp_lower(F(7, 2)) > 32
    assert F(5, 6)+(1+F(21, 5))/8 < F(3, 2) < F('1.23')**2
    assert 4/pi > F('1.27') and F(9, 4)**2 > 2*F('1.26')**4
    interpolation(F(7, 4), F('2.14'), F('1.27')*F('1.26'), 64)

    assert F(9, 8)*(F(5, 6)+F(9, 10)+F(33, 75)) < F('2.5')
    assert (pi**2/12)/(1-F(35, 163)**2) < F('.95')**2
    assert F(70, 33) < F('2.13')
    assert F('2.13')**2/2 < F('2.27') < F('12.5')/4
    assert F('2.13')+F('2.27')*F('4.5') < F('12.5')
    assert F('12.5')+F(17*18, 16**2) < 14
    assert F('12.5') < (17-F('12.5'))**2
    assert F(33, 16)*(14*F(32, 31)**2+17)/120 < F('.75')**2
    assert 16/(3*pi) > F('1.69') and F('5.25')**2 > 6*F('1.46')**4
    interpolation(F('1.7')**2+F('.25'), F('2.61'), F('1.69')*F('1.46'), 64)

    assert 3**2*21 > F('3.7')**4
    assert (4/pi)**2*F('8.25')**2 > 12*F('1.73')**4
    assert F('1.92')**2 < F('3.7')
    interpolation(F('.83')+F('.25')/F('3.7'),
                  F('.91')+F('.91')/F('1.92'), F('1.73'), 1)
    assert 4*(F(5, 3)+F(2, 9)+1) < 12
    print("Exact constant inequalities passed.")

    # Wrong but still monic. Preserve the sum of two product coefficients,
    # changing their distribution. The full node check must detect this.
    a, b, m = 20, 22, 15
    xw = [1]*(b+1)
    for j in range(1, m+1):
        xw = [w*((b+2*j)**2-x*x) for w, x in zip(xw, range(-b, b+1, 2))]
    assert len(list(shells.check_lift(a, b, m, xw))) == a+1
    candidate = shells.candidate

    def wrong(r, poly, norm, h0, u, v, y_polys, y_weights):
        z = candidate(r, poly, norm, h0, u, v, y_polys, y_weights)
        if r == 2:
            z[0] += 1
            z[1] -= u[1]/v[2]
        return z

    try:
        shells.candidate = wrong
        list(shells.check_lift(a, b, m, xw))
    except AssertionError as failure:
        trace = failure.__traceback__
        while trace.tb_next:
            trace = trace.tb_next
        from linecache import getline
        line = getline(trace.tb_frame.f_code.co_filename, trace.tb_lineno)
        assert "assert D[r][j]" in line
        print("A wrong monic extension failed the diagonal node test as required.")
    else:
        raise AssertionError("the negative control was accepted")
    finally:
        shells.candidate = candidate


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    run()

