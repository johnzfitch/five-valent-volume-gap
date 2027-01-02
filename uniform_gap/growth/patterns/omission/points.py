"""The integral points used in Lemma 6.1 of "Which Spin to Leave Out".

Needs SageMath, for instance the packages passagemath-schemes, passagemath-eclib, passagemath-pari and
passagemath-symbolics. Run: python points.py > points.txt
"""
import passagemath_schemes
from sage.all__sagemath_schemes import EllipticCurve

E = EllipticCurve([0, -1, 0, -15, -9])
print("curve", E.ainvs(), " conductor", E.conductor(), " torsion", E.torsion_subgroup().order())
gens = E.gens(proof=True)
print("generators, proved:", [tuple(p) for p in gens])
pts = E.integral_points(mw_base=gens, both_signs=False)
print("integral points up to the sign of y:", [(p[0], abs(p[1])) for p in pts])
roots = [(p[0], h) for p in pts for h in range(200) if p[0] + 3 == 8 * h * h]
print("with x + 3 = 8 h^2:", roots)
