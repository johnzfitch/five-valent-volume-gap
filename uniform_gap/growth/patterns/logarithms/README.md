# Logarithms at the physical boundary

A draft of 1 January 2027. No independent expert has read it, and there is no formal proof.

- *Logarithms at the Physical Boundary*, 15 pages: [`logarithms.pdf`](logarithms.pdf), source [`logarithms.tex`](logarithms.tex)

It continues [*Which Frequencies Can the Mean See?*](../boundary-orders/README.md). On the left end of the half-strip the mean of a zero mode over the angle can be any function of the radius, except for n missing directions. This paper studies them if the two differences within the pairs of outer spins are equal, m = n.

| Where | What is proved | For |
|---|---|---|
| physical boundary | Only one missing direction is analytic. The others have logarithms, up to the power n − 1. A turn around the boundary is a single Jordan block (Theorem 1.1). | all n |
| infinity | The orders are exactly 2, 4, …, 2n (Theorem 1.2). | n = 3, 4, 5, and n = 1, 2 before |
| in between | There are directions with at least 4, 6, 8 zeros (Theorem 1.2). | n = 3, 4, 5 |
| in between | A Wronskian determinant is positive everywhere (Theorem 1.3). | n ≤ 4 |

So the missing directions can have more zeros than one expects from n functions, and the orders at infinity are still the conjectured ones.

**Why there are logarithms.** The first one is necessary if a certain number is not zero. This number is a mean of squares, by a formula of Clausen from 1828.

**A law in numbers.** For n ≤ 9 the determinant is 2^(n(n−1)/2) x^(n(n−1)) (1+x)^(−2n²) times a number between one half and one, with x = tanh s. The factor at x = 1 is the one of Hilbert's matrix. If the last number is positive for all n, the orders at infinity are proved for all equal pairs.

## The programs

Theorems 1.2 and 1.3 depend on `jets.py` and `wronskian.py`. They use ball arithmetic and need python-flint 0.9.0. The bounds are proved in Sections 4 and 6.

```text
python jets.py 3 435
python jets.py 4 700
python jets.py 5 1050
python wronskian.py 3 555
python wronskian.py 4 990
python logarithms.py
```

| Program | What it does | Output |
|---|---|---|
| [`jets.py`](jets.py) | The orders at infinity and the zeros for (3, 3), (4, 4) and (5, 5). The last run takes several minutes and several gigabytes. | [`certificates.txt`](certificates.txt) |
| [`wronskian.py`](wronskian.py) | The sign of the determinant on the whole interval for n = 3 and n = 4. | [`certificates.txt`](certificates.txt) |
| [`logarithms.py`](logarithms.py) | An independent test of the solutions by quadrature, and the numbers of Section 8. It needs NumPy, SciPy, mpmath and python-flint and takes about a quarter of an hour. | [`logarithms.txt`](logarithms.txt) |
