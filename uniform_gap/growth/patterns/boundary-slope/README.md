# The slope of the boundary determinant

A draft of 2 January 2027. No independent expert has read it, and there is no formal proof.

- *The Slope of the Boundary Determinant*, 13 pages: [`slope.pdf`](slope.pdf), source [`slope.tex`](slope.tex)

It continues [*Logarithms at the Physical Boundary*](../logarithms/README.md). There a determinant of size n decides how certain directions of the half-strip behave at infinity. After a large explicit factor is taken out, a function Cₙ(x) on 0 ≤ x ≤ 1 remains, with Cₙ(0) = 1. In numbers it is positive, and nobody knows why.

- **The slope (Theorem 1.1).** For every n the slope of Cₙ at x = 0 is negative. There is an exact formula with positive terms. For large n the slope is ½ − √(n/π) (1 + 3/(16n) + …), and all further terms can be computed.
- **Moments (Theorem 1.2).** The determinant is a determinant of moments. The densities are solutions of an explicit integral equation with the complementary error function.
- **Both signs (Proposition 1.3).** For every even n, and for n = 3 and n = 5, the density of the corresponding multiple integral has both signs. So for these n the formula does not show directly that the determinant is positive.
- **A guess for the whole curve (not proved).** Cₙ(x) is close to √((1 + x) exp(nx²) erfc(√n x)). This has no free parameter. For n = 9 the error is below 0.32% at five points. Section 8 has the first correction in closed form, found from numbers. With it the error is below 0.09%.

The paper gives nothing new on the volume gap.

**Open.**

- Whether Cₙ is positive on the whole interval for every n.
- A proof of the guess, or of its first correction.
- Whether the density has both signs for odd n ≥ 7.

## The programs

The proofs do not use them. Proposition 1.3 for n = 3 and n = 5 rests on a theorem of the earlier paper that was proved with ball arithmetic.

| Program | What it does | Output |
|---|---|---|
| [`slope.py`](slope.py) | The identities of Section 4, the slopes in three ways, the first five coefficients of the expansion with exact fractions, the moments for n = 1, and the two tables of Section 8 with errors. It needs SymPy and mpmath and takes about half a minute. | [`slope.txt`](slope.txt) |
| [`local.py`](local.py) | The first eight Taylor coefficients for n = 10, 20, 40, 64 in ball arithmetic, and their limits. It needs python-flint and mpmath and takes about ten minutes. | [`local.txt`](local.txt) |

```text
python -I -B slope.py
python -I -B local.py
```
