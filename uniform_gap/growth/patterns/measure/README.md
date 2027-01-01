# What the exponent measures

A draft of 31 December 2026. No independent expert has read it, and there is no formal proof.

- *What the Exponent Measures*, 24 pages: [`measure.pdf`](measure.pdf), source [`measure.tex`](measure.tex)

[*One Equation in the Exponent*](../exponent/README.md) tests the states of the equal-weight operator T with the function Γ(1 + l + s)/Γ(1 + l − s) of a pair spin l, where s is a complex number. It was a tool there. This paper says what the test measures, and it treats unequal outer spins.

- **Three readings (Theorem 1.1).** For imaginary s the test is the operator that exchanges two neighbouring spins. At whole numbers it is a polynomial. On the line Re s = −½ it is a Fourier transform that loses nothing.
- **Any five spins (Theorem 1.2).** T and the second conserved operator Q join four neighbouring exponents. The matrices have at most the size 2J + 1, where J is the common spin, whatever the outer spins are. Three exponents are not enough in general.
- **Two reflections (Theorem 1.3).** For J = 1 and four equal outer spins T is, up to signs, a sum of two reflections in the plane of the exponent.
- **The quarter turn (Theorem 1.4).** In this case the cyclic move of the four outer spins commutes with T. On the positive levels its eigenvalues are i, −i, i, −i, and so on, exactly and for every size.
- **Unequal outer spins (Theorem 1.5).** For J = 1 the squared levels are the squares of the singular values of one matrix minus one square. The matrix comes from two reflections, and its transpose is the same matrix for another pairing.
- **When a pole comes back (Theorem 1.6).** For large spins the levels at J = 1 have an expansion whose coefficients can have poles at −1, −4, −9, and so on. The three differences of the outer spins decide which poles occur, at which order they begin, and what the first coefficients are.

**Related results.** The transform in Theorem 1.1 is a special case of one by Koelink. Poles that come back with a higher multiplicity are known from Mathieu's equation. Section 1 has the references.

**Open.**

- A short form of Theorem 1.2 for J > 1, like the two reflections at J = 1.
- The energy for unequal outer spins. Theorem 1.6 is about the level and the phase only.

[*Moving One Spin Around the Other Three*](../moving/README.md) continues this paper. It shows that the matrix in Theorem 1.5 is a change of the pairing of four spins.

## The programs

No proof depends on a computation.

```text
python -I -B exchange.py
python -I -B poles.py
```

| Program | What it does | Output |
|---|---|---|
| [`exchange.py`](exchange.py) | Theorems 1.1 to 1.5 on matrices built from spin matrices, in floating point, and Theorem 1.3 in exact arithmetic. It needs NumPy, SciPy and SymPy and takes about ten seconds. | [`exchange.txt`](exchange.txt) |
| [`poles.py`](poles.py) | Theorem 1.6 through the order six for all differences up to 5, in exact arithmetic, and a comparison with [`orders.py`](../mirror/orders.py). It needs SymPy and takes about three minutes. | [`poles.txt`](poles.txt) |

[`spins.py`](spins.py) has the spin matrices that both papers use.
