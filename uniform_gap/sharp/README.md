# The Sharp Five-Valent Gap at Common Spin One Half

Draft of 30 December 2026, 18 pages: [`sharp.pdf`](sharp.pdf), source [`sharp.tex`](sharp.tex). No independent expert has read it. Both theorems are proved in Lean 4. [The table](../statements.md#the-sharp-five-valent-gap-at-common-spin-one-half) has the list. On 31 December one sentence in Section 2.2 got its reason: why the inequality is strict for K < M.

Let T = J₁·(J₂×J₃ + J₄×J₅) on the invariant space of five spins, with common spin j₁ = ½. All statements are on the moduli of the eigenvalues of 8T. The dimensionless volume is the square root.

- **Theorem 1.1.** For each largest spin j the least nonzero modulus belongs to the outer spins j − ½, j, j, j in some order, and to no others. It increases strictly with j. So the constant 2√(18 − 2√41), conjectured in *The Volume Gap at Five-Valent Vertices*, v1.2.0, holds when the common spin is ½.
- **Theorem 1.2.** A phase formula for the low spectrum of this family, and of four equal outer spins at common spin 1. The lowest eigenvalues, in units of M/log M with M = 2j, tend to π and 2π.
- **Proposition A.1.** The first ratio passes π exactly at M = 10844. The second stays below 2π. This is the only place where a proof uses a computer, for M below 50,000.

The constant for every common spin is still a conjecture. It is proved for common spin ½ here and for common spin 1 in v1.2.0. [*The Sharp Gap with a Repeated Outer Spin*](../repeated_spin/README.md) proves it if two outer spins are equal, and in several other cases. The proofs take three things from v1.2.0: the symmetry in the outer spins (Section 4), the chain at common spin ½ (Appendix A) and the pencil at common spin 1 (Section 6).

## The programs

```text
python -I -B crossing.py
python -I -B check.py
python -I -B phase.py
python -I -B spin.py
```

They were run with Python 3.14.6 and again with Python 3.10.12, and gave the same output, which is in [`results/`](results). Only `spin.py` needs SymPy (1.14.0).

1. [`crossing.py`](crossing.py) proves the finite part of Proposition A.1 with outward integer rounding. It groups the levels M = 3 to 49,999 into 4,823 blocks by Theorem 1.1. [The transcript](results/crossing.txt) has the hashes of the accepted blocks. Each hash is over the ASCII lines `m n q side`, with one space between the fields and a line feed at the end. Here m is the matrix size that was tested, n the other end of the block, q the integer trial numerator in units of 10⁻²⁴, and the side is −1 below the crossing and 1 above it.
2. [`check.py`](check.py) checks the rational margins of the tail estimate and the table of the appendix. It also tests the minimiser on 105,664 assignments through M = 48, with another pairing and exact leading minors.
3. [`phase.py`](phase.py) bounds the error in the phase formula for four low eigenvalues of each family at four sizes. The entries of [its table](results/phase.txt) are in billionths. These 32 checks say nothing about other sizes.
4. [`spin.py`](spin.py) compares the characteristic polynomials of the two difference equations with a calculation from the spin generators, for M = 2 to 5.

The source uses the etch-and-sketch style files and LuaLaTeX.
