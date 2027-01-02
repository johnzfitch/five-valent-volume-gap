# Extra states in rows

A draft of January 2027. No independent expert has read it, and there is no formal proof.

- *Extra States in Rows*, 18 pages: [`rows.pdf`](rows.pdf), source [`rows.tex`](rows.tex)

It continues [*One State Too Many*](../exceptions/README.md). There an extra state of one large class corresponds to a zero of an odd moment. Most zeros belong to one simple family. Nine others were known for outer spins up to 165, and six of them, all of degree three, had no explanation. This paper explains them.

- **Three infinite rows (Theorem 1.1).** In a suitable coordinate t the zeros of degree three lie in rows. Exactly three rows are infinite. The row t = 0 is the simple family. The rows t = 2 and t = 10 come from the equations x² − 13y² = 36 and y² − 10n² = 9. Every other row is finite, and its zeros can be listed. For t up to 1,000,000 there are only three of them. So the list of zeros of degree three is complete for d ≤ 840,000.
- **One point, two degrees (Theorem 1.2).** Each point of x² − 13y² = 36 with the right remainder gives a zero of some larger degree and a zero of degree three at the same time.
- **Large spins (Theorem 1.3).** For a fixed odd degree, all other zeros satisfy b − a ≤ K (2d + 2)^(4/5). So at every other zero with large spins two of the outer spins are close to each other, compared with their size.
- **Neighbouring shapes (Theorem 1.4).** If the two pairs of shapes differ by (i, −1), there are infinitely many zeros of degree larger than one for i = 3, and none for i = 1, 2, 4, 5.

The paper gives nothing new on the size of the volume gap.

**Related results.** Equations of Pell for zeros of coupling coefficients are known since the 1980s. Section 1 has the references.

**Open.**

- Whether there are infinitely many zeros of degree three outside the three rows.
- Whether there is any zero of degree five outside the simple family.

## The program

The proofs use it for the finite test in Theorem 1.1, for polynomial identities, and for short lists of numbers in Theorem 1.4. Section 6 of the paper names all of them. All of this is done with exact numbers.

```text
python -I -B rows.py
python -I -B rows.py far
python -I -B rows.py search
```

| Command | What it does | Output |
|---|---|---|
| `rows.py` | All identities, certificates and lists. It needs SymPy and python-flint and takes about one minute. | [`rows.txt`](rows.txt) |
| `rows.py far` | The finite test for all rows with t up to 1,000,000. It also needs NumPy and takes about forty minutes on two cores. | [`far.txt`](far.txt) |
| `rows.py search` | All zeros with 2d + 2 ≤ 1300 and odd degree up to 61. It also needs NumPy and takes about twenty minutes. | [`search.txt`](search.txt) |
