# The operator on the half-strip

Three drafts of 30 December 2026. No independent expert has read them, and there are no formal proofs.

- *The Spectrum on the Half-Strip*, 17 pages: [`strip.pdf`](strip.pdf), source [`strip.tex`](strip.tex)
- *Which Angular Modes Reach the Far End?*, 8 pages: [`modes.pdf`](modes.pdf), source [`modes.tex`](modes.tex)
- *Harmonic Numbers in the Five-Spin Gap*, 9 pages: [`harmonic.pdf`](harmonic.pdf), source [`harmonic.tex`](harmonic.tex)

They continue the two papers in the [folder above](../README.md). Let T be the equal-weight operator, J the common spin and B the second smallest of the four outer spins. Write q₁ ≤ q₂ ≤ … for the positive eigenvalues of 8T. The outer spins are j, j, j − (λ+1)/4 and j − (λ−1)/4 for a fixed odd integer λ. For λ = 1 they are j, j, j, j − ½. Put a = 2j + 1, and let (J + ½)/√a tend to a positive number c.

- **The limit exists (first paper, Theorem 1.1).** For each k, q_k/(2a) tends to σ_k, the k-th singular value of a differential operator on a half-strip. So q₁/(J√j) has a limit on the half-step family for every c, and it is below 3.09 when J is near 2√j. The inverses of the matrices converge in operator norm (Theorem 8.1). This answers the question that *Square-Root Growth on the Half-Step Family* left open.
- **All low levels for small c (second paper, Theorem 1.1).** Put L = log(1/c²). As c tends to zero, L σ_i tends to the i-th number of an explicit list. The first number is π/2 for λ > 0 and π for λ < 0.
- **What separates the shifts (third paper, Theorem 1.1).** For λ > 0 the first number is always π/2, so it doesn't tell which family has the smaller gap. The next term does. Raise the two equal spins of the half-step family by k/2 each and keep the second smallest spin at B. Then the first singular value grows by (π/2)·H_k/L² to leading order, where H_k = 1 + ½ + … + 1/k.

**Open.**

- Whether q/(J√B) has a positive lower bound over all five spins, and where it is least.
- Whether the half-step family has the smallest gap at every c. Among the families above, the second and third papers prove this for any finite set of shifts λ when c is small. *Three Harmonic Numbers*, in [`patterns/`](../patterns/README.md), extends it to any finite set of fixed patterns.
- A certified lower bound for σ₁. The papers bound it from above only.

## The nearest competitors

This is numerical and not proved. The limits for these families exist by *Four Outer Spins at Fixed Differences*, in [`patterns/`](../patterns/README.md), but their order near J = 2√B is still open. Near J = 2√B the closest rivals of the half-step family are not the shifts of the third paper. They raise only the largest spin. The table has the least q₁/(J√B) that was found at B = 256.

| Outer spins | Least q₁/(J√B) |
|---|---:|
| B − ½, B, B, B | 3.10 |
| B − ½, B, B, B + ½ | 3.46 |
| B − ½, B, B, B + 1 | 3.61 |
| B − 3/2, B, B, B | 3.86 |
| B − ½, B, B + ½, B + ½ | 3.92 |

## The programs

Only the numbers 3.0891403504 and 3.0891403505 in Section 9 of the first paper depend on a computation, and with them the bound 3.09. `verify.py` proves them from the integers in `trial.txt`, and `moments.py` proves them again by another method. The other programs are checks.

```text
python -I -B verify.py
python -I -B moments.py
python -I -B crossing.py
python -I -B algebra.py
python -I -B shifts.py
python -I -B search.py
```

All six were run again with Python 3.13.18. The first four gave the stored outputs. In `shifts.txt` all levels are the same, and only the three columns with residuals differ. `search.py` finds the stored trial function to a relative accuracy of 10⁻⁵.

`verify.py` and `moments.py` need python-flint. `crossing.py` and `algebra.py` need SymPy. `shifts.py` and `search.py` need NumPy and SciPy, and `shifts.py` also uses `finite.py` from the folder above.

| Program | What it does | Output |
|---|---|---|
| [`verify.py`](verify.py) | The bounds in Section 9 of the first paper, in exact arithmetic. | [`verify.txt`](verify.txt) |
| [`moments.py`](moments.py) | The same bounds with other variables and another way to integrate. | [`moments.txt`](moments.txt) |
| [`crossing.py`](crossing.py) | The two small matrices at the end of the second paper, in exact arithmetic. | [`crossing.txt`](crossing.txt) |
| [`algebra.py`](algebra.py) | The polynomial identities behind the flux in the third paper. | [`algebra.txt`](algebra.txt) |
| [`shifts.py`](shifts.py) | The first three levels for several λ, in floating point. | [`shifts.txt`](shifts.txt) |
| [`search.py`](search.py) | The search that proposed `trial.txt`. It writes to a folder `build/`, and the proof does not use it. | [`trial.txt`](trial.txt), [`search.txt`](search.txt) |

The sources use the etch-and-sketch style files and LuaLaTeX.
