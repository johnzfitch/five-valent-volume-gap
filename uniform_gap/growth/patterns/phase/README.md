# Five spins and one ordinary equation

Four drafts of 31 December 2026. No independent expert has read them, and there are no formal proofs.

- *One Equation for the Five-Spin Strip*, 11 pages: [`phase.pdf`](phase.pdf), source [`phase.tex`](phase.tex)
- *Completeness of Separation*, 12 pages: [`complete.pdf`](complete.pdf), source [`complete.tex`](complete.tex)
- *A Crossing at the Bottom of the Strip*, 9 pages: [`crossing.pdf`](crossing.pdf), source [`crossing.tex`](crossing.tex)
- *Hearing the Four Outer Spins*, 10 pages: [`inverse.pdf`](inverse.pdf), source [`inverse.tex`](inverse.tex) with the figure [`plot.tex`](plot.tex)

They continue the three papers in [the folder above](../README.md). Three later drafts, in the folder [`waves`](../waves/README.md), study the two ends of the strip separately. Let T be the equal-weight operator, J the common spin, and B the second smallest outer spin. Keep the differences of the four outer spins fixed, and let B grow so that (J + ½)/√(2B + 1) tends to a positive number c. Then the positive levels of 8T, divided by 2(2B + 1), tend to numbers σ₁ ≤ σ₂ ≤ …. Put L = log(1/c²).

- **One phase gives every level (first paper, Theorem 1.1).** The four outer spins can be split into two pairs in three ways. Each way contributes one gamma function to a phase φ_r, one for each angular frequency r. The root p of pL + φ_r(p) = π(j − δ_r/2) gives the level 2rp, with an error of at most a power of L times e^(−L). This holds for integral and half-odd J.
- **The first level for integral J (first paper, Corollary 6.1).** Four equal outer spins give π/σ₁ = L + 2 − γ + O(L⁻²). The pattern B − ½, B, B, B + ½ gives L + 4 log 2 − γ + O(L⁻²), so its gap is smaller. Compared with any other fixed pattern for integral J, it has the smallest gap once L is large enough.
- **The next term (first paper, end of Section 6).** After the constant the length changes at order L⁻². This term grows with the square of the leading number of the level. For B − ½, B, B, B + ½ its coefficient for the first level is π²ζ(3)/48.
- **The ordinary equation is exact at every scale (second paper, Theorem 1.1).** For every c the whole positive list comes from one complex ordinary differential equation and a linear test on four real numbers. It is the confluent Heun equation.
- **A crossing (third paper, Theorem 1.1).** For the outer spins B − ½, B, B, B + 1 the two lowest levels change places at L = 11.3525353987736…. This is proved with interval arithmetic.
- **One level determines the spins (fourth paper, Theorem 1.1).** If a single level is known exactly for arbitrarily large L, then the four outer spins are determined up to a common shift.
- **What the phase does not see (fourth paper, Theorem 5.1).** For integral J a pattern and its reflection have the same expansion in 1/L. The first difference is of size e^(−L), and Theorem 5.1 gives its sign.

**Known before.** The derivative of the connection ratio in Theorem 3.1 of the fourth paper is known in substance for the confluent Heun equation, from work on Liouville theory and gauge theory. The paper says where. Its proof here is direct.

**Open.**

- An order of the patterns at a given c, for example near J = 2√B. The exact equation gives each level but doesn't compare them.
- Other crossings.
- Error bounds in B, and differences that grow with B.
- An error bound that joins the strip to a fixed common spin J. The strip needs J to grow with B. For fixed J the low levels are in [*Two Reflections at Fixed Common Spin*](../every-common-spin/reflections.pdf).

## The programs

Only the third paper depends on a computation. `crossing.py` proves its enclosures. The other programs are checks and calculators.

```text
python -I -B crossing.py
python -I -B identities.py
python -I -B levels.py
python -I -B series.py
python -I -B shoot.py
python -I -B plot.py
```

All six were run again from this folder with Python 3.13.18. The first four and `plot.py` gave the stored outputs. In `shoot.txt` only the last digits of the last column differ.

`crossing.py` needs python-flint, `identities.py` SymPy and SciPy, `series.py` mpmath, and the other three NumPy and SciPy. `identities.py` also uses `spectrum.py` from [the folder above](../README.md).

| Program | What it does | Output |
|---|---|---|
| [`crossing.py`](crossing.py) | Encloses the crossing, the common level and both slopes in ball arithmetic. | [`crossing.txt`](crossing.txt) |
| [`identities.py`](identities.py) | The algebra behind the fourth paper in exact arithmetic, and the parities δ_r against the earlier lists for 969 patterns. | [`identities.txt`](identities.txt) |
| [`levels.py`](levels.py) | A calculator for the phase and the first exponentially small term. | [`levels.txt`](levels.txt) |
| [`series.py`](series.py) | The crossing from truncated expansions, for the table in the fourth paper. | [`series.txt`](series.txt) |
| [`shoot.py`](shoot.py) | Numerical solutions of the ordinary equation at L = 8, 10 and 12, in floating point. | [`shoot.txt`](shoot.txt) |
| [`plot.py`](plot.py) | Writes the figure of the fourth paper. | [`plot.tex`](plot.tex) |

`python -I -B levels.py 15.5 16 16 17 --length 11.35 --waves 3 --indices 2` gives the levels for these outer spins. The answer is accurate only for large L.

The sources use the etch-and-sketch style files and LuaLaTeX.
