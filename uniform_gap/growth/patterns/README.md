# Four outer spins at fixed differences

Three drafts of 30 December 2026. No independent expert has read them, and there are no formal proofs.

- *Four Outer Spins at Fixed Differences*, 13 pages: [`patterns.pdf`](patterns.pdf), source [`patterns.tex`](patterns.tex)
- *Which End Is Free?*, 11 pages: [`ends.pdf`](ends.pdf), source [`ends.tex`](ends.tex)
- *Three Harmonic Numbers*, 12 pages: [`three.pdf`](three.pdf), source [`three.tex`](three.tex)

They extend the three papers on [the half-strip](../strip/README.md) from the half-step family and its shifts to every fixed pattern of the four outer spins. Four more drafts, in the folder [`phase`](phase/README.md), and then three in the folder [`waves`](waves/README.md) continue them. Let T be the equal-weight operator and J the common spin. Write the outer spins in order as x ≤ y ≤ z ≤ w and put B = y. Keep their differences fixed. Write q₁ ≤ q₂ ≤ … for the positive eigenvalues of 8T.

- **The limits exist (first paper, Theorem 1.1).** Let B grow so that (J + ½)/√(2B + 1) tends to a positive number c. Then q_i/(4B) tends to σ_i, the i-th positive singular value of a differential operator on a half-strip. This holds for integral and half-odd J. Theorem 6.1 gives convergence in operator norm.
- **All low levels for small c (second paper, Theorem 1.1).** Put L = log(1/c²). As c tends to zero, L σ_i tends to the i-th number of an explicit list. The table shows the first number, a.
- **The next term (third paper, Theorems 1.1 and 7.1).** Let J be half-odd. There are three ways to split the four outer spins into two pairs. For each one take the absolute difference of the two pair sums and subtract ½. This gives whole numbers d₁, d₂, d₃. Then a/σ₁ = L − (5 log 2 − 4 + γ + H_d₁ + H_d₂ + H_d₃) + o(1), where H_d = 1 + ½ + … + 1/d and γ is Euler's constant. The constant 5 log 2 − 4 + γ is 0.04295….

| J | Condition | First number a |
|---|---|---|
| half-odd | y − x > w − z | π/2 |
| half-odd | y − x < w − z | π |
| integral | an odd number of the three splits have equal pair sums | π |
| integral | an even number of them have equal pair sums | 2π |

**Which pattern has the smallest gap for small c.** Compared with any other fixed pattern, the half-step family (B − ½, B, B, B) has the smaller σ₁ once c is small enough. How small depends on the other pattern. Among all patterns with a given positive w − x = D, the smallest is (B − ½, B, B + D − ½, B + D − ½).

**One switch at B = 16.** Raise the half-step family by one unit in total, either all on one spin or half a unit on each of two. For J up to 7/2 the split has the smaller gap. From J = 9/2 to 127/2 the single raised spin does. This is proved with interval arithmetic (second paper, Section 6).

**Answered since.** The next term for integral J, and for all levels after the first, is in [*One Equation for the Five-Spin Strip*](phase/phase.pdf). The note [`conjecture.md`](conjecture.md) has the same formula, found from numbers. The low levels for a fixed common spin J are in [*Two Reflections at Fixed Common Spin*](every-common-spin/reflections.pdf) and [*Low Levels at Fixed Common Spin*](low-levels/low_levels.pdf). The note in the [same folder](every-common-spin/README.md) also has one closed formula for the least gaps at small J. What the three ways to pair the outer spins measure on one state is in [*The Three Pairings on One State*](three-pairings/pairings.pdf). How freely the mean of a zero mode can be prescribed at the boundary of one end is in [*Prescribing the Mean up to the Boundary*](boundary/boundary.pdf), and how the missing directions vanish at both ends of the interval is in [*Which Frequencies Can the Mean See?*](boundary-orders/orders.pdf). Two more operators that commute with T are in [*The Other Conserved Quantity*](conserved/conserved.pdf). The corrections to the rule at fixed J are in [*The Mirror Image of the Low Levels*](mirror/mirror.pdf), and for J = 1 and four equal outer spins one equation in [*One Equation in the Exponent*](exponent/exponent.pdf) contains them all. The values that two neighbouring pair spins have together on a low state are in [*What the Three Pairings Measure*](digammas/digammas.pdf).

**Open.**

- Whether q₁/(J√B) has a positive lower bound over all five spins, and where it is least.
- Which fixed pattern has the smallest gap when J is near 2√B. The first paper gives all these limits but does not put them in order, and neither does the exact equation in [`phase`](phase/README.md).
- What happens when the differences grow with B, up to the case where the largest spin runs away.

## How soon the limits set in

The numbers for finite spins in this section are numerical and not proved. For small c the limits can set in very late. Take (B − ½, B, B, B + 1) and J = 7/2. The level that decides the limit is the second one until B is somewhere between 5·10⁵ and 10⁶. Below that the least level is another one, which has the limit 3π/2 instead of π. In the limit of large spins the two levels change places at log(1/c²) = 11.3525…, which [*A Crossing at the Bottom of the Strip*](phase/crossing.pdf) proves with interval arithmetic.

## The programs

Only Section 6 of the second paper depends on a computation. `switch.py` proves it. The other programs are checks.

```text
python -I -B switch.py
python -I -B algebra.py
python -I -B spectrum.py --check
python -I -B masses.py
python -I -B grids.py
```

All five were run again with Python 3.13.18. The first four gave the stored outputs. In `grids.txt` all levels are the same, and only the column with residuals differs.

`spectrum.py` is also a calculator. `python -I -B spectrum.py 15.5 16 16 17` gives the list of the second paper for these outer spins, in units of π. It needs only the standard library. `switch.py` needs python-flint, `algebra.py` needs SymPy, and `masses.py` and `grids.py` need NumPy and SciPy. `grids.py` also uses `finite.py` from the [folder above](../README.md).

| Program | What it does | Output |
|---|---|---|
| [`switch.py`](switch.py) | The order of the two gaps at B = 16 for all 64 half-odd J, with a rational number between them for each J. | [`switch.txt`](switch.txt) |
| [`algebra.py`](algebra.py) | The identities behind the kernel, the two left profiles, the masses and the moments, in exact arithmetic. | [`algebra.txt`](algebra.txt) |
| [`spectrum.py`](spectrum.py) | The list of the second paper and the harmonic numbers of the third. The check compares two descriptions on 969 patterns. | [`spectrum.txt`](spectrum.txt) |
| [`masses.py`](masses.py) | The two masses of the third paper, in floating point. | [`masses.txt`](masses.txt) |
| [`grids.py`](grids.py) | Gaps on finite matrices next to the limits, in floating point. At these sizes many are still far from the limit. | [`grids.txt`](grids.txt) |

Three more programs belong to the note [`conjecture.md`](conjecture.md), and the papers do not use them. `constants.py` needs SymPy and takes about three minutes. `halfodd.py` needs python-flint, NumPy and SciPy. `levels.py` needs NumPy and SciPy.

| Program | What it does | Output |
|---|---|---|
| [`constants.py`](constants.py) | The masses at each end of the strip next to the formula of the note, in exact arithmetic. | [`constants.txt`](constants.txt) |
| [`halfodd.py`](halfodd.py) | The same at the right end for half-odd J, in floating point. | [`halfodd.txt`](halfodd.txt) |
| [`levels.py`](levels.py) | The first three levels of twelve patterns on matrices next to the formula, in floating point. | [`levels.txt`](levels.txt) |

The sources use the etch-and-sketch style files and LuaLaTeX.
