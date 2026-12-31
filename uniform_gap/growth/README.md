# Square-root growth of the least eigenvalue

Two drafts of 30 December 2026. No independent expert has read them. All their theorems are proved in Lean 4. [`lean/COVERAGE.md`](../../lean/COVERAGE.md) has the list.

- *Square-Root Growth on the Half-Step Family*, 16 pages: [`growth.pdf`](growth.pdf), source [`growth.tex`](growth.tex)
- *The Crossover for Four Spins of Bounded Diameter*, 14 pages: [`diameter.pdf`](diameter.pdf), source [`diameter.tex`](diameter.tex)

Let T be the equal-weight operator, J the common spin and B the second smallest of the four outer spins. Write q for the least nonzero modulus among the eigenvalues of 8T. Earlier drafts bound q/J from below by a constant, or by a multiple of B^(1/4) for some spins. Here the exact order is found when J is comparable to √B.

- **The law (second paper, Theorem 1.1).** Let the four outer spins differ by at most a fixed number, and let J/√B stay between two positive constants. Then q/J has exactly the order √B as B grows. Equal spins, spins of both residues and half-odd J are all included. The same holds for the second eigenvalue, the third, and so on. For any fixed M, only a bounded number of positive eigenvalues lie below MB.
- **One family (first paper).** For the outer spins j − ½, j, j, j and J near 2√j, the limit superior of q/(J√j) is below 3.137237. So no lower bound q/J ≥ C B^α with C > 0 can hold for all spins if α > ½. The upper bound comes from a differential operator on a half-strip (Theorem 1.2).

**Open.** Whether q/(J√B) has a positive lower bound over all five spins. The constants here may get worse when the outer spins move apart or when J/√B tends to zero or infinity. The first paper also asks whether the operator on the half-strip gives the actual limit. It does: see *The Spectrum on the Half-Strip* in [`strip/`](strip/README.md), with two further papers on that operator. Three more, on every fixed pattern of the four outer spins, are in [`patterns/`](patterns/README.md).

The first paper uses Section 2 of *A Uniform Volume Gap at Equal Weights*. The second uses Sections 2 and 3 of it, and the first paper. All of these are drafts.

## On finite grids

![q/(J√j) falls towards about 3.05 along K² = 2a, while q/a is almost constant; at K = 48 the ratio is least near K²/a = 2](profile.svg)

Put K = J + ½ and a = 2j + 1. Along K² = 2a the ratio q/(J√j) falls slowly, from 3.42 at j = 8.5 to 3.068 at j = 2303.5. The ratio q/a has the same limit and is already 3.0517 there. The fits in `center.txt` put the least value near 3.05173. These are numerical estimates, and neither paper uses them.

## The programs

Only the number 3.137237 depends on a computation. `verify.py` proves it from the integers in `trial.txt`, and `moments.py` proves it again by another method. The other programs are checks.

```text
python -I -B verify.py
python -I -B moments.py
python -I -B controls.py
python -I -B finite.py
python -I -B center.py
python -I -B profile.py
python -I -B search.py
```

They were run with Python 3.14.6 and python-flint 0.9.0, and run again with Python 3.13.18. The exact programs gave the same outputs. The values from `finite.py` and `center.py` agree to 10⁻⁹. `verify.py`, `moments.py` and `controls.py` need python-flint. `finite.py`, `center.py` and `search.py` need NumPy and SciPy, and `search.py` uses a few gigabytes of memory.

| Program | What it does | Output |
|---|---|---|
| [`verify.py`](verify.py) | The bound 3.137237 of the first paper, in exact arithmetic. | [`verify.txt`](verify.txt) |
| [`moments.py`](moments.py) | The same bound with other variables and another way to integrate. | [`moments.txt`](moments.txt) |
| [`controls.py`](controls.py) | Kernel dimensions and polynomial identities of the second paper on small grids, in exact arithmetic. | [`controls.txt`](controls.txt) |
| [`finite.py`](finite.py) | The least eigenvalue on several patterns of spins and on the half-step family. | [`finite.txt`](finite.txt) |
| [`center.py`](center.py) | The fits near the least value on the half-step family. | [`center.txt`](center.txt) |
| [`profile.py`](profile.py) | The figure above, from `finite.txt`. | [`profile.svg`](profile.svg) |
| [`search.py`](search.py) | The search that proposed `trial.txt`. It writes to a folder `build/`, and the proof does not use it. | [`trial.txt`](trial.txt) |

The sources use the etch-and-sketch style files and LuaLaTeX.
