# Programs for the square-root law

These programs belong to [*The Square-Root Law*](../square_root_law/README.md). Two subfolders continue this one:

- [`strip`](strip/README.md): the differential operator on the half-strip
- [`patterns`](patterns/README.md): every fixed pattern of the outer spins, with twenty-two of the current papers

The drafts that first came with the programs here, *Square-Root Growth on the Half-Step Family* and *The Crossover for Four Spins of Bounded Diameter*, are in the [archive](../archive/README.md).

T is the equal-weight operator, J the common spin, and q the least nonzero modulus among the eigenvalues of 8T. The half-step family has the outer spins j − ½, j, j, j.

## On finite grids

![q/(J√j) falls towards about 3.05 along K² = 2a, while q/a is almost constant; at K = 48 the ratio is least near K²/a = 2](profile.svg)

Put K = J + ½ and a = 2j + 1. Along K² = 2a the ratio q/(J√j) falls slowly, from 3.42 at j = 8.5 to 3.068 at j = 2303.5. The ratio q/a has the same limit and is already 3.0517 there. The fits in `center.txt` put the least value near 3.05173. These are numerical estimates, and no proof uses them.

## The programs

`verify.py` proves the number 3.137237 from the integers in `trial.txt`, and `moments.py` proves it again by another method. The paper only mentions this number, because the bound 3.09 from [`strip`](strip/README.md) is better. The other programs are checks.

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
| [`verify.py`](verify.py) | The bound 3.137237, in exact arithmetic. | [`verify.txt`](verify.txt) |
| [`moments.py`](moments.py) | The same bound with other variables and another way to integrate. | [`moments.txt`](moments.txt) |
| [`controls.py`](controls.py) | Kernel dimensions and polynomial identities behind Theorem 1.1 on small grids, in exact arithmetic. | [`controls.txt`](controls.txt) |
| [`finite.py`](finite.py) | The least eigenvalue on several patterns of spins and on the half-step family. | [`finite.txt`](finite.txt) |
| [`center.py`](center.py) | The fits near the least value on the half-step family. | [`center.txt`](center.txt) |
| [`profile.py`](profile.py) | The figure above, from `finite.txt`. | [`profile.svg`](profile.svg) |
| [`search.py`](search.py) | The search that proposed `trial.txt`. It writes to a folder `build/`, and the proof does not use it. | [`trial.txt`](trial.txt) |
