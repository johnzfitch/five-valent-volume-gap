# The Cost of Lower Degrees in the Five-Spin Problem

Draft of 30 December 2026, 24 pages: [`layers.pdf`](layers.pdf), source [`layers.tex`](layers.tex). No independent expert has read it. All its theorems are proved in Lean 4. [`lean/COVERAGE.md`](../../lean/COVERAGE.md) has the list.

It continues *The Sharp Slope on Every Fixed-Difference Ray*. That paper bounds the least nonzero eigenvalue of 8T by a multiple of the common spin J, for the equal-weight operator T. Here the bound grows faster than J.

- **Growth (Theorem 1.1).** Order the outer spins as A < B < C ≤ D, with A, B, C all integers or all half-odd, and fix the gap m = C − B. If J is an integer, or if J + D ≥ A + B + C, every nonzero eigenvalue of 8T has modulus q ≥ c J B^(1/4), where c > 0 depends only on m. So q/J tends to infinity as B grows. The proof gives no value for c.
- **Lower degrees (Theorem 1.2).** The slope paper found a logarithm in the cost of extending a polynomial of one total degree. With L degrees of the same parity allowed, the logarithm is divided by L. With all of them allowed, it is gone, and the cost tends to a constant. For m = 1 this constant is between 2.471 and 2.485 (Proposition 8.1).
- **One extension for all inputs (Theorem 1.3).** A single linear extension respects every degree cutoff and has bounded cost, for the binomial weight and for the two weights of the five-spin problem. Theorem 1.1 rests on this.

**Open.** The growth when the gap m also grows, when two of A, B, C are equal, when they do not agree modulo one, and for the half-odd J that Theorem 1.1 leaves out. The lower bound 4√(10 − 6√2) J for all five spins, and the sharp gap for every common spin.

**Proved since, in part.** A later draft, [*The Crossover for Four Spins of Bounded Diameter*](../growth/diameter.pdf), covers equal spins, both residues and all half-odd J, with the exact order √B, when the four outer spins stay close together and J is comparable to √B.

The paper uses the transfer of the slope paper, one lemma of *The Three-Spin Limit of the Five-Valent Volume Operator*, and Sections 2 and 3 of *A Uniform Volume Gap at Equal Weights*. All three are also drafts.

## The programs

Only Proposition 8.1 depends on a computation. `disk.py` proves it from the numbers in `lower.txt` and `upper.txt`, and `integer_disk.py` proves it again with integers. The other programs are checks.

```text
python -I -B disk.py
python -I -B integer_disk.py
python -I -B grid.py
python -I -B minima.py
python -I -B minima.py --large
python -I -B explore.py 161 321 641 1281 2561
python -I -B witnesses.py
```

They were run with Python 3.14.6 and python-flint 0.9.0, and run again with Python 3.13.18. The outputs were the same. `explore.py` and `witnesses.py` need NumPy and SciPy, and the others need python-flint. `minima.py --large` takes several minutes and a few gigabytes of memory.

| Program | What it does | Output |
|---|---|---|
| [`disk.py`](disk.py) | The two bounds of Section 8 in ball arithmetic. | [`disk.txt`](disk.txt) |
| [`integer_disk.py`](integer_disk.py) | The same two bounds with integers and outward rounding. | [`integer_disk.txt`](integer_disk.txt) |
| [`grid.py`](grid.py) | The formulas and the inverse of Sections 6 and 7 on 100 small sets of outer spins, in exact arithmetic. It also finds the leak in the cases that Theorem 1.1 leaves out. | [`grid.txt`](grid.txt) |
| [`minima.py`](minima.py) | The table in Section 9, in exact arithmetic. The option `--large` gives its last row. | [`minima.txt`](minima.txt), [`minima-large.txt`](minima-large.txt) |
| [`explore.py`](explore.py) | The same costs in floating point up to B = 2561. | [`explore.txt`](explore.txt) |
| [`witnesses.py`](witnesses.py) | The search that gave `lower.txt` and `upper.txt`. It writes to a folder `build/`, and the proof does not use it. | [`lower.txt`](lower.txt), [`upper.txt`](upper.txt) |

[`profiles.py`](profiles.py) and [`shells.py`](shells.py) are copies from the slope paper, and `grid.py` and `minima.py` call them. The source uses the etch-and-sketch style files and LuaLaTeX.
