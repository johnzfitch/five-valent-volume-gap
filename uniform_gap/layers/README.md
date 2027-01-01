# Programs for lower degrees

These programs belong to [*Growth with the Common Spin*](../common_spin/README.md). Section numbers are those of this paper. Only Proposition 19.1 depends on a computation. `disk.py` proves it from the numbers in `lower.txt` and `upper.txt`, and `integer_disk.py` proves it again with integers. The others are checks.

The draft that first came with them, *The Cost of Lower Degrees in the Five-Spin Problem*, is in the [archive](../archive/README.md).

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
| [`disk.py`](disk.py) | The two bounds of Section 19 in ball arithmetic. | [`disk.txt`](disk.txt) |
| [`integer_disk.py`](integer_disk.py) | The same two bounds with integers and outward rounding. | [`integer_disk.txt`](integer_disk.txt) |
| [`grid.py`](grid.py) | The formulas and the inverse of Sections 17 and 18 on 100 small sets of outer spins, in exact arithmetic. It also finds the leak in the cases that Theorem 1.3 leaves out. | [`grid.txt`](grid.txt) |
| [`minima.py`](minima.py) | The table in Section 21, in exact arithmetic. The option `--large` gives its last row. | [`minima.txt`](minima.txt), [`minima-large.txt`](minima-large.txt) |
| [`explore.py`](explore.py) | The same costs in floating point up to B = 2561. | [`explore.txt`](explore.txt) |
| [`witnesses.py`](witnesses.py) | The search that gave `lower.txt` and `upper.txt`. It writes to a folder `build/`, and the proof does not use it. | [`lower.txt`](lower.txt), [`upper.txt`](upper.txt) |

[`profiles.py`](profiles.py) and [`shells.py`](shells.py) are copies from [`slope`](../slope/README.md), and `grid.py` and `minima.py` call them.
