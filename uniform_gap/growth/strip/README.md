# Programs for the operator on the half-strip

These programs belong to [*The Square-Root Law*](../../square_root_law/README.md) and [*One Phase for the Low Levels*](../../one_phase/README.md).

The drafts that first came with them, *The Spectrum on the Half-Strip*, *Which Angular Modes Reach the Far End?* and *Harmonic Numbers in the Five-Spin Gap*, are in the [archive](../../archive/README.md).

T is the equal-weight operator, J the common spin, B the second smallest of the four outer spins, and q₁ the least positive eigenvalue of 8T.

## The nearest competitors

This is numerical and not proved. The limits for these families exist by Theorem 1.2 of *The Square-Root Law*, but their order near J = 2√B is still open. Near J = 2√B the closest rivals of the half-step family are not its shifts, in which two equal spins are raised together. They raise only the largest spin. The table has the least q₁/(J√B) that was found at B = 256.

| Outer spins | Least q₁/(J√B) |
|---|---:|
| B − ½, B, B, B | 3.10 |
| B − ½, B, B, B + ½ | 3.46 |
| B − ½, B, B, B + 1 | 3.61 |
| B − 3/2, B, B, B | 3.86 |
| B − ½, B, B + ½, B + ½ | 3.92 |

## The programs

Only the numbers 3.0891403504 and 3.0891403505 in Section 23 of *The Square-Root Law* depend on a computation, and with them the bound 3.09 of Corollary 1.3. `verify.py` proves them from the integers in `trial.txt`, and `moments.py` proves them again by another method. The other programs are checks.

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
| [`verify.py`](verify.py) | The bounds in Section 23 of *The Square-Root Law*, in exact arithmetic. | [`verify.txt`](verify.txt) |
| [`moments.py`](moments.py) | The same bounds with other variables and another way to integrate. | [`moments.txt`](moments.txt) |
| [`crossing.py`](crossing.py) | The two small matrices in Section 2 of *One Phase for the Low Levels*, in exact arithmetic. | [`crossing.txt`](crossing.txt) |
| [`algebra.py`](algebra.py) | The polynomial identities behind a flux in the archived draft *Harmonic Numbers in the Five-Spin Gap*. The current papers do not need them. | [`algebra.txt`](algebra.txt) |
| [`shifts.py`](shifts.py) | The first three levels for several λ, in floating point. | [`shifts.txt`](shifts.txt) |
| [`search.py`](search.py) | The search that proposed `trial.txt`. It writes to a folder `build/`, and the proof does not use it. | [`trial.txt`](trial.txt), [`search.txt`](search.txt) |
