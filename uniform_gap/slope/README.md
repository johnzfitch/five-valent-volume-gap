# Programs for the sharp slope

These programs belong to [*Growth with the Common Spin*](../common_spin/README.md). Section numbers are those of this paper. The proofs of Theorems 1.1 and 1.2 use two of them, `certificate.py` and `small.py`. The others are checks.

The draft that first came with them, *The Sharp Slope on Every Fixed-Difference Ray*, is in the [archive](../archive/README.md).

```text
python -I -B certificate.py
python -I -B small.py
python -B integers.py
python -I -B independent.py
python -I -B identities.py
python -I -B profiles.py
python -I -B optimum.py
```

They were run with Python 3.14.6 and python-flint 0.9.0, and run again with Python 3.13. The outputs were the same. `certificate.py` and `optimum.py` need python-flint, `identities.py` needs SymPy, and `independent.py` needs NumPy.

| Program | What it does | Output |
|---|---|---|
| [`certificate.py`](certificate.py) | The two inequalities of Section 10 in interval arithmetic. One continuous range covers all large values of the transfer index, so there is no cutoff on the spins. | [`certificate.txt`](certificate.txt) |
| [`small.py`](small.py) | The 11,270 small triples of Section 5 in exact arithmetic. | [`small.txt`](small.txt) |
| [`integers.py`](integers.py) | The tests of `certificate.py` with integer endpoints in place of its arithmetic. | [`integers.txt`](integers.txt) |
| [`independent.py`](independent.py) | The same two inequalities, written again from the definitions with other interval arithmetic. It also checks that a weakened version is rejected. | [`independent.txt`](independent.txt) |
| [`identities.py`](identities.py) | The algebra of Sections 8 and 9, and the constants. | [`identities.txt`](identities.txt) |
| [`profiles.py`](profiles.py) | The transfer costs in the table of Section 15, in exact arithmetic. | [`profiles.txt`](profiles.txt) |
| [`optimum.py`](optimum.py) | The least costs in the table of Section 15, in exact arithmetic. | [`optimum.txt`](optimum.txt) |

[`shells.py`](shells.py) is the same file as in [`chirality`](../chirality/README.md), and `small.py` and `profiles.py` call it.
