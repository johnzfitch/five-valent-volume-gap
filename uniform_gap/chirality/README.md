# Programs for three spins

These programs belong to [*Growth with the Common Spin*](../common_spin/README.md). Section numbers are those of this paper. No proof depends on them directly.

The draft that first came with them, *The Three-Spin Limit of the Five-Valent Volume Operator*, is in the [archive](../archive/README.md).

```text
python -I -B shells.py
python -B bounds.py
python -B magnetic.py
python -B arithmetic.py
python -I -B parallel.py
```

They were run with Python 3.14.6 and python-flint 0.9.0, and run again with other versions. The outputs were the same. `shells.py`, `bounds.py` and `parallel.py` need only Python and use python-flint if it is there. The other two need it.

| Program | What it does | Output |
|---|---|---|
| [`shells.py`](shells.py) | The test for one triple, which `small.py` in [`slope`](../slope/README.md) calls. Run by itself it covers the 1,335,909 triples with smallest spin at most 20 (Section 5). | [`shells.txt`](shells.txt) |
| [`bounds.py`](bounds.py) | Exact checks of constants, and a wrong extension that the test has to reject. | [`bounds.txt`](bounds.txt) |
| [`magnetic.py`](magnetic.py) | The count of zeros and the pencil against matrices built from ladder operators, for spins up to 9/2. | [`magnetic.txt`](magnetic.txt) |
| [`arithmetic.py`](arithmetic.py) | Ranks, invertibility and the arithmetic spectrum of Appendix B, for spins up to 6. | [`arithmetic.txt`](arithmetic.txt) |
| [`parallel.py`](parallel.py) | The example of Section 21 that rules out a shorter proof. | [`parallel.txt`](parallel.txt) |

[`parallel.md`](parallel.md) says more about that shorter route and why it fails. Its two counterexamples are in [`witness/`](witness).
