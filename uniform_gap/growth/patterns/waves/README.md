# Programs for the waves and the coefficients

These programs belong to [*Waves at the Ends*](../../../waves/README.md) and [*Hearing the Spins*](../../../hearing/README.md).

The drafts that first came with them, *Six Coefficients of One Level*, *Which Wave at Zero?* and *All the Waves of One End*, are in the [archive](../../../archive/README.md).

No proof depends on a computation, except for the example of the tie. `coefficients.py` gives its count and its rational bounds in exact arithmetic. The other programs are checks.

```text
python -I -B coefficients.py
python -I -B profiles.py
python -I -B packets.py
python -I -B tail.py
```

All four were run again from this folder with Python 3.13.18. `coefficients.py`, `profiles.py` and `tail.py` gave the stored outputs. In `packets.txt` only the last digits differ.

`coefficients.py` needs only the standard library, `profiles.py` python-flint, and the other two NumPy and SciPy.

| Program | What it does | Output |
|---|---|---|
| [`coefficients.py`](coefficients.py) | Eight constants, the recurrences, and the example of the tie in Section 3 of *Hearing the Spins*. | [`coefficients.txt`](coefficients.txt) |
| [`profiles.py`](profiles.py) | The angular products in Section 6 of *Waves at the Ends* for 80 diagonal and 85 mixed cases, and their integrals. | [`profiles.txt`](profiles.txt) |
| [`packets.py`](packets.py) | The unitary transform on six test functions, in floating point. | [`packets.txt`](packets.txt) |
| [`tail.py`](tail.py) | The mass of an end, read off from zero modes far out, in floating point. | [`tail.txt`](tail.txt) |
