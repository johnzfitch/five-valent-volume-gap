# Programs for the phase

These programs belong to [*One Phase for the Low Levels*](../../../one_phase/README.md) and [*Hearing the Spins*](../../../hearing/README.md). Only the crossing in Theorem 1.4 of the first paper depends on a computation, and `crossing.py` proves it. The others are checks and calculators.

The drafts that first came with them, *One Equation for the Five-Spin Strip*, *Completeness of Separation*, *A Crossing at the Bottom of the Strip* and *Hearing the Four Outer Spins*, are in the [archive](../../../archive/README.md).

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
| [`crossing.py`](crossing.py) | Theorem 1.4 of *One Phase for the Low Levels*: encloses the crossing, the common level and both slopes in ball arithmetic. | [`crossing.txt`](crossing.txt) |
| [`identities.py`](identities.py) | The algebra behind *Hearing the Spins* in exact arithmetic, and the parities δ_r against the earlier lists for 969 patterns. | [`identities.txt`](identities.txt) |
| [`levels.py`](levels.py) | A calculator for the phase and the first exponentially small term. | [`levels.txt`](levels.txt) |
| [`series.py`](series.py) | The crossing from truncated expansions, for the table in Section 10 of *Hearing the Spins*. | [`series.txt`](series.txt) |
| [`shoot.py`](shoot.py) | Numerical solutions of the ordinary equation at L = 8, 10 and 12, in floating point. | [`shoot.txt`](shoot.txt) |
| [`plot.py`](plot.py) | Writes the figure of *Hearing the Spins*. | [`plot.tex`](../../../hearing/plot.tex) |

`python -I -B levels.py 15.5 16 16 17 --length 11.35 --waves 3 --indices 2` gives the levels for these outer spins. The answer is accurate only for large L.
