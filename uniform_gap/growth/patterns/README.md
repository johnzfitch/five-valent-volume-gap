# Fixed patterns of the outer spins

Twenty-two of the current papers are here, each in its own folder with its programs. Most of them keep the differences of the four outer spins fixed, or ask what one end of the strip does. The six papers *What One Direction Remembers*, *The Last Condition*, *One State Too Many*, *Which Spin to Leave Out*, *Every Extra State* and *An Infinite Family of Extra States* are about finite spins. *Two Products Balance at Most Once*, *Extra States in Rows* and *Two Products at Every Shape* study the moments that appear in them.

- [*Two Reflections at Fixed Common Spin*](every-common-spin/README.md)
- [*Low Levels at Fixed Common Spin*](low-levels/README.md)
- [*The Mirror Image of the Low Levels*](mirror/README.md)
- [*One Equation in the Exponent*](exponent/README.md)
- [*What the Exponent Measures*](measure/README.md)
- [*Moving One Spin Around the Other Three*](moving/README.md)
- [*What One Direction Remembers*](direction/README.md)
- [*The Last Condition*](condition/README.md)
- [*One State Too Many*](exceptions/README.md)
- [*Which Spin to Leave Out*](omission/README.md)
- [*Two Products Balance at Most Once*](balance/README.md)
- [*Extra States in Rows*](rows/README.md)
- [*Every Extra State*](every/README.md)
- [*An Infinite Family of Extra States*](family/README.md)
- [*Two Products at Every Shape*](shapes/README.md)
- [*The Three Pairings on One State*](three-pairings/README.md)
- [*The Other Conserved Quantity*](conserved/README.md)
- [*What the Three Pairings Measure*](digammas/README.md)
- [*Prescribing the Mean up to the Boundary*](boundary/README.md)
- [*Which Frequencies Can the Mean See?*](boundary-orders/README.md)
- [*Logarithms at the Physical Boundary*](logarithms/README.md)
- [*The Slope of the Boundary Determinant*](boundary-slope/README.md)

Two more folders, [`phase`](phase/README.md) and [`waves`](waves/README.md), have programs for *One Phase for the Low Levels*, *Hearing the Spins* and *Waves at the Ends*. The note [`conjecture.md`](conjecture.md) tells how the phase was first found from numbers.

The drafts that first came with the programs in this folder, *Four Outer Spins at Fixed Differences*, *Which End Is Free?* and *Three Harmonic Numbers*, are in the [archive](../../archive/README.md).

T is the equal-weight operator and J the common spin. The outer spins in order are x ≤ y ≤ z ≤ w, and B = y.

## How soon the limits set in

The numbers for finite spins in this section are numerical and not proved. For small c the limits can set in very late. Take (B − ½, B, B, B + 1) and J = 7/2. The level that decides the limit is the second one until B is somewhere between 5·10⁵ and 10⁶. Below that the least level is another one, which has the limit 3π/2 instead of π. In the limit of large spins the two levels change places at log(1/c²) = 11.3525…, which Theorem 1.4 of [*One Phase for the Low Levels*](../../one_phase/README.md) proves with interval arithmetic.

## The programs

The programs in this folder belong to *The Square-Root Law* and *One Phase for the Low Levels*. Only Section 22 of the second paper depends on a computation, and `switch.py` proves it. The others are checks.

```text
python -I -B switch.py
python -I -B algebra.py
python -I -B spectrum.py --check
python -I -B masses.py
python -I -B grids.py
```

All five were run again with Python 3.13.18. The first four gave the stored outputs. In `grids.txt` all levels are the same, and only the column with residuals differs.

`spectrum.py` is also a calculator. `python -I -B spectrum.py 15.5 16 16 17` gives the list of Theorem 2.1 of *One Phase for the Low Levels* for these outer spins, in units of π. It needs only the standard library. `switch.py` needs python-flint, `algebra.py` needs SymPy, and `masses.py` and `grids.py` need NumPy and SciPy. `grids.py` also uses `finite.py` from the [folder above](../README.md).

| Program | What it does | Output |
|---|---|---|
| [`switch.py`](switch.py) | The order of the two gaps at B = 16 for all 64 half-odd J, with a rational number between them for each J. | [`switch.txt`](switch.txt) |
| [`algebra.py`](algebra.py) | The identities behind the kernel, the two left profiles, the masses and the moments, in exact arithmetic. | [`algebra.txt`](algebra.txt) |
| [`spectrum.py`](spectrum.py) | The list of Theorem 2.1 and the harmonic numbers of Corollary 1.2 of *One Phase for the Low Levels*. The check compares two descriptions on 969 patterns. | [`spectrum.txt`](spectrum.txt) |
| [`masses.py`](masses.py) | The two masses of Theorem 1.2 of *Waves at the Ends*, in floating point. | [`masses.txt`](masses.txt) |
| [`grids.py`](grids.py) | Gaps on finite matrices next to the limits, in floating point. At these sizes many are still far from the limit. | [`grids.txt`](grids.txt) |

Three more programs belong to the note [`conjecture.md`](conjecture.md), and the papers do not use them. `constants.py` needs SymPy and takes about three minutes. `halfodd.py` needs python-flint, NumPy and SciPy. `levels.py` needs NumPy and SciPy.

| Program | What it does | Output |
|---|---|---|
| [`constants.py`](constants.py) | The masses at each end of the strip next to the formula of the note, in exact arithmetic. | [`constants.txt`](constants.txt) |
| [`halfodd.py`](halfodd.py) | The same at the right end for half-odd J, in floating point. | [`halfodd.txt`](halfodd.txt) |
| [`levels.py`](levels.py) | The first three levels of twelve patterns on matrices next to the formula, in floating point. | [`levels.txt`](levels.txt) |
