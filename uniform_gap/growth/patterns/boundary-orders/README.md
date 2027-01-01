# Which frequencies can the mean see?

A draft of 31 December 2026. No independent expert has read it, and there is no formal proof.

- *Which Frequencies Can the Mean See?*, 17 pages: [`orders.pdf`](orders.pdf), source [`orders.tex`](orders.tex)

It continues [*Prescribing the Mean up to the Boundary*](../boundary/boundary.pdf). Let the common spin J be integral, and let m ≤ n be the two differences within the pairs of outer spins. On the whole left end of the half-strip the mean of a zero mode over the angle can be any function of the radius, except for n missing directions. This paper asks how the missing directions vanish at the two ends.

| Where | How the n missing directions vanish | Proved for |
|---|---|---|
| physical boundary | like 1, s², s⁴, …, s^(2n−2) | all m ≤ n (Theorem 1.3) |
| infinity, z = e^(−s) | the j-th one at least as fast as z to the j-th integer that is not in the list n − m + 1, n − m + 3, … | all m ≤ n (Theorem 1.1) |
| infinity | with exactly these orders | (m, n) = (0, 1), (1, 1), (2, 2) (Theorem 1.2) |

**Where the list comes from.** Near infinity one can treat one sine wave sin(rt) at a time. For the frequencies r in the list the wave has no mean at all, and for the others the mean starts exactly with zʳ. The reason is a hypergeometric series that stops just before its denominator vanishes.

**The cost of a long interval.** On the interval (0, Y) every mean can be reached, at a cost that grows like e^(DY). Here D is the largest order at infinity. The paper has the exact constant in front (Theorem 1.4).

**Equal differences.** For m = n the problem on the strip becomes one integral equation for one function. For (2, 2) a comparison function with an exact rational certificate settles it. The same method shows that a missing direction has at most one zero there.

**What does not work in general.** One might hope that a missing direction never has more than n − 1 zeros, and that this gives the orders. The numbers say no. For n = 3 there are missing directions with three zeros (Section 11). This is numerical here. [*Logarithms at the Physical Boundary*](../logarithms/README.md) proves that there are four zeros for (3, 3).

**Open.** Whether the largest order at infinity is always m + n. By Theorem 1.1 it is m + n or at least m + n + 2. For (3, 3), (4, 4) and (5, 5) it is m + n, by [*Logarithms at the Physical Boundary*](../logarithms/README.md). Section 10 has identities that a counterexample would have to satisfy.

## The programs

Only the case (2, 2) of Theorem 1.2 depends on a computation, `comparison.py`.

```text
python -I -B comparison.py
python -I -B frequencies.py
python -I -B obstructions.py
```

| Program | What it does | Output |
|---|---|---|
| [`comparison.py`](comparison.py) | The certificate for (2, 2): two polynomials are positive on [0, 1], by their Bernstein coefficients in rational arithmetic. | [`comparison.txt`](comparison.txt) |
| [`frequencies.py`](frequencies.py) | The mean of one wave and the identities of Section 10, for 28 pairs (m, n), in exact arithmetic. | [`frequencies.txt`](frequencies.txt) |
| [`obstructions.py`](obstructions.py) | The numbers of Section 11, by two methods, in floating point. It needs NumPy and SciPy and takes about five minutes. | [`obstructions.txt`](obstructions.txt) |

The first two need only the standard library.
