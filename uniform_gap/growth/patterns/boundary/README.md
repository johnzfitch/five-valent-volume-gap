# The mean up to the boundary

A draft of 31 December 2026. No independent expert has read it. Both theorems are proved in Lean 4. These files are not public yet, and [the table](../../../statements.md#prescribing-the-mean-up-to-the-boundary) says what they cover.

- *Prescribing the Mean up to the Boundary*, 17 pages: [`boundary.pdf`](boundary.pdf), source [`boundary.tex`](boundary.tex)

It answers a question that [*Waves at the Ends*](../../../waves/waves.pdf) left open. When the common spin J is integral, each end of the half-strip has a very large space of zero modes. One can prescribe their mean over the angle on any interval inside the end. This paper lets the interval reach the physical boundary. Let m ≤ n be the two differences within the pairs of outer spins.

| End | Interval | Which means occur? |
|---|---|---|
| left | (0, Y) | all |
| left | the whole end | a closed subspace, with exactly n directions missing |
| right | (−∞, Y) | a dense subspace, but not all |
| right | the whole end | not all |

**Why n.** The left end has two corners. A source has m free numbers at the first corner and n at the second. The two halves of the strip have to agree in the middle. Of the m + n combinations, m belong to sources with image zero. Each of the other n forces a function of the radius, and the mean of every zero mode has to be perpendicular to it. The solutions of the two corners meet in the middle with explicit traces, and these give the count.

**The cost.** On the interval (0, Y) every mean can be reached. The least possible cost is one. For short intervals the cost exceeds it by the order of Y if n = 0, and of Y·|log Y| if n > 0. The logarithm comes from one bound state, with the eigenvalue −1/4. For long intervals and n > 0 the cost grows like e^(DY) with a whole number D ≥ n.

**An observation, not proved.** In all cases that were computed, D = m + n. More precisely, take the positive integers without n − m + 1, n − m + 3, n − m + 5, and so on. The n missing directions then vanish at infinity with the first n orders of this list (Section 8).

**Proved since.** [*Which Frequencies Can the Mean See?*](../boundary-orders/orders.pdf) proves that these numbers are lower bounds, so D ≥ m + n, and that they are the orders for (m, n) = (0, 1), (1, 1) and (2, 2).

**Close relatives.** For the Laplacian on a polygon, Birman and Skvortsov found that the number of missing directions is the number of non-convex corners. There each corner counts once. Here the second corner counts n times.

**Open.**

- A proof that D = m + n for the other pairs (m, n).
- An upper bound for the cost at the right end, and whether the means on the full right end are dense.

## The programs

No proof depends on a computation.

```text
python -I -B algebra.py
python -I -B count.py
```

| Program | What it does | Output |
|---|---|---|
| [`algebra.py`](algebra.py) | The bound states, the traces in the middle and their ranks for 0 ≤ m ≤ n ≤ 12, in exact arithmetic. It needs only the standard library. | [`algebra.txt`](algebra.txt) |
| [`count.py`](count.py) | An independent count of the missing directions, which uses neither the corner lemma nor the traces, and the orders at infinity. It needs NumPy and SciPy and takes about five minutes. | [`count.txt`](count.txt) |
