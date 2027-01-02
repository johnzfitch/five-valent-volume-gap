# The sharp gap with a repeated outer spin

A draft of 2 January 2027. No independent expert has read it, and there is no formal proof.

- *The Sharp Gap with a Repeated Outer Spin*, 40 pages: [`repeated_spin.pdf`](repeated_spin.pdf), source [`repeated_spin.tex`](repeated_spin.tex)

It continues [*A Uniform Volume Gap at Equal Weights*](../house_style/README.md) and [*The Sharp Five-Valent Gap at Common Spin One Half*](../sharp/README.md). Conjecture 11.1 of the paper on the volume gap says that every nonzero eigenvalue of 8T at equal weights has modulus at least 2√(18 − 2√41) = 4.5579…. This value occurs at common spin ½ with the outer spins ½, 1, 1, 1. Before this paper the bound was known for common spin ½ and 1, if an outer spin is ½, and in some cases with an integral common spin. Section 1.1 has the list.

- **The sharp gap (Theorem 1.1).** The bound holds if two outer spins are equal. It also holds if the smallest outer spin is at most 7, if the common spin is at most 3/2 or one of 2, 3, 4, 5, and in three more cases. One of them, integral common spin with outer spins that do not all agree modulo one, is not new.
- **A line for a short spin (Theorem 1.2).** If one outer spin is ½, every nonzero eigenvalue is larger than 4√(10 − 6√2) J, and this constant is the best one.
- **Growth (Theorem 1.3).** If two outer spins are equal to P and J ≥ 5/2 is half-odd, the least nonzero eigenvalue grows at least like P to the power ¼. In numbers it grows almost like P.
- **A bound for one chain (Theorem 3.2).** A triangular inverse has norm less than π/2 for all spins.

**What is left of the conjecture.** Four different outer spins, all larger than 7, with J ≥ 5/2, and not in one of the other cases of Theorem 1.1. In numbers no eigenvalue below 50 occurs there. So the conjecture is almost certainly true, but this case has no proof. [*How the Levels Move When the Spins Change*](../moving_levels/README.md) describes a way to make the remaining case smaller.

## The programs

The proofs use eight programs. They calculate only with integers and fractions. `short.py`, `range_count.py` and `pivots.py` need python-flint, the others only the standard library. In `gap.py` everything is floating point, and no proof uses it. It needs NumPy and SciPy.

| Program | What it does | Time | Output |
|---|---|---|---|
| [`short.py`](short.py) | 319,352 cases with an outer spin ½ (Section 4) | 6 s | [`short.txt`](short.txt) |
| [`range_count.py`](range_count.py) | the list of 32,847 vertices with smallest spin up to 7 (Section 5) | 7 s | [`range_count.txt`](range_count.txt) |
| [`pivots.py`](pivots.py) | counts the eigenvalues at these vertices | 2 min | [`pivots.txt`](pivots.txt) |
| [`three.py`](three.py) | the inequality and the sum for middle difference three (Section 6) | 1 s | [`three.txt`](three.txt) |
| [`slices.py`](slices.py) | the tails and two families for J = 3/2 (Section 7) | 1 s | [`slices.txt`](slices.txt) |
| [`energy.py`](energy.py) | the sum of Section 8 for M ≤ 2400 | 20 s | [`energy.txt`](energy.txt) |
| [`pair.py`](pair.py) | boxes and single sites for Section 9 | 1 s | [`pair.txt`](pair.txt) |
| [`corner.py`](corner.py) | the same for Section 10, and 7,508 vertices. It uses `inertia.py`. | 2 min | [`corner.txt`](corner.txt) |
| [`inertia.py`](inertia.py) | the count of eigenvalues with integers | 1 s | [`inertia.txt`](inertia.txt) |
| [`gap.py`](gap.py) | compares the statements of the paper with direct calculations | 3 min | [`gap.txt`](gap.txt) |

```text
python -I -B short.py
```
