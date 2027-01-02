# Every extra state

A draft of 2 January 2027. No independent expert has read it, and there is no formal proof.

- *Every Extra State*, 19 pages: [`every.pdf`](every.pdf), source [`every.tex`](every.tex)

It continues [*The Last Condition*](../condition/README.md), [*One State Too Many*](../exceptions/README.md) and [*Which Spin to Leave Out*](../omission/README.md). The levels of a five-valent vertex are the common solutions of at most six equations. Read as operators on the states of three spins, these equations leave all true states, and sometimes one more. This paper finds every extra state, for any five spins and for every choice of the spin that is left out.

- **Only at volume zero (Theorem 1.1).** An extra state always has T = 0.
- **A real spectrum (Theorem 1.2).** Replace the spin d that is left out by −d − 1. If one of the other three outer spins is at most d + ½, the operators become self-adjoint for a hidden positive inner product. This is the reason for Theorem 1.1.
- **Two intervals (Theorem 1.3).** Let d < a < c be the spin that is left out and the next two outer spins of its kind. Each of the two intervals between them has a small tridiagonal matrix. The extra states are the common eigenvalues of these two matrices. One has to check only the order of the spins and two bounds for the common spin.
- **The space at an extra state (Theorem 1.4).** There are always exactly two joint eigenstates. The derivatives of the two determinants decide whether the generalised eigenspace has dimension five.

There are 13 extra states for outer spins up to 13/2, and 301 for outer spins up to 24. In all of them the dimension is five.

The paper gives nothing new on the size of the volume gap.

**Open.**

- Whether the dimension is always five.
- Whether the bounds for the common spin in Theorem 1.3 are needed at all. No example is known in which they matter.
- Whether there are infinitely many extra states in which both intervals have more than two points. [*An Infinite Family of Extra States*](../family/README.md) has infinitely many in which the second interval has two points.

## The program

The proofs do not use it. All calculations are exact. It needs SymPy and python-flint.

```text
python -I -B every.py
python -I -B every.py 13 15 17 31/2 3/2
```

The first line runs all tests and takes about thirteen minutes. Its output is [`every.txt`](every.txt). The second line finds the extra states for five given spins. The first spin is the one that is left out, and the last one is the common spin.
