# The last condition

A draft of 1 January 2027. No independent expert has read it, and there is no formal proof.

- *The Last Condition*, 22 pages: [`condition.pdf`](condition.pdf), source [`condition.tex`](condition.tex)

The equal-weight operator T and the second operator Q of [*The Other Conserved Quantity*](../conserved/README.md) commute. A level is a pair of their eigenvalues on a common state. The paper describes all levels exactly. Then it asks what happens if one equation is left out.

- **Six equations (Theorem 1.1).** The levels are the solutions of at most six polynomial equations in two unknowns, for all spins. No solution is false, none is missing, and each one is simple. Two equations say that Baxter's equation has a polynomial solution. Each outer spin gives at most one more.
- **Five spins inside three (Theorem 1.2).** The states of the vertex are a part of the states of three outer spins with one fixed magnetic weight. The two operators extend to this larger space.
- **One state generates the larger space (Theorems 1.3 and 1.4).** It is the aligned state of [*What One Direction Remembers*](../direction/README.md). After one fixed operator is applied to it, its inner product with every state of the vertex is nonzero, and a product formula gives it.
- **The last condition is a kernel (Theorem 1.5).** If the equation of the largest outer spin of its kind is left out, it becomes an operator on the larger space, and it annihilates exactly the states of the vertex. An exact level follows: T = 0 and Q = −(d + 1)abc if J = a + b + c − d − 1.
- **Infinitely many exceptions (Theorem 1.6).** For other outer spins all equations together can fail to cut out the states. One infinite family comes from the integer solutions of x² + y² = z² + 1.

The paper gives nothing new on the size of the volume gap.

**Related results.** Equations of this kind are known for spins ½ and for equal spins. Section 1 has the references.

**Open.**

- Whether the block at a level in Theorem 1.5 can be longer than two. No longer one was found.
- A complete rule for the exceptions. [*Every Extra State*](../every/README.md) has one. With outer spins up to 4 there are four. [*One State Too Many*](../exceptions/README.md) has a rule for many of them, and it describes the states of the vertex in every order of the spins.

## The program

No proof depends on a computation.

```text
python -I -B condition.py
```

| Program | What it does | Output |
|---|---|---|
| [`condition.py`](condition.py) | All theorems on matrices built from spin matrices, with integers modulo a prime, a search for exceptions, and some cases with exact fractions. It needs NumPy and SymPy and takes about three minutes. | [`condition.txt`](condition.txt) |
