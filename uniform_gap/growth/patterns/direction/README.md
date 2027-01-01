# What one direction remembers

A draft of 1 January 2027. No independent expert has read it, and there is no formal proof.

- *What One Direction Remembers*, 16 pages: [`direction.pdf`](direction.pdf), source [`direction.tex`](direction.tex)

Put several spins in a row and multiply their two by two matrices, s + σ·J for each spin. Each entry of the product is a polynomial in s whose coefficients are operators. The paper looks at one diagonal entry and at the state in which all spins point in the x-direction. It calls this the aligned state.

- **One state generates all states (Theorem 1.1).** The coefficients of the entry commute. Applied to the aligned state they give every state, for any number of spins of any size.
- **Where eigenvalues coincide (Theorems 1.2 and 1.3).** The entry then has nilpotent parts. The theorems describe them completely. The algebra at a coincidence is the cohomology ring of a space of chains of subspaces. For three spins the nilpotent blocks have the sizes 1, 2, 3, 3 and 1, or 4 and 2.
- **Every spin can be read off (Theorem 1.4).** The entry and the aligned state determine every single spin operator, by division of polynomials and linear algebra.
- **What this means for five spins (Theorem 1.5).** In [*Moving One Spin Around the Other Three*](../moving/README.md) a determinant gives the phase for moving two spins. All these determinants, for every fourth spin and every common spin, come from this one entry for three spins. If the magnetic weight is known, two numbers give all the others.
- **Without the weight (Theorem 1.6).** Four numbers still decide whether two readings agree, and three are not enough. But the number of operators that generate the rest has no bound. For the spins c + 1, c, c + 1 it is 4c + 2.

[*The Last Condition*](../condition/README.md) continues this paper.

**Related results.** For spins ½ the first two theorems are known, from the work of Gorbounov, Rimányi, Tarasov and Varchenko on the cohomology of flag varieties. Section 1 has the references.

## The program

No proof depends on a computation, except for one small table.

```text
python -I -B direction.py
```

| Program | What it does | Output |
|---|---|---|
| [`direction.py`](direction.py) | All theorems on matrices built from spin matrices, with integers modulo a prime. It needs NumPy and takes a few seconds. | [`direction.txt`](direction.txt) |
