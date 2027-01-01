# One equation in the exponent

A draft of 31 December 2026. No independent expert has read it, and there is no formal proof.

- *One Equation in the Exponent*, 24 pages: [`exponent.pdf`](exponent.pdf), source [`exponent.tex`](exponent.tex)

The common spin is 1 and the four outer spins are equal to B. T is the equal-weight operator, and A = 2B + 1. Two operators commute here: T, and the sum of four digamma functions of the pair spins from [*The Other Conserved Quantity*](../conserved/README.md). The paper calls the value of this sum the energy. For large B both are series in 1/A², with coefficients that depend on one number w, the momentum.

- **One equation (Theorem 1.1).** A single difference equation in a complex variable s contains all three series. That it has a rational solution fixes the level as a function of w. The logarithmic derivative of the solution at s = 1 is the energy. Its argument at an imaginary s is the phase that selects w.
- **What is never corrected (Theorem 1.2).** The coefficient of w² in half the energy is exactly ζ(3)/4, to every order in 1/A. The constant term is the mean of ψ(A) and ψ(A + 1), minus Euler's constant.
- **Only odd squares (Theorem 1.3).** The coefficients could have poles at w² = −1, −4, −9, and so on. Those at the even squares are absent. The paper gives the first residue at each odd square, for example −1/8 at −1 and −729/524288 at −9.
- **Whole exponents (Theorem 1.4).** At whole numbers s the equation is exact for every B, and there is no series. It is then the equation for the eigenvector itself, written for the neighbouring way to pair the four outer spins. The first r whole exponents together give the amplitude at the neighbouring spins r − 1 and r.

**Related results.** In a family of integrable chains one function plays a similar role through the Baxter equation. Section 1 compares the two. We do not know a direct relation.

**Corrected on 31 December 2026.** The first version of Theorem 1.4 did not say which signs the basis has, and its formulas hold only for one choice. The theorem now names it. It also has the sign (−1)^(j−1) of the j-th level, which was only seen in numbers before.

**Not proved.** The coefficients grow so fast that the series very probably diverge. This comes from numbers only.

**Continued.** [*What the Exponent Measures*](../measure/README.md) says what the equation means at other complex s, where no spin has that value, and has it for unequal outer spins. For every common spin it has a system of equations for both conserved operators.

**Open.** The expansion for common spin larger than 1.

The expansion of the level and of the phase, on which this paper rests, is in [*The Mirror Image of the Low Levels*](../mirror/README.md).

## The programs

No proof depends on a computation.

```text
python -I -B equation.py
python -I -B moments.py
python -I -B states.py
```

| Program | What it does | Output |
|---|---|---|
| [`equation.py`](equation.py) | Solves the equation through the fifth order in exact arithmetic, and compares the result with Theorems 1.2 and 1.3 and with [`orders.py`](../mirror/orders.py). It needs SymPy and takes about 15 seconds. | [`equation.txt`](equation.txt) |
| [`moments.py`](moments.py) | Finite matrices against Theorems 1.1 and 1.4, with up to 70 digits, and the data of Figure 1. It uses `charges.py` from [`conserved`](../conserved/README.md), needs NumPy, SymPy and mpmath, and takes a few seconds. | [`moments.txt`](moments.txt) |
| [`states.py`](states.py) | Theorem 1.4 from the definition of T, with Clebsch–Gordan coefficients and 60 digits, for ten values of B. No formula of the paper goes into the operator or the states. It needs mpmath and takes about half a minute. | [`states.txt`](states.txt) |
