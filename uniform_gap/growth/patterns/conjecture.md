# The next term: a conjecture that is now proved

A note of 30 December 2026, changed on 31 December. A session of Anthropic's Claude found the formula by fitting it to numbers, and then tested it on others. **It is now proved.** It follows from Theorem 1.1 of [*One Equation for the Five-Spin Strip*](../../archive/phase.pdf), where it is equation (1.3). OpenAI's Codex found that proof before it had seen this note. The rest of the note says how the formula was found and tested.

The notation is that of *Which End Is Free?* and *Three Harmonic Numbers*. Keep the differences of the four outer spins fixed, take the limit in spin first, and let σ₁ ≤ σ₂ ≤ … be the positive levels of the operator on the half-strip. Put L = log(1/c²) and let c tend to zero. By Theorem 1.1 of *Which End Is Free?* every level belongs to an angular frequency r, which is ½, 3/2, … for half-odd J and 1, 2, … for integral J, and Lσ tends to a number a that is a multiple of π/2.

*Three Harmonic Numbers* finds the next term for the first level when J is half-odd. The question here is the next term for every level and for both kinds of J.

## The formula

For each of the three splits of the outer spins into two pairs, let D₁, D₂, D₃ be the absolute differences of the pair sums. Let ψ be the digamma function. At its poles 0, −1, −2, … take the finite part, which is ψ(1 − x).

**Formula.** For every fixed pattern and every level with frequency r,

$$
\frac{a}{\sigma}=L-C_r+o(1),\qquad
C_r=\frac12\sum_{i=1}^{3}\left[\psi\!\left(\frac{1+r+D_i}{2}\right)+\psi\!\left(\frac{1-r+D_i}{2}\right)\right]-2\psi(r)-2\psi(r+1).
$$

So the correction depends on the frequency and on the three differences, and not on the number of the overtone.

**The case that was proved first.** For r = ½ the duplication formula turns this into 5 log 2 − 4 + γ + H_d₁ + H_d₂ + H_d₃ with dᵢ = Dᵢ − ½. That is Theorem 7.1 of *Three Harmonic Numbers*, which covers the first level for half-odd J.

## The first level for integral J

The table has the limit of a/σ₁ − L by the formula. The numbers from matrices were known first, and the formula was fitted to them.

| Outer spins | D₁, D₂, D₃ | a | r | Limit | Value | Matrices, J = 6, L = 7 |
|---|---|---|---|---|---:|---:|
| B, B, B, B | 0, 0, 0 | π | 1 | 2 − γ | 1.4228 | 1.44 |
| B − ½, B, B, B + ½ | 0, 1, 1 | π | 1 | 4 log 2 − γ | 2.1954 | 2.19 |
| B − ½, B, B + ½, B + 1 | 0, 1, 2 | π | 1 | ½ + 2 log 2 − γ | 1.3091 | 1.32 |
| B − 1, B, B, B + 1 | 0, 2, 2 | π | 1 | 1 − γ | 0.4228 | 0.45, still falling |
| B, B, B + 1, B + 1 | 0, 0, 2 | 2π | 1 | 3/2 − γ | 0.9228 | 1.02, still falling |
| B − 1, B, B, B | 1, 1, 1 | 2π | 2 | 7/2 − γ | 2.9228 | 2.92 |
| B, B, B, B + 1 | 1, 1, 1 | 2π | 2 | 7/2 − γ | 2.9228 | 2.92 |
| B − ½, B, B, B + 3/2 | 1, 2, 2 | 2π | 2 | 11/6 + 4 log 2 − γ | 4.0287 | 4.02 |

In the last three rows r = 1 has the same a = 2π. The formula makes the level with r = 2 the lower one.

## What it says

- **The poles are the free ends.** Let J be integral. *Which End Is Free?* counts a split at the frequency r when r is one of D + 1, D + 3, …. These are exactly the r at which ψ((1 − r + D)/2) has a pole. So one function seems to hold both the leading term and the next one. This looks like the behaviour of a product of gamma functions near a threshold. For half-odd J it is different: there the signs of the three shifts decide which end is free, and C_r does not depend on them.
- **Each split contributes by itself.** The three terms have the same form, as the three harmonic numbers do.
- **The constants.** Euler's constant enters C_r exactly once. For half-odd J the logarithm is always 5 log 2. For integral J every split with D and r of the same parity contributes −2 log 2, and the others contribute none.

## The evidence

**The two ends separately.** In *Three Harmonic Numbers* the correction is a difference of two regularised masses, one for each end of the strip. The formula splits in the same way. With g(r, D) = ½[ψ((1 + r + D)/2) + ψ((1 − r + D)/2)], the left end should contribute g(r, n − m) + g(r, n + m) − ψ(r) − ψ(r + 1) + 2 log 2, and the right end g(r, |λ|/2) − ψ(r) − ψ(r + 1) − 2 log 2. These were compared with the masses of waves that are free at that end.

- **Left end:** exact agreement in all 50 cases with m ≤ 4 and n ≤ m + 2, 30 with integral J and 20 with half-odd J. The squared norm of the wave is a rational function of e^(−s), and its integral can be computed exactly. The function was found from its power series. That the numerator ends was seen on at least ten further coefficients and not proved.
- **Right end, integral J:** exact agreement in all 35 cases with |λ|/2 ≤ 6 and the first five frequencies for each. Both exact checks are in [`constants.py`](constants.py), with output in [`constants.txt`](constants.txt).
- **Right end, half-odd J:** for six pairs (r, λ) numerical integration agrees to between 5·10⁻⁶ and 9·10⁻⁴ when the integral is carried out to U = 80. At U = 20 the differences were between 4·10⁻⁴ and 0.14. This is [`halfodd.py`](halfodd.py), with output in [`halfodd.txt`](halfodd.txt).

**Five-spin matrices.** [`levels.py`](levels.py) takes the first three levels of twelve patterns at J = 3 or 7/2, with L near 8 and 9, and extrapolates. It reads a off from the growth of 1/σ, without the formula. The output is in [`levels.txt`](levels.txt).

- Integral J: all 21 levels agree to within 0.054, and 14 of them to within 0.02. Of the seven patterns, only the first is in the table above.
- Half-odd J and r = 3/2 or 5/2: all five levels agree to within 0.006.
- Half-odd J and r = ½: the four levels with a = π/2 agree to within 0.054. The other six move towards the formula but are still 0.1 to 0.6 away, so they do not test it. One of these six is a proved case, which shows how slowly it can go.

## The proof

A rule of the same form, with the logarithm of the size and the argument of one gamma function, was found in 1999 for three quarks in quantum chromodynamics: V. M. Braun, S. É. Derkachov, G. P. Korchemsky and A. N. Manashov, *Baryon distribution amplitudes in QCD*, Nucl. Phys. B 553 (1999) 355–426, [arXiv:hep-ph/9902375](https://arxiv.org/abs/hep-ph/9902375), equation (4.81). [*The Other Conserved Quantity*](conserved/conserved.pdf) compares the two problems.

*One Equation for the Five-Spin Strip* does not use the two masses. It solves the equation on the whole strip, and the connection formula has one gamma function for each of the three splits and for each of the two signs of r. Its digamma derivative at zero is C_r. This answers the questions that an earlier version of this note left open: why the three splits enter in the same way, how the poles come in, and what happens to waves that are not free at an end. The two mass formulas above are proved separately in Theorem 1.2 of [*Which Wave at Zero?*](../../archive/masses.pdf). Theorem 6.1 there shows that the squared norm of the wave at the left end is a rational function of e^(−s).
