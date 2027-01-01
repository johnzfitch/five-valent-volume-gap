# Patterns in the numbers of the five-spin papers

A note of 31 December 2026. A session of Anthropic's Claude found what is in it and wrote it, when it looked for exact forms of the numbers in the earlier papers. Its two formulas started as guesses from numbers. **The phase, and the half of the closed formula that had no proof, are now proved in a later draft:**

- *Two Reflections at Fixed Common Spin*, 15 pages: [`reflections.pdf`](reflections.pdf), source [`reflections.tex`](reflections.tex)

No independent expert has read the draft. Its theorem is proved in Lean 4. These files are not public yet, and [the table](../../../statements.md#two-reflections-at-fixed-common-spin) says what they cover. The search for the least gaps below is still only a search.

T is the equal-weight operator, J the common spin, and q the least positive eigenvalue of 8T. The four outer spins are written in order, and B is the second smallest.

- **When J is small,** the least gap almost always sits on one family of spins, and one closed formula gives its value.
- **When the outer spins grow and J stays fixed,** one phase made of gamma functions gives all low levels, for every J. It contains the constants of the earlier papers.

# One formula for the least gaps

For each J from ½ to 8, [`leastgaps.py`](leastgaps.py) looks for the four outer spins with the smallest q. The three smaller ones go up to 5, and the largest takes every possible value. The output is in [`leastgaps.txt`](leastgaps.txt).

| J | Outer spins | Least q | Exact value of q² |
|---|---|---:|---|
| ½ | ½, 1, 1, 1 | 4.5580 | 72 − 8√41 |
| 1 | ½, 1, 1, 3/2 | 7.3534 | 304 − 32√61 |
| 3/2 | ½, 1, 1, 1 | 7.4763 | 360 − 136√5 |
| 2 | ½, 1, 1, 3/2 | 10.5410 | 688 − 160√13 |
| 5/2 | 1, 3/2, 3/2, 3/2 | 12.8129 | the least root of x⁴ − 9924x³ + 21762480x² − 13606099136x + 1690356584448 |
| 3 | ½, 1, 1, 5/2 | 15.8792 | 1584 − 208√41 |
| 7/2 | ½, 1, 1, 3 | 18.4397 | 2152 − 232√61 |
| 4 | ½, 1, 1, 7/2 | 20.9713 | 2800 − 256√85 |

**The pattern.** In every row but one the outer spins are ½, 1, 1 and a fourth spin that is half a step from J. For J = ½ and 1 it is J + ½, and from J = 3/2 on it is J − ½. The search finds the same family for every J up to 8, with J = 5/2 as the only exception. There the family has q² = 176, so q = 13.27, and the spins 1, 3/2, 3/2, 3/2 are a little lower.

**The formula.** Put d = 2J + 1 if the fourth spin is J − ½, and d = −(2J + 1) if it is J + ½. Then

$$
q^2=40d^2-32d-152-8\,|3d+5|\,\sqrt{(d-2)^2+(d-3)^2}.
$$

- For the fourth spin J − ½ this is Theorem 7.2 of [*The Volume Gap at Five-Valent Vertices*](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lqg_volume_gap.pdf), "The sharp slope", in another variable. It is proved there for every J ≥ 3/2. For J = 1 it fails: it gives 0, and the least nonzero level has q² = 224. The first version of [*Two Reflections at Fixed Common Spin*](reflections.pdf) left this case out, and the Lean proof of Appendix A found it.
- For the fourth spin J + ½ it is the same formula with −1 − J in place of J. This change leaves J(J + 1) as it is. Appendix A of [*Two Reflections at Fixed Common Spin*](reflections.pdf) proves it for every J ≥ ½.
- So the constant 2√(18 − 2√41) of Conjecture 11.1 in that paper and the slope 4√(10 − 6√2) belong to one formula. The first is its value at d = −2, and the second is its growth for large J.
- Under the root there is always a sum of two consecutive squares: 41 = 4² + 5², 61 = 5² + 6², 5 = 1² + 2², 13 = 2² + 3². At J = 5/2 it is 3² + 4² = 5², and the root disappears.

A search does not prove that no other spins have a smaller gap. For J = ½ this is proved, in [*The Sharp Five-Valent Gap at Common Spin One Half*](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/uniform_gap/sharp/sharp.pdf).

# One phase for every common spin

[*One Equation for the Five-Spin Strip*](../../../archive/phase.pdf) gives all low levels when J grows with the outer spins. The first paper and *The Sharp Five-Valent Gap at Common Spin One Half* also have results for large outer spins with J fixed. The numbers of both cases come from a single formula.

Fix J and the differences of the four outer spins, and let B grow. Let φ_r and δ_r be the phase and the parity of that paper. They depend only on the angular frequency r and on the absolute differences of the pair sums.

**The formula.** The low positive eigenvalues of 8T are those with r ≤ J, and

$$
p\log(2B+1)-2\arg\Gamma(J+1+ip)+\varphi_r(p)=\pi\left(j-\frac{\delta_r}{2}\right),\qquad
q=4rp\,(2B+1)\,(1+o(1)),\qquad j=1,2,\dots
$$

The common spin enters only through Γ(J + 1 + ip), and this term is the same for every r and every pattern.

This was a conjecture in the first version of the note. Theorem 1.1 of [*Two Reflections at Fixed Common Spin*](reflections.pdf) proves it for every fixed J, with an error of at most a negative power of 2B + 1 in q/(2(2B + 1)). [*Low Levels at Fixed Common Spin*](../low-levels/low_levels.pdf) proves it in another way, with the power ¼ and the eigenvectors. **Where the gamma function comes from:** at the first end the volume operator is twice a Casimir operator of the Lorentz group, in a product of two representations. Its waves are known, and the end reflects them with a factor Γ(J + 1 − ip)/Γ(J + 1 + ip). The other end is the same problem in reverse, with two large labels, and gives the same factor again.

**Each end separately.** [*Which Wave at Zero?*](../../../archive/masses.pdf) describes the two ends of the strip, where J grows with the outer spins, by two phases θ_L and θ_R. Let R_L and R_R be the reflection factors of the two ends at fixed J. Then

$$
R_L=-2^{4ip}\,W\,e^{2i\theta_L},\qquad R_R=-2^{-4ip}\,W\,e^{2i\theta_R},\qquad W=\frac{\Gamma(J+1-ip)}{\Gamma(J+1+ip)}.
$$

So a fixed and a growing common spin differ only by the factor W, and it is the same at both ends. The powers of two move length from one end to the other and cancel in the product. A session of OpenAI's Codex found this when it read the older papers again. It follows from the explicit formulas of the two papers with Γ(z)Γ(1 − z) = π/sin(πz). For J = ½ and J = 1 the product gives back the phase of *The Sharp Five-Valent Gap at Common Spin One Half*.

## What it contains

- **The strip.** For large J the term 2 arg Γ(J + 1 + ip) is close to 2p log(J + ½). Then p is multiplied by log((2B + 1)/(J + ½)²), which is the length L of the strip.
- **Common spin ½ with outer spins j − ½, j, j, j, and common spin 1 with four equal outer spins.** *The Sharp Five-Valent Gap at Common Spin One Half* proves these two cases. With M = 2j the lengths are log M + γ − log 2 and log M + γ.
- **The slow ratio in the first paper.** Section 7 of *The Volume Gap at Five-Valent Vertices* has the ratio q ln M / M for these two families. It could not tell whether the limits are π and 2π, and the half-spin paper proves that they are. The formula gives the whole rise:

| M | First family, in the paper | From the formula | Second family, in the paper | From the formula |
|---:|---:|---:|---:|---:|
| 60 | 2.97 | 2.926 | 5.52 | 5.447 |
| 4096 | 3.13 | 3.132 | 5.87 | 5.865 |
| 2¹⁶ | 3.151 | 3.151 | 5.97 | 5.968 |
| 2¹⁸ | 3.154 | 3.154 | 6.00 | 6.002 |

- **The first family passes π and comes back.** Its limit is π, but the ratio is above π from about M = 2¹⁴ on, and it must turn round at some larger M.

## The numbers behind it

[`allspins.py`](allspins.py) compares the formula with the first three levels on five-spin matrices, for ten patterns and the common spins ½, 3/2, 5/2 or 1, 2, 3. The output is in [`allspins.txt`](allspins.txt). This program and `leastgaps.py` use [`levels.py`](../levels.py) from [the folder above](../README.md). They need NumPy and SciPy. In three runs of `allspins.py` only two lines changed, by at most 10⁻⁹, because the eigenvalue solver starts from a random vector.

- At 2B = 20,000 the relative errors are at most 2.5·10⁻³. At 2B = 200,000, or 100,000 for J = 5/2 and 3, they are at most 6.8·10⁻⁴.
- With 2p log(J + ½) in place of 2 arg Γ(J + 1 + ip) every error is larger. They then lie between 5.8·10⁻⁴ and 2.7·10⁻².
- For J = 3/2 and the outer spins B − ½, B, B, B + 1 the formula lets the two lowest levels meet at B = 178,523. On the matrices they are 0.0001690 apart at B = 175,000, then 0.0000036 at 178,500 and 0.0001719 at 182,000. This is the crossing of [*A Crossing at the Bottom of the Strip*](../../../archive/crossing.pdf) at a finite J.

[`reflections.py`](reflections.py) tests the two reflections of the paper one at a time, in floating point. It needs NumPy and SciPy. The output is in [`reflections.txt`](reflections.txt), and the proofs do not use it.

# Numbers with no short form yet

- The least value of q/(J√B) near J = 2√B is about 3.0517. It comes from the ordinary differential equation at a finite length, so a short form is not expected. The equation gives as many digits as one wants.
- The constant of [*The Cost of Lower Degrees in the Five-Spin Problem*](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/uniform_gap/archive/layers.pdf), between 2.471 and 2.485, is open.
- The bounds 3.0891403505 and 3.137237 come from trial functions. They only bound such values from above.

What the three pairings of the outer spins measure on one of these states is in [*The Three Pairings on One State*](../three-pairings/pairings.pdf).

# What is missing

- An error bound that holds for all J at once. It would join the case of fixed J to the strip.
- A proof that ½, 1, 1, J − ½ has the least gap for every J ≥ 3.
