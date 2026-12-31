# One Phase for the Low Levels

Draft of 31 December 2026, 48 pages: [`one_phase.pdf`](one_phase.pdf), source [`one_phase.tex`](one_phase.tex). No independent expert has read it.

It puts together seven drafts: [*Which Angular Modes Reach the Far End?* and *Harmonic Numbers in the Five-Spin Gap*](../growth/strip/README.md), [*Which End Is Free?* and *Three Harmonic Numbers*](../growth/patterns/README.md), and [*One Equation for the Five-Spin Strip*, *Completeness of Separation* and *A Crossing at the Bottom of the Strip*](../growth/patterns/phase/README.md). [Old and new numbers](../concordance.md) says where each statement went.

It continues [*The Square-Root Law*](../square_root_law/README.md). Let J be the common spin and B the second smallest outer spin. Keep the differences of the four outer spins fixed, and let B grow so that (J + ½)/√(2B + 1) tends to c > 0. Then the positive levels of 8T, divided by 2(2B + 1), tend to numbers σ₁ ≤ σ₂ ≤ …. Put L = log(1/c²).

- **The leading list (Theorem 2.1).** As c tends to zero, L σ_i tends to the i-th number of an explicit list. The first number can be read off from the sorted outer spins.
- **One phase gives every level (Theorem 1.1).** Each of the three ways to pair the outer spins contributes one gamma function to a phase φ_r, one for each angular frequency r. The root p of pL + φ_r(p) = π(j − δ_r/2) gives the level 2rp, with an error of at most a power of L times e^(−L). This holds for integral and half-odd J.
- **Three harmonic numbers (Corollary 1.2).** For half-odd J the next term of σ₁ is a constant plus three harmonic numbers, one for each pairing. So the outer spins B − ½, B, B, B have a smaller gap than any other fixed pattern once c is small enough for that pattern. For integral J the winner is B − ½, B, B, B + ½ (Corollary 11.5).
- **The ordinary equation is exact at every scale (Theorem 1.3).** For every c the whole positive list comes from one complex ordinary differential equation and a linear test on four real numbers.
- **A crossing (Theorem 1.4).** For the outer spins B − ½, B, B, B + 1 the two lowest levels change places at L = 11.3525353987736….
- **One switch on finite matrices (Section 22).** At B = 16 the least levels of two patterns change order once as J grows.

**Open.** An order of the patterns at a given c, for example near J = 2√B. Error bounds in B, and differences that grow with B.

## The programs

The programs are in the folders of the drafts. Two of them prove something here. The others are checks and calculators, and the guides linked above describe them.

| Program | What it proves | Where |
|---|---|---|
| [`growth/patterns/phase/crossing.py`](../growth/patterns/phase/crossing.py) | The crossing, the common level and both slopes, in ball arithmetic. | Theorem 1.4 |
| [`growth/patterns/switch.py`](../growth/patterns/switch.py) | The order of the two gaps at B = 16 for all 64 half-odd J. | Section 22 |

The source uses the etch-and-sketch style files and LuaLaTeX.
