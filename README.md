# The Volume Gap at Five-Valent Vertices

John Zachary Fitch (zack@internetuniverse.org) · ORCID [0009-0007-7953-1531](https://orcid.org/0009-0007-7953-1531)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23589733.svg)](https://doi.org/10.5281/zenodo.23589733)

**DOI:** [10.5281/zenodo.23589733](https://doi.org/10.5281/zenodo.23589733) (all versions; resolves to the latest). Release `v1.2.0` is archived as [10.5281/zenodo.25735004](https://doi.org/10.5281/zenodo.25735004), `v1.1.0` as [10.5281/zenodo.25731794](https://doi.org/10.5281/zenodo.25731794), and `v1.0.1` as [10.5281/zenodo.23589734](https://doi.org/10.5281/zenodo.23589734).

This repository holds the paper, its LaTeX sources, the code written for it, and the certificates behind its computer-assisted proofs. The paper is [`lqg_volume_gap.pdf`](lqg_volume_gap.pdf), 90 pages: release v1.2.0 of December 2026 with the corrections and the links to Lean of 31 December listed below.

**After v1.2.0 (thirty-one drafts, not part of a release).** They are about t = 1, the case that v1.2.0 leaves open. No independent expert has read them. [Every statement, and what is proved in Lean](uniform_gap/statements.md) goes through this paper and all thirty-one. In the PDFs of this paper and of the twelve, a table near the end leads to the Lean version of each statement. The theorems of twelve of them are proved in Lean 4, in [`lean/`](lean/README.md), with one file for each paper in [`lean/Papers`](lean/Papers), except for Theorems 3.1 and 9.1 and a part of Theorem 6.1 of *What the Three Pairings Measure*. The last nineteen papers in the table have no Lean proofs.

**The gap itself**

- [*A Uniform Volume Gap at Equal Weights*](uniform_gap/house_style/equal_weight_gap.pdf), 47 pages. One lower bound holds for all five spins: every nonzero eigenvalue of 8T has modulus at least 10⁻¹². So an embedding in general position has a gap exactly when some closed half-space contains all five tangents. [Guide](uniform_gap/house_style/README.md)
- [*The Sharp Five-Valent Gap at Common Spin One Half*](uniform_gap/sharp/sharp.pdf), 18 pages. Conjecture 11.1 holds for common spin ½, with the constant 2√(18 − 2√41), and the two growth constants of Section 7 are π and 2π. [Guide](uniform_gap/sharp/README.md)
- [*The Sharp Gap with a Repeated Outer Spin*](uniform_gap/repeated_spin/repeated_spin.pdf), 40 pages. Conjecture 11.1 holds with the same constant if two outer spins are equal, if the smallest outer spin is at most 7, or if the common spin is at most 3/2. Only four different outer spins, all larger than 7, are left. For an outer spin ½ there is a sharp line, and for a repeated spin the levels grow. [Guide](uniform_gap/repeated_spin/README.md)
- [*How the Levels Move When the Spins Change*](uniform_gap/moving_levels/moving_levels.pdf), 18 pages. If all four outer spins are raised by ½, the least eigenvalue can go down. If two of them are raised by one and are large enough, every level goes up in all tests, and this is proved for two equal spins under a simple condition. The general statement would leave only a small part of Conjecture 11.1. [Guide](uniform_gap/moving_levels/README.md)

**Growth with the common spin**

- [*Growth with the Common Spin*](uniform_gap/common_spin/common_spin.pdf), 61 pages. The question on three spins in Section 11 is answered for every triple. The lower bound 4√(10 − 6√2) j₁ also holds for five finite spins when j₁ and one outer spin are large enough against the other three. For a fixed positive gap between the middle two outer spins, and three outer spins that agree modulo one, the least nonzero eigenvalue divided by j₁ tends to infinity with the second smallest outer spin. Some half-odd j₁ are left out. [Guide](uniform_gap/common_spin/README.md)
- [*The Square-Root Law*](uniform_gap/square_root_law/square_root_law.pdf), 50 pages. Let the four outer spins stay within a fixed distance of each other, let B be the second smallest, and let j₁ be comparable to √B. Then the least nonzero eigenvalue divided by j₁ has exactly the order √B. For fixed differences all low eigenvalues have limits, and a differential operator on a half-strip gives them. For the outer spins j − ½, j, j, j and j₁ near 2√j the least nonzero eigenvalue divided by j₁√j has a limit below 3.09. [Guide](uniform_gap/square_root_law/README.md)

**The operator on the half-strip**

- [*One Phase for the Low Levels*](uniform_gap/one_phase/one_phase.pdf), 50 pages. All low singular values of the operator on the half-strip in *The Square-Root Law*, as its parameter, the limit of (j₁ + ½)/√(2B + 1), tends to zero. One phase made of gamma functions gives them up to an exponentially small error, for every fixed pattern of the outer spins. It names the pattern with the smallest gap, for integral and for half-odd j₁. At every value of the parameter all singular values come from one ordinary differential equation. For the outer spins B − ½, B, B, B + 1 the two lowest ones change places at one value of the parameter. [Guide](uniform_gap/one_phase/README.md)
- [*Hearing the Spins*](uniform_gap/hearing/hearing.pdf), 16 pages. One singular value, known exactly for arbitrarily small values of the parameter, determines the four outer spins up to a common shift. The leading number and the next six coefficients of its expansion are enough, up to a reflection for integral j₁. [Guide](uniform_gap/hearing/README.md)
- [*Waves at the Ends*](uniform_gap/waves/waves.pdf), 25 pages. Each end of the half-strip has its own standing waves. They give a unitary transform for the nonzero spectrum of that end, and the mass that the end contributes to the phase. For integral j₁ the space of zero modes is infinite-dimensional, in a precise sense. [Guide](uniform_gap/waves/README.md)
- [*Prescribing the Mean up to the Boundary*](uniform_gap/growth/patterns/boundary/boundary.pdf), 18 pages. For integral j₁ the zero modes at one end of the strip can have any angular mean on a bounded interval at the left boundary. On the whole left end exactly n directions are missing, where n is the larger difference within the pairs of outer spins. [Guide](uniform_gap/growth/patterns/boundary/README.md)
- [*Which Frequencies Can the Mean See?*](uniform_gap/growth/patterns/boundary-orders/orders.pdf), 17 pages. How the n missing directions of *Prescribing the Mean up to the Boundary* vanish at the left boundary and at infinity. At the boundary their orders are 0, 2, …, 2n − 2. At infinity there is a lower bound for each order, and three cases are settled. [Guide](uniform_gap/growth/patterns/boundary-orders/README.md)
- [*Logarithms at the Physical Boundary*](uniform_gap/growth/patterns/logarithms/logarithms.pdf), 15 pages. If the two differences within the pairs are equal, only one missing direction is analytic at the boundary of the strip that belongs to real spins. The others have logarithms there. For n = 3, 4, 5 the orders at infinity are 2, 4, …, 2n, and some directions have at least 2n − 2 zeros. [Guide](uniform_gap/growth/patterns/logarithms/README.md)
- [*The Slope of the Boundary Determinant*](uniform_gap/growth/patterns/boundary-slope/slope.pdf), 13 pages. The determinant at the end of *Logarithms at the Physical Boundary* falls at x = 0 with a slope of about √(n/π), for every size n. It is a determinant of moments, but the moments have signs. In numbers a formula with the error function describes the whole curve. [Guide](uniform_gap/growth/patterns/boundary-slope/README.md)

**Fixed common spin and large outer spins**

- [*Two Reflections at Fixed Common Spin*](uniform_gap/growth/patterns/every-common-spin/reflections.pdf), 16 pages. When j₁ stays fixed and the four outer spins grow with fixed differences, one phase gives all low eigenvalues of 8T. At one end the operator is twice a Casimir operator of the Lorentz group, and the gamma function in the phase comes from there. [Guide](uniform_gap/growth/patterns/every-common-spin/README.md)
- [*Low Levels at Fixed Common Spin*](uniform_gap/growth/patterns/low-levels/low_levels.pdf), 28 pages. A second proof of the phase in *Two Reflections at Fixed Common Spin*, with the eigenvectors and an explicit power in the error. It also gives all levels on every bounded interval of the scaled operator. If two levels there nearly agree, the second operator of *The Other Conserved Quantity* tells them apart. [Guide](uniform_gap/growth/patterns/low-levels/README.md)
- [*The Mirror Image of the Low Levels*](uniform_gap/growth/patterns/mirror/mirror.pdf), 24 pages. The first error of the phase rule at fixed common spin has one sign, and it changes when the outer spins are reflected about their mean. For j₁ = 1 the reflection moves every squared level by the same exact amount, and the levels are known to every order. For larger j₁ the first correction is known. [Guide](uniform_gap/growth/patterns/mirror/README.md)
- [*One Equation in the Exponent*](uniform_gap/growth/patterns/exponent/exponent.pdf), 24 pages. For j₁ = 1 and four equal outer spins one difference equation gives the level, the phase and the digamma sum of *The Other Conserved Quantity* to every order. At whole numbers it is exact for finite spins, and it is the equation of the state itself, written for the neighbouring pairs of spins. [Guide](uniform_gap/growth/patterns/exponent/README.md)
- [*What the Exponent Measures*](uniform_gap/growth/patterns/measure/measure.pdf), 24 pages. The complex number in *One Equation in the Exponent* stands for an exchange of two neighbouring spins. For j₁ = 1 the operator then becomes a sum of two reflections, also for unequal outer spins. A cyclic move of four equal outer spins has the eigenvalues i, −i, i, … along the positive levels. [Guide](uniform_gap/growth/patterns/measure/README.md)
- [*Moving One Spin Around the Other Three*](uniform_gap/growth/patterns/moving/moving.pdf), 34 pages. One outer spin is moved around the other three. This gives a phase on every state. For j₁ = 1 it is a product of three explicit numbers. For every integral j₁ a determinant of size j₁ gives the phase for moving two spins, and this determinant is an inner product of two vectors. [Guide](uniform_gap/growth/patterns/moving/README.md)

**Exact results for finite spins**

- [*What One Direction Remembers*](uniform_gap/growth/patterns/direction/direction.pdf), 16 pages. One entry of a product of spin matrices, applied to the state in which all spins point in the same direction, gives every state. Together they determine every single spin operator. All determinants of *Moving One Spin Around the Other Three*, for every fourth spin and every common spin, come from this entry for three spins. [Guide](uniform_gap/growth/patterns/direction/README.md)
- [*The Last Condition*](uniform_gap/growth/patterns/condition/condition.pdf), 22 pages. At most six polynomial equations in two unknowns give all pairs of eigenvalues of the equal-weight operator and its second conserved quantity, for all spins. If the equation of the largest outer spin of its kind is left out, it becomes an operator that cuts the states out of a larger space. For other outer spins this can fail, and there are infinitely many exceptions. [Guide](uniform_gap/growth/patterns/condition/README.md)
- [*One State Too Many*](uniform_gap/growth/patterns/exceptions/exceptions.pdf), 26 pages. The equations of *The Last Condition* with the fourth spin d replaced by −d − 1 have exactly the true states as their image, in every order of the spins. Many of the exceptions come from zeros of Clebsch–Gordan coefficients. Three infinite families are known, and two of them come from Pell's equation. [Guide](uniform_gap/growth/patterns/exceptions/README.md)
- [*Which Spin to Leave Out*](uniform_gap/growth/patterns/omission/omission.pdf), 22 pages. An extra state can occur only if the smallest outer spin is left out. If exactly two outer spins are integers and T = 0, there is none, because the power of two in a resultant is finite. There are extra states of a second kind, and two of them come from integral points of an elliptic curve. [Guide](uniform_gap/growth/patterns/omission/README.md)
- [*Two Products Balance at Most Once*](uniform_gap/growth/patterns/balance/balance.pdf), 18 pages. The odd moment that decides about an extra state is a moment of a difference of two products of gamma variables. For given shapes, the signed moment is zero for at most one real exponent. If the shapes are shifted, the zero moves slowly to an explicit limit. [Guide](uniform_gap/growth/patterns/balance/README.md)
- [*Extra States in Rows*](uniform_gap/growth/patterns/rows/rows.pdf), 18 pages. The extra states of degree three in *One State Too Many* lie in rows. Three rows are infinite, and two of them belong to the Pell equations for 13 and 10. All others can be listed. For each fixed degree all other extra states with large spins have two outer spins that are close to each other, compared with their size. [Guide](uniform_gap/growth/patterns/rows/README.md)
- [*Every Extra State*](uniform_gap/growth/patterns/every/every.pdf), 19 pages. Every extra state has volume zero, and a short test finds all of them, for any five spins and every choice of the spin that is left out. The extra states are the common eigenvalues of two small tridiagonal matrices. The proof uses a hidden positive inner product. [Guide](uniform_gap/growth/patterns/every/README.md)
- [*An Infinite Family of Extra States*](uniform_gap/growth/patterns/family/family.pdf), 15 pages. A family of extra states in *Every Extra State* was found by a search. Here it is proved, with one member for every odd length. The proof takes differences, which removes one eigenvalue of one matrix and keeps those of the other one. [Guide](uniform_gap/growth/patterns/family/README.md)
- [*Two Products at Every Shape*](uniform_gap/growth/patterns/shapes/shapes.pdf), 16 pages. The theorem of *Two Products Balance at Most Once* holds for all positive shapes and also for negative exponents. If the shapes are shifted, the zero moves with a speed that is never zero. At one exponent the ratio of the two parts is a quotient of sines. [Guide](uniform_gap/growth/patterns/shapes/README.md)

**What a measurement of the pair spins shows**

- [*The Three Pairings on One State*](uniform_gap/growth/patterns/three-pairings/pairings.pdf), 13 pages. On one low eigenstate, with j₁ fixed and growing outer spins, a single uniform variable describes the pair spins of all three ways to pair the outer spins. If the spin of one pair is small, that of the next pair is large. [Guide](uniform_gap/growth/patterns/three-pairings/README.md)
- [*The Other Conserved Quantity*](uniform_gap/growth/patterns/conserved/conserved.pdf), 13 pages. The equal-weight operator is a conserved quantity of an integrable ring of four spins. So a second operator commutes with it, and a third one for four equal outer spins. On low levels they show the weight and the frequency of the level separately. [Guide](uniform_gap/growth/patterns/conserved/README.md)
- [*What the Three Pairings Measure*](uniform_gap/growth/patterns/digammas/digammas.pdf), 40 pages. On one low eigenstate, with j₁ fixed and growing outer spins, the logarithms of two neighbouring pair spins have an almost constant sum. What is left takes two values of the digamma function, each half of the time. [Guide](uniform_gap/growth/patterns/digammas/README.md)

Five of these replace eighteen earlier drafts, which are in an [archive](uniform_gap/archive/README.md). [Old and new numbers](uniform_gap/concordance.md) says where each statement of a draft is now.

A note on [patterns in the numbers of these papers](uniform_gap/growth/patterns/every-common-spin/README.md) has one closed formula for the least gaps at small j₁. The formula of *Two Reflections at Fixed Common Spin* was first found there, from numbers.

**Corrections after v1.2.0 (31 December 2026, not part of a release).** Proving the paper in Lean found fourteen places that were wrong in an edge case, or left out a condition or a formula. All bounds, constants, certificates and numbers of statements are the same, and no later step used the faulty cases. The archived v1.2.0 does not have these corrections.

- **Section 2.2:** the sentence before equation (3) now says that two terms of the sum cancel.
- **Theorem 5.3:** the proof of the limit now says that the entries with a + b ≥ N are zero.
- **Theorem 6.1(e)** speaks of tuples with an integral sum of spins. **Lemma 6.4 and Theorem 6.5** assume that the region has sites of both colours. Otherwise T = 0.
- **Lemma B.2:** the proof treats the case β = s − ½, which occurs when j is a half-integer.
- **Lemma E.1** has the condition T ≠ 0 in its second claim. **Lemma E.2** gives the types only of the zigzags that have a site. One zigzag in regime R4 can be empty, for example at (3/2; ½, ½, ½, 2). The sentence on the census of 54,019 tuples is worded to match.
- **Lemma E.5** has the condition ℓ_c > 0, and the proof of **Lemma E.8** treats θ = 0.
- **Lemma F.3:** the wall chain can only be wide if it has a site, so there is one more condition, n₂ ≥ m₁ + 2. **Lemma F.6** prints the bound W, which was only in the certificate.
- **Lemma H.2:** one inequality in the proof fails at n = 1, and that case now has its own line. **Lemma H.3** is stated for odd n ≥ 3.
- **Section 10.3, Section 12 and the new Appendix K**  say that the theorems are proved in Lean. The table in Appendix K leads to the Lean version of each statement. Nothing else in the text changed for this.

**What changed in v1.2.0 (December 2026).**

- The abstract and Sections 1 to 6 are rewritten to be easier to read, and have small worked examples. All 71 numbered statements were compared with v1.1.0: their numbers are the same, and so are their words, except for two remarks that are split into shorter sentences (Sections 3 and 4) and a full stop in Theorem 7.3.
- Section 10.4 describes later work by Arhan Canli: [a second proof](https://github.com/arhancanli/quantavane-volume-gap) that the gap closes at t = ½, with a formal proof in Lean 4, and two further preprints, on [equal weights](https://github.com/arhancanli/quantavane-volume-gap-five-edges) and on [vertices with four to seven edges](https://github.com/arhancanli/quantavane-volume-gap-many-edges). We have not checked the proofs in the last two.
- The abstract says more exactly which constants are new: those of the decay and of the slope.
- The code, the certificates, the stored outputs and the Lean proofs are unchanged.

**What changed in v1.1.0 (December 2026).**

- Sections 7 to 11 and Appendices A to I are rewritten to be easier to read. All definitions, theorems, propositions, lemmas, corollaries and conjectures were compared with v1.0.1: their words and numbers are the same. One remark, on parallel tangents in Section 8, is reworded.
- The folder [`lean/`](lean/README.md) is new. In that release it has machine-checked proofs of some of the results.
- The code, the certificates and the stored outputs are unchanged.

## What the paper proves

Whether the volume operator of loop quantum gravity has a spectral gap was known at valence five and higher only from numerics. Brunnemann and Rideout observed that some embeddings produce eigenvalues accumulating at zero and others do not, and that the decaying ones are exactly those whose reduced sign factors contain ±4. The paper explains this rule for the Ashtekar–Lewandowski operator and proves most of it.

Up to relabelling, every five-valent vertex operator whose edge tangents are in general position (no three coplanar) is zero or −4i[α J₁·(J₂×J₃) + β J₁·(J₄×J₅)] with (α, β) one of (2, 0), (2, 2) and (4, 2). "Contains ±4" means t = β/α = ½. For every |t| other than 0 and 1 the gap closes, exponentially in the spin. At t = 0 the gap is exactly 2√3. At t = 1 the gap is proved on several infinite classes and certified for all spins up to 19; the rest of t = 1 is stated as a conjecture.

Along the way the paper proves the sharp four-valent law λ² ≥ j_max(j_max + 1)/4, through a factorisation into a hydrogen Stark matrix. It also proves a factorial gap closing at a six-valent vertex, and a uniform gap for the Rovelli–Smolin operator on every five-valent vertex with an edge of spin ½.

## Layout

The LaTeX sources are `lqg_volume_gap.tex`, `sec*.tex`, `app*.tex` and `refs.tex`.

`code/` holds the code written for this paper (Section 10.3). `su2.py` builds the vertex operators twice, from the generators and by Racah recoupling. `grid.py` builds the normal-form operator. `orbits.py` and `nongeneric.py` classify the sign vectors. `validate.py`, `checks.py`, `reproduce.py` and `b2_constants.py` check the operator, the constants quoted in the text, the published numbers of Brunnemann–Rideout and Bianchi–Haggard, and the two constants of Theorem 6.10. `figdata.py` writes the data for the figures. The outputs are in `outputs/`.

`certificates/` holds the computer-assisted steps on which the proofs rest (Section 10.2), one subfolder for each. [`certificates/MANIFEST.txt`](certificates/MANIFEST.txt) says which statement each folder proves, in which arithmetic, how to run it and how long it takes. Most folders were copied from the research folders where the computations were first run, and keep the checksum list of their source as `SOURCE_SHA256SUMS.txt`. [`certificates/PATH_FIXES.md`](certificates/PATH_FIXES.md) lists the 17 scripts whose file paths were changed so that they run inside this tree.

`lean/` holds Lean 4 proofs of the theorems of this paper and of twelve of the thirty-one drafts above ([statement by statement](uniform_gap/statements.md)), written by Anthropic's Claude. For this paper they start from the volume operator on the invariant vectors. They use only Lean's three standard axioms, and no theorem takes a computation as an assumption. Some of them go another way than the text, so they do not check every lemma and every passage. [`lean/COVERAGE.md`](lean/COVERAGE.md) compares the papers with Lean in more detail, with the numbers of the archived drafts. [`lean/FINDINGS.md`](lean/FINDINGS.md) lists what this work found in the papers, and the passages that it does not follow. The archived v1.2.0 has only the beginning of these proofs.

`SHA256SUMS.txt` lists a SHA-256 checksum for every file of the paper, its code, its certificates and its Lean proofs. Verify with `sha256sum -c SHA256SUMS.txt`. Git stores the files byte for byte (`.gitattributes`), so the checksums hold on every platform.

## Large outputs

Two sets of per-tuple outputs are too large for the repository and are attached to the [v1.0 release](https://github.com/johnzfitch/five-valent-volume-gap/releases/tag/v1.0).

| Archive | Contents | Unzip into |
|---|---|---|
| `fc-outputs-M021-M038.zip` | the first certificate of Theorem 6.1(h), levels 21 to 38 (195 MB unpacked) | `certificates/fc/outputs/` |
| `rfloat_sqrt-outputs-large.zip` | the cited certificate of Theorem 6.1(h), levels 21 to 38, and the j₁ = 5/2 run (245 MB unpacked) | `certificates/rfloat_sqrt/outputs/` |

Each folder's `LARGE_OUTPUTS_SHA256.txt` lists their checksums; run `sha256sum -c LARGE_OUTPUTS_SHA256.txt` from the `outputs/` folder after unzipping. The proofs do not need these files to be read, since the scripts regenerate them, but the summaries and two cross-checks read them.

## Running the checks

Install the requirements with `python -m pip install -r requirements.txt`. The scripts need Python 3, NumPy, SciPy, SymPy, mpmath and python-flint. The GPU benchmarks and the interval box for j₁ = 3/2 also use PyTorch with CUDA. From the repository root, these reproduce the outputs of the paper's own code. On 22 October 2026 each run below wrote a file identical to the stored one, apart from the elapsed times that `r3` prints.

```
python code/orbits.py                                        # under 1 s
python code/validate.py                                      # about 3 min
python code/checks.py                                        # about 30 s
python code/nongeneric.py                                    # about 20 s
python code/b2_constants.py outputs/b2_constants_out.txt     # about 1 s
python code/reproduce.py r1 outputs/repro_r1.txt              # about 1 s
python code/reproduce.py r2 outputs/repro_r2.txt              # under 1 s
python code/reproduce.py r5 outputs/repro_r5.txt              # about 5 s
python code/reproduce.py r3 outputs/repro_r3_small.txt 14     # about 2 s
python code/reproduce.py r4 outputs/repro_r4_small.txt 5      # about 10 s
```

The full runs `r3 … 30` and `r4 … 9` write `repro_r3.txt` and `repro_r4.txt` and take longer. The certificates are run from their own `scripts/` folders as `certificates/MANIFEST.txt` describes; some of them take hours.

## Not included

- **The typesetting kit.** The sources use the author's etch-and-sketch style files (`etch-math`, `etch-plot`), which are not part of this repository, so the LaTeX does not compile as is. The compiled PDF is provided.
- **The review files.** The internal referee reports and the external reviews of drafts, with their triage, are not published. Section 12 and Appendix J of the paper describe how they were used.

## Companion paper

[Bohr–Sommerfeld Asymptotics for Limit-Circle Jacobi Matrices](https://github.com/johnzfitch/limit-circle-jacobi-asymptotics) comes from the same operator with su(1,1) labels.

## License

The paper (the LaTeX sources and the PDF) and the stored outputs are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The code (all `.py` files and the folder `lean/`) is licensed under the MIT License. See [`LICENSE`](LICENSE).
