# The Volume Gap at Five-Valent Vertices

John Zachary Fitch (zack@internetuniverse.org) · ORCID [0009-0007-7953-1531](https://orcid.org/0009-0007-7953-1531)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.23589733.svg)](https://doi.org/10.5281/zenodo.23589733)

**DOI:** [10.5281/zenodo.23589733](https://doi.org/10.5281/zenodo.23589733) (all versions; resolves to the latest). Release `v1.2.0` is archived as [10.5281/zenodo.25735004](https://doi.org/10.5281/zenodo.25735004), `v1.1.0` as [10.5281/zenodo.25731794](https://doi.org/10.5281/zenodo.25731794), and `v1.0.1` as [10.5281/zenodo.23589734](https://doi.org/10.5281/zenodo.23589734).

This repository holds the paper, its LaTeX sources, the code written for it, and the certificates behind its computer-assisted proofs. The paper is [`lqg_volume_gap.pdf`](lqg_volume_gap.pdf), 86 pages: release v1.2.0 of December 2026 with the corrections of 31 December listed below.

**After v1.2.0 (twenty-five drafts, not part of a release).** They are about t = 1, the case that v1.2.0 leaves open. No independent expert has read them. The theorems of the first seven are proved in Lean 4 ([list](lean/COVERAGE.md)). The others have no formal proofs.

- [*A Uniform Volume Gap at Equal Weights*](uniform_gap/house_style/equal_weight_gap.pdf), 46 pages. One lower bound holds for all five spins: every nonzero eigenvalue of 8T has modulus at least 10⁻¹². So an embedding in general position has a gap exactly when some closed half-space contains all five tangents. [Guide](uniform_gap/house_style/README.md)
- [*The Sharp Five-Valent Gap at Common Spin One Half*](uniform_gap/sharp/sharp.pdf), 17 pages. Conjecture 11.1 holds for common spin ½, with the constant 2√(18 − 2√41), and the two growth constants of Section 7 are π and 2π. For every common spin the conjecture is still open. [Guide](uniform_gap/sharp/README.md)
- [*The Three-Spin Limit of the Five-Valent Volume Operator*](uniform_gap/chirality/chirality.pdf), 21 pages. The question on three spins in Section 11 is answered for several classes, among them every triple with smallest spin at most 20. [Guide](uniform_gap/chirality/README.md)
- [*The Sharp Slope on Every Fixed-Difference Ray*](uniform_gap/slope/slope.pdf), 23 pages. It answers that question for every triple. The lower bound 4√(10 − 6√2) j₁ also holds for five finite spins when j₁ and one outer spin are large enough against the other three. [Guide](uniform_gap/slope/README.md)
- [*The Cost of Lower Degrees in the Five-Spin Problem*](uniform_gap/layers/layers.pdf), 24 pages. For a fixed positive gap between the middle two outer spins, and three outer spins that agree modulo one, the least nonzero eigenvalue divided by j₁ tends to infinity with the second smallest outer spin. Some half-odd j₁ are left out. [Guide](uniform_gap/layers/README.md)
- [*Square-Root Growth on the Half-Step Family*](uniform_gap/growth/growth.pdf), 16 pages. For the outer spins j − ½, j, j, j and j₁ near √j, the least nonzero eigenvalue divided by j₁ has exactly the order √j. [Guide](uniform_gap/growth/README.md)
- [*The Crossover for Four Spins of Bounded Diameter*](uniform_gap/growth/diameter.pdf), 14 pages. The same law, with the second smallest outer spin in place of j, whenever the four outer spins stay within a fixed distance of each other. [Guide](uniform_gap/growth/README.md)
- [*The Spectrum on the Half-Strip*](uniform_gap/growth/strip/strip.pdf), 17 pages. On the half-step family and its shifts, the low eigenvalues divided by 2j + 1 have limits, and a differential operator on a half-strip gives them. For j₁ near 2√j the least nonzero eigenvalue divided by j₁√j has a limit below 3.09. [Guide](uniform_gap/growth/strip/README.md)
- [*Which Angular Modes Reach the Far End?*](uniform_gap/growth/strip/modes.pdf), 8 pages. All low singular values of that operator as its parameter, the limit of (j₁ + ½)/√(2j + 1), tends to zero. They follow an explicit list. [Guide](uniform_gap/growth/strip/README.md)
- [*Harmonic Numbers in the Five-Spin Gap*](uniform_gap/growth/strip/harmonic.pdf), 9 pages. In the same limit the half-step family and its positive shifts agree to leading order, and the next term is a harmonic number. [Guide](uniform_gap/growth/strip/README.md)
- [*Four Outer Spins at Fixed Differences*](uniform_gap/growth/patterns/patterns.pdf), 13 pages. The low eigenvalues have such limits for every fixed pattern of the four outer spins, with integral or half-odd j₁. The operator on the half-strip depends on three numbers. [Guide](uniform_gap/growth/patterns/README.md)
- [*Which End Is Free?*](uniform_gap/growth/patterns/ends.pdf), 11 pages. All low singular values of these operators as the same parameter tends to zero. The first one can be read off from the sorted spins. At second smallest spin 16, a computation in interval arithmetic shows that two patterns change order once. [Guide](uniform_gap/growth/patterns/README.md)
- [*Three Harmonic Numbers*](uniform_gap/growth/patterns/three.pdf), 12 pages. For half-odd j₁ the next term is a constant plus three harmonic numbers, one for each way to pair the outer spins. So the half-step family has a smaller gap than any other fixed pattern, once the parameter is small enough for that pattern. [Guide](uniform_gap/growth/patterns/README.md)
- [*One Equation for the Five-Spin Strip*](uniform_gap/growth/patterns/phase/phase.pdf), 11 pages. For every fixed pattern, with integral or half-odd j₁, one phase made of gamma functions gives all low singular values up to an exponentially small error. It also names the pattern with the smallest gap for integral j₁. [Guide](uniform_gap/growth/patterns/phase/README.md)
- [*Completeness of Separation*](uniform_gap/growth/patterns/phase/complete.pdf), 12 pages. At every value of the parameter, all these singular values come from one ordinary differential equation. [Guide](uniform_gap/growth/patterns/phase/README.md)
- [*A Crossing at the Bottom of the Strip*](uniform_gap/growth/patterns/phase/crossing.pdf), 9 pages. For the outer spins B − ½, B, B, B + 1 the two lowest singular values change places at one value of the parameter, which is enclosed with interval arithmetic. [Guide](uniform_gap/growth/patterns/phase/README.md)
- [*Hearing the Four Outer Spins*](uniform_gap/growth/patterns/phase/inverse.pdf), 10 pages. One singular value, known exactly for arbitrarily small values of the parameter, determines the four outer spins up to a common shift. [Guide](uniform_gap/growth/patterns/phase/README.md)
- [*Six Coefficients of One Level*](uniform_gap/growth/patterns/waves/six.pdf), 6 pages. The leading number of one singular value and the next six coefficients of its expansion are enough to determine the four outer spins, up to a common shift and, for integral j₁, a reflection. Two singular values of one pattern always separate at the fourth inverse power of the length of the strip, or earlier. [Guide](uniform_gap/growth/patterns/waves/README.md)
- [*Which Wave at Zero?*](uniform_gap/growth/patterns/waves/masses.pdf), 13 pages. Each end of the strip contributes its own mass to the constant in *One Equation for the Five-Spin Strip*. For integral j₁ there are infinitely many solutions at energy zero, and the right one has the least mass. [Guide](uniform_gap/growth/patterns/waves/README.md)
- [*All the Waves of One End*](uniform_gap/growth/patterns/waves/transform.pdf), 12 pages. The standing waves of one end give a unitary transform for its nonzero spectrum. For integral j₁ the space of zero modes is infinite-dimensional, in a precise sense. [Guide](uniform_gap/growth/patterns/waves/README.md)
- [*Two Reflections at Fixed Common Spin*](uniform_gap/growth/patterns/every-common-spin/reflections.pdf), 15 pages. When j₁ stays fixed and the four outer spins grow with fixed differences, one phase gives all low eigenvalues of 8T. At one end the operator is twice a Casimir operator of the Lorentz group, and the gamma function in the phase comes from there. [Guide](uniform_gap/growth/patterns/every-common-spin/README.md)
- [*The Three Pairings on One State*](uniform_gap/growth/patterns/three-pairings/pairings.pdf), 12 pages. On one low eigenstate, with j₁ fixed and growing outer spins, a single uniform variable describes the pair spins of all three ways to pair the outer spins. If the spin of one pair is small, that of the next pair is large. [Guide](uniform_gap/growth/patterns/three-pairings/README.md)
- [*Prescribing the Mean up to the Boundary*](uniform_gap/growth/patterns/boundary/boundary.pdf), 17 pages. For integral j₁ the zero modes at one end of the strip can have any angular mean on a bounded interval at the left boundary. On the whole left end exactly n directions are missing, where n is the larger difference within the pairs of outer spins. [Guide](uniform_gap/growth/patterns/boundary/README.md)
- [*The Other Conserved Quantity*](uniform_gap/growth/patterns/conserved/conserved.pdf), 12 pages. The equal-weight operator is a conserved quantity of an integrable ring of four spins. So a second operator commutes with it, and a third one for four equal outer spins. On low levels they show the weight and the frequency of the level separately. [Guide](uniform_gap/growth/patterns/conserved/README.md)
- [*What the Three Pairings Measure*](uniform_gap/growth/patterns/digammas/digammas.pdf), 39 pages. On one low eigenstate, with j₁ fixed and growing outer spins, the logarithms of two neighbouring pair spins have an almost constant sum. What is left takes two values of the digamma function, each half of the time. [Guide](uniform_gap/growth/patterns/digammas/README.md)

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

`lean/` holds Lean 4 proofs of the theorems of this paper and of the first seven drafts above, written by Anthropic's Claude. For this paper they start from the volume operator on the invariant vectors. They use only Lean's three standard axioms, and no theorem takes a computation as an assumption. Some of them go another way than the text, so they do not check every lemma and every passage. [`lean/COVERAGE.md`](lean/COVERAGE.md) compares the papers with Lean statement by statement. [`lean/FINDINGS.md`](lean/FINDINGS.md) lists what this work found in the papers, and the passages that it does not follow. The archived v1.2.0 has only the beginning of these proofs.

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
