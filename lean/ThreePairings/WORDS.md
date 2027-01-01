# From the uniform law of two side pairings to all ordered products

Paper 22, "The Three Pairings on One State": the sections on the uncertainty inequality and on the deficit, the proof of Theorem 1.1, and the
second part of the corollary. State: **complete, no open statement in these files**.

## Input
`ThreePairings.UniformOn S d V` (`WordFrame.lean`): `V b` is a set of unit vectors of the invariant space on which the distribution functions of
the exponents of the pairs 23 and 34 tend to `c` on `[0, 1]`. It is a hypothesis here. It comes from the Lemma "The wave".

## Results
| theorem | file | content |
|---|---|---|
| `Word.of_uniform` | `WordMain.lean` | both conclusions of `one_variable`, uniformly on `V b` |
| `Word.one_variable_of` | `WordMain.lean` | the frozen `one_variable` from `UniformOn S d (levelSet S d i)` |
| `Word.uniform_low_of` | `WordLow.lean` | the frozen `uniform_low` from this law for all `i` and the growth of the levels |

The hypotheses `0 < S` and `Even (S + ∑ d)` of the frozen statements are not needed.

## Files, in the order of the imports
| file | content |
|---|---|
| `Defs.lean` | the frozen definitions, moved from `Main.lean` word for word |
| `WordOp.lean` | `pairFun` on vectors, weights on the spins of a pair, `nq` (the size of a vector of operators) |
| `WordGeom.lean` | complementary pairs (`near_zero`), `anticomm_eq`, `cutoff_energy`, `deficit_bound` |
| `WordRank.lean` | the overlap bound for functions of two pair spins (`overlap_low`, `overlap_high`) |
| `WordScale.lean` | the size of the spins against `M`, the observables on the spectrum, the operators `F`, `G` |
| `WordFrame.lean` | `UniformOn`, small quantities (`Small`), masses of intervals (`mass`, `short`) |
| `WordStep.lean` | step functions, the class `Good` |
| `WordRel.lean` | the relation `Rel A w`: `A g(X) ψ = w(X) g(X) ψ + o(1)` |
| `WordBase.lean` | from half lines of each observable (`Base`) to words (`factor_word`) |
| `WordOver.lean` | the overlap bounds and the comparison of complementary pairs in terms of the observables |
| `WordPair.lean` | the pair 34 (`complement`, `base_one`), complementary pairs (`Base.transfer`) |
| `WordInner.lean` | the interior interval for the pair 24 (`interior`) |
| `WordDiag.lean` | the pair 24 (`base_four`) |
| `WordMain.lean`, `WordLow.lean` | the results |

## Where the proof differs from the paper
* Exterior intervals of the pair 24: the overlap bound of Lemma 3.1 for 23 and 24, and for 34 and 24. No form bound is needed.
* Interior interval: the cutoff is the rational function `(1 + V / H²)⁻¹`. The identity `U V + V U = 2 ∑ Aᵢ V Aᵢ + 4 J₃·J₄` gives
  `⟨η, U η⟩ ≤ ⟨φ, U φ⟩ + 2 (C₃ + C₄) / H² ‖η‖²`, so no estimate of a commutator with a smooth cutoff is needed.
* Complementary pairs: `|√⟨U⟩ - √⟨U'⟩| ≤ √C_J ‖v‖` on the invariant space, and the projections commute. No joint eigenbasis is needed.
* Low part of the spectrum: the state is grouped by the distinct eigenvalues, of which at most `2N` are below the level `N`. No multiplicities are counted.

## The eigenvectors: from the wave to `Main.lean`

| file | content |
|---|---|
| `WaveRow`, `WaveRefl`, `WaveGrid`, `WaveLimit` | the sums of two waves over the grid with a cut in `l₂₃`: integral, reflection coefficient at zero, cut, limit |
| `WaveIso`, `WaveBase`, `WaveGood` | from grid vectors to states; explicit vectors near all unit eigenvectors, with the limits of their scalar products (`good_wave`) |
| `WaveMean` | the law of the pair 34 from the law of the pair 23 and the sum law (`other_law`); only first moments are used |
| `WaveLaw` | good order: the law of the pair 23 (`good_law`), eigenvectors with the right phases (`good_off`) |
| `WaveOff` | from cuts to all ordered products between two eigenvectors (`off_word`) |
| `WaveMove`, `WaveOrder`, `WavePhase` | all orders, through the rotation and the exchange of the first two outer spins (`all_uniform`, `all_off`) |
| `WaveGrow` | the growth of the levels (`levels_grow`) |
| `WaveSum` | the sum law from the first order of `D` (`sum_of_order`); **the one open statement `d_zero`** |
| `WaveMain` | what `Main.lean` uses |

`d_zero` is the part `k = 0` of `PairingMeasurements.order_one`, for every order of the outer spins. Its proof must not import `ThreePairings.Main`.
Every order is needed: the passage from the good order to the given one uses the sum law in each order on the way, also when the good order starts with the pairing 24|35.
