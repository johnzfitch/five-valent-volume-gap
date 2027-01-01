# Plan and state for paper 16 (`crossing.tex`, "A Crossing at the Bottom of the Strip")

`L = log (1/ρ)`, `ρ = c²`, `σ = 4 Im E`. Frozen statement: `Main.lean`, `lowest_levels_cross`.

**State.** Everything is proved; there is no `sorry` in the folder. The first half (two exact branches, their crossing point to 14 digits, the common level, the slopes) is `two_branches` in
`TwoBranches.lean`. The second half (only two levels below 0.479) is `third_level` in `Third.lean`. `Main.lean` puts them together.

`Copy.lean` repeats the definition of `lev` word by word, because the helper files come before `Main.lean`.

## 1. The first half

### Route
The levels are the same in the pairing `(m, dn, λ) = (1, 1, 3)` (`Assemble.lean`, `lev_eq`). There `n = 1/2`, and the corner `w = πi` is an ordinary point. With `z = sinh²(w/2)`, `f = z^(3/4) y`,

    z (1 + z) y'' + (2 + 5z/2) y' + (1/2 - a - D z - H z²) y = 0,  a = E + (6ρ + ρ² - 1)/16,  D = 3ρ/4 + ρ²/4,  H = ρ²/4.

* `U` (regular) and `V` (with the logarithm) are the two solutions at `z = 0`; `(A, C)` and `(B, F)` are their coefficients in the two solutions at `z = -1`, `R₀ = C/A`, `R₁ = F/B`, and
  `R∞ = lim V/U` on the positive ray.
* `g1 = (R₁ - R₀)/a`, `g2 = (R∞ - R₀)/a`. **Criterion** (`Limit.lean`, `singular_g`): `Re g1 = 0`, `g1 ≠ 0`, `Re g2 = 0`, `Im E > 0` make `4 Im E` a singular value. It rests on
  `PhaseRule.linear_test`, not on `connection`.
* `R∞` has the explicit error `6 |w₀| / |y_U(z)|²` at every point `z ≥ 1/2` of the ray, because `|U|²` is convex enough there (`Ray.lean`: `Re (Ū U') ≥ k |U|²` stays true if `Re E ≥ k²`,
  `Re ρ ≥ 0`, `Re ρ² ≥ 0`; here `k = 0.15`).
* `g1`, `g2` are holomorphic in `E` and in `ρ` (`Holo.lean`). A wide run bounds them in a bidisc; Cauchy's bounds (`Bidisc.lean`) then control the derivatives (`cert_of` in `Newton.lean`), and three
  runs per branch give values and slopes.
* Four real equations for `(Re E₁, σ/4, Re E₂, ρ)` are solved by Newton's method with a fixed matrix (`Solve.lean`, `Four.lean`); mathlib's implicit function theorem continues each branch.
* `Assemble.lean`, `crossing_of_halves`: two branches with `f' < g'` that meet below the third level are the two lowest levels, exchanged at `L*`.

### Files, in the order of the imports
`Copy`, `BallCode`, `Ball` (complex balls in integers), `Series`, `Bounds`, `Loops`, `Tail` (the series and their tails), `Local`, `Match`, `Global`, `Pair` (the solutions on the half-plane), `Grow`, `Test` (the
criterion), `Ray` (the tail at infinity), `Step` (Taylor steps `z → 5z/4`), `Prog` (the program), `Quot`, `Chain`, `Limit`, `Encl` (its correctness, `quotE_ok`), `Holo`, `Bidisc`, `Solve`, `Newton`, `Four`,
`Param`, `Assemble`, `Wide`, `Run1c … Run2y`, `Data`, `Inverse`, `Branches`, `TwoBranches`, `Final`, `Third`, `Main`.

### Certificate
`Wide`, `Run*`, `Data` and `Inverse` are written by a script (`cross_cert.py`, with `cross_run.py` and `cross_int.py`) that repeats the program with Python integers and tests every inequality with exact fractions.

| run | scale | terms | time of the whole file |
|---|---|---|---|
| wide, both branches | `2^60` | 26 per series, no ray | 15 s |
| six point runs | `2^360` | 240 per series at `± 1/2`; 74 steps to `z ≈ 7.4·10⁶`, 130 terms each | 46 – 51 s each |

The numbers in the files take about 20 kB. Balls grow by a factor near 3.5 per Taylor step, which is why the scale is `2^360`. Peak memory of `Run2c`: 1.6 GB working set, of which
the imports alone take 1.5 GB.

### Margins
| quantity | value | allowed |
|---|---|---|
| bidisc | `E` radius `2^-7`, `ρ` radius `2^-20` | `Re E ≥ 0.0225` for the tail: `0.0287` at the worst point |
| bounds for `g1`, `g2` | 9.624, 1125.97; 32.804, 143.47 | 10, 1200; 33, 150 |
| error of `g1`, `g2` in a point run | `10⁻⁶⁷`; `10⁻²⁷` and `1.5·10⁻³¹` | `2^-100`; `2^-88` and `2^-100` |
| contraction (`am_1`) | 0.0069 | 0.1667 |
| residual at the centre (`am_2`), units of the step `2^-57` | 0.00045 | 1 |
| `L* = 11.352535398773672699` | distance to the ends `2.7·10⁻¹⁵`, `7.3·10⁻¹⁵` | error below `10⁻¹⁷` |
| level `0.32192678339705233` | distance to the ends `2.3·10⁻¹⁵`, `7.7·10⁻¹⁵` | error below `10⁻¹⁷` |
| slopes | `-0.030677`, `-0.022006` | `(-0.036, -0.029)`, `(-0.026, -0.019)` |

The four equations for the second branch are nearly dependent (determinant `-2.2·10⁻⁸` in scaled variables, entries of the inverse up to `4·10⁹`); this is the reason for steps as small as `2^-56`.

### Statements of the main pieces
```lean
-- Assemble.lean
theorem crossing_of_halves {L : ℝ} {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' L) (hg : HasDerivAt g g' L) (hfg : f L = g L)
    (hs : f' < g') (h3 : f L < lev 2 L) (hfl : ∀ᶠ x in 𝓝 L, ∃ i, lev i x = f x) (hgl : ∀ᶠ x in 𝓝 L, ∃ i, lev i x = g x) :
    lev 0 L = f L ∧ lev 1 L = f L ∧ (∀ᶠ x in 𝓝[<] L, lev 0 x = g x ∧ lev 1 x = f x ∧ g x < f x) ∧
      ∀ᶠ x in 𝓝[>] L, lev 0 x = f x ∧ lev 1 x = g x ∧ f x < g x

-- Limit.lean
theorem singular_g {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {E : ℂ} (hE : 0 < E.im) (h : Ok E ((c ^ 2 : ℝ) : ℂ)) (h1 : (g1 E ((c ^ 2 : ℝ) : ℂ)).re = 0)
    (h1' : g1 E ((c ^ 2 : ℝ) : ℂ) ≠ 0) (h2 : (g2 E ((c ^ 2 : ℝ) : ℂ)).re = 0) :
    IsSingular (stripGraph (1 : ℕ) ((1 : ℕ) / 2) (3 : ℤ) c (Even 1)) (4 * E.im)

-- Encl.lean
theorem quotE_ok (hW : 0 < W) {M N M' : ℕ} (hM : 14 ≤ M) {E ρ : ℂ} {e r : B} (hE : In W E e) (hr : In W ρ r) (hg : Good 0.15 E ρ) {k : B → B → Bool}
    (h : quotE W M N M' e r k = true) : Ok E ρ ∧ ∃ b1 b2, In W (g1 E ρ) b1 ∧ In W (g2 E ρ) b2 ∧ k b1 b2 = true

-- Holo.lean
theorem holo {S : Set ℂ} (hS : IsOpen S) {E ρ : ℂ → ℂ} (dE : DifferentiableOn ℂ E S) (dρ : DifferentiableOn ℂ ρ S) (h : ∀ s ∈ S, Ok (E s) (ρ s)) :
    DifferentiableOn ℂ (fun s => g1 (E s) (ρ s)) S ∧ DifferentiableOn ℂ (fun s => g2 (E s) (ρ s)) S

-- Newton.lean
theorem cert_of {F : ℂ → ℂ → ℂ} {M ε η τ : ℝ} {c a b cx cy : ℂ} (hF : Sep F M) (h0 : ‖F 0 0 - c‖ ≤ ε) (hx : ‖F (1 / 2 ^ 56) 0 - cx‖ ≤ ε) (hy : ‖F 0 (1 / 2 ^ 56) - cy‖ ≤ ε)
    (ha : ‖cx - c - a / 2 ^ 56‖ ≤ τ) (hb : ‖cy - c - b / 2 ^ 56‖ ≤ τ) (hη : 200 * M / 2 ^ 55 + 2 ^ 56 * (2 * ε + τ) ≤ η) : Cert F M ε η c a b

-- Four.lean
theorem four {F₁ F₂ F₃ F₄ : ℂ → ℂ → ℂ} {M₁ M₂ M₃ M₄ ε₁ ε₂ ε₃ ε₄ η₁ η₂ η₃ η₄ : ℝ} {c₁ c₂ c₃ c₄ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℂ}
    (h₁ : Cert F₁ M₁ ε₁ η₁ c₁ a₁ b₁) (h₂ : Cert F₂ M₂ ε₂ η₂ c₂ a₂ b₂) (h₃ : Cert F₃ M₃ ε₃ η₃ c₃ a₃ b₃) (h₄ : Cert F₄ M₄ ε₄ η₄ c₄ a₄ b₄)
    (p₁ : 0 ≤ η₁) (p₂ : 0 ≤ η₂) (p₃ : 0 ≤ η₃) (p₄ : 0 ≤ η₄) (A : Matrix (Fin 4) (Fin 4) ℝ) (hJA : jac a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ * A = 1)
    (hAJ : A * jac a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ = 1)
    (e1 : ∀ i, |A i 0| * η₁ + |A i 1| * η₂ + |A i 2| * η₃ + |A i 3| * η₄ ≤ 1 / 6)
    (e2 : ∀ i, |A i 0| * (|c₁.re| + ε₁) + |A i 1| * (|c₂.re| + ε₂) + |A i 2| * (|c₃.re| + ε₃) + |A i 3| * (|c₄.re| + ε₄) ≤ 1 / 2 ^ 57) :
    ∃ (x₁ x₂ : ℂ) (y : ℝ), ‖x₁‖ ≤ 1 / 2 ^ 55 ∧ ‖x₂‖ ≤ 1 / 2 ^ 55 ∧ |y| ≤ 1 / 2 ^ 55 ∧ x₁.im = x₂.im ∧
      (F₁ x₁ y).re = 0 ∧ (F₂ x₁ y).re = 0 ∧ (F₃ x₂ y).re = 0 ∧ (F₄ x₂ y).re = 0

-- Four.lean
theorem branch_slope {F₁ F₂ : ℂ → ℂ → ℂ} {M₁ M₂ ε₁ ε₂ η₁ η₂ κ V : ℝ} {c₁ c₂ a₁ b₁ a₂ b₂ : ℂ} (h₁ : Cert F₁ M₁ ε₁ η₁ c₁ a₁ b₁) (h₂ : Cert F₂ M₂ ε₂ η₂ c₂ a₂ b₂)
    {x : ℂ} {y : ℝ} (hx : ‖x‖ ≤ 1 / 2 ^ 55) (hy : |y| ≤ 1 / 2 ^ 55) (z1 : (F₁ x y).re = 0) (z2 : (F₂ x y).re = 0)
    (hd : a₁.re * -a₂.im - -a₁.im * a₂.re ≠ 0)
    (hκ : (|a₁.re| + |-a₁.im|) * η₂ + (|a₂.re| + |-a₂.im|) * η₁ ≤ κ * |a₁.re * -a₂.im - -a₁.im * a₂.re|) (hκ1 : κ ≤ 1 / 2) (hκ0 : 0 ≤ κ)
    (hV : |a₁.re * b₂.re - a₂.re * b₁.re| + |-a₂.im * b₁.re - -a₁.im * b₂.re| ≤ V * |a₁.re * -a₂.im - -a₁.im * a₂.re|) :
    ∃ (ψ : ℝ → ℂ) (v : ℂ), HasDerivAt ψ v y ∧ ψ y = x ∧ (∀ᶠ t : ℝ in 𝓝 y, (F₁ (ψ t) t).re = 0 ∧ (F₂ (ψ t) t).re = 0) ∧
      |v.im + (a₁.re * b₂.re - a₂.re * b₁.re) / (a₁.re * -a₂.im - -a₁.im * a₂.re)| ≤ 2 * κ * (V + 1)

-- TwoBranches.lean
theorem two_branches : ∃ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368, ∃ (f g : ℝ → ℝ) (f' g' : ℝ), HasDerivAt f f' L ∧ HasDerivAt g g' L ∧
    f' ∈ Ioo (-0.036 : ℝ) (-0.029) ∧ g' ∈ Ioo (-0.026 : ℝ) (-0.019) ∧ f L = g L ∧ f L ∈ Ioo (0.32192678339705 : ℝ) 0.32192678339706 ∧
      (∀ᶠ x in 𝓝 L, ∃ i, lev i x = f x) ∧ ∀ᶠ x in 𝓝 L, ∃ i, lev i x = g x

-- Final.lean
theorem crossing_of_third (h3 : ∀ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368, 0.479 < lev 2 L) : ∃ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368,
    lev 0 L = lev 1 L ∧ lev 0 L ∈ Ioo (0.32192678339705 : ℝ) 0.32192678339706 ∧ 0.479 < lev 2 L ∧
      ∃ (f g : ℝ → ℝ) (f' g' : ℝ), HasDerivAt f f' L ∧ HasDerivAt g g' L ∧ f' ∈ Ioo (-0.036 : ℝ) (-0.029) ∧ g' ∈ Ioo (-0.026 : ℝ) (-0.019) ∧
        (∀ᶠ x in 𝓝[<] L, lev 0 x = g x ∧ lev 1 x = f x ∧ g x < f x) ∧ ∀ᶠ x in 𝓝[>] L, lev 0 x = f x ∧ lev 1 x = g x ∧ f x < g x
```

## 2. The third level

`Third.third_level`: `0.479 < lev 2 L` on the small interval for `L`. It is proved. The proof is a shorter version of the paper's homotopy (Lemma 2.1).

**One curve is enough** (`ThirdTop.third_of_curve`). `L * lev 2 L` is continuous in `L` and tends to `2π` for long strips, so it stays above `5.45` for `L ≥ 11.3525` if it is never equal to `5.45` there, and
`5.45 / 11.35253539877368 = 0.48007… > 0.479`. So one has to show for every single `L ≥ 11.3525` that `5.45 / L` is not the third level. No continuity of a cut operator in `L` is needed.

**The cut at a fixed `L`** (`ThirdNear`, `ThirdPot`). The potential of the strip is replaced by the potential for `ρ = 0` on the left of the junction and by its limit at the free end on the right. The change is a bounded
operator, so the domain stays the same. The junction is `jun L = L/2 + 3/2` and not `L/2`: then the change is at most `(5/2) e^(-L/2)` (the paper has `10 e^(-S)`). If `5.45 / L` were a level, the cut operator
would have a singular value `σ` with `5.33 ≤ σ L ≤ 5.57`.

**The cut operator has no such singular value** (`ThirdFin.third_of_pieces`, from `ThirdJoin.no_pair`). Green's identity with exact pairs of each end gives for a singular pair on both sides of the junction the evolution of
free waves with the frequencies `r = 1/2, 3/2, …` in `L²(0, π)`, up to an operator of norm `1/10`; the two evolutions fit only if the pair vanishes at the junction, and then everywhere. Three pieces enter:

* `LeftPiece` (`ThirdLeftK.left_piece`): for every frequency `r` the exact pair of the left end, with its `t`-derivatives near the junction: `r cos Θ cos (r t)` and `r sin Θ sin (r t)` up to the synthesis bound `1/10`.
* `RightPiece` (`ThirdRightK.right_piece`): the same for the free end.
* `AnglePiece` (`ThirdAngle.angle_piece`): `r |sin (Θ_left - Θ_right)| ≥ 1/4` for all `r`, by bounds for the digamma function on vertical lines.

The exact pairs are `K = Im (f ḡ)` for Gauss's functions (left) and Kummer's functions (right) with `κ = r + i σ/(2r)` and `-κ`. Near the junction they are power series in `e^(-s)` and `e^(s-L)`; the coefficients satisfy
`|a_d| ≤ K^d / 2` and `|d + z| |a_d| ≤ K^d / 4` with `K = 10` and `K = 1` (`ThirdSer`). The terms after the first form a double series of shifted waves, and Bessel's inequality for shifted frequencies with Minkowski's
inequality bounds it by `√π / 4 * (1/(1 - K X)² - 1) ≤ 1/10` for `K X ≤ 0.09`; Lean proves `K X ≤ 0.09` on both sides (`ThirdSyn`, `ThirdTrace`);
the true values are below `0.008` on the left and `0.016` on the right.

### Exact statements
```lean
def Syn (e : ℕ → ℝ → ℝ) (δ : ℝ) : Prop := ∀ g : ℝ → ℝ, MemLp g 2 nu → ∀ n, ∑ j ∈ Finset.range n, (∫ t, e j t * g t ∂nu) ^ 2 ≤ δ ^ 2 * ∫ t, g t ^ 2 ∂nu

def Traces (U : ℝ × ℝ → ℝ) (σ : ℝ) (E : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → Prop) (I : Set ℝ) (θ : ℕ → ℝ) : Prop :=
  ∃ φ ψ φs ψs φt ψt : ℕ → ℝ × ℝ → ℝ, (∀ j, Mode U σ (φ j) (ψ j) (φs j) (ψs j) (φt j) (ψt j)) ∧ (∀ j, E (φ j) (ψ j)) ∧
    ∀ s ∈ I, Syn (fun j t => φt j (s, t) - fr j * (Real.cos (angle σ θ j s) * Real.cos (fr j * t))) (1 / 10) ∧
      Syn (fun j t => ψt j (s, t) - fr j * (Real.sin (angle σ θ j s) * Real.sin (fr j * t))) (1 / 10)

def Range (L σ : ℝ) : Prop := 11.3525 ≤ L ∧ 5.33 ≤ σ * L ∧ σ * L ≤ 5.57

def LeftPiece : Prop := ∀ L σ : ℝ, Range L σ → Traces potL σ LeftEnd (Ioo (jun L - 1 / 100) (jun L)) (thL σ)

def RightPiece : Prop := ∀ L σ : ℝ, Range L σ → Traces (potR L) σ RightEnd (Ioo (jun L) (jun L + 1 / 100)) (thR L σ)

def AnglePiece : Prop := ∀ L σ : ℝ, Range L σ → ∀ j, 1 / 4 ≤ fr j * |Real.sin (thL σ j - thR L σ j)|
```

### Files
| files | content |
|---|---|
| `ThirdTop`, `ThirdNear`, `ThirdPot` | one curve is enough; bounded perturbations; the cut potential and its distance |
| `ThirdProf`, `ThirdPrim`, `ThirdWeak`, `ThirdGreen`, `ThirdMode` | Green's identity for an exact pair of one end and an element of the closure |
| `ThirdRow`, `ThirdOne`, `ThirdBasis`, `ThirdEvo`, `ThirdStep`, `ThirdSpread` | the rows as functions of `s`, the half-odd sines and cosines in `L²(0, π)`, the evolution, a pair that vanishes at the junction vanishes |
| `ThirdEnd`, `ThirdJoin`, `ThirdFin` | the notions `Syn`, `Traces`; the two sides together; the three pieces |
| `ThirdPsi`, `ThirdPhase`, `ThirdSlope`, `ThirdAngle` | the angles |
| `ThirdSyn`, `ThirdSer`, `ThirdKey`, `ThirdTrace` | the synthesis bound, the series solutions, the pair of two solutions, its traces |
| `ThirdInf`, `ThirdInfK`, `ThirdIdent`, `ThirdRight`, `ThirdRightK` | the right end: decay at infinity, Kummer's functions as series, the piece |
| `ThirdCorner`, `ThirdLeft`, `ThirdLeftK` | the left end: the two corners, Gauss's functions as series, the piece |

`ThirdInf`, `ThirdInfK` and `ThirdCorner` repeat proofs of `PhaseRule/LinearTest*.lean` for `ρ = 0` and for the limit equation, which those files do not cover.
