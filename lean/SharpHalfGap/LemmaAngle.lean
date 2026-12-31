/-
"The Sharp Five-Valent Gap at Common Spin One Half", the angle equation (3.12) and the general part of the
proof of Lemma 3.2, for a coefficient `E` such that `(1 + x)² (|E| + E²)` is integrable on the half-line.
-/
import SharpHalfGap.LemmaODE

namespace SharpHalfGap

open MeasureTheory Set Filter Topology

/-- The right side of the angle equation, `ω + ω² E sin 2θ + ω³ E² c(θ)`. In (3.12) `c = cos²`; for the
angle measured from the right end `c = sin²`. -/
noncomputable def angRhs (c : ℝ → ℝ) (E : ℝ → ℝ) (w x θ : ℝ) : ℝ :=
  w + w ^ 2 * E x * Real.sin (2 * θ) + w ^ 3 * E x ^ 2 * c θ

/-- The equation for `β = θ - ω x`. -/
noncomputable def betRhs (c : ℝ → ℝ) (E : ℝ → ℝ) (w x β : ℝ) : ℝ :=
  w ^ 2 * E x * Real.sin (2 * (w * x + β)) + w ^ 3 * E x ^ 2 * c (w * x + β)

open Classical in
/-- The angle: the solution of `θ' = ω + ω² E sin 2θ + ω³ E² c(θ)`, `θ(0) = 0`. -/
noncomputable def angle (c E : ℝ → ℝ) (w : ℝ) : ℝ → ℝ :=
  if h : ∃ θ, Sol (angRhs c E w) θ then h.choose else 0

/-- `|E| + E²`. -/
noncomputable def en (E : ℝ → ℝ) (x : ℝ) : ℝ := |E x| + E x ^ 2

/-- What is needed of a coefficient. -/
structure Coef (E : ℝ → ℝ) : Prop where
  meas : Measurable E
  int : IntegrableOn (fun x => (1 + x) ^ 2 * en E x) (Ioi 0)

/-- What is needed of `cos²` and `sin²`. -/
structure Trig (c c' : ℝ → ℝ) : Prop where
  cont : Continuous c
  cont' : Continuous c'
  bdd : ∀ x, |c x| ≤ 1
  bdd' : ∀ x, |c' x| ≤ 1
  lip : ∀ x y, |c x - c y| ≤ 2 * |x - y|
  tay : ∀ x δ, |c (x + δ) - c x - δ * c' x| ≤ 2 * δ ^ 2

lemma en_nonneg (E : ℝ → ℝ) (x : ℝ) : 0 ≤ en E x := by unfold en; positivity

lemma sin_two_taylor (y δ : ℝ) : |Real.sin (2 * (y + δ)) - Real.sin (2 * y) - δ * (2 * Real.cos (2 * y))| ≤
    2 * δ ^ 2 * 2 := by
  have e : Real.sin (2 * (y + δ)) - Real.sin (2 * y) - δ * (2 * Real.cos (2 * y)) =
      Real.sin (2 * y) * (Real.cos (2 * δ) - 1) + Real.cos (2 * y) * (Real.sin (2 * δ) - 2 * δ) := by
    rw [mul_add, Real.sin_add]; ring
  have h1 : |Real.cos (2 * δ) - 1| ≤ 2 * δ ^ 2 := by
    have := Real.one_sub_sq_div_two_le_cos (x := 2 * δ)
    have := Real.cos_le_one (2 * δ)
    rw [abs_le]; constructor <;> nlinarith
  have h2 : |Real.sin (2 * δ) - 2 * δ| ≤ 2 * δ ^ 2 := by
    have key : ∀ x : ℝ, 0 ≤ x → |Real.sin x - x| ≤ x ^ 2 / 2 := fun x hx => by
      have a1 := Real.sin_le hx
      rw [abs_le]
      refine ⟨?_, by linarith [sq_nonneg x]⟩
      rcases le_or_gt x 3 with h | h
      · rcases hx.eq_or_lt with rfl | hx'
        · simp
        have := Real.sin_gt_sub_cube hx'
        nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 h)]
      · have := Real.neg_one_le_sin x
        nlinarith
    rcases le_total 0 δ with h | h
    · have := key (2 * δ) (by linarith); nlinarith
    · have := key (2 * -δ) (by linarith)
      rw [mul_neg, Real.sin_neg] at this
      rw [show -(Real.sin (2 * δ)) - -(2 * δ) = -(Real.sin (2 * δ) - 2 * δ) by ring, abs_neg] at this
      nlinarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h3 := mul_le_mul (Real.abs_sin_le_one (2 * y)) h1 (abs_nonneg _) zero_le_one
  have h4 := mul_le_mul (Real.abs_cos_le_one (2 * y)) h2 (abs_nonneg _) zero_le_one
  linarith

lemma sin_two_lip (x y : ℝ) : |Real.sin (2 * x) - Real.sin (2 * y)| ≤ 2 * |x - y| := by
  have := Real.abs_sin_sub_sin_le (2 * x) (2 * y)
  rwa [← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at this

/-! ### Bounds of the right side -/

/-- The constant of the estimates. -/
def cA (W : ℝ) : ℝ := 20 * (1 + W) ^ 3

lemma cA_nonneg {W : ℝ} (hW : 0 ≤ W) : 0 ≤ cA W := by unfold cA; positivity

section Bounds

variable {c c' E : ℝ → ℝ} {w w' W : ℝ}

/-- Combination of the two terms, with the powers of the frequency bounded. -/
lemma two_terms {W a b p q X e : ℝ} (hW : 0 ≤ W) (_hX : 0 ≤ X) (ha : |a| ≤ 5 * (1 + W) ^ 3 * p)
    (hb : |b| ≤ 5 * (1 + W) ^ 3 * p) (hq : 5 * p ≤ 20 * q * X) (_hp : 0 ≤ p) :
    |a * e + b * e ^ 2| ≤ cA W * q * X * (|e| + e ^ 2) := by
  have h0 : 0 ≤ (1 + W) ^ 3 := by positivity
  calc |a * e + b * e ^ 2| ≤ |a| * |e| + |b| * e ^ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg e)]
    _ ≤ 5 * (1 + W) ^ 3 * p * |e| + 5 * (1 + W) ^ 3 * p * e ^ 2 := by gcongr
    _ = (1 + W) ^ 3 * (5 * p) * (|e| + e ^ 2) := by ring
    _ ≤ (1 + W) ^ 3 * (20 * q * X) * (|e| + e ^ 2) := by gcongr
    _ = _ := by unfold cA; ring

lemma pow_bounds (hw : |w| ≤ W) : 0 ≤ W ∧ |w ^ 2| ≤ (1 + W) ^ 3 ∧ |w ^ 3| ≤ (1 + W) ^ 3 ∧
    |w| ≤ (1 + W) ^ 3 ∧ 1 ≤ (1 + W) ^ 3 := by
  have h0 : 0 ≤ W := (abs_nonneg w).trans hw
  have h1 : |w| ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (abs_nonneg w) hw 2
  have h2 : |w| ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ (abs_nonneg w) hw 3
  rw [abs_pow, abs_pow]
  refine ⟨h0, ?_, ?_, ?_, ?_⟩ <;> nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]

/-- The size. -/
lemma betRhs_abs (hc : Trig c c') (hw : |w| ≤ W) (x β : ℝ) : |betRhs c E w x β| ≤ cA W * en E x := by
  obtain ⟨h0, h1, h2, -, -⟩ := pow_bounds hw
  have e : betRhs c E w x β = (w ^ 2 * Real.sin (2 * (w * x + β))) * E x +
      (w ^ 3 * c (w * x + β)) * E x ^ 2 := by unfold betRhs; ring
  rw [e]
  have q : 0 ≤ (1 + W) ^ 3 := by positivity
  refine (two_terms (p := 1) (q := 1) (X := 1) h0 zero_le_one ?_ ?_ (by norm_num) zero_le_one).trans
    (le_of_eq (by unfold en; ring))
  · rw [abs_mul]
    have := mul_le_mul h1 (Real.abs_sin_le_one (2 * (w * x + β))) (abs_nonneg _) q
    linarith
  · rw [abs_mul]
    have := mul_le_mul h2 (hc.bdd (w * x + β)) (abs_nonneg _) q
    linarith

/-- The dependence on the frequency and on the angle. -/
lemma betRhs_sub (hc : Trig c c') (hw : |w| ≤ W) (hw' : |w'| ≤ W) {x : ℝ} (hx : 0 ≤ x) (β β' : ℝ) :
    |betRhs c E w x β - betRhs c E w' x β'| ≤
      cA W * en E x * |β - β'| + cA W * |w - w'| * ((1 + x) * en E x) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := pow_bounds hw
  obtain ⟨-, g1, g2, g3, -⟩ := pow_bounds hw'
  obtain ⟨p, hp⟩ : ∃ p, p = |β - β'| + |w - w'| * (1 + x) := ⟨_, rfl⟩
  have q : 0 ≤ (1 + W) ^ 3 := by positivity
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have hy : |(w * x + β) - (w' * x + β')| ≤ p := by
    rw [show (w * x + β) - (w' * x + β') = (β - β') + (w - w') * x by ring, hp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hx]
    nlinarith [abs_nonneg (w - w')]
  have hww : |w - w'| ≤ p := by rw [hp]; nlinarith [abs_nonneg (w - w'), abs_nonneg (β - β')]
  have s2 : |w ^ 2 - w' ^ 2| ≤ 3 * (1 + W) ^ 3 * p := by
    rw [show w ^ 2 - w' ^ 2 = (w + w') * (w - w') by ring, abs_mul]
    have : |w + w'| ≤ 3 * (1 + W) ^ 3 := (abs_add_le _ _).trans (by linarith)
    exact mul_le_mul this hww (abs_nonneg _) (by positivity)
  have s3 : |w ^ 3 - w' ^ 3| ≤ 3 * (1 + W) ^ 3 * p := by
    rw [show w ^ 3 - w' ^ 3 = (w ^ 2 + w * w' + w' ^ 2) * (w - w') by ring, abs_mul]
    have t : |w * w'| ≤ (1 + W) ^ 3 := by
      rw [abs_mul]
      calc _ ≤ W * W := mul_le_mul hw hw' (abs_nonneg _) h0
        _ ≤ _ := by nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]
    have : |w ^ 2 + w * w' + w' ^ 2| ≤ 3 * (1 + W) ^ 3 := (abs_add_three _ _ _).trans (by linarith)
    exact mul_le_mul this hww (abs_nonneg _) (by positivity)
  have key : ∀ (a a' f f' : ℝ), |a - a'| ≤ 3 * (1 + W) ^ 3 * p → |a'| ≤ (1 + W) ^ 3 → |f| ≤ 1 →
      |f - f'| ≤ 2 * p → |a * f - a' * f'| ≤ 5 * (1 + W) ^ 3 * p := fun a a' f f' k1 k2 k3 k4 => by
    rw [show a * f - a' * f' = (a - a') * f + a' * (f - f') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have m1 := mul_le_mul k1 k3 (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul k2 k4 (abs_nonneg _) q
    linarith
  have e : betRhs c E w x β - betRhs c E w' x β' =
      (w ^ 2 * Real.sin (2 * (w * x + β)) - w' ^ 2 * Real.sin (2 * (w' * x + β'))) * E x +
      (w ^ 3 * c (w * x + β) - w' ^ 3 * c (w' * x + β')) * E x ^ 2 := by unfold betRhs; ring
  rw [e]
  refine (two_terms (p := p) (q := 1) (X := p) h0 p0
    (key _ _ _ _ s2 g1 (Real.abs_sin_le_one _) ((sin_two_lip _ _).trans (by linarith)))
    (key _ _ _ _ s3 g2 (hc.bdd _) ((hc.lip _ _).trans (by linarith))) (by linarith) p0).trans
    (le_of_eq ?_)
  rw [hp]; unfold en; ring

/-- Two coefficients at one angle. -/
lemma betRhs_coef (hc : Trig c c') (hw : |w| ≤ W) (E E' : ℝ → ℝ) (x β : ℝ) :
    |betRhs c E w x β - betRhs c E' w x β| ≤ cA W * (|E x - E' x| + |E x ^ 2 - E' x ^ 2|) := by
  obtain ⟨h0, h1, h2, -, -⟩ := pow_bounds hw
  have q : 0 ≤ (1 + W) ^ 3 := by positivity
  have e : betRhs c E w x β - betRhs c E' w x β = (w ^ 2 * Real.sin (2 * (w * x + β))) * (E x - E' x) +
      (w ^ 3 * c (w * x + β)) * (E x ^ 2 - E' x ^ 2) := by unfold betRhs; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (w ^ 3 * _), mul_add (cA W)]
  have m1 := mul_le_mul h1 (Real.abs_sin_le_one (2 * (w * x + β))) (abs_nonneg _) q
  have m2 := mul_le_mul h2 (hc.bdd (w * x + β)) (abs_nonneg _) q
  rw [← abs_mul] at m1 m2
  have hq : (1 + W) ^ 3 * 1 ≤ cA W := by unfold cA; linarith
  exact add_le_add (mul_le_mul_of_nonneg_right (m1.trans hq) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (m2.trans hq) (abs_nonneg _))

end Bounds

/-! ### The two trigonometric functions -/

lemma trig_cos : Trig (fun x => Real.cos x ^ 2) fun x => -Real.sin (2 * x) := by
  have e : ∀ x, Real.cos x ^ 2 = 1 / 2 + Real.cos (2 * x) / 2 := fun x => by rw [Real.cos_sq]
  refine ⟨by fun_prop, by fun_prop, fun x => ?_, fun x => ?_, fun x y => ?_, fun x δ => ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _)]; exact Real.cos_sq_le_one x
  · rw [abs_neg]; exact Real.abs_sin_le_one _
  · have h := Real.abs_cos_sub_cos_le (2 * x) (2 * y)
    rw [← mul_sub, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h
    rw [e, e, show 1 / 2 + Real.cos (2 * x) / 2 - (1 / 2 + Real.cos (2 * y) / 2) =
      (Real.cos (2 * x) - Real.cos (2 * y)) / 2 by ring, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_nonneg (x - y)]
  · have h := sin_two_taylor (x + Real.pi / 4) δ
    have e1 : ∀ y : ℝ, Real.sin (2 * (y + Real.pi / 4)) = Real.cos (2 * y) := fun y => by
      rw [show 2 * (y + Real.pi / 4) = 2 * y + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
    have e2 : Real.cos (2 * (x + Real.pi / 4)) = -Real.sin (2 * x) := by
      rw [show 2 * (x + Real.pi / 4) = 2 * x + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    rw [show x + Real.pi / 4 + δ = x + δ + Real.pi / 4 by ring, e1, e1, e2] at h
    rw [e, e, show 1 / 2 + Real.cos (2 * (x + δ)) / 2 - (1 / 2 + Real.cos (2 * x) / 2) - δ * -Real.sin (2 * x) =
      (Real.cos (2 * (x + δ)) - Real.cos (2 * x) - δ * (2 * -Real.sin (2 * x))) / 2 by ring, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith

lemma trig_sin : Trig (fun x => Real.sin x ^ 2) fun x => Real.sin (2 * x) := by
  have h := trig_cos
  have e : ∀ x, Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := fun x => by linarith [Real.sin_sq_add_cos_sq x]
  refine ⟨by fun_prop, by fun_prop, fun x => ?_, fun x => Real.abs_sin_le_one _, fun x y => ?_, fun x δ => ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one x
  · have := h.lip x y
    rw [← abs_neg] at this
    rw [e, e]; convert this using 2; ring
  · have := h.tay x δ
    rw [← abs_neg] at this
    rw [e, e]; convert this using 2; ring

end SharpHalfGap
