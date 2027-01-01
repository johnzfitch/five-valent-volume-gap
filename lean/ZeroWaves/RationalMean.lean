/-
The means over `t` of the products of powers of `1 / (X - cos t)` and `1 / (X + cos t)`, with `X = cosh s` as a function of `q = e^{-s}`.
Negative `q` is allowed too.
-/
import ZeroWaves.Defs

namespace ZeroWaves

open Polynomial Real

/-- `X = (q + 1/q) / 2`. -/
noncomputable def xq (q : ℝ) : ℝ := (1 + q ^ 2) / (2 * q)

/-- `S = (1/q - q) / 2`. -/
noncomputable def sq (q : ℝ) : ℝ := (1 - q ^ 2) / (2 * q)

lemma xq_sq {q : ℝ} (hq : q ≠ 0) : xq q ^ 2 - 1 = sq q ^ 2 := by unfold xq sq; field_simp; ring

lemma xq_ne {q : ℝ} (hq : q ≠ 0) : xq q ≠ 0 := by unfold xq; positivity

lemma sq_ne {q : ℝ} (hq : q ≠ 0) (h1 : |q| < 1) : sq q ≠ 0 := by
  have : q ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg q]
  unfold sq; exact div_ne_zero (by linarith) (by positivity)

lemma sub_cos_pos {q : ℝ} (h1 : |q| < 1) (c : ℝ) (hc : |c| ≤ 1) : 0 < 1 + q ^ 2 - 2 * q * c := by
  have h2 : |q * c| ≤ |q| := by rw [abs_mul]; nlinarith [abs_nonneg q, abs_nonneg c]
  have h3 := abs_le.mp h2
  have h4 : (|q|) ^ 2 = q ^ 2 := sq_abs q
  nlinarith [abs_nonneg q]

lemma xq_sub_ne {q : ℝ} (hq : q ≠ 0) (h1 : |q| < 1) {c : ℝ} (hc : |c| ≤ 1) : xq q - c ≠ 0 := by
  have h := sub_cos_pos h1 c hc
  have e : xq q - c = (1 + q ^ 2 - 2 * q * c) / (2 * q) := by unfold xq; field_simp
  rw [e]; exact div_ne_zero h.ne' (by positivity)

lemma xq_add_ne {q : ℝ} (hq : q ≠ 0) (h1 : |q| < 1) {c : ℝ} (hc : |c| ≤ 1) : xq q + c ≠ 0 := by
  have := xq_sub_ne hq h1 (c := -c) (by rwa [abs_neg]); rwa [sub_neg_eq_add] at this

/-- The mean over `t` of a function of `cos t`. -/
noncomputable def avg (f : ℝ → ℝ) : ℝ := (1 / π) * ∫ t in (0 : ℝ)..π, f (cos t)

/-- The mean of `(X - c)^{-i} (X + c)^{-j}`. -/
noncomputable def jm (i j : ℕ) (q : ℝ) : ℝ := avg fun c => (1 / (xq q - c)) ^ i * (1 / (xq q + c)) ^ j

lemma cont_term {q : ℝ} (hq : q ≠ 0) (h1 : |q| < 1) (i j : ℕ) :
    Continuous fun t : ℝ => (1 / (xq q - cos t)) ^ i * (1 / (xq q + cos t)) ^ j :=
  ((continuous_const.div (continuous_const.sub continuous_cos) fun t => xq_sub_ne hq h1 (abs_cos_le_one t)).pow i).mul
    ((continuous_const.div (continuous_const.add continuous_cos) fun t => xq_add_ne hq h1 (abs_cos_le_one t)).pow j)

lemma jm_zero (q : ℝ) : jm 0 0 q = 1 := by simp [jm, avg, pi_ne_zero]

lemma jm_one {q : ℝ} (hq : q ≠ 0) (h1 : |q| < 1) : jm 1 0 q = 1 / sq q := by
  have hd : ∀ t ∈ Set.uIcc 0 π, HasDerivAt (fun t => (1 / sq q) * (t + 2 * arctan (q * sin t / (1 - q * cos t))))
      ((1 / (xq q - cos t)) ^ 1 * (1 / (xq q + cos t)) ^ 0) t := by
    intro t _
    have hp := sub_cos_pos h1 (cos t) (abs_cos_le_one t)
    have hd0 : 1 - q * cos t ≠ 0 := by
      have h2 : |q * cos t| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg q, abs_nonneg (cos t), abs_cos_le_one t]
      have := (abs_lt.mp h2).2; linarith
    have hs : HasDerivAt (fun t => q * sin t / (1 - q * cos t)) ((q * cos t * (1 - q * cos t) - q * sin t * (-(q * -sin t))) / (1 - q * cos t) ^ 2) t :=
      ((hasDerivAt_sin t).const_mul q).div (((hasDerivAt_cos t).const_mul q).const_sub 1) hd0
    have h3 := ((hasDerivAt_id t).add ((hs.arctan).const_mul 2)).const_mul (1 / sq q)
    refine h3.congr_deriv ?_
    have hq2 : 1 - q ^ 2 ≠ 0 := by have : q ^ 2 < 1 := by { rw [← sq_abs]; nlinarith [abs_nonneg q] }; linarith
    have hsc := sin_sq_add_cos_sq t
    have e1 : 1 + (q * sin t / (1 - q * cos t)) ^ 2 = (1 + q ^ 2 - 2 * q * cos t) / (1 - q * cos t) ^ 2 := by
      field_simp; linear_combination q ^ 2 * hsc
    have e2 : q * cos t * (1 - q * cos t) - q * sin t * (-(q * -sin t)) = (1 - q ^ 2 - (1 + q ^ 2 - 2 * q * cos t)) / 2 := by
      linear_combination -q ^ 2 * hsc
    have e3 : xq q - cos t = (1 + q ^ 2 - 2 * q * cos t) / (2 * q) := by unfold xq; field_simp
    rw [e1, e2, e3, sq]
    have hp' := hp.ne'
    generalize 1 + q ^ 2 - 2 * q * cos t = p at hp' ⊢
    field_simp
    ring
  rw [jm, avg, intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((cont_term hq h1 1 0).intervalIntegrable _ _)]
  have := pi_ne_zero
  simp; field_simp

lemma jm_symm (i : ℕ) (q : ℝ) : jm 0 i q = jm i 0 q := by
  unfold jm avg
  congr 1
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) (fun t => (1 / (xq q - cos t)) ^ i * (1 / (xq q + cos t)) ^ 0) π
  rw [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [cos_pi_sub]

/-- The recursion of the Legendre functions. -/
lemma jm_rec {q : ℝ} (hq : q ≠ 0) (h1 : |q| < 1) (i : ℕ) :
    ((i : ℝ) + 1) * sq q ^ 2 * jm (i + 2) 0 q = (2 * i + 1) * xq q * jm (i + 1) 0 q - i * jm i 0 q := by
  have hd : ∀ t ∈ Set.uIcc 0 π, HasDerivAt (fun t => sin t * (1 / (xq q - cos t)) ^ (i + 1))
      (-((i : ℝ) + 1) * -sq q ^ 2 * ((1 / (xq q - cos t)) ^ (i + 2) * (1 / (xq q + cos t)) ^ 0) +
        (-(2 * i + 1) * xq q * ((1 / (xq q - cos t)) ^ (i + 1) * (1 / (xq q + cos t)) ^ 0) + i * ((1 / (xq q - cos t)) ^ i * (1 / (xq q + cos t)) ^ 0))) t := by
    intro t _
    have hx := xq_sub_ne hq h1 (abs_cos_le_one t)
    have h2 : HasDerivAt (fun t => 1 / (xq q - cos t)) (-(sin t) / (xq q - cos t) ^ 2) t := by
      have := ((hasDerivAt_cos t).const_sub (xq q)).fun_inv hx
      simpa only [one_div, neg_neg] using this
    have h3 := (hasDerivAt_sin t).fun_mul (h2.fun_pow (i + 1))
    refine h3.congr_deriv ?_
    rw [← xq_sq hq, Nat.add_sub_cancel]
    have hsc := sin_sq_add_cos_sq t
    push_cast
    rw [pow_succ (1 / (xq q - cos t)) (i + 1), pow_succ (1 / (xq q - cos t)) i]
    generalize (1 / (xq q - cos t)) ^ i = u
    field_simp
    linear_combination (-(i + 1)) * u * hsc
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    refine Continuous.intervalIntegrable ?_ _ _
    exact ((cont_term hq h1 _ _).const_mul _).add (((cont_term hq h1 _ _).const_mul _).add ((cont_term hq h1 _ _).const_mul _)))
  have hc := fun a : ℕ => (cont_term hq h1 a 0).intervalIntegrable (μ := MeasureTheory.volume) 0 π
  rw [intervalIntegral.integral_add ((hc _).const_mul _) (((hc _).const_mul _).add ((hc _).const_mul _)),
    intervalIntegral.integral_add ((hc _).const_mul _) ((hc _).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi
  simp only [sin_pi, sin_zero, zero_mul, sub_self] at hi
  unfold jm avg
  linear_combination (1 / π) * hi

/-- Partial fractions. -/
lemma jm_mixed {q : ℝ} (hq : q ≠ 0) (h1 : |q| < 1) (i j : ℕ) : jm (i + 1) (j + 1) q = (jm (i + 1) j q + jm i (j + 1) q) / (2 * xq q) := by
  have hx := xq_ne hq
  have hc := fun a b : ℕ => (cont_term hq h1 a b).intervalIntegrable (μ := MeasureTheory.volume) 0 π
  unfold jm avg
  rw [← mul_add, ← intervalIntegral.integral_add (hc _ _) (hc _ _), mul_div_assoc, ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h2 := xq_sub_ne hq h1 (abs_cos_le_one t)
  have h3 := xq_add_ne hq h1 (abs_cos_le_one t)
  simp only [pow_succ]
  generalize (1 / (xq q - cos t)) ^ i = u
  generalize (1 / (xq q + cos t)) ^ j = v
  field_simp
  ring

/-! ### The form of the means -/

/-- `f = g(X) / (X^D (X² - 1)^E S)` on `0 < |q| < 1`, and `g(X) / (X² - 1)^E` has the value `v` at `X = 0`. -/
def Rat (D : ℕ) (v : ℚ) (f : ℝ → ℝ) : Prop :=
  ∃ (E : ℕ) (g : ℚ[X]), g.eval 0 = (-1) ^ E * v ∧ ∀ q, q ≠ 0 → |q| < 1 → f q = aeval (xq q) g / (xq q ^ D * (xq q ^ 2 - 1) ^ E * sq q)

lemma Rat.raise {D : ℕ} {f : ℝ → ℝ} {v : ℚ} {E : ℕ} {g : ℚ[X]} (h : g.eval 0 = (-1) ^ E * v)
    (hf : ∀ q, q ≠ 0 → |q| < 1 → f q = aeval (xq q) g / (xq q ^ D * (xq q ^ 2 - 1) ^ E * sq q)) (k : ℕ) :
    ∃ g' : ℚ[X], g'.eval 0 = (-1) ^ (E + k) * v ∧
      ∀ q, q ≠ 0 → |q| < 1 → f q = aeval (xq q) g' / (xq q ^ D * (xq q ^ 2 - 1) ^ (E + k) * sq q) := by
  refine ⟨(X ^ 2 - 1) ^ k * g, by simp [h, pow_add]; ring, fun q hq h1 => ?_⟩
  have h2 := sq_ne hq h1
  have h3 := xq_ne hq
  have h4 : xq q ^ 2 - 1 ≠ 0 := by rw [xq_sq hq]; positivity
  rw [hf q hq h1]
  simp only [map_mul, map_pow, map_sub, aeval_X, map_one, pow_add]
  field_simp

lemma Rat.add {D : ℕ} {v w : ℚ} {f g : ℝ → ℝ} (hf : Rat D v f) (hg : Rat D w g) : Rat D (v + w) fun q => f q + g q := by
  obtain ⟨E, p, hp, hf⟩ := hf
  obtain ⟨E', p', hp', hg⟩ := hg
  obtain ⟨a, ha, hfa⟩ := Rat.raise hp hf E'
  obtain ⟨b, hb, hgb⟩ := Rat.raise hp' hg E
  rw [add_comm E' E] at hb hgb
  exact ⟨E + E', a + b, by rw [eval_add, ha, hb]; ring, fun q hq h1 => by change f q + g q = _; rw [hfa q hq h1, hgb q hq h1, map_add, add_div]⟩

lemma Rat.mul_poly {D : ℕ} {v : ℚ} {f : ℝ → ℝ} (hf : Rat D v f) (p : ℚ[X]) : Rat D (p.eval 0 * v) fun q => aeval (xq q) p * f q := by
  obtain ⟨E, g, hg, hf⟩ := hf
  exact ⟨E, p * g, by rw [eval_mul, hg]; ring, fun q hq h1 => by simp only [hf q hq h1, map_mul]; ring⟩

lemma Rat.lift {D : ℕ} {v : ℚ} {f : ℝ → ℝ} (hf : Rat D v f) {D' : ℕ} (h : D < D') : Rat D' 0 f := by
  obtain ⟨E, g, hg, hf⟩ := hf
  refine ⟨E, X ^ (D' - D) * g, by simp [show D' - D ≠ 0 by omega], fun q hq h1 => ?_⟩
  have h2 := sq_ne hq h1
  have h3 := xq_ne hq
  have h4 : xq q ^ 2 - 1 ≠ 0 := by rw [xq_sq hq]; positivity
  have h5 : xq q ^ D' = xq q ^ (D' - D) * xq q ^ D := by rw [← pow_add]; congr 1; omega
  rw [hf q hq h1, h5]; simp only [map_mul, map_pow, aeval_X]; field_simp

lemma Rat.div_S {D : ℕ} {v : ℚ} {f : ℝ → ℝ} (hf : Rat D v f) : Rat D (-v) fun q => f q / sq q ^ 2 := by
  obtain ⟨E, g, hg, hf⟩ := hf
  refine ⟨E + 1, g, by rw [hg, pow_succ]; ring, fun q hq h1 => ?_⟩
  simp only [hf q hq h1]; rw [← xq_sq hq, pow_succ, div_div]; congr 1; ring

lemma Rat.div_X {D : ℕ} {v : ℚ} {f : ℝ → ℝ} (hf : Rat D v f) : Rat (D + 1) (v / 2) fun q => f q / (2 * xq q) := by
  obtain ⟨E, g, hg, hf⟩ := hf
  refine ⟨E, C (1 / 2) * g, by rw [eval_mul, eval_C, hg]; ring, fun q hq h1 => ?_⟩
  simp only [hf q hq h1, map_mul, aeval_C]; rw [pow_succ, div_div]; norm_num; rw [one_div, inv_mul_eq_div, div_div]; congr 1; ring

lemma Rat.congr {D : ℕ} {v : ℚ} {f g : ℝ → ℝ} (hf : Rat D v f) (h : ∀ q, q ≠ 0 → |q| < 1 → g q = f q) : Rat D v g := by
  obtain ⟨E, p, hp, hf⟩ := hf
  exact ⟨E, p, hp, fun q hq h1 => by rw [h q hq h1, hf q hq h1]⟩

lemma jm_rat_one : Rat 0 1 (jm 1 0) := ⟨0, 1, by simp, fun q hq h1 => by simp [jm_one hq h1]⟩

lemma jm_rat_pure (i : ℕ) : (∃ v, Rat 0 v (jm (i + 1) 0)) ∧ ∃ v, Rat 0 v (jm (i + 2) 0) := by
  induction i with
  | zero =>
    refine ⟨⟨1, jm_rat_one⟩, _, ((jm_rat_one.mul_poly X).div_S).congr fun q hq h1 => ?_⟩
    have h := jm_rec hq h1 0
    have h2 := sq_ne hq h1
    simp only [aeval_X]; rw [eq_div_iff (pow_ne_zero 2 h2)]
    push_cast at h; linear_combination h
  | succ i ih =>
    obtain ⟨⟨v, hv⟩, w, hw⟩ := ih
    refine ⟨⟨w, hw⟩, _, (((hw.mul_poly (C ((2 * (i : ℚ) + 3) / (i + 2)) * X)).add (hv.mul_poly (C (-((i : ℚ) + 1) / (i + 2))))).div_S).congr fun q hq h1 => ?_⟩
    have h := jm_rec hq h1 (i + 1)
    have h2 := sq_ne hq h1
    have h3 : ((i : ℝ) + 2) ≠ 0 := by positivity
    simp only [map_mul, aeval_X, aeval_C]; rw [eq_div_iff (pow_ne_zero 2 h2)]
    push_cast at h ⊢
    simp only [eq_ratCast]; push_cast
    apply mul_left_cancel₀ h3
    field_simp
    linear_combination h

lemma jm_rat_mixed (n : ℕ) : ∀ i j : ℕ, i + j = n → ∃ v > 0, Rat (n + 1) v (jm (i + 1) (j + 1)) := by
  induction n with
  | zero =>
    intro i j h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    refine ⟨(1 + 1) / 2, by norm_num, ((jm_rat_one.add (jm_rat_one.congr fun q _ _ => jm_symm 1 q)).div_X).congr fun q hq h1 => jm_mixed hq h1 0 0⟩
  | succ n ih =>
    intro i j h
    have h1 : ∃ v ≥ 0, Rat (n + 1) v (jm (i + 1) j) ∧ (j ≠ 0 → 0 < v) := by
      rcases j with _ | j
      · obtain ⟨v, hv⟩ := (jm_rat_pure i).1
        exact ⟨0, le_rfl, hv.lift (Nat.succ_pos n), fun h => absurd rfl h⟩
      · obtain ⟨v, hv, h⟩ := ih i j (by omega); exact ⟨v, hv.le, h, fun _ => hv⟩
    have h2 : ∃ v ≥ 0, Rat (n + 1) v (jm i (j + 1)) ∧ (i ≠ 0 → 0 < v) := by
      rcases i with _ | i
      · obtain ⟨v, hv⟩ := (jm_rat_pure j).1
        exact ⟨0, le_rfl, (hv.congr fun q _ _ => jm_symm (j + 1) q).lift (Nat.succ_pos n), fun h => absurd rfl h⟩
      · obtain ⟨v, hv, h⟩ := ih i j (by omega); exact ⟨v, hv.le, h, fun _ => hv⟩
    obtain ⟨v, hv, hv1, hv2⟩ := h1
    obtain ⟨w, hw, hw1, hw2⟩ := h2
    refine ⟨(v + w) / 2, ?_, ((hv1.add hw1).div_X).congr fun q hq h1 => jm_mixed hq h1 i j⟩
    have : j ≠ 0 ∨ i ≠ 0 := by omega
    rcases this with h | h
    · have := hv2 h; positivity
    · have := hw2 h; positivity

end ZeroWaves
