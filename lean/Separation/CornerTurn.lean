/-
The forward half of "Completeness of Separation", the corners: a matrix that the half-turn preserves up to a sign has a null singular column if the index is zero or the sign is `-1`.
-/
import Separation.CornerNull

namespace Separation.CornerZ

open Complex Filter Topology Set Metric PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm ComplexConjugate Matrix

variable {m δ L : ℝ} {q Y Z h : ℂ → ℂ} {F : Fin 2 → ℂ → ℂ} {P Q : Fin 2 → ℂ} {C R : Matrix (Fin 2) (Fin 2) ℂ}

/-- The half-turn of the second solution. -/
theorem turn_Z (T : Pair m q Y h Z δ L) (hq : DifferentiableOn ℂ q Om) (he : ∀ w, q (-w) = q w) :
    ∃ β, ∀ w ∈ Lo, Z (-w) = exp (Real.pi * I * (1 / 2 - m)) * Z w + β * Y w := by
  have sY := T.reg.sol.mono Lo_sub
  have sZ := T.sol.mono Lo_sub
  have sT : Sol Lo q fun w => Z (-w) := T.sol.turn he
  have sT' : Sol Lo q fun w => Y (-w) := T.reg.sol.turn he
  obtain ⟨a, b, hab⟩ := sZ.exists_comb sY sT isOpen_Lo convex_Lo.isPreconnected (hq.mono Lo_sub) lo_pt.2 (by
    have := T.wr _ (Lo_sub lo_pt.2)
    unfold LinearTest.wr at this ⊢
    intro h; exact one_ne_zero (α := ℂ) (by linear_combination -this - h))
  refine ⟨b, fun w hw => ?_⟩
  have hZ := hab hw
  dsimp only at hZ
  rw [hZ]
  suffices a = exp (Real.pi * I * (1 / 2 - m)) by rw [this]
  -- the Wronskian after the half-turn
  set w₀ : ℂ := 1 - Real.pi / 2 * I with hw0
  have h0 : w₀ ∈ Lo := lo_pt.2
  have h1 : -w₀ ∈ Om := Up_sub (neg_mem_Up h0)
  have k1 := wr_comb (a := 0) (b := exp (Real.pi * I * (1 / 2 + m))) (a' := a) (b' := b) sZ sY isOpen_Lo (fun w hw => by show Y (-w) = _; rw [T.reg.turn w hw]; ring : EqOn (fun w => Y (-w)) _ Lo) hab h0
  have k2 := T.wr _ h1
  have k3 := T.wr _ (Lo_sub h0)
  have d : ∀ f : ℂ → ℂ, deriv (fun w => f (-w)) w₀ = -deriv f (-w₀) := fun f => deriv_comp_neg f w₀
  unfold LinearTest.wr at k1 k2 k3
  rw [d, d] at k1
  have k4 : exp (Real.pi * I * (1 / 2 + m)) * a = -1 := by linear_combination -k1 - k2 - exp (Real.pi * I * (1 / 2 + m)) * a * k3
  have k5 : exp (Real.pi * I * (1 / 2 + m)) * exp (Real.pi * I * (1 / 2 - m)) = -1 := by
    rw [← exp_add, ← exp_pi_mul_I]; congr 1; ring
  exact mul_left_cancel₀ (exp_ne_zero _) (k4.trans k5.symm)

/-- For the index zero the half-turn of `Z` contains `Y`. -/
theorem beta_ne (T : Pair 0 q Y h Z δ L) {β : ℂ} (hβ : ∀ w ∈ Lo, Z (-w) = exp (Real.pi * I * (1 / 2 - (0 : ℝ))) * Z w + β * Y w) : β ≠ 0 := by
  rintro rfl
  have hδ := T.reg.pos
  have hδ1 := T.reg.le
  have hL0 : 0 ≤ L := by
    have := (norm_nonneg _).trans (T.lin ((δ / 2 : ℝ) : ℂ) (by rw [norm_real, Real.norm_of_nonneg (by positivity)]; linarith))
    rw [norm_real, Real.norm_of_nonneg (by positivity)] at this
    exact nonneg_of_mul_nonneg_left this (by positivity)
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r < δ ∧ 10 * L * (2 * r) < 1 := by
    refine ⟨min (δ / 2) (1 / (40 * (L + 1))), lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt (by linarith), ?_⟩
    have h1 : min (δ / 2) (1 / (40 * (L + 1))) ≤ 1 / (40 * (L + 1)) := min_le_right _ _
    have h2 : 1 / (40 * (L + 1)) * (40 * (L + 1)) = 1 := by field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 40 * (L + 1))
    rw [h2] at h3
    have h4 : 0 < min (δ / 2) (1 / (40 * (L + 1))) := lt_min (by positivity) (by positivity)
    generalize min (δ / 2) (1 / (40 * (L + 1))) = a at *
    nlinarith
  have hpi := Real.pi_gt_three
  have hlo : (-(r * I) : ℂ) ∈ Lo := by simp only [Lo, mem_ofPred_eq]; simp; exact ⟨by linarith, hr0⟩
  have hup : (r * I : ℂ) ∈ Om := Up_sub (by simp only [Up, mem_ofPred_eq]; simp; exact ⟨hr0, by linarith⟩)
  have hn : ‖(r * I : ℂ)‖ = r := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hr0.le]
  -- the jump of the logarithm
  have jump : EE 0 Y Z (r * I) - EE 0 Y Z (-(r * I)) = -(Real.pi * I) := by
    have h1 := hβ _ hlo
    have h2 := T.reg.turn _ hlo
    rw [neg_neg] at h1 h2
    have h3 := T.reg.ne (Lo_sub hlo) (by rw [norm_neg, hn]; exact hr1)
    have h4 : log (r * I) - log (-(r * I)) = Real.pi * I := by
      rw [show (-(r * I) : ℂ) = r * (-I) by ring, log_ofReal_mul hr0 I_ne_zero, log_ofReal_mul hr0 (neg_ne_zero.2 I_ne_zero), log_I, log_neg_I]; ring
    unfold EE SS
    rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2, ofReal_zero, sub_zero, add_zero, zero_mul, add_zero, mul_div_mul_left _ _ (exp_ne_zero _)]
    linear_combination -h4
  -- the Lipschitz bound on the right half
  have lip : ∀ x : ℝ, 0 < x → ‖(x + r * I : ℂ)‖ < δ → ‖(x + -(r * I) : ℂ)‖ < δ → ‖EE 0 Y Z (x + r * I) - EE 0 Y Z (x + -(r * I))‖ ≤ 10 * L * (2 * r) := fun x hx a1 a2 => by
    have hconv : Convex ℝ (Rp ∩ ball (0 : ℂ) δ) := convex_Rp.inter (convex_ball _ _)
    have key := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := EE 0 Y Z) (f' := fun w => w ^ (-1 - 2 * (0 : ℝ) : ℂ) * ((h w ^ 2)⁻¹ - 1)) (C := 10 * L)
      (fun w hw => (EE_deriv T.reg T.sol T.wr (Rp_sub hw.1) (mem_ball_zero_iff.1 hw.2)).hasDerivWithinAt)
      (fun w hw => by
        have h0 : w ≠ 0 := by rintro rfl; have := hw.1; simp [Rp] at this
        simpa using EE_bound (m := 0) T.reg T.lin h0 (mem_ball_zero_iff.1 hw.2))
      (x := (x + -(r * I) : ℂ)) (y := (x + r * I : ℂ)) ⟨by simpa [Rp] using hx, mem_ball_zero_iff.2 a2⟩ ⟨by simpa [Rp] using hx, mem_ball_zero_iff.2 a1⟩
    refine key.trans (le_of_eq ?_)
    rw [show (x + r * I - (x + -(r * I)) : ℂ) = ((2 * r : ℝ) : ℂ) * I by push_cast; ring, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  have cont : ∀ z : ℂ, z ∈ Om → ‖z‖ < δ → Tendsto (fun x : ℝ => (x + z : ℂ)) (𝓝[>] 0) (𝓝 z) ∧ Tendsto (fun x : ℝ => EE 0 Y Z (x + z)) (𝓝[>] 0) (𝓝 (EE 0 Y Z z)) := fun z hz hz1 => by
    have h1 : Tendsto (fun x : ℝ => (x : ℂ) + z) (𝓝[>] 0) (𝓝 z) := by
      have : Tendsto (fun x : ℝ => (x : ℂ) + z) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) + z)) := (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + z).tendsto 0
      rw [ofReal_zero, zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact ⟨h1, (EE_deriv T.reg T.sol T.wr hz hz1).continuousAt.tendsto.comp h1⟩
  obtain ⟨c1, c2⟩ := cont _ hup (by rw [hn]; exact hr1)
  obtain ⟨c3, c4⟩ := cont _ (Lo_sub hlo) (by rw [norm_neg, hn]; exact hr1)
  have fin := le_of_tendsto (c2.sub c4).norm (b := 10 * L * (2 * r)) (by
    filter_upwards [self_mem_nhdsWithin, c1.norm.eventually_lt_const (by rw [hn]; exact hr1 : ‖(r * I : ℂ)‖ < δ), c3.norm.eventually_lt_const (by rw [norm_neg, hn]; exact hr1 : ‖(-(r * I) : ℂ)‖ < δ)] with x a1 a2 a3
    exact lip x a1 a2 a3)
  rw [jump, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)] at fin
  linarith

/-- Coefficients with respect to `Z` and `Y` are unique. -/
lemma pair_unique (T : Pair m q Y h Z δ L) {a b a' b' : ℂ} (H : ∀ w ∈ Lo, a * Z w + b * Y w = a' * Z w + b' * Y w) : a = a' ∧ b = b' :=
  comb_unique (T.sol.mono Lo_sub) (T.reg.sol.mono Lo_sub) isOpen_Lo lo_pt.2 (by
    have := T.wr _ (Lo_sub lo_pt.2)
    unfold LinearTest.wr at this ⊢
    intro h; exact one_ne_zero (α := ℂ) (by linear_combination -this - h)) H

/-- **Nullity from the half-turn.** -/
theorem null_of_turn (T : Pair m q Y h Z δ L) (hq : DifferentiableOn ℂ q Om) (he : ∀ w, q (-w) = q w) (hF : ∀ a, ∀ w ∈ Om, F a w = P a * Z w + Q a * Y w)
    (hR : ∀ w ∈ Lo, ∀ a, F a (-w) = R.mulVec (fun b => F b w) a) {ε : ℂ} (hC : R.conjTranspose * C * R = ε • C) (hcase : ε = -1 ∨ ε = 1 ∧ m = 0) : bf C P P = 0 := by
  obtain ⟨β, hβ⟩ := turn_Z T hq he
  set α := exp (Real.pi * I * (1 / 2 - m)) with hα
  set γ := exp (Real.pi * I * (1 / 2 + m)) with hγ
  have ha : conj α * α = 1 := by
    rw [hα, ← exp_conj, ← exp_add]
    refine Eq.trans (congrArg exp ?_) exp_zero
    simp only [map_mul, map_sub, map_div₀, conj_ofReal, conj_I, map_one, map_ofNat]; ring
  have k : ∀ a, R.mulVec P a = α * P a ∧ R.mulVec Q a = β * P a + γ * Q a := fun a => by
    refine pair_unique T fun w hw => ?_
    have h1 := hR w hw a
    rw [hF a _ (Up_sub (neg_mem_Up hw)), hβ w hw, T.reg.turn w hw] at h1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hF _ _ (Lo_sub hw)] at h1 ⊢
    linear_combination -h1
  have k1 : R.mulVec P = fun a => α * P a := funext fun a => (k a).1
  have k2 : R.mulVec Q = fun a => β * P a + γ * Q a := funext fun a => (k a).2
  have e1 : bf C (R.mulVec P) (R.mulVec P) = ε * bf C P P := by rw [bf_mulVec, hC, bf_smul]
  have e2 : bf C (R.mulVec P) (R.mulVec Q) = ε * bf C P Q := by rw [bf_mulVec, hC, bf_smul]
  have e3 : bf C (R.mulVec P) (R.mulVec P) = bf C P P := by
    rw [k1, bf_eq, bf_eq]; simp only [map_mul]
    linear_combination (conj (P 0) * (C 0 0 * P 0 + C 0 1 * P 1) + conj (P 1) * (C 1 0 * P 0 + C 1 1 * P 1)) * ha
  rcases hcase with rfl | ⟨rfl, hm⟩
  · linear_combination (e1 - e3) / 2
  · subst hm
    have hag : γ = α := by rw [hα, hγ]; simp
    have hb0 : β ≠ 0 := beta_ne T hβ
    have e4 : bf C (R.mulVec P) (R.mulVec Q) = conj α * β * bf C P P + bf C P Q := by
      rw [k1, k2, hag]
      simp only [bf_eq, map_mul]
      linear_combination (conj (P 0) * (C 0 0 * Q 0 + C 0 1 * Q 1) + conj (P 1) * (C 1 0 * Q 0 + C 1 1 * Q 1)) * ha
    have e5 : conj α * β * bf C P P = 0 := by linear_combination e2 - e4
    exact (mul_eq_zero.1 e5).resolve_left (mul_ne_zero (left_ne_zero_of_mul (by rw [ha]; exact one_ne_zero)) hb0)

end Separation.CornerZ
