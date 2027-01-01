/-
Tools for `connection`: the trace of the propagator over a period, its relation to the multipliers, and its dependence on `(E, ρ)`.
-/
import PhaseRule.ConnectionStable

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- The solution on the left with the data `a, b` at `s`. -/
noncomputable def fund (m n lam : ℝ) {s : ℝ} (hs : 0 < s) (ρ : ℝ) (E a b : ℂ) : ℂ → ℂ := (exists_sol (qL_diff m n lam ρ E) (real_mem hs) a b).choose

section
variable (m n lam : ℝ) {s : ℝ} (hs : 0 < s) (ρ : ℝ) (E : ℂ)

theorem fund_spec (a b : ℂ) : Sol (qL m n lam ρ E) (fund m n lam hs ρ E a b) ∧ fund m n lam hs ρ E a b s = a ∧ deriv (fund m n lam hs ρ E a b) s = b :=
  (exists_sol (qL_diff m n lam ρ E) (real_mem hs) a b).choose_spec

/-- The trace of the propagator from `s` to `s + 2πi`. -/
noncomputable def TR : ℂ := fund m n lam hs ρ E 1 0 (s + per) + deriv (fund m n lam hs ρ E 0 1) (s + per)

variable {m n lam ρ E}

/-- Every solution in the fundamental system. -/
theorem fund_comb {f : ℂ → ℂ} (hf : Sol (qL m n lam ρ E) f) :
    f (s + per) = f s * fund m n lam hs ρ E 1 0 (s + per) + deriv f s * fund m n lam hs ρ E 0 1 (s + per) ∧
      deriv f (s + per) = f s * deriv (fund m n lam hs ρ E 1 0) (s + per) + deriv f s * deriv (fund m n lam hs ρ E 0 1) (s + per) := by
  obtain ⟨h1, h2, h3⟩ := fund_spec m n lam hs ρ E 1 0
  obtain ⟨k1, k2, k3⟩ := fund_spec m n lam hs ρ E 0 1
  have hsm := real_mem hs
  have h := Sol.unique (qL_diff m n lam ρ E) hf (h1.comb k1 (f s) (deriv f s)) hsm (by rw [h2, k2]; ring)
    (by rw [deriv_comb h1.1 k1.1 _ _ hsm, h3, k3]; ring)
  exact ⟨h (per_mem hsm), by rw [deriv_eqOn h (per_mem hsm), deriv_comb h1.1 k1.1 _ _ (per_mem hsm)]⟩

/-- Two solutions with different multipliers give the trace. -/
theorem TR_eq {f g : ℂ → ℂ} (hf : Sol (qL m n lam ρ E) f) (hg : Sol (qL m n lam ρ E) g) {μ ν : ℂ} (hμ : HasMultiplier μ f) (hν : HasMultiplier ν g)
    (hne : μ ≠ ν) (hf0 : (f s, deriv f s) ≠ 0) (hg0 : (g s, deriv g s) ≠ 0) : TR m n lam hs ρ E = μ + ν := by
  have hsm := real_mem hs
  have hW := wronskian_ne_zero (qL_diff m n lam ρ E) hf hg hμ hν hne hsm hf0 hg0
  obtain ⟨a1, a2⟩ := fund_comb hs hf
  obtain ⟨b1, b2⟩ := fund_comb hs hg
  have c1 : f (s + per) = μ * f s := hμ _ hsm
  have c2 : g (s + per) = ν * g s := hν _ hsm
  rw [mult_deriv hμ hsm] at a2
  rw [mult_deriv hν hsm] at b2
  rw [c1] at a1
  rw [c2] at b1
  refine mul_right_cancel₀ hW ?_
  unfold TR
  linear_combination (-deriv g s) * a1 + deriv f s * b1 - f s * b2 + g s * a2

/-- A root of the characteristic equation is a multiplier. -/
theorem exists_multiplier {μ : ℂ} (hμ : μ ≠ 0) (h : TR m n lam hs ρ E = μ + μ⁻¹) :
    ∃ f, Sol (qL m n lam ρ E) f ∧ HasMultiplier μ f ∧ (f s, deriv f s) ≠ 0 := by
  have hsm := real_mem hs
  obtain ⟨h1, h2, h3⟩ := fund_spec m n lam hs ρ E 1 0
  obtain ⟨k1, k2, k3⟩ := fund_spec m n lam hs ρ E 0 1
  have hdet := wronskian_const isOpen_RH convex_RH.isPreconnected h1.1 k1.1 h1.2 k1.2 (per_mem hsm) hsm
  rw [h2, h3, k2, k3] at hdet
  unfold TR at h
  set a := fund m n lam hs ρ E 1 0 (s + per)
  set b := fund m n lam hs ρ E 0 1 (s + per)
  set c := deriv (fund m n lam hs ρ E 1 0) (s + per)
  set d := deriv (fund m n lam hs ρ E 0 1) (s + per)
  have hz : (a - μ) * (d - μ) - b * c = 0 := by
    have : μ * (a + d) = μ ^ 2 + 1 := by rw [h]; field_simp
    linear_combination hdet - this
  obtain ⟨x, y, hxy, e1, e2⟩ : ∃ x y : ℂ, (x, y) ≠ 0 ∧ (a - μ) * x + b * y = 0 ∧ c * x + (d - μ) * y = 0 := by
    by_cases h4 : b = 0 ∧ a - μ = 0
    · by_cases h5 : c = 0 ∧ d - μ = 0
      · exact ⟨1, 0, by simp, by simp [h4.2], by simp [h5.1]⟩
      · refine ⟨-(d - μ), c, fun h6 => h5 ?_, by rw [h4.1, h4.2]; ring, by ring⟩
        rw [Prod.mk_eq_zero] at h6
        exact ⟨h6.2, neg_eq_zero.1 h6.1⟩
    · refine ⟨-b, a - μ, fun h6 => h4 ?_, by ring, by linear_combination hz⟩
      rw [Prod.mk_eq_zero] at h6
      exact ⟨neg_eq_zero.1 h6.1, h6.2⟩
  obtain ⟨f, hf, f1, f2⟩ := exists_sol (qL_diff m n lam ρ E) hsm x y
  obtain ⟨a1, a2⟩ := fund_comb hs hf
  rw [f1, f2] at a1 a2
  have ht : Sol (qL m n lam ρ E) fun w => f (w + per) := by
    have := hf.translate per_re.ge
    simpa only [qL_per] using this
  have hE := Sol.unique (qL_diff m n lam ρ E) ht (hf.smul μ) hsm (by simp only [f1]; rw [a1]; linear_combination e1)
    (by rw [deriv_comp_add_const, deriv_smul, f2, a2]; linear_combination e2)
  exact ⟨f, hf, fun w hw => hE hw, by rwa [f1, f2]⟩

end

/-- The dependence of the propagator on `(E, ρ)`. -/
theorem TR_bounds (m n lam Λ : ℝ) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (E E' : ℂ), 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ → ‖E'‖ ≤ Λ →
    ‖TR m n lam hs ρ E - TR m n lam hs 0 E‖ ≤ C * ρ ∧ ‖TR m n lam hs ρ E - TR m n lam hs ρ E'‖ ≤ C * ‖E - E'‖ ∧
      ‖TR m n lam hs ρ E - TR m n lam hs ρ E' - (TR m n lam hs 0 E - TR m n lam hs 0 E')‖ ≤ C * (ρ * ‖E - E'‖) := by
  have hsm := real_mem hs
  obtain ⟨M, hM, hK⟩ := qL_compact m n lam Λ (isCompact_seg (s : ℂ) (s + per)) (convex_RH.segment_subset hsm (per_mem hsm))
  have hπ := Real.pi_pos
  set G := gc (2 * Real.pi) M with hG
  have hG1 : 1 ≤ G := one_le_gc (by positivity) hM
  have key : ∀ (ρ : ℝ) (E E' a b : ℂ), 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ → ‖E'‖ ≤ Λ → ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      dat (fun w => fund m n lam hs ρ E a b w - fund m n lam hs 0 E a b w) (s + per) ≤ G ^ 2 * M * ρ ∧
      dat (fun w => fund m n lam hs ρ E a b w - fund m n lam hs ρ E' a b w) (s + per) ≤ G ^ 2 * M * ‖E - E'‖ ∧
      dat (fun w => (fund m n lam hs ρ E a b w - fund m n lam hs ρ E' a b w) - (fund m n lam hs 0 E a b w - fund m n lam hs 0 E' a b w)) (s + per) ≤
        G * (G ^ 2 * M * (M + 1) * (ρ * ‖E - E'‖)) := by
    intro ρ E E' a b h0 h1 hE hE' ha hb
    have spec := fun ρ E => fund_spec m n lam hs ρ E a b
    have hdat : ∀ ρ E, dat (fund m n lam hs ρ E a b) s ≤ 1 := fun ρ E => by
      refine dat_le ?_ ?_
      · rwa [(spec ρ E).2.1]
      · rwa [(spec ρ E).2.2]
    have hz : ∀ ρ E ρ' E', dat (fun w => fund m n lam hs ρ E a b w - fund m n lam hs ρ' E' a b w) s = 0 := fun ρ E ρ' E' => by
      unfold dat
      rw [deriv_sub' (spec ρ E).1.1 (spec ρ' E').1.1 hsm]; simp [(spec ρ E).2.1, (spec ρ' E').2.1, (spec ρ E).2.2, (spec ρ' E').2.2]
    have hdiff : ∀ ρ E ρ' E', 0 ≤ ρ → ρ ≤ 1 → 0 ≤ ρ' → ρ' ≤ 1 → ‖E‖ ≤ Λ → ‖E'‖ ≤ Λ → ∀ w ∈ segment ℝ (s : ℂ) (s + per),
        dat (fun w => fund m n lam hs ρ E a b w - fund m n lam hs ρ' E' a b w) w ≤ G ^ 2 * M * (|ρ - ρ'| + ‖E - E'‖) := by
      intro ρ E ρ' E' h0 h1 h0' h1' hE hE' w hw
      have h2 := sol_diff (spec ρ E).1 (spec ρ' E').1 hsm (per_mem hsm) hM (δ := M * (|ρ - ρ'| + ‖E - E'‖)) (by positivity) (hK ρ E h0 h1 hE).1
        (hK ρ' E' h0' h1' hE').1 ((hK ρ E h0 h1 hE).2 ρ' E' h0' h1') hw
      rw [hz, zero_add, add_sub_cancel_left, norm_per, ← hG] at h2
      refine h2.trans ?_
      have h3 : M * (|ρ - ρ'| + ‖E - E'‖) * dat (fund m n lam hs ρ' E' a b) s ≤ M * (|ρ - ρ'| + ‖E - E'‖) * 1 :=
        mul_le_mul_of_nonneg_left (hdat ρ' E') (by positivity)
      rw [mul_assoc (G ^ 2)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · simpa [abs_of_nonneg h0] using hdiff ρ E 0 E h0 h1 le_rfl zero_le_one hE hE _ (right_mem_segment ℝ _ _)
    · simpa using hdiff ρ E ρ E' h0 h1 h0 h1 hE hE' _ (right_mem_segment ℝ _ _)
    · have d1 := (spec ρ E).1.1.fun_sub (spec ρ E').1.1
      have d2 := (spec 0 E).1.1.fun_sub (spec 0 E').1.1
      have hF1 := FSol.sub (spec ρ E).1 (spec ρ E').1
      have hF2 := FSol.sub (spec 0 E).1 (spec 0 E').1
      have hF : FSol (qL m n lam ρ E) (fun w => (qL m n lam ρ E w - qL m n lam 0 E w) * (fund m n lam hs 0 E a b w - fund m n lam hs 0 E' a b w) +
          (E - E') * (fund m n lam hs ρ E' a b w - fund m n lam hs 0 E' a b w))
          (fun w => (fund m n lam hs ρ E a b w - fund m n lam hs ρ E' a b w) - (fund m n lam hs 0 E a b w - fund m n lam hs 0 E' a b w)) := by
        refine ⟨d1.fun_sub d2, fun w hw => ?_⟩
        have e : (fun w => (fund m n lam hs ρ E a b w - fund m n lam hs ρ E' a b w) - (fund m n lam hs 0 E a b w - fund m n lam hs 0 E' a b w)) =
            fun w => 1 * (fund m n lam hs ρ E a b w - fund m n lam hs ρ E' a b w) + (-1) * (fund m n lam hs 0 E a b w - fund m n lam hs 0 E' a b w) := by
          funext w; ring
        rw [e, deriv2_comb d1 d2 1 (-1) hw, hF1.2 w hw, hF2.2 w hw]
        simp only [qL]; ring
      have hb1 := fun w hw => (norm_le_dat _ w).trans (hdiff 0 E 0 E' le_rfl zero_le_one le_rfl zero_le_one hE hE' w hw)
      have hb2 := fun w hw => (norm_le_dat _ w).trans (hdiff ρ E' 0 E' h0 h1 le_rfl zero_le_one hE' hE' w hw)
      have hb3 := fun w hw => (hK ρ E h0 h1 hE).2 0 E le_rfl zero_le_one w hw
      simp only [sub_self, abs_zero, zero_add, norm_zero, add_zero, sub_zero, abs_of_nonneg h0] at hb1 hb2 hb3
      have h2 := gron_path hF hsm (per_mem hsm) hM (ε := G ^ 2 * M * (M + 1) * (ρ * ‖E - E'‖)) (by positivity) (hK ρ E h0 h1 hE).1 (fun w hw => by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h3 := mul_le_mul (hb3 w hw) (hb1 w hw) (norm_nonneg _) (by positivity)
        have h4 := mul_le_mul_of_nonneg_left (hb2 w hw) (norm_nonneg (E - E'))
        calc _ ≤ _ := add_le_add h3 h4
          _ = _ := by ring) (right_mem_segment ℝ _ _)
      have hz' : dat (fun w => (fund m n lam hs ρ E a b w - fund m n lam hs ρ E' a b w) - (fund m n lam hs 0 E a b w - fund m n lam hs 0 E' a b w)) s = 0 := by
        unfold dat
        rw [deriv_sub' d1 d2 hsm, deriv_sub' (spec ρ E).1.1 (spec ρ E').1.1 hsm, deriv_sub' (spec 0 E).1.1 (spec 0 E').1.1 hsm]
        simp [(spec ρ E).2.1, (spec ρ E').2.1, (spec ρ E).2.2, (spec ρ E').2.2, (spec 0 E).2.1, (spec 0 E').2.1, (spec 0 E).2.2, (spec 0 E').2.2]
      rw [hz', zero_add, add_sub_cancel_left, norm_per] at h2
      refine h2.trans ?_
      rw [mul_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [hG]; unfold gc
      have := Real.exp_pos (2 * Real.pi * (1 + M))
      nlinarith
  have h1 : ‖(1 : ℂ)‖ ≤ 1 := by simp
  have h2 : ‖(0 : ℂ)‖ ≤ 1 := by simp
  have hp := per_mem hsm
  refine ⟨2 * (G * (G ^ 2 * M * (M + 1))) + 2 * (G ^ 2 * M), by positivity, fun ρ E E' h0 h1' hE hE' => ?_⟩
  obtain ⟨a1, a2, a3⟩ := key ρ E E' 1 0 h0 h1' hE hE' h1 h2
  obtain ⟨b1, b2, b3⟩ := key ρ E E' 0 1 h0 h1' hE hE' h2 h1
  have a1' := (norm_le_dat _ _).trans a1
  have a2' := (norm_le_dat _ _).trans a2
  have a3' := (norm_le_dat _ _).trans a3
  have b1' := (norm_deriv_le_dat _ _).trans b1
  have b2' := (norm_deriv_le_dat _ _).trans b2
  have b3' := (norm_deriv_le_dat _ _).trans b3
  have dd := fun ρ E => (fund_spec m n lam hs ρ E 0 1).1.1
  rw [deriv_sub' (dd _ _) (dd _ _) hp] at b1' b2'
  rw [deriv_sub' ((dd _ _).fun_sub (dd _ _)) ((dd _ _).fun_sub (dd _ _)) hp, deriv_sub' (dd _ _) (dd _ _) hp, deriv_sub' (dd _ _) (dd _ _) hp] at b3'
  have hc : 0 ≤ G * (G ^ 2 * M * (M + 1)) := by positivity
  have hc' : 0 ≤ G ^ 2 * M := by positivity
  have hEE := norm_nonneg (E - E')
  refine ⟨?_, ?_, ?_⟩
  · have e : TR m n lam hs ρ E - TR m n lam hs 0 E = (fund m n lam hs ρ E 1 0 (s + per) - fund m n lam hs 0 E 1 0 (s + per)) +
        (deriv (fund m n lam hs ρ E 0 1) (s + per) - deriv (fund m n lam hs 0 E 0 1) (s + per)) := by unfold TR; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add a1' b1').trans ?_)
    nlinarith [mul_nonneg hc h0]
  · have e : TR m n lam hs ρ E - TR m n lam hs ρ E' = (fund m n lam hs ρ E 1 0 (s + per) - fund m n lam hs ρ E' 1 0 (s + per)) +
        (deriv (fund m n lam hs ρ E 0 1) (s + per) - deriv (fund m n lam hs ρ E' 0 1) (s + per)) := by unfold TR; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add a2' b2').trans ?_)
    nlinarith [mul_nonneg hc hEE]
  · have e : TR m n lam hs ρ E - TR m n lam hs ρ E' - (TR m n lam hs 0 E - TR m n lam hs 0 E') =
        (fund m n lam hs ρ E 1 0 (s + per) - fund m n lam hs ρ E' 1 0 (s + per) - (fund m n lam hs 0 E 1 0 (s + per) - fund m n lam hs 0 E' 1 0 (s + per))) +
        (deriv (fund m n lam hs ρ E 0 1) (s + per) - deriv (fund m n lam hs ρ E' 0 1) (s + per) -
          (deriv (fund m n lam hs 0 E 0 1) (s + per) - deriv (fund m n lam hs 0 E' 0 1) (s + per))) := by unfold TR; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add a3' b3').trans ?_)
    nlinarith [mul_nonneg hc' (mul_nonneg h0 hEE)]

end PhaseRule.Connection
