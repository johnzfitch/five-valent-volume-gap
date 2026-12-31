/-
"Square-root growth on the half-step family", Section 3: the mixed derivative of a `C²` function and the mixed
difference over a rectangle.
-/
import SquareRootGrowth.Defs

namespace SquareRootGrowth.Trial

open Set Filter Topology

/-- `F_t`. -/
noncomputable def trialT (F : ℝ × ℝ → ℝ) (s t : ℝ) : ℝ := deriv (fun t' => F (s, t')) t
/-- `F_{st}`. -/
noncomputable def trialST (F : ℝ × ℝ → ℝ) (s t : ℝ) : ℝ := deriv (fun s' => trialT F s' t) s

lemma stripOp_eq (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : stripOp c F p = 2 * trialST F p.1 p.2 +
    Real.sinh p.1 * Real.sin p.2 / 2 *
      (c ^ 2 + c ^ 4 * Real.cosh p.1 * Real.cos p.2 + 1 / (Real.cosh p.1 - Real.cos p.2) ^ 2) * F p := rfl

section
variable {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F)
include hF

lemma trialT_fderiv : (fun p : ℝ × ℝ => trialT F p.1 p.2) = fun p => fderiv ℝ F p (0, 1) := by
  funext p
  have h1 : HasFDerivAt F (fderiv ℝ F (p.1, p.2)) (p.1, p.2) :=
    ((hF.differentiable (by norm_num)) _).hasFDerivAt
  have h2 : HasDerivAt (fun t' : ℝ => (p.1, t')) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (h1.comp_hasDerivAt p.2 h2).deriv

lemma trialT_hasDerivAt (s t : ℝ) : HasDerivAt (fun t' => F (s, t')) (trialT F s t) t := by
  have h : DifferentiableAt ℝ (fun t' => F (s, t')) t :=
    ((hF.differentiable (by norm_num)) (s, t)).comp t (by fun_prop)
  exact h.hasDerivAt

lemma trialT_contDiff : ContDiff ℝ 1 fun p : ℝ × ℝ => trialT F p.1 p.2 := by
  rw [trialT_fderiv hF]
  exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma trialST_hasDerivAt (s t : ℝ) : HasDerivAt (fun s' => trialT F s' t) (trialST F s t) s := by
  have h1 : DifferentiableAt ℝ (fun s' : ℝ => (s', t)) s := by fun_prop
  have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => trialT F p.1 p.2) (s, t) :=
    ((trialT_contDiff hF).differentiable (by norm_num)) (s, t)
  have h : DifferentiableAt ℝ (fun s' => trialT F s' t) s :=
    DifferentiableAt.comp (g := fun p : ℝ × ℝ => trialT F p.1 p.2) (f := fun s' : ℝ => (s', t)) s h2 h1
  exact h.hasDerivAt

lemma trialST_continuous : Continuous fun p : ℝ × ℝ => trialST F p.1 p.2 := by
  have e : (fun p : ℝ × ℝ => trialST F p.1 p.2) =
      fun p => fderiv ℝ (fun p : ℝ × ℝ => trialT F p.1 p.2) p (1, 0) := by
    funext p
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => trialT F p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => trialT F p.1 p.2) (p.1, p.2)) (p.1, p.2) :=
      (((trialT_contDiff hF).differentiable (by norm_num)) _).hasFDerivAt
    have h2 : HasDerivAt (fun s' : ℝ => (s', p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (h1.comp_hasDerivAt p.1 h2).deriv
  rw [e]
  exact ((trialT_contDiff hF).continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- The mean value theorem for the mixed difference. -/
lemma mixed_mvt {s₀ s₁ t₀ t₁ : ℝ} (hs : s₀ < s₁) (ht : t₀ < t₁) : ∃ ξ ∈ Ioo s₀ s₁, ∃ η ∈ Ioo t₀ t₁,
    F (s₁, t₁) - F (s₁, t₀) - F (s₀, t₁) + F (s₀, t₀) = trialST F ξ η * ((s₁ - s₀) * (t₁ - t₀)) := by
  have h1 : ∀ x, HasDerivAt (fun t => F (s₁, t) - F (s₀, t)) (trialT F s₁ x - trialT F s₀ x) x := fun x =>
    (trialT_hasDerivAt hF s₁ x).sub (trialT_hasDerivAt hF s₀ x)
  obtain ⟨η, hη, e1⟩ := exists_hasDerivAt_eq_slope (fun t => F (s₁, t) - F (s₀, t))
    (fun x => trialT F s₁ x - trialT F s₀ x) ht (fun x _ => (h1 x).continuousAt.continuousWithinAt) fun x _ => h1 x
  obtain ⟨ξ, hξ, e2⟩ := exists_hasDerivAt_eq_slope (fun s => trialT F s η) (fun x => trialST F x η) hs
    (fun x _ => (trialST_hasDerivAt hF x η).continuousAt.continuousWithinAt) fun x _ => trialST_hasDerivAt hF x η
  refine ⟨ξ, hξ, η, hη, ?_⟩
  have h3 : s₁ - s₀ ≠ 0 := (sub_pos.2 hs).ne'
  have h4 : t₁ - t₀ ≠ 0 := (sub_pos.2 ht).ne'
  rw [eq_div_iff h4] at e1
  rw [eq_div_iff h3] at e2
  linear_combination -e1 - (t₁ - t₀) * e2

end

/-- The two traces give `|F| ≤ M s t`. -/
lemma corner_le {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (h0 : ∀ t, 0 ≤ t → t ≤ Real.pi → F (0, t) = 0)
    (h1 : ∀ s, 0 ≤ s → F (s, 0) = 0) {X M : ℝ}
    (hM : ∀ s t, 0 ≤ s → s ≤ X → 0 ≤ t → t ≤ Real.pi → |trialST F s t| ≤ M) {s t : ℝ} (hs : 0 ≤ s) (hsX : s ≤ X)
    (ht : 0 ≤ t) (hpi : t ≤ Real.pi) : |F (s, t)| ≤ M * (s * t) := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp [h0 t ht hpi]
  rcases ht.eq_or_lt with rfl | ht'
  · simp [h1 s hs]
  obtain ⟨ξ, hξ, η, hη, e⟩ := mixed_mvt hF hs' ht'
  rw [h1 s hs, h0 t ht hpi, h0 0 le_rfl Real.pi_pos.le, sub_zero, sub_zero, add_zero, sub_zero, sub_zero] at e
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg hs ht)]
  exact mul_le_mul_of_nonneg_right (hM ξ η hξ.1.le (hξ.2.le.trans hsX) hη.1.le (hη.2.le.trans hpi)) (by positivity)

end SquareRootGrowth.Trial
