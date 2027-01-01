/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): a solution of a forced equation with a multiplier is close to a multiple of
the exact solution with the same multiplier, and so are its mean and its end coefficient.
-/
import HearingSpins.ExpEnd

namespace HearingSpins.ExpSide

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

theorem fsol_sub {q h f f₁ : ℂ → ℂ} (hf : Sol q f) (hf₁ : FSol q h f₁) : FSol q (fun w => -h w) fun w => f w - f₁ w := by
  have e : (fun w => f w - f₁ w) = fun w => 1 * f w + (-1) * f₁ w := by ext w; ring
  rw [e]
  refine ⟨diff_comb hf.1 hf₁.1 1 (-1), fun w hw => ?_⟩
  rw [deriv2_comb hf.1 hf₁.1 1 (-1) hw, hf.2 w hw, hf₁.2 w hw]; ring

/-- The projection at the starting point. -/
theorem fproject {q h f g f₁ : ℂ → ℂ} {μ ν : ℂ} (hq : DifferentiableOn ℂ q RH) (hf : Sol q f) (hg : Sol q g) (hf₁ : FSol q h f₁) (hμ : HasMultiplier μ f)
    (hν : HasMultiplier ν g) (hμ₁ : HasMultiplier μ f₁) (hne : μ ≠ ν) {s : ℝ} (hs : 0 < s) (hf0 : (f s, deriv f s) ≠ 0) (hg0 : (g s, deriv g s) ≠ 0)
    {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A) (hqM : ∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖q w‖ ≤ M) (hh : ∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖h w‖ ≤ A) :
    ∃ a : ℂ, dat (fun w => a * f w - f₁ w) s ≤ 2 * Real.pi * Real.exp (2 * Real.pi * (1 + M)) * (A / ‖μ - ν‖) := by
  have hsm : (s : ℂ) ∈ RH := real_mem hs
  obtain ⟨y, hy, hy0, hy1⟩ := exists_sol hq hsm (f₁ s) (deriv f₁ s)
  obtain ⟨a, b, hab⟩ := ode_combination isOpen_RH convex_RH.isPreconnected hq hf.1 hg.1 hy.1 hf.2 hg.2 hy.2 hsm
    (wronskian_ne_zero hq hf hg hμ hν hne hsm hf0 hg0)
  have hab' : EqOn y (fun w => a * f w + b * g w) RH := hab
  have hsub : μ - ν ≠ 0 := sub_ne_zero.2 hne
  have e0 : f₁ s = a * f s + b * g s := by rw [← hy0]; exact hab _ hsm
  have e1 : deriv f₁ s = a * deriv f s + b * deriv g s := by rw [← hy1, deriv_eqOn hab' hsm, deriv_comb hf.1 hg.1 a b hsm]
  have e2 : y (s + per) = a * (μ * f s) + b * (ν * g s) := by
    rw [hab _ (per_mem hsm), ← hμ _ hsm, ← hν _ hsm]; rfl
  have e3 : deriv y (s + per) = a * (μ * deriv f s) + b * (ν * deriv g s) := by
    rw [deriv_eqOn hab' (per_mem hsm), deriv_comb hf.1 hg.1 a b (per_mem hsm), mult_deriv hμ hsm, mult_deriv hν hsm]
  have h1 := gron_path (fsol_sub hy hf₁) hsm (per_mem hsm) hM hA hqM (fun w hw => by rw [norm_neg]; exact hh w hw) (right_mem_segment ℝ _ _)
  have hz : dat (fun w => y w - f₁ w) s = 0 := by
    unfold dat
    rw [deriv_sub' hy.1 hf₁.1 hsm]; simp [hy0, hy1]
  rw [hz, zero_add, add_sub_cancel_left, norm_per] at h1
  have k0 := (norm_le_dat _ _).trans h1
  have k1 := (norm_deriv_le_dat _ _).trans h1
  rw [deriv_sub' hy.1 hf₁.1 (per_mem hsm), mult_deriv hμ₁ hsm] at k1
  have hm0 : f₁ (s + per) = μ * f₁ s := hμ₁ _ hsm
  simp only [hm0] at k0
  have hp : 0 < ‖μ - ν‖ := norm_pos_iff.2 hsub
  have fin : ∀ u v : ℂ, ‖u - μ * v‖ ≤ 2 * Real.pi * A * Real.exp (2 * Real.pi * (1 + M)) →
      ‖(u - ν * v) / (μ - ν) - v‖ ≤ 2 * Real.pi * Real.exp (2 * Real.pi * (1 + M)) * (A / ‖μ - ν‖) := by
    intro u v hu
    have : (u - ν * v) / (μ - ν) - v = (u - μ * v) / (μ - ν) := by field_simp; ring
    rw [this, norm_div, ← mul_div_assoc]
    gcongr
    linarith
  refine ⟨a, dat_le ?_ ?_⟩
  · have := fin _ _ k0
    have e : (y (s + per) - ν * f₁ s) / (μ - ν) = a * f s := by rw [e2, e0]; field_simp; ring
    rwa [e] at this
  · have := fin _ _ k1
    have e : (deriv y (s + per) - ν * deriv f₁ s) / (μ - ν) = a * deriv f s := by rw [e3, e1]; field_simp; ring
    rwa [e, ← deriv_smul, ← deriv_sub' (hf.smul a).1 hf₁.1 hsm] at this

/-- The size of the numbers `μ - μ⁻¹`. -/
theorem mu_diff_le {z : ℂ} {Z : ℝ} (hz : ‖z‖ ≤ Z) : ‖mu z - mu (-z)‖ ≤ 2 * Real.exp (Real.pi * Z) := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mu_le hz, norm_mu_le (z := -z) (Z := Z) (by rwa [norm_neg])]

theorem step {d l A K D θ X : ℝ} (hd : d ≤ K * θ) (hA : A ≤ D * θ) (hl : 0 ≤ l) (hX : 0 ≤ X) : (d + l * A) * X ≤ (K + l * D) * X * θ := by
  calc (d + l * A) * X ≤ (K * θ + l * (D * θ)) * X := by gcongr
    _ = _ := by ring

/-- **The forced side lemma.** -/
theorem forced_side {q : ℝ → ℂ → ℂ → ℂ} {Coef : (ℂ → ℂ) → ℂ → Prop} {End : (ℂ → ℂ) → ℝ → Prop} {Z Λ s x₁ C₁ M : ℝ} (hs : 0 < s) (hx₁ : 0 < x₁)
    (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) (hq : ∀ ρ E, 0 ≤ ρ → ρ ≤ 1 → DifferentiableOn ℂ (q ρ E) RH)
    (hqM : ∀ ρ E, 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ → ∀ w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) x₁, ‖q ρ E w‖ ≤ M)
    (hneg : ∀ h A, End h A → End (fun w => -h w) A)
    (hex : ∀ ρ E f, 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ → Sol (q ρ E) f → ∃ β, Coef f β)
    (hsub : ∀ f f₁ a β β₁ β', Coef f β → Coef f₁ β₁ → Coef (fun w => a * f w - f₁ w) β' → β' = a * β - β₁)
    (hend : ∀ ρ E h u A, 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ → 0 ≤ A → FSol (q ρ E) h u → End h A → ∃ β, Coef u β ∧ ‖β‖ ≤ C₁ * (dat u x₁ + A)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (E z : ℂ) (f g f₁ h : ℂ → ℂ) (A : ℝ) (β₁ : ℂ), 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ → ‖z‖ ≤ Z → Sol (q ρ E) f → Sol (q ρ E) g →
      FSol (q ρ E) h f₁ → HasMultiplier (mu z) f → HasMultiplier (mu (-z)) g → HasMultiplier (mu z) f₁ → mu z ≠ mu (-z) → (f s, deriv f s) ≠ 0 →
      (g s, deriv g s) ≠ 0 → 0 ≤ A → (∀ w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) x₁, ‖h w‖ ≤ A) → End h A → Coef f₁ β₁ →
      ∃ a β : ℂ, Coef f β ∧ ‖a * β - β₁‖ ≤ C * (A / ‖mu z - mu (-z)‖) ∧ ‖a * mean z f s - mean z f₁ s‖ ≤ C * (A / ‖mu z - mu (-z)‖) := by
  have hπ := Real.pi_pos
  have hsm : (s : ℂ) ∈ RH := real_mem hs
  set K := 2 * Real.pi * Real.exp (2 * Real.pi * (1 + M)) with hK
  set D := 2 * Real.exp (Real.pi * Z) with hD
  set l := ‖(x₁ : ℂ) - s‖ with hl
  have hl0 : 0 ≤ l := norm_nonneg _
  set W := s + 2 * Real.pi with hW
  have hK0 : 0 < K := by positivity
  have hD0 : 0 < D := by positivity
  set P := (K + 2 * Real.pi * D) * Real.exp (2 * Real.pi * (1 + M)) with hP
  set P' := (K + l * D) * Real.exp (l * (1 + M)) with hP'
  refine ⟨C₁ * (P' + D) + Real.exp (|Z| / 2 * W) * P, by positivity, ?_⟩
  intro ρ E z f g f₁ h A β₁ h0 h1 hE hz hf hg hf₁ hμ hν hμ₁ hne hf0 hg0 hA hh hhe hβ₁
  obtain ⟨a, ha⟩ := fproject (hq ρ E h0 h1) hf hg hf₁ hμ hν hμ₁ hne hs hf0 hg0 hM hA (fun w hw => hqM ρ E h0 h1 hE w (Or.inl hw)) fun w hw => hh w (Or.inl hw)
  have hp : 0 < ‖mu z - mu (-z)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set θ := A / ‖mu z - mu (-z)‖ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hAθ : A ≤ D * θ := by
    have h2 : A = ‖mu z - mu (-z)‖ * θ := by rw [hθ]; field_simp
    conv_lhs => rw [h2]
    gcongr
    exact mu_diff_le hz
  rw [← hK] at ha
  have hF := fsol_sub (hf.smul a) hf₁
  have hh' : ∀ w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) x₁, ‖-h w‖ ≤ A := fun w hw => by rw [norm_neg]; exact hh w hw
  obtain ⟨β, hβ⟩ := hex ρ E f h0 h1 hE hf
  obtain ⟨β', hb1, hb2⟩ := hend ρ E _ _ A h0 h1 hE hA hF (hneg _ _ hhe)
  refine ⟨a, β, hβ, ?_, ?_⟩
  · rw [← hsub _ _ _ _ _ _ hβ hβ₁ hb1]
    have h2 := gron_path hF hsm (real_mem hx₁) hM hA (fun w hw => hqM ρ E h0 h1 hE w (Or.inr hw)) (fun w hw => hh' w (Or.inr hw)) (right_mem_segment ℝ _ _)
    rw [← hl] at h2
    have h3 : dat (fun w => a * f w - f₁ w) x₁ ≤ P' * θ := h2.trans (step ha hAθ hl0 (Real.exp_pos _).le)
    have h4 : 0 ≤ Real.exp (|Z| / 2 * W) * P * θ := by positivity
    calc _ ≤ C₁ * (P' * θ + D * θ) := hb2.trans (by gcongr)
      _ ≤ _ := by linarith
  · rw [← mean_smul]
    have h5 := mean_sub_le (z := z) (z₀ := z) (hf.smul a).1 hf₁.1 hs (r := Real.exp (|Z| / 2 * W) * (P * θ)) fun t ht => by
      have h2 := gron_path hF hsm (per_mem hsm) hM hA (fun w hw => hqM ρ E h0 h1 hE w (Or.inl hw)) (fun w hw => hh' w (Or.inl hw)) (pt_seg ht)
      rw [add_sub_cancel_left, norm_per] at h2
      have h3 : dat (fun w => a * f w - f₁ w) (pt s t) ≤ P * θ := h2.trans (step ha hAθ (by positivity) (Real.exp_pos _).le)
      rw [← mul_sub, norm_mul]
      have hpt : ‖pt s t‖ ≤ W := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.1]
        linarith [ht.2]
      have h6 : ‖exp (-(z / 2) * pt s t)‖ ≤ Real.exp (|Z| / 2 * W) := by
        refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
        rw [norm_mul, norm_neg, norm_div, Complex.norm_two]
        have := hz.trans (le_abs_self Z)
        gcongr
      exact mul_le_mul h6 ((norm_le_dat (fun w => a * f w - f₁ w) _).trans h3) (norm_nonneg _) (Real.exp_pos _).le
    refine h5.trans ?_
    have : 0 ≤ C₁ * (P' + D) * θ := by positivity
    linarith

end HearingSpins.ExpSide
