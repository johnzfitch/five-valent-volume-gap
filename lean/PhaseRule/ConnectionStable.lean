/-
Tools for `connection`: the two sides in one form. For a solution `f` with the multiplier `e^{πiz}` a multiple of `f` has almost the same mean and
the same coefficient (at the corner, or at infinity) as a solution `f₀` with the multiplier `e^{πiz₀}` for nearby parameters.
-/
import PhaseRule.ConnectionCoeff

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- The size of the error. -/
noncomputable def err (ρ ρ₀ : ℝ) (E E₀ z z₀ : ℂ) (f₀ : ℂ → ℂ) (s : ℝ) : ℝ :=
  (|ρ - ρ₀| + ‖E - E₀‖ + ‖z - z₀‖) * dat f₀ s / ‖mu z - mu (-z)‖

/-- The stability of a coefficient `Coef` for the equations `f'' = q ρ E f`. -/
def SideBound (q : ℝ → ℂ → ℂ → ℂ) (Coef : (ℂ → ℂ) → ℂ → Prop) (Z Λ s C : ℝ) : Prop :=
  ∀ (ρ ρ₀ : ℝ) (E E₀ z z₀ : ℂ) (f g f₀ : ℂ → ℂ), 0 ≤ ρ → ρ ≤ 1 → 0 ≤ ρ₀ → ρ₀ ≤ 1 → ‖E‖ ≤ Λ → ‖E₀‖ ≤ Λ → ‖z‖ ≤ Z → ‖z₀‖ ≤ Z →
    Sol (q ρ E) f → Sol (q ρ E) g → Sol (q ρ₀ E₀) f₀ → HasMultiplier (mu z) f → HasMultiplier (mu (-z)) g → HasMultiplier (mu z₀) f₀ →
    mu z ≠ mu (-z) → (f s, deriv f s) ≠ 0 → (g s, deriv g s) ≠ 0 →
    ∃ a β β₀ : ℂ, Coef f β ∧ Coef f₀ β₀ ∧ ‖a * β - β₀‖ ≤ C * err ρ ρ₀ E E₀ z z₀ f₀ s ∧ ‖a * mean z f s - mean z₀ f₀ s‖ ≤ C * err ρ ρ₀ E E₀ z z₀ f₀ s

/-- From a stability statement for the data at a point `x₁`. -/
theorem sideBound_of {q : ℝ → ℂ → ℂ → ℂ} {Coef : (ℂ → ℂ) → ℂ → Prop} (hsm : ∀ f a β, Coef f β → Coef (fun w => a * f w) (a * β))
    (hun : ∀ f β β', Coef f β → Coef f β' → β = β') {Z Λ s : ℝ} (hs : 0 < s) (hq : ∀ ρ E, 0 ≤ ρ → ρ ≤ 1 → DifferentiableOn ℂ (q ρ E) RH) {x₁ C₁ C₂ : ℝ}
    (hx₁ : 0 < x₁) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hq1 : ∀ ρ E, 0 ≤ ρ → ρ ≤ 1 → ‖E‖ ≤ Λ → ∀ w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) x₁, ‖q ρ E w‖ ≤ C₂)
    (hq2 : ∀ ρ E ρ₀ E₀, 0 ≤ ρ → ρ ≤ 1 → 0 ≤ ρ₀ → ρ₀ ≤ 1 → ‖E‖ ≤ Λ → ‖E₀‖ ≤ Λ → ∀ w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) x₁,
      ‖q ρ E w - q ρ₀ E₀ w‖ ≤ C₂ * (|ρ - ρ₀| + ‖E - E₀‖))
    (hst : ∀ (ρ ρ₀ : ℝ) (E E₀ : ℂ) (f g : ℂ → ℂ), 0 ≤ ρ → ρ ≤ 1 → 0 ≤ ρ₀ → ρ₀ ≤ 1 → ‖E‖ ≤ Λ → ‖E₀‖ ≤ Λ → Sol (q ρ E) f → Sol (q ρ₀ E₀) g →
      ∃ β β₀ : ℂ, Coef f β ∧ Coef g β₀ ∧ ‖β - β₀‖ ≤ C₁ * (dat (fun w => f w - g w) x₁ + (|ρ - ρ₀| + ‖E - E₀‖) * dat g x₁)) :
    ∃ C : ℝ, 0 ≤ C ∧ SideBound q Coef Z Λ s C := by
  obtain ⟨C, hC, hside⟩ := side hs Z hC₂
  set l := ‖(x₁ : ℂ) - s‖ with hl
  have hl0 : 0 ≤ l := norm_nonneg _
  set G := gc l C₂ with hG
  have hG1 : 1 ≤ G := one_le_gc hl0 hC₂
  set D := 2 * Real.exp (Real.pi * Z)
  have hD : 0 < D := by positivity
  set C' := C * (C₂ + 1) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨C' + C₁ * (G ^ 2 * (C' + C₂ * D) + D * G), by positivity, ?_⟩
  intro ρ ρ₀ E E₀ z z₀ f g f₀ h0 h1 h0' h1' hE hE₀ hz hz₀ hf hg hf₀ hμ hν hμ₀ hne hfs hgs
  have hsm' : (s : ℂ) ∈ RH := real_mem hs
  have hxm : (x₁ : ℂ) ∈ RH := real_mem hx₁
  set δ₁ := |ρ - ρ₀| + ‖E - E₀‖ with hδ₁
  have hδ₁0 : 0 ≤ δ₁ := by positivity
  set δ := δ₁ + ‖z - z₀‖ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδδ : δ₁ ≤ δ := by linarith [norm_nonneg (z - z₀)]
  set A := dat f₀ s with hA
  have hA0 : 0 ≤ A := dat_nonneg _ _
  have hp : 0 < ‖mu z - mu (-z)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have herr : err ρ ρ₀ E E₀ z z₀ f₀ s = δ * A / ‖mu z - mu (-z)‖ := rfl
  set θ := err ρ ρ₀ E E₀ z z₀ f₀ s
  have hθ0 : 0 ≤ θ := by rw [herr]; positivity
  have hden : δ * A ≤ D * θ := by
    have h2 : ‖mu z - mu (-z)‖ ≤ D := by
      refine (norm_sub_le _ _).trans ?_
      have : D = 2 * Real.exp (Real.pi * Z) := rfl
      linarith [norm_mu_le hz, norm_mu_le (z := -z) (Z := Z) (by rwa [norm_neg])]
    have h3 : δ * A = ‖mu z - mu (-z)‖ * θ := by rw [herr]; field_simp
    rw [h3]; gcongr
  obtain ⟨a, ha1, ha2⟩ := hside (q ρ E) (q ρ₀ E₀) f g f₀ z z₀ ((C₂ + 1) * δ) hz hz₀ (by nlinarith [norm_nonneg (z - z₀), mul_nonneg hC₂ hδ0]) (hq ρ E h0 h1) hf hg hf₀ hμ hν hμ₀ hne hfs hgs
    (fun w hw => hq1 ρ E h0 h1 hE w (Or.inl hw)) (fun w hw => hq1 ρ₀ E₀ h0' h1' hE₀ w (Or.inl hw))
    (fun w hw => (hq2 ρ E ρ₀ E₀ h0 h1 h0' h1' hE hE₀ w (Or.inl hw)).trans (by
      have : C₂ * δ₁ ≤ C₂ * δ := by gcongr
      nlinarith))
  have e1 : C * ((C₂ + 1) * δ * dat f₀ s / ‖mu z - mu (-z)‖) = C' * θ := by rw [herr, hC']; ring
  rw [e1] at ha1 ha2
  have h2 := sol_diff (hf.smul a) hf₀ hsm' hxm hC₂ (δ := C₂ * δ₁) (by positivity) (fun w hw => hq1 ρ E h0 h1 hE w (Or.inr hw))
    (fun w hw => hq1 ρ₀ E₀ h0' h1' hE₀ w (Or.inr hw)) (fun w hw => hq2 ρ E ρ₀ E₀ h0 h1 h0' h1' hE hE₀ w (Or.inr hw)) (right_mem_segment ℝ _ _)
  have h3 := sol_bound hf₀ hsm' hxm hC₂ (fun w hw => hq1 ρ₀ E₀ h0' h1' hE₀ w (Or.inr hw)) (right_mem_segment ℝ _ _)
  rw [← hl, ← hG] at h2 h3
  obtain ⟨β', β₀, hb1, hb2, hb3⟩ := hst ρ ρ₀ E E₀ (fun w => a * f w) f₀ h0 h1 h0' h1' hE hE₀ (hf.smul a) hf₀
  obtain ⟨β, -, hb4, -, -⟩ := hst ρ ρ₀ E E₀ f f₀ h0 h1 h0' h1' hE hE₀ hf hf₀
  have hb5 := hun _ _ _ hb1 (hsm f a β hb4)
  rw [hb5] at hb3
  have hδA : δ₁ * A ≤ D * θ := le_trans (by gcongr) hden
  refine ⟨a, β, β₀, hb4, hb2, hb3.trans ?_, ha2.trans ?_⟩
  · have k1 : dat (fun w => a * f w - f₀ w) x₁ ≤ G ^ 2 * (C' + C₂ * D) * θ := by
      refine h2.trans ?_
      rw [mul_assoc (G ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc dat (fun w => a * f w - f₀ w) s + C₂ * δ₁ * dat f₀ s ≤ C' * θ + C₂ * (δ₁ * A) := by rw [mul_assoc C₂]; gcongr
        _ ≤ C' * θ + C₂ * (D * θ) := by gcongr
        _ = _ := by ring
    have k2 : δ₁ * dat f₀ x₁ ≤ D * G * θ := by
      calc δ₁ * dat f₀ x₁ ≤ δ₁ * (G * A) := by gcongr
        _ = G * (δ₁ * A) := by ring
        _ ≤ G * (D * θ) := by gcongr
        _ = _ := by ring
    calc C₁ * (dat (fun w => a * f w - f₀ w) x₁ + δ₁ * dat f₀ x₁) ≤ C₁ * (G ^ 2 * (C' + C₂ * D) * θ + D * G * θ) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ C' * θ := by positivity
        rw [add_mul C']
        nlinarith
  · have : 0 ≤ C₁ * (G ^ 2 * (C' + C₂ * D) + D * G) * θ := by positivity
    rw [add_mul]; linarith

theorem singular_unique {m : ℕ} {f : ℂ → ℂ} {β β' : ℂ} (h : SingularAt m f β) (h' : SingularAt m f β') : β = β' := tendsto_nhds_unique h h'

theorem singular_smul {m : ℕ} {f : ℂ → ℂ} (a : ℂ) {β : ℂ} (h : SingularAt m f β) : SingularAt m (fun w => a * f w) (a * β) := by
  refine (Tendsto.const_mul a h).congr fun x => ?_
  rw [mul_div_assoc]

theorem grows_unique {lam ρ : ℝ} {f : ℂ → ℂ} {β β' : ℂ} (h : GrowsLike lam ρ f β) (h' : GrowsLike lam ρ f β') : β = β' := tendsto_nhds_unique h h'

theorem grows_smul {lam ρ : ℝ} {f : ℂ → ℂ} (a : ℂ) {β : ℂ} (h : GrowsLike lam ρ f β) : GrowsLike lam ρ (fun w => a * f w) (a * β) :=
  (Tendsto.const_mul a h).congr fun _ => (mul_div_assoc _ _ _).symm

theorem isCompact_seg (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

/-- Stability on the left. -/
theorem left_side (m : ℕ) (n lam Z Λ : ℝ) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 ≤ C ∧ SideBound (qL m n lam) (SingularAt m) Z Λ s C := by
  obtain ⟨M, hM, hrest⟩ := qL_rest m n lam Λ
  obtain ⟨x₁, C₁, hx, hx1, hC₁, hst⟩ := left_stable m hM
  have hsm : (s : ℂ) ∈ RH := real_mem hs
  obtain ⟨C₂, hC₂, hK⟩ := qL_compact m n lam Λ ((isCompact_seg (s : ℂ) (s + per)).union (isCompact_seg (s : ℂ) x₁))
    (union_subset (convex_RH.segment_subset hsm (per_mem hsm)) (convex_RH.segment_subset hsm (real_mem hx)))
  refine sideBound_of (C₁ := C₁ * (M + 1)) (fun f a β h => singular_smul a h) (fun f β β' h h' => singular_unique h h') hs (fun ρ E _ _ => qL_diff m n lam ρ E) hx (by positivity) hC₂
    (fun ρ E h0 h1 hE => (hK ρ E h0 h1 hE).1) (fun ρ E ρ₀ E₀ h0 h1 h0' h1' hE _ => (hK ρ E h0 h1 hE).2 ρ₀ E₀ h0' h1') ?_
  intro ρ ρ₀ E E₀ f g h0 h1 h0' h1' hE hE₀ hf hg
  obtain ⟨β, β₀, hb, hb', hb3⟩ := hst _ _ f g (M * (|ρ - ρ₀| + ‖E - E₀‖)) (by positivity) (hrest ρ E h0 h1 hE).1 (hrest ρ₀ E₀ h0' h1' hE₀).1
    ((hrest ρ E h0 h1 hE).2 ρ₀ E₀ h0' h1') hf hg
  refine ⟨β, β₀, hb, hb', hb3.trans ?_⟩
  have k1 := dat_nonneg (fun w => f w - g w) x₁
  have k2 := dat_nonneg g x₁
  rw [mul_assoc C₁]
  refine mul_le_mul_of_nonneg_left ?_ hC₁
  have : 0 ≤ (|ρ - ρ₀| + ‖E - E₀‖) * dat g x₁ := by positivity
  nlinarith

/-- Stability on the right. -/
theorem right_side (m n lam Z Λ : ℝ) : ∃ s C : ℝ, 1 ≤ s ∧ 0 ≤ C ∧ SideBound (qR m n lam) (GrowsLike lam 1) Z Λ s C := by
  obtain ⟨M, hM, hrest⟩ := qR_bounds m n lam Λ
  obtain ⟨s, C₁, hs1, hC₁, hst⟩ := right_stable lam hM
  have hs : 0 < s := by linarith
  have hX := Real.exp_pos s
  have hre : ∀ w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) s, w.re = s := by
    intro w hw
    rw [segment_same, segment_eq_image'] at hw
    rcases hw with ⟨t, -, rfl⟩ | hw
    · simp [per_re]
    · rw [mem_singleton_iff.1 hw, ofReal_re]
  have hexp : ∀ w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) s, ‖exp w‖ = Real.exp s := fun w hw => by rw [norm_exp, hre w hw]
  obtain ⟨C, hC, h⟩ := sideBound_of (q := qR m n lam) (Coef := GrowsLike lam 1) (Z := Z) (Λ := Λ) (C₁ := C₁ * (M + 1)) (C₂ := M + Real.exp s ^ 2 + |lam| * Real.exp s)
    (fun f a β h => grows_smul a h) (fun f β β' h h' => grows_unique h h') hs (fun ρ E h0 h1 => qR_diff m n lam h0 h1 E) hs (by positivity) (by positivity)
    (fun ρ E h0 h1 hE w hw => by
      have := (hrest ρ E h0 h1 hE).2.1 w (by rw [hre w hw]; exact hs1)
      rwa [hexp w hw] at this)
    (fun ρ E ρ₀ E₀ h0 h1 h0' h1' hE _ w hw => by
      refine ((hrest ρ E h0 h1 hE).2.2 ρ₀ E₀ h0' h1' w (by rw [hre w hw]; exact hs1)).trans ?_
      gcongr
      have : 0 ≤ |lam| * Real.exp s := by positivity
      nlinarith [sq_nonneg (Real.exp s)])
    (fun ρ ρ₀ E E₀ f g h0 h1 h0' h1' hE hE₀ hf hg => by
      obtain ⟨β, β₀, hb, hb', hb3⟩ := hst _ _ f g (M * (|ρ - ρ₀| + ‖E - E₀‖)) (by positivity) (hrest ρ E h0 h1 hE).1 (hrest ρ₀ E₀ h0' h1' hE₀).1
        (fun x hx => (hrest ρ E h0 h1 hE).2.2 ρ₀ E₀ h0' h1' x (by simpa using hx)) hf hg
      refine ⟨β, β₀, hb, hb', hb3.trans ?_⟩
      have k1 := dat_nonneg (fun w => f w - g w) s
      have k2 := dat_nonneg g s
      rw [mul_assoc C₁]
      refine mul_le_mul_of_nonneg_left ?_ hC₁
      have : 0 ≤ (|ρ - ρ₀| + ‖E - E₀‖) * dat g s := by positivity
      nlinarith)
  exact ⟨s, C, hs1, hC, h⟩

end PhaseRule.Connection
