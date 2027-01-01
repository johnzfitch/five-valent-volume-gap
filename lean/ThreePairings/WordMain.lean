/-
"The Three Pairings on One State", the end of the proof of Theorem 1.1: from the uniform law of the pairs 23 and 34 to all ordered products
(`of_uniform`), and the frozen statement `one_variable` from the uniform law on its eigenvectors (`one_variable_of`).
-/
import ThreePairings.WordDiag

namespace ThreePairings.Word

open Matrix VolumeGap ConservedQuantity Set Filter Topology MeasureTheory

variable {S : ℕ} {d : Fin 4 → ℕ} {V : (b : ℕ) → Set (Sp (spins S d b))}

/-- The theorem for the half lines of every observable. -/
theorem base_all (h : UniformOn S d V) : ∀ k : Fin 6, Base V k
  | 0 => base_zero
  | 1 => base_one h
  | 2 => Base.transfer h (k := 0) (k' := 2) (Or.inl ⟨rfl, rfl⟩) (funext fun _ => rfl) base_zero
  | 3 => Base.transfer h (k := 1) (k' := 3) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (funext fun _ => rfl) (base_one h)
  | 4 => base_four h
  | 5 => Base.transfer h (k := 4) (k' := 5) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) (funext fun _ => rfl) (base_four h)

/-- The part of `[0, 1]` below `c` as an integral. -/
lemma integral_le (c : ℝ) : ∫ t in (0 : ℝ)..1, le c t = (clip c : ℂ) := by
  have h0 : ∀ u v : ℝ, IntervalIntegrable (le c) volume u v := fun u v => by
    rw [intervalIntegrable_iff]
    refine Measure.integrableOn_of_bounded (M := 1) (by simp) (le_meas c).aestronglyMeasurable (Eventually.of_forall fun t => norm_le_le c t)
  have hc : 0 ≤ clip c ∧ clip c ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (h0 0 (clip c)) (h0 (clip c) 1)]
  have h1 : ∫ t in (0 : ℝ)..clip c, le c t = ∫ t in (0 : ℝ)..clip c, (1 : ℂ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hc.1] at ht
    refine le_of_le (ht.2.trans ?_)
    have h2 : 0 < clip c := ht.1.trans_le ht.2
    unfold clip at h2 ⊢
    rcases max_cases 0 (min c 1) with h3 | h3
    · rw [h3.1] at h2; exact absurd h2 (lt_irrefl _)
    · rw [h3.1]; exact min_le_left _ _
  have h2 : ∫ t in clip c..1, le c t = ∫ t in clip c..1, (0 : ℂ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hc.2] at ht
    refine le_of_lt ?_
    by_contra h3
    rw [not_lt] at h3
    exact absurd ht.1 (not_lt.2 ((le_min h3 ht.2).trans (le_max_right _ _)))
  rw [h1, h2]; simp

/-- The expectation of `g(X₂₃)` tends to the mean of `g`. -/
theorem Good.mean (h : UniformOn S d V) {g : ℝ → ℂ} (hg : Good V g) :
    Small V fun b ψ => ‖inner ℂ ψ (G S d b 0 g ψ) - ∫ t in (0 : ℝ)..1, g t‖ := by
  have hstep : ∀ σ ∈ Step, Small V fun b ψ => ‖inner ℂ ψ (G S d b 0 σ ψ) - ∫ t in (0 : ℝ)..1, σ t‖ := by
    intro σ hσ
    induction hσ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      intro ε hε
      filter_upwards [mass h (k := 0) (by simp) c hε] with b hb ψ hψ
      rw [G_sq_le, integral_le, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hb ψ hψ
    | zero =>
      refine small_zero.mono (Eventually.of_forall fun b ψ _ => le_of_eq ?_)
      have := G_smul (S := S) (d := d) b 0 0 0 ψ
      rw [zero_smul, zero_smul] at this
      rw [this]; simp
    | add x y hx' hy' hx hy =>
      refine (hx.add hy).mono (Eventually.of_forall fun b ψ _ => ?_)
      have e : ∫ t in (0 : ℝ)..1, (x + y) t = (∫ t in (0 : ℝ)..1, x t) + ∫ t in (0 : ℝ)..1, y t :=
        intervalIntegral.integral_add (step_integrable hx') (step_integrable hy')
      rw [e, G_add, inner_add_right, add_sub_add_comm]
      exact norm_add_le _ _
    | smul c x _ hx =>
      refine (hx.const_mul (norm_nonneg c)).mono (Eventually.of_forall fun b ψ _ => ?_)
      have e : ∫ t in (0 : ℝ)..1, (c • x) t = c * ∫ t in (0 : ℝ)..1, x t := intervalIntegral.integral_const_mul c x
      rw [e, G_smul, inner_smul_right, ← mul_sub, norm_mul]
  refine Small.approx fun ε hε => ?_
  obtain ⟨σ, hσ, h1, h2⟩ := hg.app (ε / 2) (half_pos hε)
  refine ⟨_, hstep σ hσ, ?_⟩
  filter_upwards [h1] with b h3 ψ hψ
  have e1 : G S d b 0 g ψ = G S d b 0 (g - σ) ψ + G S d b 0 σ ψ := by rw [← G_add, sub_add_cancel]
  have e2 : ∫ t in (0 : ℝ)..1, g t = (∫ t in (0 : ℝ)..1, (g t - σ t)) + ∫ t in (0 : ℝ)..1, σ t := by
    rw [intervalIntegral.integral_sub hg.integrable (step_integrable hσ), sub_add_cancel]
  have h4 : ‖inner ℂ ψ (G S d b 0 (g - σ) ψ)‖ ≤ ε / 2 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(h.inv b ψ hψ).2, one_mul]; exact h3 ψ hψ
  have h5 : ‖∫ t in (0 : ℝ)..1, (g t - σ t)‖ ≤ ε / 2 := (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans h2
  rw [e1, e2, inner_add_right, add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (inner ℂ ψ (G S d b 0 (g - σ) ψ)) (∫ t in (0 : ℝ)..1, (g t - σ t))
  linarith

/-- **All ordered products from the uniform law of the pairs 23 and 34**: both conclusions of Theorem 1.1, uniformly on `V b`. -/
theorem of_uniform (h : UniformOn S d V) {w : List (Fin 6 × (ℝ → ℂ))} (hw : Allowed w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ ∈ V b,
      ‖toEuclideanLin (word (spins S d b) (bigM d b) w - lawOp (spins S d b) (bigM d b) w) ψ‖ < ε ∧
        ‖inner ℂ ψ (toEuclideanLin (word (spins S d b) (bigM d b) w) ψ) - ∫ t in (0 : ℝ)..1, wordLaw w t‖ < ε := by
  have hf := factor_word h (base_all h) hw
  filter_upwards [hf.rel 2 (ε / 4) (by positivity), hf.good.mean h (ε / 4) (by positivity), fine_ev S d] with b h1 h2 hb ψ hψ
  have h3 := h1 ψ hψ
  have h4 := h2 ψ hψ
  have e1 : G S d b 0 (le 2) ψ = ψ := by
    rw [hb.congr (g := 1) (fun t ht => le_of_le ht.2) ψ, G_one]
  have e2 : G S d b 0 (fun t => wordLaw w t * le 2 t) ψ = G S d b 0 (wordLaw w) ψ := hb.congr (fun t ht => by rw [le_of_le ht.2, mul_one]) ψ
  rw [e1, e2] at h3
  have e3 : toEuclideanLin (lawOp (spins S d b) (bigM d b) w) ψ = G S d b 0 (wordLaw w) ψ := rfl
  constructor
  · rw [act_sub, e3]; linarith
  · set x := toEuclideanLin (word (spins S d b) (bigM d b) w) ψ
    have h5 : ‖inner ℂ ψ (x - G S d b 0 (wordLaw w) ψ)‖ ≤ ε / 4 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [(h.inv b ψ hψ).2, one_mul]; exact h3
    have e4 : inner ℂ ψ x - ∫ t in (0 : ℝ)..1, wordLaw w t = inner ℂ ψ (x - G S d b 0 (wordLaw w) ψ) +
        (inner ℂ ψ (G S d b 0 (wordLaw w) ψ) - ∫ t in (0 : ℝ)..1, wordLaw w t) := by rw [inner_sub_right]; ring
    rw [e4]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    linarith

/-- The unit eigenvectors of `8T` at the positive level with the index `i` and at its negative. -/
def levelSet (S : ℕ) (d : Fin 4 → ℕ) (i b : ℕ) : Set (Sp (spins S d b)) :=
  {ψ | ∃ s ∈ ({1, -1} : Set ℝ), IsUnitEigen (spins S d b) (s * q S d b i) ψ}

/-- **Theorem 1.1** (`one_variable`) from the uniform law of the pairs 23 and 34 on the eigenvectors. -/
theorem one_variable_of (d : Fin 4 → ℕ) (i : ℕ) (h : UniformOn S d (levelSet S d i)) {w : List (Fin 6 × (ℝ → ℂ))} (hw : Allowed w)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, IsUnitEigen (spins S d b) (s * q S d b i) ψ →
      ‖toEuclideanLin (word (spins S d b) (bigM d b) w - lawOp (spins S d b) (bigM d b) w) ψ‖ < ε ∧
        ‖inner ℂ ψ (toEuclideanLin (word (spins S d b) (bigM d b) w) ψ) - ∫ t in (0 : ℝ)..1, wordLaw w t‖ < ε := by
  filter_upwards [of_uniform h hw hε] with b hb s hs ψ hψ
  exact hb ψ ⟨s, hs, hψ⟩

end ThreePairings.Word
