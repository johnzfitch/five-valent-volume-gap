/-
"Which Wave at Zero?" (`masses.tex`), Section 3: vectors whose Gram matrix off the diagonal has a continuous extension to the diagonal
have limits. The defect on the diagonal is zero off a countable set, because the space is separable.
-/
import Mathlib

namespace ZeroWaves.Gram

open Filter Topology Set

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [CompleteSpace H₁] [CompleteSpace H₂] [SecondCountableTopology H₁] [SecondCountableTopology H₂]

/-- Only countably many values are isolated. -/
theorem countable_bad {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] (T : Set ℝ) (φ : ℝ → X) :
    {σ | σ ∈ T ∧ ∃ U, IsOpen U ∧ φ σ ∈ U ∧ ∀ τ ∈ T, φ τ ∈ U → τ = σ}.Countable := by
  have hB := TopologicalSpace.isBasis_countableBasis X
  refine ((TopologicalSpace.countable_countableBasis X).biUnion (t := fun U _ => {σ | σ ∈ T ∧ φ σ ∈ U ∧ ∀ τ ∈ T, φ τ ∈ U → τ = σ}) fun U _ => ?_).mono ?_
  · refine Set.Subsingleton.countable fun σ h1 τ h2 => ?_
    exact h2.2.2 σ h1.1 h1.2.1
  · rintro σ ⟨h1, U, hU, h2, h3⟩
    obtain ⟨W, hW, h4, h5⟩ := hB.exists_subset_of_mem_open h2 hU
    exact mem_biUnion hW ⟨h1, h4, fun τ hτ h => h3 τ hτ (h5 h)⟩

theorem cau {H : Type*} [NormedAddCommGroup H] {K s : ℝ} (hK : 0 ≤ K) {u : ℕ → ℝ} (hu4 : ∀ n : ℕ, |u n - s| < 1 / ((n : ℝ) + 1)) (v : ℕ → H)
    (hv : ∀ n k, ‖v n - v k‖ ^ 2 ≤ 6 * K * (|u n - s| + |u k - s|)) : CauchySeq v := by
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine cauchySeq_of_le_tendsto_0 (fun N => √(6 * K * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)))) (fun n k N h1 h2 => ?_) ?_
  · rw [dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ((hv n k).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)))
    · exact (hu4 n).le.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h1 1))
    · exact (hu4 k).le.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h2 1))
  · have := ((hz.add hz).const_mul (6 * K)).sqrt
    simpa using this

theorem exists_limit {T : Set ℝ} (hT : IsOpen T) (hTd : Dense T) {f : ℝ → H₁} {g : ℝ → H₂} {D : ℝ → ℝ → ℝ} {D₀ : ℝ → ℝ} {K S : ℝ} (hK : 0 ≤ K)
    (hG : ∀ σ ∈ T, ∀ τ ∈ T, σ ≠ τ → inner ℝ (f σ) (f τ) + inner ℝ (g σ) (g τ) = D σ τ)
    (hD : ∀ s ∈ Icc (-S) S, ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S, σ ≠ τ → |D σ τ - D₀ s| ≤ K * (|σ - s| + |τ - s|)) {s : ℝ} (hs : s ∈ Ioo (-S) S) :
    ∃ (u : ℕ → ℝ) (x : H₁) (y : H₂), (∀ n, u n ∈ T) ∧ Tendsto u atTop (𝓝 s) ∧ Tendsto (fun n => f (u n)) atTop (𝓝 x) ∧ Tendsto (fun n => g (u n)) atTop (𝓝 y) ∧
      ‖x‖ ^ 2 + ‖y‖ ^ 2 = D₀ s := by
  set bad := {σ | σ ∈ T ∧ ∃ U, IsOpen U ∧ (σ, f σ, g σ) ∈ U ∧ ∀ τ ∈ T, (τ, f τ, g τ) ∈ U → τ = σ} with hbad
  have hc : bad.Countable := countable_bad T fun σ => (σ, f σ, g σ)
  -- no defect at the good points
  have good : ∀ σ ∈ Ioo (-S) S, σ ∈ T → σ ∉ bad → ‖f σ‖ ^ 2 + ‖g σ‖ ^ 2 = D₀ σ := by
    intro σ hσ hσT hσb
    have hn : ∀ U, IsOpen U → (σ, f σ, g σ) ∈ U → ∃ τ ∈ T, (τ, f τ, g τ) ∈ U ∧ τ ≠ σ := fun U hU h => by
      by_contra h1
      push Not at h1
      exact hσb ⟨hσT, U, hU, h, h1⟩
    refine eq_of_abs_sub_le_all (fun ε hε => ?_)
    set M := K + ‖f σ‖ + ‖g σ‖ + 1 with hM
    have hM0 : 0 < M := by positivity
    set δ := ε / M with hδ
    have hδ0 : 0 < δ := by positivity
    have ho : IsOpen (Ioo (-S) S ∩ Metric.ball σ δ) := isOpen_Ioo.inter Metric.isOpen_ball
    obtain ⟨τ, hτT, ⟨⟨h1, h2⟩, h3, h4⟩, hne⟩ := hn ((Ioo (-S) S ∩ Metric.ball σ δ) ×ˢ (Metric.ball (f σ) δ ×ˢ Metric.ball (g σ) δ))
      (ho.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)) ⟨⟨hσ, Metric.mem_ball_self hδ0⟩, Metric.mem_ball_self hδ0, Metric.mem_ball_self hδ0⟩
    simp only [Metric.mem_ball, dist_eq_norm] at h2 h3 h4
    rw [Real.norm_eq_abs] at h2
    have e1 := hG σ hσT τ hτT hne.symm
    have e2 := hD σ (Ioo_subset_Icc_self hσ) σ (Ioo_subset_Icc_self hσ) τ (Ioo_subset_Icc_self h1) hne.symm
    rw [sub_self, abs_zero, zero_add] at e2
    have e3 : ‖f σ‖ ^ 2 + ‖g σ‖ ^ 2 - D₀ σ = (D σ τ - D₀ σ) - inner ℝ (f σ) (f τ - f σ) - inner ℝ (g σ) (g τ - g σ) := by
      rw [← e1, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
    have e4 := abs_real_inner_le_norm (f σ) (f τ - f σ)
    have e5 := abs_real_inner_le_norm (g σ) (g τ - g σ)
    have e6 := mul_le_mul_of_nonneg_left h2.le hK
    have e7 := mul_le_mul_of_nonneg_left h3.le (norm_nonneg (f σ))
    have e8 := mul_le_mul_of_nonneg_left h4.le (norm_nonneg (g σ))
    have e9 : M * δ = ε := by rw [hδ]; field_simp
    rw [e3]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [← e9, hM]
    nlinarith
  -- the diagonal is Lipschitz
  have dense : ∀ σ ∈ Ioo (-S) S, ∀ ε > 0, ∃ τ ∈ T, τ ∉ bad ∧ τ ∈ Ioo (-S) S ∧ |τ - σ| < ε := by
    intro σ hσ ε hε
    have ho : IsOpen (Ioo (-S) S ∩ Metric.ball σ ε) := isOpen_Ioo.inter Metric.isOpen_ball
    obtain ⟨ρ, h1, h2⟩ := hTd.inter_open_nonempty _ ho ⟨σ, hσ, Metric.mem_ball_self hε⟩
    obtain ⟨τ, h3, h4⟩ := (hc.dense_compl ℝ).inter_open_nonempty _ (ho.inter hT) ⟨ρ, h1, h2⟩
    exact ⟨τ, h3.2, h4, h3.1.1, by simpa [Real.dist_eq] using h3.1.2⟩
  have near : ∀ σ ∈ Ioo (-S) S, |D₀ σ - D₀ s| ≤ 4 * K * |σ - s| := by
    intro σ hσ
    by_cases h : σ = s
    · simp [h]
    have h0 : 0 < |σ - s| := abs_pos.2 (sub_ne_zero.2 h)
    have hds : Dense ({σ}ᶜ : Set ℝ) := (Set.countable_singleton σ).dense_compl ℝ
    obtain ⟨τ, ⟨h1, h2⟩, h3⟩ := hds.inter_open_nonempty _ (isOpen_Ioo.inter (Metric.isOpen_ball (x := σ) (ε := |σ - s|))) ⟨σ, hσ, Metric.mem_ball_self h0⟩
    have h2 : |τ - σ| < |σ - s| := by simpa [Real.dist_eq] using h2
    have a1 := hD σ (Ioo_subset_Icc_self hσ) σ (Ioo_subset_Icc_self hσ) τ (Ioo_subset_Icc_self h1) (Ne.symm h3)
    have a2 := hD s (Ioo_subset_Icc_self hs) σ (Ioo_subset_Icc_self hσ) τ (Ioo_subset_Icc_self h1) (Ne.symm h3)
    rw [sub_self, abs_zero, zero_add] at a1
    have a3 : |τ - s| ≤ |τ - σ| + |σ - s| := abs_sub_le _ _ _
    have a4 : |D₀ σ - D₀ s| ≤ |D σ τ - D₀ s| + |D σ τ - D₀ σ| := by
      rw [show D₀ σ - D₀ s = (D σ τ - D₀ s) - (D σ τ - D₀ σ) by ring]; exact abs_sub _ _
    nlinarith
  choose u hu1 hu2 hu3 hu4 using fun n : ℕ => dense s hs (1 / ((n : ℝ) + 1)) (by positivity)
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hus : Tendsto u atTop (𝓝 s) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hu4 n).le) hz
  have dist2 : ∀ n k, ‖f (u n) - f (u k)‖ ^ 2 + ‖g (u n) - g (u k)‖ ^ 2 ≤ 6 * K * (|u n - s| + |u k - s|) := by
    intro n k
    by_cases h : u n = u k
    · rw [h]; simp; positivity
    have a1 := good _ (hu3 n) (hu1 n) (hu2 n)
    have a2 := good _ (hu3 k) (hu1 k) (hu2 k)
    have a3 := hG _ (hu1 n) _ (hu1 k) h
    rw [@norm_sub_sq_real, @norm_sub_sq_real]
    have b1 := abs_le.1 (near _ (hu3 n))
    have b2 := abs_le.1 (near _ (hu3 k))
    have b3 := abs_le.1 (hD s (Ioo_subset_Icc_self hs) _ (Ioo_subset_Icc_self (hu3 n)) _ (Ioo_subset_Icc_self (hu3 k)) h)
    nlinarith [b1.2, b2.2, b3.1]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cau hK hu4 (fun n => f (u n)) fun n k => (le_add_of_nonneg_right (sq_nonneg _)).trans (dist2 n k))
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cau hK hu4 (fun n => g (u n)) fun n k => (le_add_of_nonneg_left (sq_nonneg _)).trans (dist2 n k))
  refine ⟨u, x, y, hu1, hus, hx, hy, ?_⟩
  have l1 := (hx.norm.pow 2).add (hy.norm.pow 2)
  have l2 : Tendsto (fun n => D₀ (u n)) atTop (𝓝 (D₀ s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => near _ (hu3 n)) ?_
    have := ((tendsto_iff_dist_tendsto_zero.1 hus).const_mul (4 * K))
    simpa [Real.dist_eq] using this
  exact tendsto_nhds_unique (l1.congr fun n => good _ (hu3 n) (hu1 n) (hu2 n)) l2

end ZeroWaves.Gram
