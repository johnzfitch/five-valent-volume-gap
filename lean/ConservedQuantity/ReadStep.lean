/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.3: the eigenvector in the cluster against the packets (`core_inner`) and in the window (`core_window`).
-/
import ConservedQuantity.ReadCore

namespace ConservedQuantity.Read

open Finset VolumeGap HalfStrip Middle Filter

variable {S x y z w : ℕ} {lam : ℤ}

/-- The size of the wave. -/
theorem IsWave.size {R : ℕ} {C M p μ : ℝ} {W : ℤ × ℤ → ℂ} (h : IsWave S x y z w R lam C M p μ W) (hC : 0 ≤ C) (hL : 1 + C ≤ Real.log M) :
    1 ≤ √(∑ s : gridSite S x y z w, ‖W s‖ ^ 2) ∧ √(∑ s : gridSite S x y z w, ‖W s‖ ^ 2) ≤ √(2 * TwoReflections.Mode.kappa S R + C) * Real.log M := by
  have h1 := abs_le.1 h.norm
  have hk := TwoReflections.Mode.kappa_pos S R
  have hL1 : 1 ≤ Real.log M := by linarith
  have h2 : 1 * Real.log M ≤ TwoReflections.Mode.kappa S R * Real.log M := mul_le_mul_of_nonneg_right hk (by linarith)
  constructor
  · rw [Real.one_le_sqrt]; linarith [h1.1]
  · rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have h3 : (2 * TwoReflections.Mode.kappa S R + C) * Real.log M ≤ (2 * TwoReflections.Mode.kappa S R + C) * Real.log M ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith
    have h4 : C ≤ C * Real.log M := le_mul_of_one_le_right hC hL1
    linarith [h1.2]

/-- The coefficient of the wave at another level. -/
theorem IsWave.coef {R : ℕ} {C M p μ ν : ℝ} {W : ℤ × ℤ → ℂ} (h : IsWave S x y z w R lam C M p μ W) (hC : 0 ≤ C) (hM : 0 < M) (hL : 1 + C ≤ Real.log M) (hν : ν ≠ μ)
    {u v : gridSite S x y z w → ℂ} (hu : ∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = ν * u s) (hu1 : ∑ s, ‖u s‖ ^ 2 = 1)
    (hv : ∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * v s' = μ * v s) (hv1 : ∑ s, ‖v s‖ ^ 2 = 1) :
    ‖∑ s : gridSite S x y z w, (starRingEnd ℂ) (u s) * W s‖ ≤ √(2 * TwoReflections.Mode.kappa S R + C) * √C * (Real.log M * M ^ (-(1 / 8) : ℝ)) := by
  obtain ⟨ζ, z1, z2⟩ := h.vec' hC hM hv hv1
  obtain ⟨n1, n2⟩ := h.size hC hL
  have e := coef_small (u := gv u) z1 (lt_of_lt_of_le one_pos n1) z2 (by
    have := gv_norm u
    rw [hu1] at this
    nlinarith [norm_nonneg (gv u)]) (by rw [gv_inner]; exact eig_orth gridMatrix_isHermitian hν hu hv)
  rw [gv_inner] at e
  refine e.trans ((mul_le_mul_of_nonneg_right n2 (by positivity)).trans (le_of_eq (by ring)))

open Classical in
/-- The scalar product of a packet with the eigenvector at another level of the cluster. -/
theorem IsWave.other {R : ℕ} {C M p μ Y X ω ρ : ℝ} {W : ℤ × ℤ → ℂ} (h : IsWave S x y z w R lam C M p μ W) (hC : 0 ≤ C) (hM : 0 < M) (hL : 1 + C ≤ Real.log M)
    {u : gridSite S x y z w → ℂ} (hu : ∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = μ * u s) (hu1 : ∑ s, ‖u s‖ ^ 2 = 1) {P : gridSite S x y z w → ℂ}
    (hP : ∀ s, ¬win ρ s → P s = 0) (hY : ‖vec P‖ ≤ Y) (hω : ‖cut (win ρ) ((gv fun s : gridSite S x y z w => W s) - gv fun s => TwoReflections.Mode.flat S R lam p M s)‖ ≤ ω)
    (hX : ‖inner ℂ (vec P) (gv fun s => TwoReflections.Mode.flat S R lam p M s)‖ ≤ X) :
    ‖inner ℂ (vec P) (gv u)‖ ≤ Y * (√C * M ^ (-(1 / 8) : ℝ)) + (Y * ω + X) := by
  obtain ⟨ζ, z1, z2⟩ := h.vec' hC hM hu hu1
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  have h0 := other_small (P := vec P) (F := gv fun s => TwoReflections.Mode.flat S R lam p M s) z1 (h.size hC hL).1 z2
  generalize gv (fun s : gridSite S x y z w => W s) - gv (fun s => TwoReflections.Mode.flat S R lam p M s) = D at h0 hω
  have h1 := (inner_cut' (win ρ) hP D).trans (mul_le_mul hY hω (norm_nonneg _) hY0)
  exact h0.trans (add_le_add (mul_le_mul_of_nonneg_right hY (by positivity)) (add_le_add h1 hX))

/-- The decomposition of the wave in the cluster. -/
theorem cluster_split {J : Finset ℕ} {W : ℤ × ℤ → ℂ} {v : gridSite S x y z w → ℂ} {u : ℕ → gridSite S x y z w → ℂ} (a : ℂ) (b : ℕ → ℂ) {q : ℝ} (hq : 0 ≤ q)
    (h : ∑ s : gridSite S x y z w, ‖W s - (a * v s + ∑ j ∈ J, b j * u j s)‖ ^ 2 ≤ q ^ 2) :
    ∃ ρ : EuclideanSpace ℂ (gridSite S x y z w), ‖ρ‖ ≤ q ∧ (gv fun s => W s) = a • gv v + ∑ j ∈ J, b j • gv (u j) + ρ := by
  refine ⟨gv fun s => W s - (a * v s + ∑ j ∈ J, b j * u j s), (sq_le_sq₀ (norm_nonneg _) hq).1 (by rw [gv_norm]; exact h), ?_⟩
  rw [gv_sub, gv_add, gv_smul, gv_sum J fun j s => b j * u j s]
  simp only [gv_smul]
  abel

open Classical in
/-- **A packet against the eigenvector in the cluster.** -/
theorem core_inner {J : Finset ℕ} {F ρ V : EuclideanSpace ℂ (gridSite S x y z w)} {Wg : EuclideanSpace ℂ (gridSite S x y z w)} {a : ℂ} {b : ℕ → ℂ} {u : ℕ → EuclideanSpace ℂ (gridSite S x y z w)}
    (h : Wg = a • V + ∑ j ∈ J, b j • u j + ρ) {R Y ω q b₀ c₀ : ℝ} {P : gridSite S x y z w → ℂ} (hP : ∀ s, ¬win R s → P s = 0) (hY : ‖vec P‖ ≤ Y) (hω : ‖cut (win R) (Wg - F)‖ ≤ ω)
    (hρ : ‖ρ‖ ≤ q) (hb : ∀ j ∈ J, ‖b j‖ ≤ b₀) (hc : ∀ j ∈ J, ‖inner ℂ (vec P) (u j)‖ ≤ c₀) (hb0 : 0 ≤ b₀) :
    ‖inner ℂ (vec P) (a • V - F)‖ ≤ Y * ω + #J * (b₀ * c₀) + Y * q := by
  have hY0 : 0 ≤ Y := (norm_nonneg _).trans hY
  refine (split_inner J b u h).trans (add_le_add (add_le_add ?_ ?_) (mul_le_mul hY hρ (norm_nonneg _) hY0))
  · exact (inner_cut' (win R) hP (Wg - F)).trans (mul_le_mul hY hω (norm_nonneg _) hY0)
  · rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun j hj => mul_le_mul (hb j hj) (hc j hj) (norm_nonneg _) hb0

open Classical in
/-- **The eigenvector in the cluster in the window.** -/
theorem core_window {J : Finset ℕ} {F ρ V : EuclideanSpace ℂ (gridSite S x y z w)} {Wg : EuclideanSpace ℂ (gridSite S x y z w)} {a : ℂ} {b : ℕ → ℂ} {u : ℕ → EuclideanSpace ℂ (gridSite S x y z w)}
    (h : Wg = a • V + ∑ j ∈ J, b j • u j + ρ) {R ω q b₀ : ℝ} (hω : ‖cut (win R) (Wg - F)‖ ≤ ω) (hρ : ‖ρ‖ ≤ q) (hu : ∀ j ∈ J, ‖u j‖ = 1) (hb : ∀ j ∈ J, ‖b j‖ ≤ b₀) :
    ‖cut (win R) (a • V - F)‖ ≤ ω + #J * b₀ + q := by
  refine (split_norm J b u hu h (cut (win R)) (cut_le _)).trans (add_le_add (add_le_add hω ?_) hρ)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum hb

end ConservedQuantity.Read
