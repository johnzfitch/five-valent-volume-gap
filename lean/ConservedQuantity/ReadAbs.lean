/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.3: the linear algebra of a wave `W` that lies almost in the span of an eigenvector `u i` and of finitely
many eigenvectors at other levels.
-/
import ConservedQuantity.MiddleFlat

namespace ConservedQuantity.Read

open Finset

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The scalar product with a packet `P` of the part `a • v` of the wave, against the explicit wave `F`. -/
theorem split_inner {P W F ρ v : E} {a : ℂ} (J : Finset ℕ) (b : ℕ → ℂ) (u : ℕ → E) (h : W = a • v + ∑ j ∈ J, b j • u j + ρ) :
    ‖inner ℂ P (a • v - F)‖ ≤ ‖inner ℂ P (W - F)‖ + ∑ j ∈ J, ‖b j‖ * ‖inner ℂ P (u j)‖ + ‖P‖ * ‖ρ‖ := by
  have e : a • v - F = (W - F) - ∑ j ∈ J, b j • u j - ρ := by rw [h]; abel
  rw [e, inner_sub_right, inner_sub_right, inner_sum]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)))) (norm_inner_le_norm _ _))
  rw [inner_smul_right, norm_mul]

/-- The coefficient of the wave at another eigenvector. -/
theorem coef_small {W u v : E} {ζ : ℂ} (hζ : ‖ζ‖ = 1) {N ε : ℝ} (hN : 0 < N) (h : ‖v - ζ • (((N⁻¹ : ℝ) : ℂ) • W)‖ ≤ ε) (hu : ‖u‖ = 1) (h0 : inner ℂ u v = 0) : ‖inner ℂ u W‖ ≤ N * ε := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) u (v - ζ • (((N⁻¹ : ℝ) : ℂ) • W))
  rw [inner_sub_right, h0, zero_sub, norm_neg, inner_smul_right, inner_smul_right, norm_mul, norm_mul, hζ, one_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hN)] at h1
  have h2 := h1.trans h
  rwa [inv_mul_le_iff₀ hN] at h2

/-- The scalar product of a packet and an eigenvector near another wave. -/
theorem other_small {P W F u : E} {ζ : ℂ} (hζ : ‖ζ‖ = 1) {N ε : ℝ} (hN : 1 ≤ N) (h : ‖u - ζ • (((N⁻¹ : ℝ) : ℂ) • W)‖ ≤ ε) :
    ‖inner ℂ P u‖ ≤ ‖P‖ * ε + (‖inner ℂ P (W - F)‖ + ‖inner ℂ P F‖) := by
  have e : u = (u - ζ • (((N⁻¹ : ℝ) : ℂ) • W)) + ζ • (((N⁻¹ : ℝ) : ℂ) • ((W - F) + F)) := by rw [sub_add_cancel, sub_add_cancel]
  rw [e, inner_add_right, inner_smul_right, inner_smul_right, inner_add_right]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))) ?_)
  rw [norm_mul, norm_mul, hζ, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hN)).trans (norm_add_le _ _)

/-- The same distance after a linear contraction. -/
theorem split_norm {W F ρ v : E} {a : ℂ} (J : Finset ℕ) (b : ℕ → ℂ) (u : ℕ → E) (hu : ∀ j ∈ J, ‖u j‖ = 1) (h : W = a • v + ∑ j ∈ J, b j • u j + ρ) (T : E →ₗ[ℂ] E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    ‖T (a • v - F)‖ ≤ ‖T (W - F)‖ + ∑ j ∈ J, ‖b j‖ + ‖ρ‖ := by
  have e : a • v - F = (W - F) - (∑ j ∈ J, b j • u j + ρ) := by rw [h]; abel
  rw [e, map_sub, add_assoc]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ((hT _).trans ((norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)) le_rfl))))
  rw [norm_smul, hu j hj, mul_one]

end

section

variable {ι : Type*} [Fintype ι]

/-- A function as a vector. -/
abbrev vec (f : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 f

theorem inner_vec (f g : ι → ℂ) : inner ℂ (vec f) (vec g) = ∑ i, (starRingEnd ℂ) (f i) * g i := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ => by rw [RCLike.inner_apply, mul_comm]

theorem norm_vec (f : ι → ℂ) : ‖vec f‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 := EuclideanSpace.norm_sq_eq _

theorem norm_vec_le {f : ι → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∑ i, ‖f i‖ ^ 2 ≤ c ^ 2) : ‖vec f‖ ≤ c := by
  rw [← norm_vec] at h; exact (sq_le_sq₀ (norm_nonneg _) hc).1 h

/-- The restriction to a set. -/
noncomputable def cut (p : ι → Prop) [DecidablePred p] : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun f := WithLp.toLp 2 fun i => if p i then f i else 0
  map_add' f g := by ext i; by_cases h : p i <;> simp [h]
  map_smul' c f := by ext i; by_cases h : p i <;> simp [h]

omit [Fintype ι] in
theorem cut_vec (p : ι → Prop) [DecidablePred p] (f : ι → ℂ) : cut p (vec f) = vec fun i => if p i then f i else 0 := rfl

theorem norm_cut (p : ι → Prop) [DecidablePred p] (f : ι → ℂ) : ‖cut p (vec f)‖ ^ 2 = ∑ i ∈ univ.filter p, ‖f i‖ ^ 2 := by
  rw [cut_vec, norm_vec, sum_filter]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

theorem cut_le (p : ι → Prop) [DecidablePred p] (f : EuclideanSpace ℂ ι) : ‖cut p f‖ ≤ ‖f‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  change ‖cut p (vec f.ofLp)‖ ^ 2 ≤ ‖vec f.ofLp‖ ^ 2
  rw [norm_cut, norm_vec]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

/-- A packet supported in a set sees only the restriction. -/
theorem inner_cut (p : ι → Prop) [DecidablePred p] {P : ι → ℂ} (hP : ∀ i, ¬p i → P i = 0) (f : ι → ℂ) : ‖inner ℂ (vec P) (vec f)‖ ≤ ‖vec P‖ * ‖cut p (vec f)‖ := by
  have e : inner ℂ (vec P) (vec f) = inner ℂ (vec P) (cut p (vec f)) := by
    rw [cut_vec, inner_vec, inner_vec]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : p i
    · simp [h]
    · simp [hP i h]
  rw [e]; exact norm_inner_le_norm _ _

theorem inner_cut' (p : ι → Prop) [DecidablePred p] {P : ι → ℂ} (hP : ∀ i, ¬p i → P i = 0) (D : EuclideanSpace ℂ ι) : ‖inner ℂ (vec P) D‖ ≤ ‖vec P‖ * ‖cut p D‖ :=
  inner_cut p hP D.ofLp

end

end ConservedQuantity.Read
