/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.3: the data of a wave at a level (`IsWave`), the passage to real links (`gv`), and the size of the
error of a wave in the window of a packet at the scale `M^(7/16)`.
-/
import ConservedQuantity.ReadAbs

namespace ConservedQuantity.Read

open Finset VolumeGap HalfStrip Middle

variable {S x y z w m dn : ℕ} {lam : ℤ}

/-- A wave `W` with the leg spin `R` and the frequency `p` at the level `μ`. -/
structure IsWave (S x y z w R : ℕ) (lam : ℤ) (C M p μ : ℝ) (W : ℤ × ℤ → ℂ) : Prop where
  hp : p ∈ Set.Ioo (0 : ℝ) 1
  near : ∀ s ∈ gridSite S x y z w, ‖W s - TwoReflections.Mode.flat S R lam p M s‖ ^ 2 ≤ C * (TwoReflections.Mode.row s ^ (-(5 / 2) : ℝ) + 1 / M)
  norm : |∑ s : gridSite S x y z w, ‖W s‖ ^ 2 - 2 * TwoReflections.Mode.kappa S R * Real.log M| ≤ C
  eig : ∀ u : gridSite S x y z w → ℂ, (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = μ * u s) → ∑ s, ‖u s‖ ^ 2 = 1 →
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∑ s, ‖u s - ζ * (((√(∑ s : gridSite S x y z w, ‖W s‖ ^ 2))⁻¹ : ℝ) * W s)‖ ^ 2 ≤ C * M ^ (-(1 / 4) : ℝ)

theorem IsWave.mono {R : ℕ} {C C' M p μ : ℝ} {W : ℤ × ℤ → ℂ} (h : IsWave S x y z w R lam C M p μ W) (hC : C ≤ C') (hS : 0 < S) (hM : 0 < M) : IsWave S x y z w R lam C' M p μ W where
  hp := h.hp
  near s hs := by
    have hN : 0 < TwoReflections.Mode.row s := by rw [← nu_row]; linarith [site_pos hS hs]
    exact (h.near s hs).trans (mul_le_mul_of_nonneg_right hC (by positivity))
  norm := h.norm.trans hC
  eig u hu hu1 := by
    obtain ⟨ζ, h1, h2⟩ := h.eig u hu hu1
    exact ⟨ζ, h1, h2.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

/-- A function on the grid after the change of the phases that makes the links of `T` real. -/
noncomputable def gv (f : gridSite S x y z w → ℂ) : EuclideanSpace ℂ (gridSite S x y z w) := vec fun s => star (chi S s) * f s

theorem gv_inner (f g : gridSite S x y z w → ℂ) : inner ℂ (gv f) (gv g) = ∑ s, (starRingEnd ℂ) (f s) * g s := by
  unfold gv; rw [inner_vec]
  refine sum_congr rfl fun s _ => ?_
  have e : star (chi S s) * chi S s = 1 := chi_unit _
  rw [map_mul, ← Complex.star_def, star_star]
  linear_combination (star (f s) * g s) * e

theorem norm_chi (q : ℤ × ℤ) : ‖star (chi S q)‖ = 1 := by
  rw [norm_star]; unfold chi; rw [norm_pow, Complex.norm_I, one_pow]

theorem gv_norm (f : gridSite S x y z w → ℂ) : ‖gv f‖ ^ 2 = ∑ s, ‖f s‖ ^ 2 := by
  unfold gv; rw [norm_vec]; exact sum_congr rfl fun s _ => by rw [norm_mul, norm_chi, one_mul]

theorem gv_sub (f g : gridSite S x y z w → ℂ) : gv (fun s => f s - g s) = gv f - gv g := by
  ext s; change star (chi S s) * (f s - g s) = star (chi S s) * f s - star (chi S s) * g s; ring

theorem gv_add (f g : gridSite S x y z w → ℂ) : gv (fun s => f s + g s) = gv f + gv g := by
  ext s; change star (chi S s) * (f s + g s) = star (chi S s) * f s + star (chi S s) * g s; ring

theorem gv_smul (c : ℂ) (f : gridSite S x y z w → ℂ) : gv (fun s => c * f s) = c • gv f := by
  ext s; change star (chi S s) * (c * f s) = c * (star (chi S s) * f s); ring

theorem gv_sum (J : Finset ℕ) (f : ℕ → gridSite S x y z w → ℂ) : gv (fun s => ∑ j ∈ J, f j s) = ∑ j ∈ J, gv (f j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp only [sum_empty]; ext s; change star (chi S s) * 0 = 0; ring
  | insert j J hj ih => simp only [sum_insert hj]; rw [gv_add, ih]

/-- The window of the packets. -/
def win (R : ℝ) (s : gridSite S x y z w) : Prop := R / 2 ≤ nu s ∧ nu s ≤ 3 * R

open Classical in
/-- The error of a wave in the window. -/
theorem window_error (hS : 0 < S) (hn : dn % 2 = S % 2) : ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ M : ℝ, M = secondSmallest x y z w + 1 → ∀ R : ℝ, C₀ ≤ R →
    5 * R ≤ M → ∀ (C : ℝ), 0 ≤ C → ∀ (f : gridSite S x y z w → ℂ), (∀ s : gridSite S x y z w, ‖f s‖ ^ 2 ≤ C * (nu s ^ (-(5 / 2) : ℝ) + 1 / M)) →
      ‖cut (win R) (gv f)‖ ^ 2 ≤ C * (24 * (S + 1)) * (R ^ (-(3 / 2) : ℝ) + R / M) := by
  obtain ⟨C₀, h0, h⟩ := window_sum (m := m) (lam := lam) hS hn
  refine ⟨C₀, h0, fun x y z w hp M hM R hR hRM C hC f hf => ?_⟩
  have hR0 : 0 < R := by linarith
  have hM0 : 0 < M := by linarith
  have h1 := h x y z w hp R hR (by rw [← hM]; exact hRM)
  have e1 : ∑ q ∈ (gridSite S x y z w).filter (fun q => R / 2 ≤ nu q ∧ nu q ≤ 3 * R), (nu q)⁻¹ = ∑ s ∈ univ.filter (win (S := S) (x := x) (y := y) (z := z) (w := w) R), (nu s)⁻¹ := by
    rw [sum_filter, sum_filter, ← sum_coe_sort]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : R / 2 ≤ nu s ∧ nu s ≤ 3 * R
    · rw [ite_eq_left h, ite_eq_left (show win R s from h)]
    · rw [ite_eq_right h, ite_eq_right (show ¬win R s from h)]
  rw [e1] at h1
  unfold gv
  rw [norm_cut]
  have pt : ∀ s ∈ univ.filter (win (S := S) (x := x) (y := y) (z := z) (w := w) R), ‖star (chi S s) * f s‖ ^ 2 ≤ C * (3 * (R ^ (-(3 / 2) : ℝ) + R / M)) * (nu s)⁻¹ := fun s hs => by
    obtain ⟨w1, w2⟩ := (mem_filter.1 hs).2
    have hN : 0 < nu s := by linarith
    rw [norm_mul, norm_chi, one_mul]
    refine (hf s).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have a1 : nu s ^ (-(5 / 2) : ℝ) = nu s ^ (-(3 / 2) : ℝ) * (nu s)⁻¹ := by rw [← Real.rpow_neg_one, ← Real.rpow_add hN]; norm_num
    have a2 : nu s ^ (-(3 / 2) : ℝ) ≤ 3 * R ^ (-(3 / 2) : ℝ) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) w1 (by norm_num)).trans ?_
      rw [Real.div_rpow hR0.le (by norm_num), div_eq_mul_inv, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← Real.rpow_neg (by norm_num), neg_neg]
      have b1 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) (3 / 2)]
    have a3 : 1 / M = nu s / M * (nu s)⁻¹ := by field_simp
    have a4 : nu s / M ≤ 3 * (R / M) := by rw [← mul_div_assoc]; gcongr
    rw [a1, a3, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine (sum_le_sum pt).trans ?_
  rw [← mul_sum]
  have hP : 0 ≤ C * (3 * (R ^ (-(3 / 2) : ℝ) + R / M)) := by positivity
  refine (mul_le_mul_of_nonneg_left h1 hP).trans (le_of_eq (by ring))

/-- The error at the scale `M^(7/16)`. -/
theorem scale_error {M : ℝ} (hM : 1 ≤ M) : (M ^ (7 / 16 : ℝ)) ^ (-(3 / 2) : ℝ) + M ^ (7 / 16 : ℝ) / M ≤ 2 * (M ^ (-(1 / 8) : ℝ)) ^ 4 := by
  have h0 : 0 < M := by linarith
  have e1 : (M ^ (7 / 16 : ℝ)) ^ (-(3 / 2) : ℝ) = M ^ (-(21 / 32) : ℝ) := by rw [← Real.rpow_mul h0.le]; norm_num
  have e2 : M ^ (7 / 16 : ℝ) / M = M ^ (-(9 / 16) : ℝ) := by nth_rewrite 2 [← Real.rpow_one M]; rw [← Real.rpow_sub h0]; norm_num
  have e3 : (M ^ (-(1 / 8) : ℝ)) ^ 4 = M ^ (-(1 / 2) : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  rw [e1, e2, e3, two_mul]
  exact add_le_add (Real.rpow_le_rpow_of_exponent_le hM (by norm_num)) (Real.rpow_le_rpow_of_exponent_le hM (by norm_num))

end ConservedQuantity.Read
