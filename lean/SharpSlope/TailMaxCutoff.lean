/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 9, "What the degree condition does": without the
degree cutoff the minimum of the cost is exactly `Δ = m (B + C + 1)`.
-/
import SharpSlope.ExtTransfer
import ThreeSpin.WideFull

namespace SharpSlope

open Finset VolumeGap ThreeSpin UniformGap UniformGap.FreeRowAux

/-- `w(v) ∑_i P_i(v)² / ω_i = 1/Δ` for the orthonormal polynomials of `w` on the larger grid. -/
theorem inverse_identity {b m : ℕ} (hm : 1 ≤ m) {y : ℤ} (hy : y ∈ nodes b) :
    ((rayW b m y : ℚ) : ℝ) * ∑ i ∈ range (b + 1), onP (nodes b) (rayW b m) i y ^ 2 /
      (((m : ℝ) + i) * (m + i + 1)) = 1 / ((m : ℝ) * (b + m + 1)) := by
  obtain ⟨ξ, hξ, c, hc, h0⟩ := inv_ray_basis b m
  obtain ⟨k, hk, rfl⟩ := exists_of_mem_nodes hy
  have h := casimir_inv hm hξ (fun k => (h0 k).1.ne') ⟨k, by omega⟩
  unfold Dlt at h
  rw [← h, ← Fin.sum_univ_eq_sum_range (fun i => onP (nodes b) (rayW b m) i (2 * (k : ℤ) - b) ^ 2 /
      (((m : ℝ) + i) * (m + i + 1))), mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨e1, e2⟩ := chain_first hξ hc h0 i (by omega)
  have e3 := stark_entry hξ ⟨k, by omega⟩ i
  have e4 := (h0 ⟨k, by omega⟩).2
  have hL : LX b m i ≠ 0 := link_ne i
  have e5 : ((2 * (k : ℤ) - b : ℤ) : ℝ) = nd b k := by unfold nd; push_cast; ring
  have e6 : (ξ ⟨k, by omega⟩ i * LX b m i) ^ 2 =
      c * wR b m (nd b k) * pv (sX b m) i (nd b k) ^ 2 := by
    rw [← e4, ← mul_pow]; exact congrArg (· ^ 2) e3
  unfold onP
  rw [div_pow, Real.sq_sqrt (by rw [e2]; positivity), e1, e2, rayW_cast, e5, mul_div_assoc']
  congr 1
  rw [mul_pow] at e6
  field_simp
  linear_combination -e6

/-- **What the degree condition does.** Among arbitrary functions `g_i` on the smaller grid with
`∑_{i ≤ 2B} P_i g_i = F_r`, the minimum of `∑_i (m + i)(m + i + 1) ‖g_i‖²` is exactly `Δ = m (B + C + 1)`. -/
theorem noCutoff_min {a b m r : ℕ} (hm : 1 ≤ m) (hab : a < b) (hpar : a % 2 = b % 2) (hr : r ≤ a) :
    IsLeast {t | ∃ g : ℕ → ℤ → ℝ,
      (∀ y ∈ nodes a, ((monicOP (nodes a) (fun x => rayW b m x * rayZ a x) r y : ℚ) : ℝ) /
          √((normOP (nodes a) (fun x => rayW b m x * rayZ a x) r : ℚ) : ℝ) =
        ∑ i ∈ range (b + 1), ((monicOP (nodes b) (rayW b m) i y : ℚ) : ℝ) /
          √((normOP (nodes b) (rayW b m) i : ℚ) : ℝ) * g i y) ∧
      t = ∑ i ∈ range (b + 1), ((m : ℝ) + i) * (m + i + 1) *
        ∑ y ∈ nodes a, ((rayZ a y : ℚ) : ℝ) * g i y ^ 2}
      ((m : ℝ) * (b + m + 1)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set D : ℝ := (m : ℝ) * (b + m + 1) with hD
  have D0 : 0 < D := by positivity
  have hF : EvenW (nodes a) (fun x => rayW b m x * rayZ a x) := by
    have := evenW_restWeight hab.le m 0
    have e : ∀ x, restWeight b m a 0 x = rayW b m x * rayZ a x := fun x => by
      unfold restWeight rayW
      rw [mul_comm, show Ioc 0 m = Icc 1 m by ext; simp [Nat.lt_iff_add_one_le]]
    exact ⟨this.neg_mem, fun y hy => by rw [← e, ← e]; exact this.even y hy,
      fun y hy => by rw [← e]; exact this.pos y hy⟩
  have n0 : (0 : ℝ) < ((normOP (nodes a) (fun x => rayW b m x * rayZ a x) r : ℚ) : ℝ) :=
    Rat.cast_pos.2 (hF.norm_pos (by rw [card_nodes]; omega))
  set F : ℤ → ℝ := onP (nodes a) (fun x => rayW b m x * rayZ a x) r with hFd
  set P : ℕ → ℤ → ℝ := onP (nodes b) (rayW b m) with hP
  set W : ℤ → ℝ := fun y => ((rayW b m y : ℚ) : ℝ) with hW
  set Z : ℤ → ℝ := fun y => ((rayZ a y : ℚ) : ℝ) with hZ
  set ω : ℕ → ℝ := fun i => ((m : ℝ) + i) * (m + i + 1) with hω
  have ω0 : ∀ i, 0 < ω i := fun i => by simp only [hω]; positivity
  have Z0 : ∀ y, 0 ≤ Z y := fun y => by simp only [hZ, rayZ]; positivity
  have W0 : ∀ y ∈ nodes a, 0 < W y := fun y hy =>
    Rat.cast_pos.2 ((evenW_rayW b m).pos y (nodes_subset hab.le hpar hy))
  have S : ∀ y ∈ nodes a, W y * ∑ i ∈ range (b + 1), P i y ^ 2 / ω i = 1 / D := fun y hy =>
    inverse_identity hm (nodes_subset hab.le hpar hy)
  have one : ∑ y ∈ nodes a, Z y * (D * W y * F y ^ 2) = D := by
    have : ∀ y ∈ nodes a, Z y * (D * W y * F y ^ 2) = D * (((rayW b m y * rayZ a y *
        monicOP (nodes a) (fun x => rayW b m x * rayZ a x) r y ^ 2 : ℚ) : ℝ) /
        ((normOP (nodes a) (fun x => rayW b m x * rayZ a x) r : ℚ) : ℝ)) := fun y _ => by
      simp only [hFd, onP, div_pow, Real.sq_sqrt n0.le, hZ, hW]; push_cast; ring
    rw [sum_congr rfl this, ← mul_sum, ← sum_div, ← Rat.cast_sum]
    change D * (((normOP (nodes a) (fun x => rayW b m x * rayZ a x) r : ℚ) : ℝ) / _) = D
    rw [div_self n0.ne', mul_one]
  have swap : ∀ g : ℕ → ℤ → ℝ, ∑ i ∈ range (b + 1), ω i * ∑ y ∈ nodes a, Z y * g i y ^ 2 =
      ∑ y ∈ nodes a, Z y * ∑ i ∈ range (b + 1), ω i * g i y ^ 2 := fun g => by
    simp_rw [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  constructor
  · refine ⟨fun i y => D * W y * F y * P i y / ω i, fun y hy => ?_, ?_⟩
    · change F y = ∑ i ∈ range (b + 1), P i y * (D * W y * F y * P i y / ω i)
      have : ∀ i ∈ range (b + 1), P i y * (D * W y * F y * P i y / ω i) =
          D * F y * W y * (P i y ^ 2 / ω i) := fun i _ => by ring
      rw [sum_congr rfl this, ← mul_sum, mul_assoc, S y hy]
      field_simp
    · refine Eq.trans ?_ (swap _).symm
      refine one.symm.trans ?_
      refine sum_congr rfl fun y hy => ?_
      have : ∀ i ∈ range (b + 1), ω i * (D * W y * F y * P i y / ω i) ^ 2 =
          D ^ 2 * F y ^ 2 * W y * (W y * (P i y ^ 2 / ω i)) := fun i _ => by
        have := (ω0 i).ne'
        field_simp
      rw [sum_congr rfl this, ← mul_sum, ← mul_sum, S y hy]
      field_simp
  · rintro t ⟨g, hg, rfl⟩
    refine le_of_le_of_eq ?_ (swap g).symm
    refine one.symm.le.trans ?_
    refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (Z0 y)
    have h1 : F y = ∑ i ∈ range (b + 1), P i y * g i y := hg y hy
    have h2 : F y ^ 2 ≤ (∑ i ∈ range (b + 1), P i y ^ 2 / ω i) * ∑ i ∈ range (b + 1), ω i * g i y ^ 2 := by
      rw [h1]
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => div_nonneg (sq_nonneg _) (ω0 i).le)
        (fun i _ => mul_nonneg (ω0 i).le (sq_nonneg _)) fun i _ => le_of_eq ?_
      have := (ω0 i).ne'
      field_simp
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_pos D0 (W0 y hy)).le
    refine h3.trans (le_of_eq ?_)
    rw [← mul_assoc, mul_assoc D, S y hy, mul_one_div_cancel D0.ne', one_mul]

end SharpSlope
