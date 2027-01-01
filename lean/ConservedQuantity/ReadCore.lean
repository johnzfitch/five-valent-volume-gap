/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.3: the packets see the wave of an exact eigenvector up to `O(M^(-1/4) (log M)³)`.
-/
import ConservedQuantity.ReadPacket

namespace ConservedQuantity.Read

open Finset VolumeGap HalfStrip Middle Filter

variable {S x y z w m dn : ℕ} {lam : ℤ}

/-- Eigenvectors at different levels are orthogonal. -/
theorem eig_orth {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {μ ν : ℝ} (h : ν ≠ μ) {u v : ι → ℂ} (hu : ∀ i, ∑ j, (A i j : ℂ) * u j = ν * u i)
    (hv : ∀ i, ∑ j, (A i j : ℂ) * v j = μ * v i) : ∑ i, (starRingEnd ℂ) (u i) * v i = 0 := by
  have h1 : ∑ i, (starRingEnd ℂ) (∑ j, (A i j : ℂ) * u j) * v i = ∑ i, (starRingEnd ℂ) (u i) * ∑ j, (A i j : ℂ) * v j := by
    simp only [map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have : A j i = A i j := by have := hA.apply i j; simpa using this
    rw [this]; ring
  simp only [hu, hv, map_mul, Complex.conj_ofReal] at h1
  have h2 : ((ν - μ : ℝ) : ℂ) * ∑ i, (starRingEnd ℂ) (u i) * v i = 0 := by
    push_cast
    rw [sub_mul, mul_sum, mul_sum, sub_eq_zero]
    refine Eq.trans (sum_congr rfl fun i _ => by ring) (h1.trans (sum_congr rfl fun i _ => by ring))
  exact (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 h))

theorem quarter {M : ℝ} (hM : 0 < M) : M ^ (-(1 / 4) : ℝ) = (M ^ (-(1 / 8) : ℝ)) ^ 2 ∧ M ^ (-(1 / 2) : ℝ) = (M ^ (-(1 / 8) : ℝ)) ^ 4 := by
  constructor <;> rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le] <;> norm_num

/-- A unit eigenvector and the normalised wave. -/
theorem IsWave.vec' {R : ℕ} {C M p μ : ℝ} {W : ℤ × ℤ → ℂ} (h : IsWave S x y z w R lam C M p μ W) (hC : 0 ≤ C) (hM : 0 < M) {u : gridSite S x y z w → ℂ}
    (hu : ∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = μ * u s) (hu1 : ∑ s, ‖u s‖ ^ 2 = 1) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ‖gv u - ζ • ((((√(∑ s : gridSite S x y z w, ‖W s‖ ^ 2))⁻¹ : ℝ) : ℂ) • gv fun s => W s)‖ ≤ √C * M ^ (-(1 / 8) : ℝ) := by
  obtain ⟨ζ, h1, h2⟩ := h.eig u hu hu1
  refine ⟨ζ, h1, ?_⟩
  rw [← gv_smul, ← gv_smul, ← gv_sub]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [gv_norm, mul_pow, Real.sq_sqrt hC, ← (quarter hM).1]
  exact h2

open Classical in
/-- The error of a wave in the window at the scale `M^(7/16)`. -/
theorem IsWave.window (hS : 0 < S) (hn : dn % 2 = S % 2) : ∃ C₀ : ℝ, 2 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ M : ℝ, M = secondSmallest x y z w + 1 →
    C₀ ≤ M ^ (7 / 16 : ℝ) → 5 * M ^ (7 / 16 : ℝ) ≤ M → ∀ (R : ℕ) (C p μ : ℝ) (W : ℤ × ℤ → ℂ), 0 ≤ C → IsWave S x y z w R lam C M p μ W →
      ‖cut (win (M ^ (7 / 16 : ℝ))) ((gv fun s : gridSite S x y z w => W s) - gv fun s => TwoReflections.Mode.flat S R lam p M s)‖ ≤ √(48 * (S + 1) * C) * (M ^ (-(1 / 8) : ℝ)) ^ 2 := by
  obtain ⟨C₀, h0, h⟩ := window_error (m := m) (lam := lam) hS hn
  refine ⟨C₀, h0, fun x y z w hp M hM h1 h2 R C p μ W hC hW => ?_⟩
  have hM1 : 1 ≤ M := by rw [hM]; have : (0 : ℝ) ≤ secondSmallest x y z w := Nat.cast_nonneg _
                         linarith
  have e := h x y z w hp M hM _ h1 h2 C hC (fun s => W s - TwoReflections.Mode.flat S R lam p M s) fun s => by rw [nu_row]; exact hW.near s s.2
  rw [gv_sub] at e
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (e.trans ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have := mul_le_mul_of_nonneg_left (scale_error hM1) (by positivity : 0 ≤ C * (24 * ((S : ℝ) + 1)))
  refine this.trans (le_of_eq (by ring))

/-- The mean of the outer spins and the second smallest one. -/
theorem scA_near (m dn : ℕ) (lam : ℤ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → |scA x y z w - (secondSmallest x y z w + 1)| ≤ D := by
  refine ⟨2 * m + dn + |(lam : ℝ)|, by positivity, fun x y z w hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hp
  have h1' : |(x : ℝ) - y| = 2 * m := by exact_mod_cast h1
  have h2' : |(z : ℝ) - w| = dn := by exact_mod_cast h2
  have h3' : (x : ℝ) + y - (z + w) = lam := by exact_mod_cast h3
  have a1 := abs_le.1 h1'.le; have a2 := abs_le.1 h2'.le
  have a3 := neg_abs_le (lam : ℝ); have a4 := le_abs_self (lam : ℝ)
  unfold scA
  rcases Op.secondSmallest_mem x y z w with h | h | h | h <;> rw [h] <;> exact abs_le.2 ⟨by linarith [a1.1, a1.2, a2.1, a2.2], by linarith [a1.1, a1.2, a2.1, a2.2]⟩

/-- The errors of the test at the scale `M^(7/16)`. -/
theorem err_scale {A M : ℝ} (hM : 1 ≤ M) (hA : M / 2 ≤ A) : err A (M ^ (7 / 16 : ℝ)) ≤ 7 * (M ^ (-(1 / 8) : ℝ)) ^ 2 := by
  have h0 : 0 < M := by linarith
  have hA0 : 0 < A := by linarith
  set R := M ^ (7 / 16 : ℝ) with hR
  have hR0 : 0 < R := by positivity
  rw [← (quarter h0).1]
  have e1 : 1 / R ≤ M ^ (-(1 / 4) : ℝ) := by
    rw [hR, one_div, ← Real.rpow_neg h0.le]; exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have e2 : R / A ≤ 2 * M ^ (-(1 / 4) : ℝ) := by
    have : R / A ≤ 2 * (R / M) := by
      rw [div_le_iff₀ hA0]
      have : 2 * (R / M) * (M / 2) = R := by field_simp
      calc R = 2 * (R / M) * (M / 2) := this.symm
        _ ≤ _ := by gcongr
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [hR]; nth_rewrite 2 [← Real.rpow_one M]; rw [← Real.rpow_sub h0]; exact Real.rpow_le_rpow_of_exponent_le hM (by norm_num)
  have e3 : R ^ 4 / A ^ 2 ≤ 4 * M ^ (-(1 / 4) : ℝ) := by
    have h1 : R ^ 4 = M ^ (7 / 4 : ℝ) := by rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
    have h2 : M ^ (7 / 4 : ℝ) = M ^ (-(1 / 4) : ℝ) * M ^ 2 := by rw [← Real.rpow_natCast M 2, ← Real.rpow_add h0]; norm_num
    rw [h1, h2, div_le_iff₀ (by positivity)]
    have h3 : M ^ 2 ≤ 4 * A ^ 2 := by nlinarith
    calc _ ≤ M ^ (-(1 / 4) : ℝ) * (4 * A ^ 2) := by gcongr
      _ = _ := by ring
  unfold err; linarith

end ConservedQuantity.Read
