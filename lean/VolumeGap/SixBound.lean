/-
The quasimode of Theorem 8.1 (ii): the solution of the second chain with one residual grows from the right
end to the left end, and the closed form of the bound.
-/
import VolumeGap.SixLadder

namespace VolumeGap

open Finset

variable {n : ℕ} {uL uR η : Bool → ℕ → ℂ}

theorem SixData.growth (h : SixData n uL uR η) (hn : 1 ≤ n) (ho : Odd n) {L R : Bool → ℕ → ℂ}
    (hLn : ‖L false n‖ = 1) (hRn : R false n = 0)
    (eL : ∀ ρ, ∀ i ≤ n, sixEqL n uL uR η L R ρ i = 0)
    (eR : ∀ ρ, ∀ i < n, sixEqR n uL uR η L R ρ i = 0) :
    0 < ‖sixQ uL uR L R true 0‖ ∧ (n.factorial : ℝ) ^ 2 * (n + 1).factorial ≤
      ‖sixQ uL uR L R true 0‖ ^ 2 * (16 * n ^ 2 * ((n : ℝ) + 2) ^ n) := by
  have hx := sixX_pos hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hW : ∀ j, 1 ≤ j → j ≤ n → 0 < sixW n j := fun j h1 h2 =>
    sixW_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hη : ∀ ρ j, 1 ≤ j → j ≤ n → ‖η ρ j‖ = √(sixW n j) * sixX n := by
    intro ρ j h1 h2
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (hW j h1 h2).le,
      h.link ρ j (by omega), sixX, div_pow, Real.sq_sqrt (by positivity), sixW]
    field_simp
    ring
  have hxn : ‖(sixX n : ℂ)‖ = sixX n := by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hrow : sixRow n = false := by simp [sixRow, Nat.odd_iff.1 ho]
  have htop : ‖uL false n‖ = 1 := by
    have h1 := h.unit hn false le_rfl
    rw [h.R_zero, norm_zero] at h1
    nlinarith [norm_nonneg (uL false n)]
  refine six_growth_end hn (w := fun j => √(sixW n j)) (a := fun j => ‖sixQ uL uR L R (sixRow j) j‖)
    (b := fun j => ‖R (sixRow j) j‖) (fun j h1 h2 => Real.sqrt_pos.2 (hW j h1 h2))
    (fun j h1 h2 => Real.sq_sqrt (hW j h1 h2).le) ?_ ?_ (fun j hj => ?_) (fun j hj => ?_)
  · rw [hrow, sixQ, hRn, mul_zero, add_zero, norm_mul, norm_star, htop, hLn, one_mul]
  · rw [hrow, hRn, norm_zero]
  · have e := eR (sixRow (j + 1)) j hj
    rw [sixEqR, sub_eq_zero] at e
    have e' := congrArg norm e
    have hr : (!sixRow (j + 1)) = sixRow j := by rw [sixRow_succ, Bool.not_not]
    rw [hr, norm_mul, norm_mul, norm_mul, norm_star, hxn, hη _ (j + 1) (by omega) hj] at e'
    have b1 := h.R_le hn (sixRow (j + 1)) (i := j) hj.le
    have b2 := h.R_le hn (sixRow (j + 1)) (i := j + 1) hj
    have b3 := h.L_le hn (sixRow (j + 1)) (i := j + 1) hj
    have tri : ‖sixQ uL uR L R (sixRow (j + 1)) (j + 1)‖ ≤ ‖L (sixRow (j + 1)) (j + 1)‖ +
        ‖R (sixRow (j + 1)) (j + 1)‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star, norm_star]
      gcongr
      · exact mul_le_of_le_one_left (norm_nonneg _) b3
      · exact mul_le_of_le_one_left (norm_nonneg _) b2
    set A := ‖sixQ uL uR L R (sixRow j) j‖
    set w := √(sixW n ((j + 1 : ℕ) : ℝ))
    have hw : 0 ≤ w := Real.sqrt_nonneg _
    have e2 : w * ‖L (sixRow (j + 1)) (j + 1)‖ ≤ A := by
      have : sixX n * (w * ‖L (sixRow (j + 1)) (j + 1)‖) ≤ sixX n * A := by
        calc _ = sixX n * ‖uR (sixRow (j + 1)) j‖ * A := by rw [e']; ring
          _ ≤ sixX n * 1 * A := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left this hx
    refine le_trans ?_ e2
    gcongr
    linarith
  · have e := eL (sixRow j) (j + 1) hj
    rw [sixEqL, sub_eq_zero, Nat.add_sub_cancel] at e
    have e' := congrArg norm e
    rw [← sixRow_succ, norm_mul, norm_mul, norm_mul, hxn, hη _ (j + 1) (by omega) hj] at e'
    have b1 := h.L_le hn (sixRow j) (i := j + 1) hj
    have hw : 0 < √(sixW n ((j + 1 : ℕ) : ℝ)) := Real.sqrt_pos.2 (hW _ (by omega) hj)
    rw [le_div_iff₀ hw]
    set A := ‖sixQ uL uR L R (sixRow (j + 1)) (j + 1)‖
    set w := √(sixW n ((j + 1 : ℕ) : ℝ))
    have : sixX n * (‖R (sixRow j) j‖ * w) ≤ sixX n * A := by
      calc _ = sixX n * ‖uL (sixRow j) (j + 1)‖ * A := by rw [e']; ring
        _ ≤ sixX n * 1 * A := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hx

/-- The closed form of the bound. -/
theorem six_closed_form (hn : 7 ≤ n) {A : ℝ} (hA : 0 < A) (h : (n.factorial : ℝ) ^ 2 * (n + 1).factorial ≤
      A ^ 2 * (16 * n ^ 2 * ((n : ℝ) + 2) ^ n)) :
    8 * sixX n ≤ 22700 * (((n : ℝ) + 1) * √(2 * n) / 4 + √n / 4) * √12 *
        (((n : ℝ) + 2) ^ (((n : ℝ) - 3) / 2) / ((n - 2).factorial : ℝ) ^ ((3 : ℝ) / 2)) * A := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
  rw [show m + 3 - 2 = m + 1 by omega]
  set N : ℝ := ((m + 3 : ℕ) : ℝ) with hN
  have hNm : N = m + 3 := by rw [hN]; push_cast; ring
  have hF : (0 : ℝ) < (m + 1).factorial := by exact_mod_cast (m + 1).factorial_pos
  set F : ℝ := ((m + 1).factorial : ℝ) with hFdef
  have f1 : ((m + 3).factorial : ℝ) = (m + 3) * (m + 2) * F := by
    rw [Nat.factorial_succ (m + 2), Nat.factorial_succ (m + 1)]; push_cast; ring
  have f2 : ((m + 3 + 1).factorial : ℝ) = (m + 4) * ((m + 3) * (m + 2) * F) := by
    rw [Nat.factorial_succ (m + 3), Nat.cast_mul, f1]; push_cast; ring
  set C : ℝ := (N + 1) * √(2 * N) / 4 + √N / 4 with hC
  have c1 : 1 ≤ C := by
    have s3 : 1 ≤ √(2 * N) := Real.one_le_sqrt.2 (by linarith)
    have s4 : 0 ≤ √N := Real.sqrt_nonneg _
    rw [hC]; nlinarith
  set P : ℝ := (N + 2) ^ ((N - 3) / 2) with hP
  set G : ℝ := F ^ ((3 : ℝ) / 2) with hG
  have hPpos : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have hGpos : 0 < G := Real.rpow_pos_of_pos hF _
  have hP2 : P ^ 2 = (N + 2) ^ m := by
    rw [hP, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]
    congr 1; rw [hNm]; push_cast; ring
  have hG2 : G ^ 2 = F ^ 3 := by
    rw [hG, ← Real.rpow_natCast, ← Real.rpow_mul hF.le, ← Real.rpow_natCast]
    congr 1; push_cast; norm_num
  rw [f1, f2, show (N + 2) ^ (m + 3) = (N + 2) ^ m * (N + 2) ^ 3 by rw [pow_add], ← hP2] at h
  refine (sq_le_sq₀ (by unfold sixX; positivity) (by positivity)).1 ?_
  have e1 : (8 * sixX (m + 3)) ^ 2 = 4 * (N * (N + 2)) := by
    rw [sixX, mul_pow, div_pow, Real.sq_sqrt (by positivity)]; ring
  have e2 : (22700 * C * √12 * (P / G) * A) ^ 2 = 22700 ^ 2 * 12 * C ^ 2 * (P ^ 2 * A ^ 2) / F ^ 3 := by
    rw [← hG2, mul_pow, mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [e1, e2, le_div_iff₀ (by positivity)]
  have key : F ^ 3 * ((m + 3) ^ 3 * (m + 2) ^ 3 * (m + 4)) ≤ P ^ 2 * A ^ 2 * (16 * N ^ 2 * (N + 2) ^ 3) := by
    calc _ = _ := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have poly : 4 * (N * (N + 2)) * (16 * N ^ 2 * (N + 2) ^ 3) ≤
      22700 ^ 2 * 12 * ((m + 3) ^ 3 * (m + 2) ^ 3 * (m + 4) : ℝ) := by
    rw [hNm]
    have q1 : ((m : ℝ) + 3 + 2) ≤ 2 * (m + 2) := by linarith
    have q2 : ((m : ℝ) + 3 + 2) ≤ 2 * (m + 4) := by linarith
    calc _ = 64 * ((m : ℝ) + 3) ^ 3 * (((m : ℝ) + 3 + 2) ^ 3 * ((m : ℝ) + 3 + 2)) := by ring
      _ ≤ 64 * ((m : ℝ) + 3) ^ 3 * ((2 * (m + 2)) ^ 3 * (2 * (m + 4))) := by gcongr
      _ = 1024 * (((m : ℝ) + 3) ^ 3 * (m + 2) ^ 3 * (m + 4)) := by ring
      _ ≤ _ := by gcongr; norm_num
  have hD : 0 < 16 * N ^ 2 * (N + 2) ^ 3 := by positivity
  refine le_of_mul_le_mul_right ?_ hD
  calc 4 * (N * (N + 2)) * F ^ 3 * (16 * N ^ 2 * (N + 2) ^ 3)
      = 4 * (N * (N + 2)) * (16 * N ^ 2 * (N + 2) ^ 3) * F ^ 3 := by ring
    _ ≤ 22700 ^ 2 * 12 * ((m + 3) ^ 3 * (m + 2) ^ 3 * (m + 4) : ℝ) * F ^ 3 := by gcongr
    _ = 22700 ^ 2 * 12 * (F ^ 3 * ((m + 3) ^ 3 * (m + 2) ^ 3 * (m + 4))) := by ring
    _ ≤ 22700 ^ 2 * 12 * (P ^ 2 * A ^ 2 * (16 * N ^ 2 * (N + 2) ^ 3)) := by gcongr
    _ ≤ 22700 ^ 2 * 12 * (C ^ 2 * (P ^ 2 * A ^ 2 * (16 * N ^ 2 * (N + 2) ^ 3))) := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ c1)) (by norm_num)
    _ = _ := by ring

end VolumeGap
