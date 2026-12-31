/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): the first bound
of (7.6), from Hilbert's inequality in each pair of matrix entries, and the adjoint of `raySolve`.
-/
import LowerDegrees.SpinBil

namespace LowerDegrees

open Matrix Finset Module.End UniformGap ThreeSpin SharpSlope UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

namespace SpinData

variable {a b m : ℕ} {n : ℝ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}
  (D : SpinData a b m n ξ χ) (x y : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ)

include D

theorem double_xy : spinB D.hab ξ χ x y ^ 2 ≤
    Real.pi ^ 2 / (Dlt b m * spinDy a n) * (spinQ m x * spinL n y) := by
  have hDx := D.Dx_pos
  have hDy := D.Dy_pos
  have hpi := Real.pi_pos
  obtain ⟨C, hC, h0⟩ := D.hχ0
  have hq : ∀ i : Fin (b + 1), 0 < cas m i := fun i => cas_pos D.hm i
  have hl : ∀ j : Fin (a + 1), 0 < spinLam n j := fun j => spinLam_pos D.hn j
  set G : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ := x * χᵀ with hG
  set K : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ := ξ * y with hK
  have ex : ∀ k l, invHat ξ χ x k l = ∑ i, ξ k i * G i l := fun k l => by
    unfold invHat; rw [Matrix.mul_assoc]; rfl
  have ey : ∀ k l, invHat ξ χ y k l = ∑ j, χ l j * K k j := fun k l => by
    unfold invHat; rw [Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [transpose_apply, mul_comm]
  have nG : ∀ i, ∑ l, G i l ^ 2 = ∑ j, x i j ^ 2 := fun i => by
    have h := sqn_mul_right (ι := Unit) (A := χᵀ) (by rw [transpose_transpose, D.hχ.right])
      (Matrix.of fun _ j => x i j)
    unfold sqn at h
    simp only [univ_unique, sum_singleton, of_apply] at h
    rw [← h]
    exact sum_congr rfl fun l _ => rfl
  have nK : ∀ j, ∑ k, K k j ^ 2 = ∑ i, y i j ^ 2 := fun j => by
    have h := sqn_mul_left (κ := Unit) D.hξ.right (Matrix.of fun i _ => y i j)
    unfold sqn at h
    simp only [univ_unique, sum_singleton, of_apply] at h
    rw [← h]
    exact sum_congr rfl fun l _ => rfl
  set p : Fin (b + 1) → ℤ := fun k => (k : ℕ) with hp
  have pinj : Function.Injective p := fun k k' h => Fin.ext (Int.ofNat_inj.1 h)
  have qinj : Function.Injective fun l => p (matchIx D.hab l) := pinj.comp D.match_injective
  set B : Fin (b + 1) → Fin (a + 1) → ℝ := fun i j => ∑ k, ∑ l, if p k = p (matchIx D.hab l) then 0 else
    (ξ k i * K k j) * (χ l j * G i l) / ((p k : ℝ) - p (matchIx D.hab l)) with hB
  have eB : spinB D.hab ξ χ x y = 1 / 2 * ∑ q : Fin (b + 1) × Fin (a + 1), B q.1 q.2 := by
    rw [spinB_rows, Fintype.sum_prod_type]
    have e : ∀ k l, (if k = matchIx D.hab l then 0 else
        invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l)) = ∑ i, ∑ j, 1 / 2 *
          (if p k = p (matchIx D.hab l) then 0 else
            (ξ k i * K k j) * (χ l j * G i l) / ((p k : ℝ) - p (matchIx D.hab l))) := fun k l => by
      by_cases h : k = matchIx D.hab l
      · rw [ite_eq_left h]
        exact (sum_eq_zero fun i _ => sum_eq_zero fun j _ => by rw [ite_eq_left (by rw [h]), mul_zero]).symm
      · have h' : p k ≠ p (matchIx D.hab l) := fun h' => h (pinj h')
        rw [ite_eq_right h, ex, ey, D.node_sub, nd_sub, sum_mul_sum, sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [ite_eq_right h']
        simp only [hp, Int.cast_natCast]
        rw [div_mul_div_comm]; congr 1; ring
    simp_rw [e, hB, mul_sum]
    calc _ = ∑ k, ∑ i, ∑ l, ∑ j, 1 / 2 * (if p k = p (matchIx D.hab l) then 0 else
            (ξ k i * K k j) * (χ l j * G i l) / ((p k : ℝ) - p (matchIx D.hab l))) :=
          sum_congr rfl fun k _ => sum_comm
      _ = ∑ i, ∑ k, ∑ l, ∑ j, 1 / 2 * (if p k = p (matchIx D.hab l) then 0 else
            (ξ k i * K k j) * (χ l j * G i l) / ((p k : ℝ) - p (matchIx D.hab l))) := sum_comm
      _ = _ := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm' (s := univ) (t := fun _ => univ) (t' := univ) (s' := fun _ => univ) (by simp)]
          rw [sum_comm]
          rw [sum_congr rfl fun k _ => sum_comm]
          rw [sum_comm]
  -- each entry
  set P : Fin (b + 1) × Fin (a + 1) → ℝ := fun q =>
    ∑ k, ξ k q.1 ^ 2 / cas m q.1 * (spinLam n q.2 * K k q.2 ^ 2) with hP
  set R : Fin (b + 1) × Fin (a + 1) → ℝ := fun q =>
    ∑ l, χ l q.2 ^ 2 / spinLam n q.2 * (cas m q.1 * G q.1 l ^ 2) with hR
  have P0 : ∀ q, 0 ≤ P q := fun q => sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (sq_nonneg _) (hq _).le) (mul_nonneg (hl _).le (sq_nonneg _))
  have R0 : ∀ q, 0 ≤ R q := fun q => sum_nonneg fun k _ =>
    mul_nonneg (div_nonneg (sq_nonneg _) (hl _).le) (mul_nonneg (hq _).le (sq_nonneg _))
  have key : ∀ q ∈ (univ : Finset (Fin (b + 1) × Fin (a + 1))), B q.1 q.2 ^ 2 ≤ (Real.pi ^ 2 * P q) * R q := by
    rintro ⟨i, j⟩ -
    have h1 := spin_hilbert pinj qinj (fun k => ξ k i * K k j) fun l => χ l j * G i l
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc]
    congr 1
    have a1 : ∑ k, (ξ k i * K k j) ^ 2 = cas m i / spinLam n j * P (i, j) := by
      rw [hP]; dsimp only
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have := (hq i).ne'; have := (hl j).ne'
      field_simp
    have a2 : ∑ l, (χ l j * G i l) ^ 2 = spinLam n j / cas m i * R (i, j) := by
      rw [hR]; dsimp only
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have := (hq i).ne'; have := (hl j).ne'
      field_simp
    rw [a1, a2]
    have := (hq i).ne'; have := (hl j).ne'
    field_simp
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun q _ => mul_nonneg (sq_nonneg Real.pi) (P0 q))
    (fun q _ => R0 q) key
  have sP : ∑ q, P q = 1 / Dlt b m * spinL n y := by
    rw [hP, Fintype.sum_prod_type]
    dsimp only
    calc _ = ∑ j : Fin (a + 1), ∑ k : Fin (b + 1), ∑ i : Fin (b + 1), ξ k i ^ 2 / cas m i * (spinLam n j * K k j ^ 2) := by
          rw [sum_comm]; exact sum_congr rfl fun j _ => sum_comm
      _ = ∑ j : Fin (a + 1), ∑ k : Fin (b + 1), 1 / Dlt b m * (spinLam n j * K k j ^ 2) := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
          rw [← sum_mul]
          congr 1
          exact casimir_inv D.hm D.hξ (fun k => (D.hξ0 k).ne') k
      _ = _ := by
          unfold spinL
          rw [sum_comm (s := (univ : Finset (Fin (b + 1)))) (t := (univ : Finset (Fin (a + 1)))), mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_sum, ← mul_sum, ← mul_sum, nK]
  have sR : ∑ q, R q ≤ 1 / spinDy a n * spinQ m x := by
    rw [hR, Fintype.sum_prod_type]
    dsimp only
    calc _ = ∑ i : Fin (b + 1), ∑ l : Fin (a + 1), ∑ j : Fin (a + 1), χ l j ^ 2 / spinLam n j * (cas m i * G i l ^ 2) :=
          sum_congr rfl fun i _ => sum_comm
      _ ≤ ∑ i : Fin (b + 1), ∑ l : Fin (a + 1), 1 / spinDy a n * (cas m i * G i l ^ 2) := by
          refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
          rw [← sum_mul]
          exact mul_le_mul_of_nonneg_right (spin_inv_y D.hn D.hχ hC h0 l)
            (mul_nonneg (hq i).le (sq_nonneg _))
      _ = _ := by
          unfold spinQ
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum, ← mul_sum, ← mul_sum, nG]
  have hL := D.spinL_nonneg y
  have hQ := D.spinQ_nonneg x
  rw [← mul_sum, sP] at cs
  rw [eB, mul_pow]
  calc _ ≤ 1 * (Real.pi ^ 2 * (1 / Dlt b m * spinL n y) * (1 / spinDy a n * spinQ m x)) := by
        refine mul_le_mul (by norm_num) (cs.trans (mul_le_mul_of_nonneg_left sR (by positivity)))
          (sq_nonneg _) zero_le_one
    _ = _ := by field_simp

/-! ### `raySolve` and the form -/

theorem pair_hat (c : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    ∑ i, ∑ j, x i j * unhat ξ χ c i j = ∑ k, ∑ l, invHat ξ χ x k l * c k l := by
  have p : ∀ u v : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, 4 * ∑ i, ∑ j, u i j * v i j =
      sqn (u + v) - sqn (u - v) := fun u v => by
    unfold sqn
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [Matrix.add_apply, Matrix.sub_apply]; ring
  have e1 : invHat ξ χ (x + unhat ξ χ c) = invHat ξ χ x + c := by
    rw [show invHat ξ χ (x + unhat ξ χ c) = invHat ξ χ x + invHat ξ χ (unhat ξ χ c) by
      unfold invHat; rw [Matrix.mul_add, Matrix.add_mul], hat_unhat D.hξ D.hχ]
  have e2 : invHat ξ χ (x - unhat ξ χ c) = invHat ξ χ x - c := by
    rw [show invHat ξ χ (x - unhat ξ χ c) = invHat ξ χ x - invHat ξ χ (unhat ξ χ c) by
      unfold invHat; rw [Matrix.mul_sub, Matrix.sub_mul], hat_unhat D.hξ D.hχ]
  have h1 := p x (unhat ξ χ c)
  have h2 := p (invHat ξ χ x) c
  rw [← sqn_hat D.hξ D.hχ, ← sqn_hat D.hξ D.hχ (x - _), e1, e2, ← h2] at h1
  linarith

theorem pair_solve (r : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (h : Fin (a + 1) → ℝ) :
    ∑ i, ∑ j, x i j * raySolve D.hab ξ χ r h i j =
      spinB D.hab ξ χ x r + ∑ l, h l * invHat ξ χ x (matchIx D.hab l) l := by
  unfold raySolve solve
  rw [D.pair_hat, spinB, sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← add_sum_erase _ _ (mem_univ (matchIx D.hab l)), add_comm]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    rw [solveHat, of_apply, ite_eq_right (ne_of_mem_erase hk)]; ring
  · rw [solveHat, of_apply, ite_eq_left rfl]; ring

end SpinData

end LowerDegrees
