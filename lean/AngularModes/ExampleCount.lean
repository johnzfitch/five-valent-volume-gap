/-
The levels of a Hermitian matrix with the characteristic polynomial `X^m ∏ (X² - r_i)`, `0 < r_0 < r_1 < …`, are the numbers `√r_i`.
-/
import HalfStrip.Defs
import SquareRootGrowth.DiamCount

namespace AngularModes.Count

open Polynomial HalfStrip SquareRootGrowth

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {m n : ℕ} {r : Fin n → ℝ}

theorem factor_eq {r : ℝ} (hr : 0 < r) : (X ^ 2 - C r : ℝ[X]) = (X - C √r) * (X - C (-√r)) := by
  have : (C r : ℝ[X]) = C √r * C √r := by rw [← C_mul, Real.mul_self_sqrt hr.le]
  rw [this, C_neg]; ring

theorem roots_factor {r : ℝ} (hr : 0 < r) : (X ^ 2 - C r : ℝ[X]).roots = {√r, -√r} := by
  rw [factor_eq hr, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rfl

open Classical in
theorem levelCount_eq (hM : M.IsHermitian) (hr : ∀ i, 0 < r i) (h : M.charpoly = X ^ m * ∏ i, (X ^ 2 - C (r i))) (x : ℝ) :
    levelCount M x = (Finset.univ.filter fun i => √(r i) ≤ x).card := by
  have hne (i : Fin n) : (X ^ 2 - C (r i) : ℝ[X]) ≠ 0 := by
    rw [factor_eq (hr i)]; exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  have hp : ∏ i, (X ^ 2 - C (r i) : ℝ[X]) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hne i
  rw [Diam.levelCount_eq_roots hM, h, roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) hp), roots_pow, roots_X, roots_prod _ _ hp,
    Multiset.filter_add, Multiset.card_add]
  have h0 : Multiset.filter (fun t : ℝ => 0 < t ∧ t ≤ x) (m • {0}) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha h
    rw [Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul ha)] at h
    exact lt_irrefl _ h.1
  rw [h0, Multiset.card_zero, zero_add, Multiset.filter_bind, Multiset.card_bind, Finset.card_filter]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_)
  have h1 := Real.sqrt_pos.2 (hr i)
  have h2 : ¬(0 < -√(r i)) := by linarith
  simp only [Function.comp_apply, roots_factor (hr i), Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton, h1, h2,
    true_and, false_and, ite_false]
  split_ifs <;> simp

theorem levelCount_le (hM : M.IsHermitian) (hr : ∀ i, 0 < r i) (h : M.charpoly = X ^ m * ∏ i, (X ^ 2 - C (r i))) (x : ℝ) :
    levelCount M x ≤ n := by
  classical
  rw [levelCount_eq hM hr h]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem exists_levelCount (hM : M.IsHermitian) (hr : ∀ i, 0 < r i) (h : M.charpoly = X ^ m * ∏ i, (X ^ 2 - C (r i))) :
    ∃ x, levelCount M x = n := by
  classical
  refine ⟨∑ i, √(r i), ?_⟩
  rw [levelCount_eq hM hr h, Finset.filter_true_of_mem fun i _ =>
    Finset.single_le_sum (f := fun i => √(r i)) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i)]
  simp

theorem level_eq (hM : M.IsHermitian) (hr : ∀ i, 0 < r i) (hm : StrictMono r) (h : M.charpoly = X ^ m * ∏ i, (X ^ 2 - C (r i)))
    (i : Fin n) : level M i = √(r i) := by
  classical
  have : {x | (i : ℕ) < levelCount M x} = Set.Ici √(r i) := by
    ext x
    rw [Set.mem_ofPred_eq, levelCount_eq hM hr h, Set.mem_Ici]
    constructor
    · intro hx
      by_contra hcon
      have h1 : (Finset.univ.filter fun j => √(r j) ≤ x) ⊆ Finset.Iio i := fun j hj => by
        rw [Finset.mem_Iio]
        by_contra hji
        have := Real.sqrt_le_sqrt (hm.monotone (not_lt.1 hji))
        exact hcon (this.trans (Finset.mem_filter.1 hj).2)
      have := Finset.card_le_card h1
      rw [Fin.card_Iio] at this
      omega
    · intro hx
      have h1 : Finset.Iic i ⊆ Finset.univ.filter fun j => √(r j) ≤ x := fun j hj =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Real.sqrt_le_sqrt (hm.monotone (Finset.mem_Iic.1 hj))).trans hx⟩
      have := Finset.card_le_card h1
      rw [Fin.card_Iic] at this
      omega
  rw [level, this, csInf_Ici]

theorem level_sq (hM : M.IsHermitian) (hr : ∀ i, 0 < r i) (hm : StrictMono r) (h : M.charpoly = X ^ m * ∏ i, (X ^ 2 - C (r i)))
    (i : Fin n) : level M i ^ 2 = r i := by rw [level_eq hM hr hm h, Real.sq_sqrt (hr i).le]

end AngularModes.Count
