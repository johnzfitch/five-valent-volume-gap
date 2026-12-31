/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): the operator
`H f = R₀ f + I₀ h(f)`, whose resonant part `h(f)` is linear in `f` and is defined by the lift of the exterior
functions, its three bounds, and the interpolated bound (7.10).
-/
import LowerDegrees.SpinMixed
import LowerDegrees.SpinInterp
import LowerDegrees.SpinLinear

namespace LowerDegrees

open Matrix Finset Module.End UniformGap ThreeSpin SharpSlope UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

variable {a b m : ℕ} {n : ℝ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

theorem spinHat_add (x y : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    invHat ξ χ (x + y) = invHat ξ χ x + invHat ξ χ y := by
  unfold invHat; rw [Matrix.mul_add, Matrix.add_mul]
theorem spinHat_smul (c : ℝ) (x : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    invHat ξ χ (c • x) = c • invHat ξ χ x := by
  unfold invHat; rw [Matrix.mul_smul, Matrix.smul_mul]

theorem spinB_comm (hab : a < b) (x y : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    spinB hab ξ χ x y = spinB hab ξ χ y x :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (invHat ξ χ x _ _)]

/-- `spinB` as a bilinear map. -/
noncomputable def spinBl (hab : a < b) (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ →ₗ[ℝ]
      Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ →ₗ[ℝ] ℝ :=
  have ha : ∀ x y z, spinB hab ξ χ (x + y) z = spinB hab ξ χ x z + spinB hab ξ χ y z := fun x y z => by
    unfold spinB
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [spinHat_add, Matrix.add_apply]; ring
  have hs : ∀ (c : ℝ) x z, spinB hab ξ χ (c • x) z = c * spinB hab ξ χ x z := fun c x z => by
    unfold spinB
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [spinHat_smul, Matrix.smul_apply, smul_eq_mul]; ring
  LinearMap.mk₂ ℝ (spinB hab ξ χ) ha hs
    (fun x y z => by rw [spinB_comm, ha, spinB_comm hab y, spinB_comm hab z])
    (fun c x y => by rw [spinB_comm, hs, spinB_comm hab y, smul_eq_mul])

theorem spinBl_apply (hab : a < b) (x y : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    spinBl hab ξ χ x y = spinB hab ξ χ x y := rfl

/-- The test function `x = φ/w`. -/
theorem spin_dual {ι : Type*} [Fintype ι] {φ w : ι → ℝ} (hw : ∀ i, 0 < w i) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : ι → ℝ, (∑ i, x i * φ i) ^ 2 ≤ C * ∑ i, w i * x i ^ 2) : ∑ i, φ i ^ 2 / w i ≤ C := by
  have h1 := h fun i => φ i / w i
  have e1 : ∑ i, φ i / w i * φ i = ∑ i, φ i ^ 2 / w i := sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, w i * (φ i / w i) ^ 2 = ∑ i, φ i ^ 2 / w i := sum_congr rfl fun i _ => by
    have := (hw i).ne'; field_simp
  rw [e1, e2] at h1
  have h0 : 0 ≤ ∑ i, φ i ^ 2 / w i := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le
  rcases h0.eq_or_lt with h2 | h2
  · rw [← h2]; exact hC
  · exact le_of_mul_le_mul_right (by nlinarith) h2

/-- The weight `W = min(ℓ(ℓ + 1), k(k + 1))` of (7.8). -/
noncomputable def spinW (m : ℕ) (n : ℝ) (i j : ℕ) : ℝ := min (cas m i) (spinLam n j)

theorem spinW_pos (hm : 1 ≤ m) (hn : 1 ≤ n) (i j : ℕ) : 0 < spinW m n i j :=
  lt_min (cas_pos hm i) (spinLam_pos hn j)

/-- `∑ W f²`. -/
noncomputable def spinS (m : ℕ) (n : ℝ) (x : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) : ℝ :=
  ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), spinW m n i j * x i j ^ 2

theorem spin_split (hm : 1 ≤ m) (hn : 1 ≤ n) (f : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    ∃ f₁ f₂, f = f₁ + f₂ ∧ spinQ m f₁ ≤ spinS m n f ∧ spinL n f₂ ≤ spinS m n f := by
  refine ⟨of fun i j => if cas m i ≤ spinLam n j then f i j else 0,
    of fun i j => if cas m i ≤ spinLam n j then 0 else f i j, ?_, ?_, ?_⟩
  · ext i j
    rw [Matrix.add_apply, of_apply, of_apply]; split_ifs <;> simp
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [of_apply]
    split_ifs with h
    · rw [spinW, min_eq_left h]
    · rw [zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (spinW_pos hm hn _ _).le (sq_nonneg _)
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [of_apply]
    split_ifs with h
    · rw [zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (spinW_pos hm hn _ _).le (sq_nonneg _)
    · rw [spinW, min_eq_right (not_le.1 h).le]

namespace SpinData

variable (D : SpinData a b m n ξ χ)

include D

theorem spinS_nonneg (x : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) : 0 ≤ spinS m n x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (spinW_pos D.hm D.hn _ _).le (sq_nonneg _)

theorem single_0 (x y : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    spinB D.hab ξ χ x y ^ 2 ≤ sqn x * sqn y := by
  have key : ∀ l ∈ (univ : Finset (Fin (a + 1))),
      (∑ k ∈ univ.erase (matchIx D.hab l), invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l)) ^ 2 ≤
        (∑ k, invHat ξ χ x k l ^ 2) * ∑ k, invHat ξ χ y k l ^ 2 := fun l _ => by
    have cs := sum_mul_sq_le_sq_mul_sq (univ.erase (matchIx D.hab l))
      (fun k => invHat ξ χ x k l / (nd b k + nd a l)) fun k => invHat ξ χ y k l
    have e : ∀ k ∈ univ.erase (matchIx D.hab l), invHat ξ χ x k l / (nd b k + nd a l) * invHat ξ χ y k l =
      invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l) := fun k _ => by ring
    rw [sum_congr rfl e] at cs
    refine cs.trans (mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      fun _ _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
    refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      fun _ _ _ => sq_nonneg _)
    rw [div_pow]
    refine div_le_self (sq_nonneg _) ?_
    have hne : (k : ℕ) ≠ matchIx D.hab l := fun h => ne_of_mem_erase hk (Fin.ext h)
    rw [D.node_sub, nd_sub]
    have h1 : (1 : ℤ) ≤ (((k : ℕ) : ℤ) - ((matchIx D.hab l : ℕ) : ℤ)) ^ 2 := by
      have : ((k : ℕ) : ℤ) - ((matchIx D.hab l : ℕ) : ℤ) ≠ 0 := by omega
      have := sq_pos_of_ne_zero this
      omega
    have h2 : (1 : ℝ) ≤ (((k : ℕ) : ℝ) - ((matchIx D.hab l : ℕ) : ℝ)) ^ 2 := by exact_mod_cast h1
    nlinarith
  have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun l _ => sum_nonneg fun k _ => sq_nonneg _)
    (fun l _ => sum_nonneg fun k _ => sq_nonneg _) key
  refine this.trans (le_of_eq ?_)
  rw [← sqn_hat D.hξ D.hχ x, ← sqn_hat D.hξ D.hχ y]
  unfold sqn
  rw [sum_comm]
  congr 1
  rw [sum_comm]

theorem diag_0 (x : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    ∑ l, invHat ξ χ x (matchIx D.hab l) l ^ 2 ≤ sqn x := by
  rw [← sqn_hat D.hξ D.hχ x]
  unfold sqn
  rw [sum_comm]
  exact sum_le_sum fun l _ => single_le_sum (f := fun k => invHat ξ χ x k l ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ _)

/-- `(R₀f)`-part of the third bound. -/
theorem weighted_single (f x : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    spinB D.hab ξ χ x f ^ 2 ≤ 4 / (b + 1) * (spinS m n f * sqn x) := by
  obtain ⟨f₁, f₂, e, h1, h2⟩ := spin_split D.hm D.hn f
  have hb : (0 : ℝ) < b + 1 := by positivity
  have e' : spinB D.hab ξ χ x f = spinB D.hab ξ χ f₁ x + spinB D.hab ξ χ f₂ x := by
    rw [spinB_comm, e]; exact LinearMap.map_add₂ (spinBl D.hab ξ χ) f₁ f₂ x
  have u1 := D.single_x f₁ x
  have u2 := D.single_y f₂ x
  have hx := sqn_nonneg x
  have hS := D.spinS_nonneg f
  have v1 : spinB D.hab ξ χ f₁ x ^ 2 ≤ 1 / (b + 1) * (spinS m n f * sqn x) := u1.trans (by
    have := mul_nonneg (D.spinQ_nonneg f₁) hx
    gcongr; exact D.Dx_ge)
  have v2 : spinB D.hab ξ χ f₂ x ^ 2 ≤ 1 / (b + 1) * (spinS m n f * sqn x) := u2.trans (by
    have := mul_nonneg (D.spinL_nonneg f₂) hx
    gcongr; exact D.hDy)
  rw [e', show (4 : ℝ) / (b + 1) = 4 * (1 / (b + 1)) by ring]
  nlinarith [sq_nonneg (spinB D.hab ξ χ f₁ x - spinB D.hab ξ χ f₂ x)]

/-- The constant of (7.6). -/
noncomputable def _root_.LowerDegrees.spinC (m : ℕ) : ℝ := 2 * ((15 + 8 * √((m : ℝ) * (m + 1))) ^ 2 + Real.pi ^ 2)

/-- The two-weight bound against `W`. -/
theorem weighted_double (f x : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    spinB D.hab ξ χ x f ^ 2 ≤ spinC m / (b + 1) ^ 2 * (spinQ m x * spinS m n f) := by
  obtain ⟨f₁, f₂, e, h1, h2⟩ := spin_split D.hm D.hn f
  have hb : (0 : ℝ) < b + 1 := by positivity
  have e' : spinB D.hab ξ χ x f = spinB D.hab ξ χ x f₁ + spinB D.hab ξ χ x f₂ := by
    rw [e]; exact ((spinBl D.hab ξ χ) x).map_add f₁ f₂
  have u1 := D.double_xx x f₁
  have u2 := D.double_xy x f₂
  have hx := D.spinQ_nonneg x
  have hS := D.spinS_nonneg f
  have dx := D.Dx_ge
  have dy := D.hDy
  set c := 15 + 8 * √((m : ℝ) * (m + 1)) with hc
  have v1 : spinB D.hab ξ χ x f₁ ^ 2 ≤ c ^ 2 / (b + 1) ^ 2 * (spinQ m x * spinS m n f) := u1.trans (by
    rw [div_pow]; gcongr)
  have v2 : spinB D.hab ξ χ x f₂ ^ 2 ≤ Real.pi ^ 2 / (b + 1) ^ 2 * (spinQ m x * spinS m n f) := u2.trans (by
    have : ((b : ℝ) + 1) ^ 2 ≤ Dlt b m * spinDy a n := by
      rw [sq]; exact mul_le_mul dx dy hb.le (hb.le.trans dx)
    have := mul_nonneg hx (D.spinL_nonneg f₂)
    gcongr)
  have e3 : spinC m / (b + 1) ^ 2 * (spinQ m x * spinS m n f) =
      2 * (c ^ 2 / (b + 1) ^ 2 * (spinQ m x * spinS m n f) +
        Real.pi ^ 2 / (b + 1) ^ 2 * (spinQ m x * spinS m n f)) := by unfold spinC; rw [← hc]; ring
  rw [e', e3]
  nlinarith [sq_nonneg (spinB D.hab ξ χ x f₁ - spinB D.hab ξ χ x f₂)]

end SpinData

end LowerDegrees
