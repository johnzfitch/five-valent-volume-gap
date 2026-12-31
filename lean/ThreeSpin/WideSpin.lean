/-
Helper for Section 6 of "The Three-Spin Limit of the Five-Valent Volume Operator": the eigenbasis of the
second chain `2 J_x` in the spin `a/2`, with positive first entries.

* `inv_spin_basis`: the basis, `χ_l(0)² = binom(a, l) / 2^a`;
* `spin_entry`: the entries as monic polynomials;
* `spin_moment_two`: `∑_j (2j - a)² χ_l(j)² = a + 2 l (a - l)`; `spin_moment_one`: the mean is zero.
-/
import ThreeSpin.InverseCasimir

namespace ThreeSpin

open Matrix Finset VolumeGap UniformGap UniformGap.FreeRowAux Polynomial

theorem inv_spin_basis (a : ℕ) : ∃ χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ,
    EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ ∧
      ∀ k, 0 < χ k 0 ∧ χ k 0 ^ 2 = (Nat.choose a k : ℝ) / 2 ^ a := by
  obtain ⟨ψ, h1, h2, h3, h4, -⟩ := spin_eigenbasis a
  have hne : ∀ k, ψ k 0 ≠ 0 := fun k h => by
    have h5 := h4 k
    have : (0 : ℝ) < Nat.choose a k := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.1 k.2)
    rw [h, zero_pow two_ne_zero] at h5
    have : (0 : ℝ) < (Nat.choose a k : ℝ) / 2 ^ a := by positivity
    linarith
  set σ : Fin (a + 1) → ℝ := fun k => if 0 < ψ k 0 then 1 else -1 with hσ
  have hσ2 : ∀ k, σ k * σ k = 1 := fun k => by rw [hσ]; dsimp only; split_ifs <;> norm_num
  refine ⟨Matrix.of fun k => σ k • ψ k, EigBasis.of_family (jacobi_isHermitian _ _) (fun k => ?_)
    (fun k l => ?_) (fun i j => ?_), fun k => ⟨?_, ?_⟩⟩
  · have := h1 k
    rw [starkNode_eq_nd] at this
    rw [mulVec_smul, this, smul_comm]
  · rw [smul_dotProduct, dotProduct_smul, h2]
    split_ifs with h
    · rw [h, smul_eq_mul, smul_eq_mul, mul_one, hσ2]
    · simp
  · rw [← h3]
    refine sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination ψ k i * ψ k j * hσ2 k
  · rw [of_apply, Pi.smul_apply, smul_eq_mul, hσ]
    dsimp only
    split_ifs with h
    · linarith
    · have := lt_of_le_of_ne (not_lt.1 h) (hne k); linarith
  · rw [of_apply, Pi.smul_apply, smul_eq_mul, mul_pow, sq (σ k), hσ2, one_mul, h4]

/-- The squared links `j (a + 1 - j)`. -/
noncomputable def spinS (a : ℕ) (j : ℕ) : ℝ := (j : ℝ) * (a + 1 - j)

variable {a : ℕ} {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

lemma spin_entry (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (l j : Fin (a + 1)) :
    χ l j * linkProd (spinLink a) j = χ l 0 * pv (spinS a) j (nd a l) := by
  have h : jacobi (a + 1) (spinLink a) *ᵥ χ l = nd a l • χ l := by
    funext i
    have h1 := congrFun (congrFun hχ.eig l) i
    rw [diagonal_mul, Matrix.mul_apply] at h1
    rw [Pi.smul_apply, smul_eq_mul, ← h1]
    change ∑ k, jacobi (a + 1) (spinLink a) i k * χ l k = _
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    congr 1
    exact congrFun (congrFun hχ.symm k) i
  have := jacobi_eigenvector_entry (by omega) h j
  rw [monoPoly_congr (s := fun j => spinLink a j ^ 2) (s' := spinS a) _ fun i h1 hi =>
    Real.sq_sqrt (spinLink_sq_pos h1 (by omega)).le] at this
  exact this

lemma spin_link_ne (j : Fin (a + 1)) : linkProd (spinLink a) j ≠ 0 :=
  linkProd_ne_zero (fun _ h1 hj => (spinLink_pos h1 hj).ne') j.2

/-- `2 J_z` in the basis of `2 J_x`. -/
lemma spin_row (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (h0 : ∀ k, 0 < χ k 0 ∧ χ k 0 ^ 2 = (Nat.choose a k : ℝ) / 2 ^ a) (l : Fin (a + 1)) :
    ∃ u v : ℝ, u ^ 2 = ((a : ℝ) - l) * (l + 1) ∧ v ^ 2 = (l : ℝ) * (a - l + 1) ∧
      ∀ j : Fin (a + 1), (2 * (j : ℝ) - a) * χ l j =
        (if h : (l : ℕ) + 1 < a + 1 then u * χ ⟨l + 1, h⟩ j else 0) +
        (if h : 1 ≤ (l : ℕ) then v * χ ⟨l - 1, by omega⟩ j else 0) := by
  have e4 : ((a : ℝ) - nd a l) / 2 = a - l := by unfold nd; ring
  have e5 : ((a : ℝ) + nd a l) / 2 = l := by unfold nd; ring
  refine ⟨if h : (l : ℕ) + 1 < a + 1 then -((a - l) * (χ l 0 / χ ⟨l + 1, h⟩ 0)) else 0,
    if h : 1 ≤ (l : ℕ) then -(l * (χ l 0 / χ ⟨l - 1, by omega⟩ 0)) else 0, ?_, ?_, fun j => ?_⟩
  · split_ifs with h
    · have h1 := (h0 ⟨l + 1, h⟩).2
      have hc : (Nat.choose a (l + 1) : ℝ) * (l + 1) = Nat.choose a l * (a - l) := by
        have := Nat.choose_succ_right_eq a l
        rw [← Nat.cast_sub (by omega)]; exact_mod_cast this
      have hp : (0 : ℝ) < Nat.choose a (l + 1) := by exact_mod_cast Nat.choose_pos (by omega)
      rw [neg_sq, mul_pow, div_pow, (h0 l).2, h1]
      dsimp only
      field_simp
      linear_combination (-((a : ℝ) - l)) * hc
    · have : (l : ℝ) = a := by exact_mod_cast (by omega : (l : ℕ) = a)
      rw [this]; ring
  · split_ifs with h
    · have h1 := (h0 ⟨l - 1, by omega⟩).2
      have hc : (Nat.choose a l : ℝ) * l = Nat.choose a (l - 1) * (a - l + 1) := by
        have := Nat.choose_succ_right_eq a (l - 1)
        rw [Nat.sub_add_cancel h] at this
        have e : ((a - ((l : ℕ) - 1) : ℕ) : ℝ) = a - l + 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub h]; push_cast; ring
        rw [← e]; exact_mod_cast this
      have hp : (0 : ℝ) < Nat.choose a (l - 1) := by exact_mod_cast Nat.choose_pos (by omega)
      rw [neg_sq, mul_pow, div_pow, (h0 l).2, h1]
      dsimp only
      field_simp
      linear_combination hc
    · have : (l : ℝ) = 0 := by exact_mod_cast (by omega : (l : ℕ) = 0)
      rw [this]; ring
  · refine mul_right_cancel₀ (spin_link_ne j) ?_
    have hd := spin_dual a j (nd a l)
    rw [e4, e5] at hd
    have e := spin_entry hχ l j
    change (a : ℝ) * pv (spinS a) j (nd a l) - (a - l) * pv (spinS a) j (nd a l + 2) -
      l * pv (spinS a) j (nd a l - 2) = 2 * j * pv (spinS a) j (nd a l) at hd
    have e1 : (if h : (l : ℕ) + 1 < a + 1 then (if h : (l : ℕ) + 1 < a + 1 then
        -((a - l) * (χ l 0 / χ ⟨l + 1, h⟩ 0)) else 0) * χ ⟨l + 1, h⟩ j else 0) *
        linkProd (spinLink a) j = -(χ l 0 * ((a - l) * pv (spinS a) j (nd a l + 2))) := by
      split_ifs with h
      · have e' := spin_entry hχ ⟨l + 1, h⟩ j
        have := (h0 ⟨l + 1, h⟩).1.ne'
        rw [mul_assoc, e', nd_add_two]; field_simp
      · have : (l : ℝ) = a := by exact_mod_cast (by omega : (l : ℕ) = a)
        rw [this]; ring
    have e2 : (if h : 1 ≤ (l : ℕ) then (if h : 1 ≤ (l : ℕ) then
        -(l * (χ l 0 / χ ⟨l - 1, by omega⟩ 0)) else 0) * χ ⟨l - 1, by omega⟩ j else 0) *
        linkProd (spinLink a) j = -(χ l 0 * (l * pv (spinS a) j (nd a l - 2))) := by
      split_ifs with h
      · have e' := spin_entry hχ ⟨l - 1, by omega⟩ j
        have := (h0 ⟨l - 1, by omega⟩).1.ne'
        have e3 : nd a l - 2 = nd a ((l : ℕ) - 1) := by
          have := nd_add_two a ((l : ℕ) - 1)
          rw [Nat.sub_add_cancel h] at this; linarith
        rw [mul_assoc, e', e3]; field_simp
      · have : (l : ℝ) = 0 := by exact_mod_cast (by omega : (l : ℕ) = 0)
        rw [this]; ring
    rw [add_mul, e1, e2]
    linear_combination (2 * (j : ℝ) - a) * e - χ l 0 * hd

theorem spin_moments (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (h0 : ∀ k, 0 < χ k 0 ∧ χ k 0 ^ 2 = (Nat.choose a k : ℝ) / 2 ^ a) (l : Fin (a + 1)) :
    ∑ j : Fin (a + 1), (2 * (j : ℝ) - a) * χ l j ^ 2 = 0 ∧
      ∑ j : Fin (a + 1), (2 * (j : ℝ) - a) ^ 2 * χ l j ^ 2 = (a : ℝ) + 2 * (l : ℝ) * (a - l) := by
  obtain ⟨u, v, hu, hv, h⟩ := spin_row hχ h0 l
  have o := eig_orth hχ
  set A : Fin (a + 1) → ℝ := fun j => if h : (l : ℕ) + 1 < a + 1 then u * χ ⟨l + 1, h⟩ j else 0
  set B : Fin (a + 1) → ℝ := fun j => if h : 1 ≤ (l : ℕ) then v * χ ⟨l - 1, by omega⟩ j else 0
  have h' : ∀ j : Fin (a + 1), (2 * (j : ℝ) - a) * χ l j = A j + B j := h
  have a1 : ∑ j, A j * χ l j = 0 := by
    simp only [A]
    split_ifs with hh
    · simp_rw [mul_assoc]
      rw [← mul_sum, o, ite_eq_right (fun e => by
        have := congrArg Fin.val e; dsimp only at this; omega), mul_zero]
    · simp
  have a2 : ∑ j, B j * χ l j = 0 := by
    simp only [B]
    split_ifs with hh
    · simp_rw [mul_assoc]
      rw [← mul_sum, o, ite_eq_right (fun e => by
        have := congrArg Fin.val e; dsimp only at this; omega), mul_zero]
    · simp
  have a3 : ∑ j, A j * A j = u ^ 2 := by
    simp only [A]
    split_ifs with hh
    · calc _ = ∑ j, u ^ 2 * (χ ⟨l + 1, hh⟩ j * χ ⟨l + 1, hh⟩ j) :=
            sum_congr rfl fun j _ => by ring
        _ = _ := by rw [← mul_sum, o, ite_eq_left rfl, mul_one]
    · have : (l : ℝ) = a := by exact_mod_cast (by omega : (l : ℕ) = a)
      rw [hu, this]; simp
  have a4 : ∑ j, B j * B j = v ^ 2 := by
    simp only [B]
    split_ifs with hh
    · calc _ = ∑ j, v ^ 2 * (χ ⟨l - 1, by omega⟩ j * χ ⟨l - 1, by omega⟩ j) :=
            sum_congr rfl fun j _ => by ring
        _ = _ := by rw [← mul_sum, o, ite_eq_left rfl, mul_one]
    · have : (l : ℝ) = 0 := by exact_mod_cast (by omega : (l : ℕ) = 0)
      rw [hv, this]; simp
  have a5 : ∑ j, A j * B j = 0 := by
    simp only [A, B]
    split_ifs with h1 h2
    · calc _ = ∑ j, u * v * (χ ⟨l + 1, h1⟩ j * χ ⟨l - 1, by omega⟩ j) :=
            sum_congr rfl fun j _ => by ring
        _ = _ := by
          rw [← mul_sum, o, ite_eq_right (fun e => by
            have := congrArg Fin.val e; dsimp only at this; omega), mul_zero]
    all_goals simp
  constructor
  · calc _ = ∑ j, (A j * χ l j + B j * χ l j) := sum_congr rfl fun j _ => by
          rw [← add_mul, ← h' j]; ring
      _ = 0 := by rw [sum_add_distrib, a1, a2, add_zero]
  · calc _ = ∑ j, (A j * A j + 2 * (A j * B j) + B j * B j) := sum_congr rfl fun j _ => by
          rw [show A j * A j + 2 * (A j * B j) + B j * B j = (A j + B j) ^ 2 by ring, ← h' j]; ring
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, a3, a4, a5, hu, hv]; ring

end ThreeSpin
