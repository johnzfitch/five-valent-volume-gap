/-
Three spins coupled to a fixed total: the second Casimir as a tridiagonal operator in the first pair spin `l`, in a gauge in which all coefficients are rational,
and its action on the products `Γ(l + 1 - s) / Γ(l + 1 + s)` (the ladder in `MULTIPLIER.md`).

The labels are `l = α, α + 1, …, α + n - 1`, `A = α + n`, with `|β| ≤ α` and `A ≤ C`.
-/
import Mathlib

namespace PairingMeasurements.Radial

open Finset Polynomial

/-- The parameters of a sector. -/
structure Dat where
  /-- the number of states -/
  n : ℕ
  /-- the least label -/
  al : ℝ
  /-- the other difference of the spins -/
  be : ℝ
  /-- the larger one of the two sums of spins, plus one -/
  C : ℝ
  hn : 0 < n
  hbe : |be| ≤ al
  hC : al + n ≤ C

namespace Dat

variable (D : Dat)

lemma al_nonneg : 0 ≤ D.al := (abs_nonneg _).trans D.hbe

/-- The upper end `A = α + n`. -/
def A : ℝ := D.al + D.n

/-- The label with the number `i`. -/
def ell (i : ℕ) : ℝ := D.al + i

lemma ell_nonneg (i : ℕ) : 0 ≤ D.ell i := add_nonneg D.al_nonneg i.cast_nonneg

/-- `σ = 1 + (α + β + C - A) / 2`. -/
noncomputable def sig : ℝ := 1 + (D.al + D.be + D.C - D.A) / 2

/-- The diagonal. -/
noncomputable def vd (l : ℝ) : ℝ := (D.A ^ 2 + D.C ^ 2 + D.al ^ 2 + D.be ^ 2 - 2) / 4 - l * (l + 1) / 2 - D.al * D.be * D.A * D.C / (2 * l * (l + 1))

/-- The coefficient of the lower neighbour. -/
noncomputable def ca (l : ℝ) : ℝ := (l - D.al) * (l - D.be) * (D.A + l) * (D.C - l) / (2 * l * (2 * l + 1))

/-- The coefficient of the upper neighbour. -/
noncomputable def cb (l : ℝ) : ℝ := (l + 1 + D.al) * (l + 1 + D.be) * (D.A - l - 1) * (D.C + l + 1) / (2 * (l + 1) * (2 * l + 1))

/-- The second Casimir, on functions of the number `i` of the label. -/
noncomputable def opV (y : ℕ → ℝ) (i : ℕ) : ℝ := D.vd (D.ell i) * y i - D.ca (D.ell i) * y (i - 1) - D.cb (D.ell i) * y (i + 1)

lemma ca_zero : D.ca (D.ell 0) = 0 := by simp [ca, ell]

lemma cb_last {i : ℕ} (hi : i + 1 = D.n) : D.cb (D.ell i) = 0 := by
  have : D.A - D.ell i - 1 = 0 := by unfold A ell; rw [← hi]; push_cast; ring
  simp [cb, this]

lemma ca_pos {i : ℕ} (hi : i + 1 < D.n) : 0 < D.ca (D.ell (i + 1)) := by
  have h0 := D.al_nonneg
  have h1 := abs_le.1 D.hbe
  have h2 := D.hC
  have hi' : (i : ℝ) + 1 < D.n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  unfold ca A ell; push_cast
  have a1 : 0 < D.al + ((i : ℝ) + 1) - D.al := by linarith
  have a2 : 0 < D.al + ((i : ℝ) + 1) - D.be := by linarith
  have a3 : 0 < D.al + D.n + (D.al + ((i : ℝ) + 1)) := by linarith
  have a4 : 0 < D.C - (D.al + ((i : ℝ) + 1)) := by linarith
  have a5 : 0 < D.al + ((i : ℝ) + 1) := by linarith
  positivity

lemma cb_pos {i : ℕ} (hi : i + 1 < D.n) : 0 < D.cb (D.ell i) := by
  have h0 := D.al_nonneg
  have h1 := abs_le.1 D.hbe
  have h2 := D.hC
  have hi' : (i : ℝ) + 1 < D.n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  unfold cb A ell
  have a1 : 0 < D.al + i + 1 + D.al := by linarith
  have a2 : 0 < D.al + i + 1 + D.be := by linarith
  have a3 : 0 < D.al + D.n - (D.al + i) - 1 := by linarith
  have a4 : 0 < D.C + (D.al + i) + 1 := by linarith
  have a5 : 0 < D.al + (i : ℝ) + 1 := by linarith
  have a6 : 0 < 2 * (D.al + (i : ℝ)) + 1 := by linarith
  positivity

/-! ### The products -/

/-- `Γ(l + 1 - s) / Γ(l + 1 + s)` without the factors that do not depend on `l`. -/
noncomputable def z (i : ℕ) (s : ℝ) : ℝ := (∏ j ∈ range i, (D.al + 1 + j - s)) * ∏ j ∈ Ico i D.n, (D.al + 1 + j + s)

/-- The same product at `s + 1`, without its last factor. -/
noncomputable def r (i : ℕ) (s : ℝ) : ℝ := (∏ j ∈ range i, (D.al + j - s)) * ∏ j ∈ Ico (i + 1) D.n, (D.al + 1 + j + s)

lemma z_shift {i : ℕ} (hi : i < D.n) (s : ℝ) : D.z i (s + 1) = D.r i s * (D.A + s + 1) := by
  unfold z r A
  have h1 : ∀ j : ℕ, D.al + 1 + j - (s + 1) = D.al + j - s := fun j => by ring
  have h2 : ∏ j ∈ Ico i D.n, (D.al + 1 + j + (s + 1)) = ∏ j ∈ Ico (i + 1) (D.n + 1), (D.al + 1 + j + s) := by
    rw [prod_Ico_add' (fun j : ℕ => D.al + 1 + (j : ℝ) + s) i D.n 1 |>.symm]
    refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  simp_rw [h1]
  rw [h2, prod_Ico_succ_top (by omega)]
  ring

/-- **The ladder.** -/
theorem ladder {i : ℕ} (hi : i < D.n) (s : ℝ) :
    D.opV (fun i => D.z i s) i = (D.sig - s) * (D.sig - s - 1) * D.z i s + (s - D.be) * (D.C - s) * (D.A + s) * D.r i s := by
  have h0 := D.al_nonneg
  rcases i with _ | i
  · have e0 : D.z 0 s = (D.al + 1 + s) * ∏ j ∈ Ico 1 D.n, (D.al + 1 + j + s) := by
      unfold z; rw [prod_eq_prod_Ico_succ_bot hi]; simp
    have e1 : D.z 1 s = (D.al + 1 - s) * ∏ j ∈ Ico 1 D.n, (D.al + 1 + j + s) := by unfold z; simp
    have e2 : D.r 0 s = ∏ j ∈ Ico 1 D.n, (D.al + 1 + j + s) := by unfold r; simp
    unfold opV
    beta_reduce
    rw [D.ca_zero, zero_mul, sub_zero, zero_add, e0, e1, e2]
    generalize ∏ j ∈ Ico 1 D.n, (D.al + 1 + (j : ℝ) + s) = Q
    have key : D.vd (D.ell 0) * (D.al + 1 + s) - D.cb (D.ell 0) * (D.al + 1 - s) = (D.sig - s) * (D.sig - s - 1) * (D.al + 1 + s) + (s - D.be) * (D.C - s) * (D.A + s) := by
      have e : D.ell 0 = D.al := by simp [ell]
      rw [e]
      unfold vd cb sig
      generalize D.A = A
      rcases h0.eq_or_lt with h | h
      · have hb : D.be = 0 := by have := D.hbe; rw [← h] at this; exact abs_nonpos_iff.1 this
        rw [← h, hb]; norm_num; ring
      · field_simp; ring
    linear_combination Q * key
  · have a : (0 : ℝ) ≤ i := i.cast_nonneg
    have l0 : 0 < D.ell (i + 1) := by unfold ell; push_cast; linarith
    have el : D.ell (i + 1) = D.al + 1 + i := by unfold ell; push_cast; ring
    have b1 : ∏ j ∈ Ico (i + 1) D.n, (D.al + 1 + (j : ℝ) + s) = (D.ell (i + 1) + 1 + s) * ∏ j ∈ Ico (i + 2) D.n, (D.al + 1 + (j : ℝ) + s) := by
      rw [prod_eq_prod_Ico_succ_bot hi, el]; push_cast; ring
    have b0 : ∏ j ∈ Ico i D.n, (D.al + 1 + (j : ℝ) + s) = (D.ell (i + 1) + s) * ((D.ell (i + 1) + 1 + s) * ∏ j ∈ Ico (i + 2) D.n, (D.al + 1 + (j : ℝ) + s)) := by
      rw [prod_eq_prod_Ico_succ_bot (by omega), b1, el]
    have e0 : D.z i s = (D.ell (i + 1) + s) * (D.ell (i + 1) + 1 + s) * ((∏ j ∈ range i, (D.al + 1 + (j : ℝ) - s)) * ∏ j ∈ Ico (i + 2) D.n, (D.al + 1 + (j : ℝ) + s)) := by
      unfold z; rw [b0]; ring
    have e1 : D.z (i + 1) s = (D.ell (i + 1) - s) * (D.ell (i + 1) + 1 + s) * ((∏ j ∈ range i, (D.al + 1 + (j : ℝ) - s)) * ∏ j ∈ Ico (i + 2) D.n, (D.al + 1 + (j : ℝ) + s)) := by
      unfold z; rw [b1, prod_range_succ, el]; ring
    have e2 : D.z (i + 2) s = (D.ell (i + 1) - s) * (D.ell (i + 1) + 1 - s) * ((∏ j ∈ range i, (D.al + 1 + (j : ℝ) - s)) * ∏ j ∈ Ico (i + 2) D.n, (D.al + 1 + (j : ℝ) + s)) := by
      unfold z; rw [prod_range_succ, prod_range_succ, el]; push_cast; ring
    have e3 : D.r (i + 1) s = (D.al - s) * ((∏ j ∈ range i, (D.al + 1 + (j : ℝ) - s)) * ∏ j ∈ Ico (i + 2) D.n, (D.al + 1 + (j : ℝ) + s)) := by
      unfold r; rw [prod_range_succ']
      have : ∀ j : ℕ, D.al + ((j + 1 : ℕ) : ℝ) - s = D.al + 1 + j - s := fun j => by push_cast; ring
      simp_rw [this]; push_cast; ring
    unfold opV
    simp only [Nat.add_sub_cancel]
    rw [show i + 1 + 1 = i + 2 from rfl, e0, e1, e2, e3]
    generalize (∏ j ∈ range i, (D.al + 1 + (j : ℝ) - s)) * ∏ j ∈ Ico (i + 2) D.n, (D.al + 1 + (j : ℝ) + s) = Q
    generalize D.ell (i + 1) = l at l0
    have key : D.vd l * ((l - s) * (l + 1 + s)) - D.ca l * ((l + s) * (l + 1 + s)) - D.cb l * ((l - s) * (l + 1 - s)) =
        (D.sig - s) * (D.sig - s - 1) * ((l - s) * (l + 1 + s)) + (s - D.be) * (D.C - s) * (D.A + s) * (D.al - s) := by
      unfold vd ca cb sig
      generalize D.A = A
      field_simp; ring
    linear_combination Q * key

/-! ### The weight -/

/-- The weight that makes `V` symmetric. -/
structure Weight (W : ℕ → ℝ) : Prop where
  pos : ∀ i, i < D.n → 0 < W i
  step : ∀ i, i + 1 < D.n → W (i + 1) * D.ca (D.ell (i + 1)) = W i * D.cb (D.ell i)

variable {D} {W : ℕ → ℝ}

lemma symm (hW : D.Weight W) (x y : ℕ → ℝ) : ∑ i ∈ range D.n, W i * D.opV x i * y i = ∑ i ∈ range D.n, W i * x i * D.opV y i := by
  have h : ∀ x y : ℕ → ℝ, ∑ i ∈ range D.n, W i * D.ca (D.ell i) * x (i - 1) * y i = ∑ i ∈ range D.n, W i * D.cb (D.ell i) * y (i + 1) * x i := fun x y => by
    obtain ⟨m, hm⟩ : ∃ m, D.n = m + 1 := ⟨D.n - 1, by have := D.hn; omega⟩
    rw [hm, sum_range_succ', sum_range_succ, D.ca_zero, D.cb_last hm.symm]
    simp only [mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    refine sum_congr rfl fun i hi => ?_
    have := hW.step i (by have := mem_range.1 hi; omega)
    rw [this]; ring
  have h1 := h x y
  have h2 := h y x
  have e : ∀ x y : ℕ → ℝ, ∑ i ∈ range D.n, W i * D.opV x i * y i = ∑ i ∈ range D.n, W i * D.vd (D.ell i) * x i * y i -
      ∑ i ∈ range D.n, W i * D.ca (D.ell i) * x (i - 1) * y i - ∑ i ∈ range D.n, W i * D.cb (D.ell i) * x (i + 1) * y i := fun x y => by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold opV; ring
  have e3 : ∑ i ∈ range D.n, W i * x i * D.opV y i = ∑ i ∈ range D.n, W i * D.opV y i * x i := sum_congr rfl fun i _ => by ring
  rw [e3, e, e, h1, h2]
  have e4 : ∑ i ∈ range D.n, W i * D.vd (D.ell i) * x i * y i = ∑ i ∈ range D.n, W i * D.vd (D.ell i) * y i * x i := sum_congr rfl fun i _ => by ring
  rw [e4]; ring

end Dat

end PairingMeasurements.Radial
