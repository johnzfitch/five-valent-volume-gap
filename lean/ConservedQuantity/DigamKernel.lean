/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 1: the matrix of `ψ(1 + k)`, `k` the second pair spin, in the basis of the first pair spin. Its entry
`(i, j)` is small if the rows `1 + i` and `1 + j` have a large ratio (`ent_far`).
-/
import PairingMeasurements.StateFrame

namespace ConservedQuantity.Digam

open Finset PairingMeasurements PairingMeasurements.Radial PairingMeasurements.Wave

variable {D : Dat} {W : ℕ → ℝ} {P : ℕ → ℕ → ℝ}

lemma step_factor {x a b A C : ℝ} (hb : |b| ≤ a) (hx : a < x) (hxA : x < A) (hAC : A ≤ C) :
    (x + a) * (x + b) * ((A - x) * (C + x)) * ((x - a) * (x - a)) ≤ (x - a) * (x - b) * ((A + x) * (C - x)) * ((x + a) * (x + a)) := by
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have ha : 0 ≤ a := (abs_nonneg b).trans hb
  have h1 : (x + b) * (x - a) ≤ (x - b) * (x + a) := by nlinarith
  have h2 : (A - x) * (C + x) ≤ (A + x) * (C - x) := by nlinarith
  have h3 : 0 ≤ (x + b) * (x - a) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (A - x) * (C + x) := mul_nonneg (by linarith) (by linarith)
  have h5 := mul_le_mul h1 h2 h4 (h3.trans h1)
  have h6 : 0 ≤ (x + a) * (x - a) := mul_nonneg (by linarith) (by linarith)
  calc _ = (x + a) * (x - a) * ((x + b) * (x - a) * ((A - x) * (C + x))) := by ring
    _ ≤ (x + a) * (x - a) * ((x - b) * (x + a) * ((A + x) * (C - x))) := mul_le_mul_of_nonneg_left h5 h6
    _ = _ := by ring

/-- The weight against the square of `R`. -/
lemma weight_step (hW : D.Weight W) {i : ℕ} (hi : i + 1 < D.n) : W (i + 1) * (D.R i ^ 2 * (2 * D.ell i + 1)) ≤ W i * (D.R (i + 1) ^ 2 * (2 * D.ell (i + 1) + 1)) := by
  have h := hW.step i hi
  have hw := hW.pos i (by omega)
  have hw' := hW.pos (i + 1) hi
  have hR := D.R_pos i
  have ha : 0 ≤ D.al := (abs_nonneg _).trans D.hbe
  have e : D.ell (i + 1) = D.ell i + 1 := D.ell_succ i
  have hl : D.al ≤ D.ell i := by unfold Dat.ell; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
  have hA : D.ell i + 1 < D.A := by
    unfold Dat.ell Dat.A
    have : ((i + 1 : ℕ) : ℝ) < D.n := by exact_mod_cast hi
    push_cast at this; linarith
  have hC : D.A ≤ D.C := D.hC
  have hR' := D.R_succ i
  rw [e] at h hR' ⊢
  set x := D.ell i + 1 with hx
  have hl' : D.ell i = x - 1 := by rw [hx]; ring
  rw [hl'] at h hl ⊢
  have sf := step_factor D.hbe (show D.al < x by linarith) hA hC
  obtain ⟨b1, b2⟩ := abs_le.1 D.hbe
  have p1 : 0 < x - D.al := by linarith
  have p2 : 0 < 2 * x - 1 := by linarith
  have p3 : 0 < 2 * x + 1 := by linarith
  have p4 : 0 < x := by linarith
  have p5 : 0 < (x - D.al) * (x - D.be) * ((D.A + x) * (D.C - x)) := by
    have : 0 < x - D.be := by linarith
    have : 0 < D.A + x := by linarith
    have : 0 < D.C - x := by linarith
    positivity
  have h' : W (i + 1) * ((x - D.al) * (x - D.be) * ((D.A + x) * (D.C - x))) * (2 * x - 1) = W i * ((x + D.al) * (x + D.be) * ((D.A - x) * (D.C + x))) * (2 * x + 1) := by
    unfold Dat.ca Dat.cb at h
    have q1 : 2 * (x - 1 + 1) * (2 * (x - 1) + 1) ≠ 0 := by
      rw [show 2 * (x - 1 + 1) * (2 * (x - 1) + 1) = 2 * x * (2 * x - 1) by ring]; positivity
    have q2 : 2 * x * (2 * x + 1) ≠ 0 := by positivity
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff q2 q1] at h
    have : (2 * x) * (W (i + 1) * ((x - D.al) * (x - D.be) * ((D.A + x) * (D.C - x))) * (2 * x - 1)) = (2 * x) * (W i * ((x + D.al) * (x + D.be) * ((D.A - x) * (D.C + x))) * (2 * x + 1)) := by
      linear_combination h
    exact mul_left_cancel₀ (by positivity) this
  rw [hR', show 2 * (x - 1) + 1 = 2 * x - 1 by ring]
  refine le_of_mul_le_mul_right ?_ (mul_pos p5 (pow_pos p1 2))
  calc W (i + 1) * (D.R i ^ 2 * (2 * x - 1)) * ((x - D.al) * (x - D.be) * ((D.A + x) * (D.C - x)) * (x - D.al) ^ 2)
      = D.R i ^ 2 * W i * (2 * x + 1) * ((x + D.al) * (x + D.be) * ((D.A - x) * (D.C + x)) * ((x - D.al) * (x - D.al))) := by linear_combination D.R i ^ 2 * (x - D.al) ^ 2 * h'
    _ ≤ D.R i ^ 2 * W i * (2 * x + 1) * ((x - D.al) * (x - D.be) * ((D.A + x) * (D.C - x)) * ((x + D.al) * (x + D.al))) := mul_le_mul_of_nonneg_left sf (by positivity)
    _ = _ := by field_simp

lemma weight_le (hW : D.Weight W) {i j : ℕ} (hij : j ≤ i) (hi : i < D.n) : W i * (D.R j ^ 2 * (2 * D.ell j + 1)) ≤ W j * (D.R i ^ 2 * (2 * D.ell i + 1)) := by
  induction i, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ i hij ih =>
    have h1 := ih (by omega)
    have h2 := weight_step hW hi
    have ha : 0 ≤ D.al := (abs_nonneg _).trans D.hbe
    have hl : ∀ i, 0 < D.R i ^ 2 * (2 * D.ell i + 1) := fun i => by
      have := D.R_pos i
      have : 0 ≤ D.ell i := by unfold Dat.ell; positivity
      positivity
    refine le_of_mul_le_mul_right ?_ (hl i)
    calc _ = W (i + 1) * (D.R i ^ 2 * (2 * D.ell i + 1)) * (D.R j ^ 2 * (2 * D.ell j + 1)) := by ring
      _ ≤ W i * (D.R (i + 1) ^ 2 * (2 * D.ell (i + 1) + 1)) * (D.R j ^ 2 * (2 * D.ell j + 1)) := mul_le_mul_of_nonneg_right h2 (hl j).le
      _ = W i * (D.R j ^ 2 * (2 * D.ell j + 1)) * (D.R (i + 1) ^ 2 * (2 * D.ell (i + 1) + 1)) := by ring
      _ ≤ W j * (D.R i ^ 2 * (2 * D.ell i + 1)) * (D.R (i + 1) ^ 2 * (2 * D.ell (i + 1) + 1)) := mul_le_mul_of_nonneg_right h1 (hl _).le
      _ = _ := by ring

/-- The square of the kernel. -/
lemma ker_sq (hW : D.Weight W) {i j : ℕ} (hij : j < i) (hi : i < D.n) :
    (√(W i) * √(W j) * D.ker W i j) ^ 2 ≤ (2 * D.ell i + 1) * (2 * D.ell j + 1) / ((D.ell i - D.ell j) * (D.ell i + D.ell j + 1)) ^ 2 := by
  have h := weight_le hW hij.le hi
  have wi := hW.pos i hi
  have wj := hW.pos j (by omega)
  have Ri := D.R_pos i
  have Rj := D.R_pos j
  have ha : 0 ≤ D.al := (abs_nonneg _).trans D.hbe
  have hd : 0 < (D.ell i - D.ell j) * (D.ell i + D.ell j + 1) := by
    have : (j : ℝ) < i := by exact_mod_cast hij
    refine mul_pos ?_ ?_ <;> unfold Dat.ell
    · linarith
    · positivity
  have hl : 0 < 2 * D.ell j + 1 := by unfold Dat.ell; positivity
  unfold Dat.ker
  set d := (D.ell i - D.ell j) * (D.ell i + D.ell j + 1)
  rw [mul_pow, mul_pow, Real.sq_sqrt wi.le, Real.sq_sqrt wj.le, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h (show 0 ≤ W j * (2 * D.ell j + 1) * d ^ 2 by positivity)
  linarith

/-- **Far entries are small**: if `Λ (1 + j) ≤ 1 + i`, the square of the entry is at most `K Λ⁻² / ((1 + i) (1 + j))`. -/
lemma ker_far {al : ℝ} (hal : D.al = al) (hW : D.Weight W) {i j : ℕ} {Λ : ℝ} (hΛ : 2 ≤ Λ) (h : Λ * (1 + j) ≤ 1 + i) (hi : i < D.n) :
    (√(W i) * √(W j) * D.ker W i j) ^ 2 ≤ 16 * (2 * al + 1) ^ 2 * 4 / Λ ^ 2 * (1 / ((1 + (i : ℝ)) * (1 + j))) := by
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have hij : j < i := by
    have : (j : ℝ) < i := by nlinarith
    exact_mod_cast this
  have ha : 0 ≤ al := by rw [← hal]; exact (abs_nonneg _).trans D.hbe
  refine (ker_sq hW hij hi).trans ?_
  unfold Dat.ell
  rw [hal]
  have u1 : (1 + (i : ℝ)) / 2 ≤ al + i - (al + j) := by nlinarith
  have u2 : (1 + (i : ℝ)) / 2 ≤ al + i + (al + j) + 1 := by linarith
  have u3 : 2 * (al + i) + 1 ≤ 2 * (2 * al + 1) * (1 + i) := by nlinarith [(i.cast_nonneg : (0 : ℝ) ≤ i), mul_nonneg ha (i.cast_nonneg : (0 : ℝ) ≤ i)]
  have u4 : 2 * (al + j) + 1 ≤ 2 * (2 * al + 1) * (1 + j) := by nlinarith [mul_nonneg ha hj0]
  have p1 : (0 : ℝ) < 1 + i := by positivity
  have p2 : (0 : ℝ) < 1 + j := by positivity
  have v1 : ((1 + (i : ℝ)) / 2 * ((1 + i) / 2)) ^ 2 ≤ ((al + i - (al + j)) * (al + i + (al + j) + 1)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul u1 u2 (by positivity) (by linarith)) 2
  refine (div_le_div₀ (by positivity) (mul_le_mul u3 u4 (by positivity) (by positivity)) (by positivity) v1).trans ?_
  have v2 : Λ ^ 2 * (1 + (j : ℝ)) ^ 2 ≤ (1 + i) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h 2
  rw [show 16 * (2 * al + 1) ^ 2 * 4 / Λ ^ 2 * (1 / ((1 + (i : ℝ)) * (1 + j))) = 64 * (2 * al + 1) ^ 2 / (Λ ^ 2 * ((1 + i) * (1 + j))) by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_left v2 (show 0 ≤ 4 * (2 * al + 1) ^ 2 * (1 + (i : ℝ)) ^ 2 by positivity)
  linarith

/-- The matrix of `ψ(1 + k)`. -/
noncomputable def mat (D : Dat) (P : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := ∑ κ ∈ range D.n, om D P i κ * dg (1 + D.kay κ) * om D P j κ

lemma mat_symm (i j : ℕ) : mat D P i j = mat D P j i := sum_congr rfl fun κ _ => by ring

lemma mat_ker (h : D.Sys (SectorRow.wgt D) P) (hs : D.sig = D.al + 1) {i j : ℕ} (hij : j < i) (hi : i < D.n) :
    mat D P i j = -(1 / 2) * (√(SectorRow.wgt D i) * √(SectorRow.wgt D j) * D.ker (SectorRow.wgt D) i j) := by
  have h1 := Dat.kernel h j i hij hi
  have h2 : √(SectorRow.wgt D i) * √(SectorRow.wgt D j) * D.ent P D.psm i j = 2 * mat D P i j := by
    unfold Dat.ent mat om
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    unfold Dat.psm Radial.Psi
    rw [hs, sub_self, sub_zero, add_zero, add_comm (D.kay κ) 1]; ring
  rw [h1] at h2
  linarith

/-- **Far entries of the matrix.** -/
theorem mat_far {al : ℝ} (hal : D.al = al) (h : D.Sys (SectorRow.wgt D) P) (hs : D.sig = D.al + 1) {i j : ℕ} {Λ : ℝ} (hΛ : 2 ≤ Λ) (hi : i < D.n) (hj : j < D.n)
    (hf : Λ * (1 + j) ≤ 1 + i ∨ Λ * (1 + i) ≤ 1 + j) : mat D P i j ^ 2 ≤ 16 * (2 * al + 1) ^ 2 / Λ ^ 2 * (1 / ((1 + (i : ℝ)) * (1 + j))) := by
  have key : ∀ {i j : ℕ}, i < D.n → Λ * (1 + j) ≤ 1 + (i : ℝ) → mat D P i j ^ 2 ≤ 16 * (2 * al + 1) ^ 2 / Λ ^ 2 * (1 / ((1 + (i : ℝ)) * (1 + j))) := fun {i j} hi hf => by
    have hij : j < i := by
      have : (j : ℝ) < i := by nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
      exact_mod_cast this
    rw [mat_ker h hs hij hi]
    have := ker_far hal h.weight hΛ hf hi
    rw [mul_pow]
    calc _ ≤ (-(1 / 2)) ^ 2 * (16 * (2 * al + 1) ^ 2 * 4 / Λ ^ 2 * (1 / ((1 + (i : ℝ)) * (1 + j)))) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  rcases hf with hf | hf
  · exact key hi hf
  · rw [mat_symm, mul_comm (1 + (i : ℝ))]; exact key hj hf

end ConservedQuantity.Digam
