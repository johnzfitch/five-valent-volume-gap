/-
The derivatives of the coefficients in `s`: the exact ground state, and the first column of a digamma function of the second pair spin.
-/
import PairingMeasurements.RadialCoef
import PairingMeasurements.ConstNum

namespace PairingMeasurements.Radial

open Finset

/-- The digamma function. -/
noncomputable def dg (x : ℝ) : ℝ := logDeriv Real.Gamma x

/-- `Ψ_t(x) = ½ (ψ(x + 1 - t) + ψ(x + 1 + t))`. -/
noncomputable def Psi (t x : ℝ) : ℝ := (dg (x + 1 - t) + dg (x + 1 + t)) / 2

lemma dg_succ {x : ℝ} (hx : 0 < x) : dg (x + 1) = dg x + 1 / x := ConstNum.psi_succ hx

lemma sum_dg {x : ℝ} (hx : 0 < x) (m : ℕ) : ∑ j ∈ range m, 1 / (x + j) = dg (x + m) - dg x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]; push_cast
    rw [← add_assoc, dg_succ (by positivity)]; ring

lemma sum_dg_rev {x : ℝ} {m : ℕ} (hx : 0 < x - m + 1) : ∑ j ∈ range m, 1 / (x - j) = dg (x + 1) - dg (x - m + 1) := by
  have h := sum_dg hx m
  rw [show x - m + 1 + m = x + 1 by ring] at h
  rw [← h, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast; congr 1; ring

lemma hasDerivAt_prod_sub (s : Finset ℕ) (a : ℕ → ℝ) {x : ℝ} (h : ∀ j ∈ s, a j - x ≠ 0) :
    HasDerivAt (fun y => ∏ j ∈ s, (a j - y)) (-(∏ j ∈ s, (a j - x)) * ∑ j ∈ s, 1 / (a j - x)) x := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | cons i s hi ih =>
    simp only [prod_cons, sum_cons]
    have h1 := ((hasDerivAt_id x).const_sub (a i)).mul (ih fun j hj => h j (mem_cons_of_mem hj))
    refine h1.congr_deriv ?_
    have := h i (mem_cons_self i s)
    simp only [id]
    field_simp; ring

lemma hasDerivAt_prod_add (s : Finset ℕ) (a : ℕ → ℝ) {x : ℝ} (h : ∀ j ∈ s, a j + x ≠ 0) :
    HasDerivAt (fun y => ∏ j ∈ s, (a j + y)) ((∏ j ∈ s, (a j + x)) * ∑ j ∈ s, 1 / (a j + x)) x := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | cons i s hi ih =>
    simp only [prod_cons, sum_cons]
    have h1 := ((hasDerivAt_id x).const_add (a i)).mul (ih fun j hj => h j (mem_cons_of_mem hj))
    refine h1.congr_deriv ?_
    have := h i (mem_cons_self i s)
    simp only [id]
    field_simp

namespace Dat

variable (D : Dat)

/-- The logarithmic derivative of `z_i`. -/
noncomputable def gz (i : ℕ) (s : ℝ) : ℝ := -(∑ j ∈ range i, 1 / (D.al + 1 + j - s)) + ∑ j ∈ Ico i D.n, 1 / (D.al + 1 + j + s)

/-- The logarithmic derivative of the closed form. -/
noncomputable def gc (i₀ i₁ : ℕ) (s : ℝ) : ℝ := 1 / (D.A + s) + ((∑ j ∈ range i₀, 1 / (s - D.be + j)) - ∑ j ∈ range i₁, 1 / (D.C - s - j))

lemma hasDerivAt_z {i : ℕ} {s : ℝ} (h1 : ∀ j : ℕ, j < i → D.al + 1 + j - s ≠ 0) (h2 : ∀ j : ℕ, D.al + 1 + (j : ℝ) + s ≠ 0) : HasDerivAt (D.z i) (D.z i s * D.gz i s) s := by
  have := (hasDerivAt_prod_sub (range i) (fun j => D.al + 1 + j) fun j hj => h1 j (mem_range.1 hj)).mul
    (hasDerivAt_prod_add (Ico i D.n) (fun j => D.al + 1 + j) (x := s) fun j _ => h2 j)
  refine this.congr_deriv ?_
  unfold z gz; ring

lemma hasDerivAt_cf {i₀ i₁ : ℕ} {s : ℝ} (h0 : D.A + s ≠ 0) (h1 : ∀ j : ℕ, j < i₀ → s - D.be + (j : ℝ) ≠ 0) (h2 : ∀ j : ℕ, j < i₁ → D.C - s - (j : ℝ) ≠ 0) :
    HasDerivAt (D.cf i₀ i₁) (D.cf i₀ i₁ s * D.gc i₀ i₁ s) s := by
  have e1 : ∀ (j : ℕ) (s : ℝ), s - D.be + j = (j - D.be) + s := fun j s => by ring
  have e2 : ∀ (j : ℕ) (s : ℝ), D.C - s - j = (D.C - j) - s := fun j s => by ring
  have a := hasDerivAt_prod_add (range i₀) (fun j => j - D.be) (x := s) fun j hj => by rw [← e1]; exact h1 j (mem_range.1 hj)
  have b := hasDerivAt_prod_sub (range i₁) (fun j => D.C - j) (x := s) fun j hj => by rw [← e2]; exact h2 j (mem_range.1 hj)
  have := ((hasDerivAt_id s).const_add D.A).mul (a.mul b)
  unfold cf gc
  simp_rw [e1, e2]
  refine this.congr_deriv ?_
  simp only [id, Pi.mul_apply]
  field_simp; ring

/-- The energy `τ(s)`. -/
noncomputable def tau (s : ℝ) : ℝ := (dg (D.al + 1 - s) + dg (D.A + s) + dg (s - D.be) + dg (D.C + 1 - s)) / 2

lemma gz_eq {i : ℕ} (hi : i < D.n) {s : ℝ} (h1 : s < D.al + 1) (h2 : -(D.al + 1) < s) : D.gz i s = dg (D.al + 1 - s) + dg (D.A + s + 1) - 2 * Psi s (D.ell i) := by
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have e1 : ∑ j ∈ range i, 1 / (D.al + 1 + (j : ℝ) - s) = dg (D.ell i + 1 - s) - dg (D.al + 1 - s) := by
    have := sum_dg (x := D.al + 1 - s) (by linarith) i
    rw [show D.al + 1 - s + i = D.ell i + 1 - s by unfold ell; ring] at this
    rw [← this]; exact sum_congr rfl fun j _ => by congr 1; ring
  have e2 : ∑ j ∈ Ico i D.n, 1 / (D.al + 1 + (j : ℝ) + s) = dg (D.A + s + 1) - dg (D.ell i + 1 + s) := by
    have a := sum_dg (x := D.al + 1 + s) (by linarith) D.n
    have b := sum_dg (x := D.al + 1 + s) (by linarith) i
    rw [show D.al + 1 + s + i = D.ell i + 1 + s by unfold ell; ring] at b
    rw [show D.al + 1 + s + D.n = D.A + s + 1 by unfold A; ring] at a
    rw [sum_Ico_eq_sub _ hi.le]
    have e : ∀ m, ∑ j ∈ range m, 1 / (D.al + 1 + (j : ℝ) + s) = ∑ j ∈ range m, 1 / (D.al + 1 + s + j) := fun m => sum_congr rfl fun j _ => by congr 1; ring
    rw [e, e, a, b]; ring
  unfold gz Psi
  rw [e1, e2]; ring

lemma gc_eq {i₀ i₁ : ℕ} (h : i₀ + i₁ + 1 = D.n) {s : ℝ} (h1 : s ≤ D.al + 1) (h2 : D.be < s) :
    D.gc i₀ i₁ s = 1 / (D.A + s) - dg (s - D.be) - dg (D.C + 1 - s) + 2 * Psi (D.sig - s) (D.kay i₀) := by
  have hn : (D.n : ℝ) = i₀ + i₁ + 1 := by exact_mod_cast h.symm
  have hC := D.hC
  have h0 : (0 : ℝ) ≤ i₀ := i₀.cast_nonneg
  have e1 := sum_dg (x := s - D.be) (by linarith) i₀
  have e2 := sum_dg_rev (x := D.C - s) (m := i₁) (by linarith)
  have e3 : s - D.be + i₀ = D.kay i₀ + 1 - (D.sig - s) := by unfold kay; ring
  have e4 : D.C - s - i₁ + 1 = D.kay i₀ + 1 + (D.sig - s) := by unfold kay sig A; rw [hn]; ring
  rw [e3] at e1
  rw [e4] at e2
  unfold gc Psi
  rw [e1, e2, show D.C - s + 1 = D.C + 1 - s by ring]; ring

variable {D} {W P : ℕ → ℝ} {i₀ i₁ : ℕ}

/-- **The exact ground state**, tested with an eigenfunction `P` of the second Casimir with the spin `k`. -/
theorem ground (hW : D.Weight W) (hP : D.Eig P i₀ i₁) {s : ℝ} (h1 : s < D.al + 1) (h2 : D.be < s) :
    ∑ i ∈ range D.n, W i * P i * D.z i s * (Psi s (D.ell i) + Psi (D.sig - s) (D.kay i₀) - D.tau s) = 0 := by
  obtain ⟨c, hc⟩ := coef hW hP
  have hb := abs_le.1 D.hbe
  have hC := D.hC
  have hn : (D.n : ℝ) = i₀ + i₁ + 1 := by exact_mod_cast hP.sum.symm
  have h00 : (0 : ℝ) ≤ i₀ := i₀.cast_nonneg
  have h11 : (0 : ℝ) ≤ i₁ := i₁.cast_nonneg
  have hA : 0 < D.A + s := by unfold A; linarith
  have d1 : HasDerivAt (fun s => ∑ i ∈ range D.n, W i * P i * D.z i s) (∑ i ∈ range D.n, W i * P i * (D.z i s * D.gz i s)) s := by
    refine HasDerivAt.fun_sum fun i _ => (D.hasDerivAt_z (fun j _ => ?_) fun j => ?_).const_mul _ <;>
    · have : (0 : ℝ) ≤ j := j.cast_nonneg
      intro h; linarith
  have d2 : HasDerivAt (fun s => c * D.cf i₀ i₁ s) (c * (D.cf i₀ i₁ s * D.gc i₀ i₁ s)) s := by
    refine (D.hasDerivAt_cf hA.ne' (fun j _ => ?_) fun j hj => ?_).const_mul _
    · have : (0 : ℝ) ≤ j := j.cast_nonneg
      intro h; linarith
    · have : (j : ℝ) + 1 ≤ i₁ := by exact_mod_cast hj
      intro h; linarith
  rw [← funext hc] at d2
  have h3 := d1.unique d2
  have h4 : c * (D.cf i₀ i₁ s * D.gc i₀ i₁ s) = ∑ i ∈ range D.n, W i * P i * D.z i s * D.gc i₀ i₁ s := by rw [← sum_mul, hc]; ring
  rw [h4, ← sub_eq_zero, ← sum_sub_distrib] at h3
  have h5 : ∀ i ∈ range D.n, W i * P i * (D.z i s * D.gz i s) - W i * P i * D.z i s * D.gc i₀ i₁ s =
      -2 * (W i * P i * D.z i s * (Psi s (D.ell i) + Psi (D.sig - s) (D.kay i₀) - D.tau s)) := fun i hi => by
    rw [D.gz_eq (mem_range.1 hi) h1 (by linarith), D.gc_eq hP.sum h1.le h2, dg_succ hA]
    unfold tau; ring
  rw [sum_congr rfl h5, ← mul_sum] at h3
  linarith

/-- The first column of the kernel, without a constant factor. -/
noncomputable def col (D : Dat) (i : ℕ) : ℝ := ((i - 1).factorial : ℝ) * ∏ j ∈ Ico i D.n, (D.al + 1 + j + (D.al + 1))

/-- **The first column** of `Ψ_m(k)`, `m = σ - α - 1`, tested with an eigenfunction. -/
theorem column (hW : D.Weight W) : ∃ e : ℝ, ∀ (P : ℕ → ℝ) (i₀ i₁ : ℕ), D.Eig P i₀ i₁ →
    W 0 * P 0 * D.z 0 (D.al + 1) * (e - 2 * Psi (D.sig - (D.al + 1)) (D.kay i₀)) = ∑ i ∈ Ico 1 D.n, W i * P i * D.col i := by
  have h0 := D.al_nonneg
  have hb := abs_le.1 D.hbe
  have hC := D.hC
  refine ⟨∑ j ∈ range D.n, 1 / (D.al + 1 + (j : ℝ) + (D.al + 1)) - (1 / (D.A + (D.al + 1)) - dg (D.al + 1 - D.be) - dg (D.C + 1 - (D.al + 1))), fun P i₀ i₁ hP => ?_⟩
  obtain ⟨c, hc⟩ := coef hW hP
  have hn : (D.n : ℝ) = i₀ + i₁ + 1 := by exact_mod_cast hP.sum.symm
  have h00 : (0 : ℝ) ≤ i₀ := i₀.cast_nonneg
  have hA : 0 < D.A + (D.al + 1) := by unfold A; have := D.n.cast_nonneg (α := ℝ); linarith
  have z0 : ∀ i, D.z (i + 1) (D.al + 1) = 0 := fun i => by unfold z; rw [prod_range_succ']; simp
  have dz : ∀ i, HasDerivAt (D.z (i + 1)) (-D.col (i + 1)) (D.al + 1) := fun i => by
    have e : D.z (i + 1) = fun s => (D.al + 1 - s) * ((∏ j ∈ range i, (D.al + 1 + ((j + 1 : ℕ) : ℝ) - s)) * ∏ j ∈ Ico (i + 1) D.n, (D.al + 1 + j + s)) := by
      funext s; unfold z; rw [prod_range_succ']; simp only [Nat.cast_zero, add_zero]; ring
    rw [e]
    have a := (hasDerivAt_prod_sub (range i) (fun j => D.al + 1 + ((j + 1 : ℕ) : ℝ)) (x := D.al + 1) fun j _ => by
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      push_cast; intro h; linarith).mul (hasDerivAt_prod_add (Ico (i + 1) D.n) (fun j => D.al + 1 + j) (x := D.al + 1) fun j _ => by
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      intro h; linarith)
    refine (((hasDerivAt_id (D.al + 1)).const_sub (D.al + 1)).mul a).congr_deriv ?_
    have f : ∏ j ∈ range i, (D.al + 1 + ((j + 1 : ℕ) : ℝ) - (D.al + 1)) = (i.factorial : ℝ) := by
      rw [← prod_range_add_one_eq_factorial]; push_cast
      exact prod_congr rfl fun j _ => by ring
    unfold col
    simp only [id, sub_self, zero_mul, add_zero, Nat.add_sub_cancel, Pi.mul_apply]
    rw [f]; ring
  have d0 : HasDerivAt (D.z 0) (D.z 0 (D.al + 1) * ∑ j ∈ range D.n, 1 / (D.al + 1 + (j : ℝ) + (D.al + 1))) (D.al + 1) := by
    refine (D.hasDerivAt_z (fun j hj => absurd hj (Nat.not_lt_zero _)) fun j => ?_).congr_deriv ?_
    · have : (0 : ℝ) ≤ j := j.cast_nonneg
      intro h; linarith
    · unfold gz; simp
  obtain ⟨m, hm⟩ : ∃ m, D.n = m + 1 := ⟨D.n - 1, by have := D.hn; omega⟩
  have d1 : HasDerivAt (fun s => ∑ i ∈ range D.n, W i * P i * D.z i s)
      ((∑ i ∈ range m, W (i + 1) * P (i + 1) * -D.col (i + 1)) + W 0 * P 0 * (D.z 0 (D.al + 1) * ∑ j ∈ range D.n, 1 / (D.al + 1 + (j : ℝ) + (D.al + 1)))) (D.al + 1) := by
    have : (fun s => ∑ i ∈ range D.n, W i * P i * D.z i s) = fun s => (∑ i ∈ range m, W (i + 1) * P (i + 1) * D.z (i + 1) s) + W 0 * P 0 * D.z 0 s := by
      funext s; rw [hm, sum_range_succ']
    rw [this]
    exact (HasDerivAt.fun_sum fun i _ => (dz i).const_mul _).add (d0.const_mul _)
  have d2 : HasDerivAt (fun s => c * D.cf i₀ i₁ s) (c * (D.cf i₀ i₁ (D.al + 1) * D.gc i₀ i₁ (D.al + 1))) (D.al + 1) := by
    refine (D.hasDerivAt_cf hA.ne' (fun j _ => ?_) fun j hj => ?_).const_mul _
    · have : (0 : ℝ) ≤ j := j.cast_nonneg
      intro h; linarith
    · have : (j : ℝ) + 1 ≤ i₁ := by exact_mod_cast hj
      intro h; linarith
  rw [← funext hc] at d2
  have h3 := d1.unique d2
  have h4 : c * D.cf i₀ i₁ (D.al + 1) = W 0 * P 0 * D.z 0 (D.al + 1) := by
    rw [← hc, hm, sum_range_succ', sum_eq_zero fun i _ => by rw [z0, mul_zero], zero_add]
  have h7 : c * (D.cf i₀ i₁ (D.al + 1) * D.gc i₀ i₁ (D.al + 1)) = W 0 * P 0 * D.z 0 (D.al + 1) * D.gc i₀ i₁ (D.al + 1) := by rw [← mul_assoc, h4]
  rw [h7, D.gc_eq hP.sum le_rfl (by linarith)] at h3
  have h5 : ∑ i ∈ Ico 1 D.n, W i * P i * D.col i = ∑ i ∈ range m, W (i + 1) * P (i + 1) * D.col (i + 1) := by
    rw [hm, sum_Ico_eq_sum_range]; exact sum_congr rfl fun i _ => by rw [add_comm 1 i]
  have h6 : ∑ i ∈ range m, W (i + 1) * P (i + 1) * -D.col (i + 1) = -∑ i ∈ range m, W (i + 1) * P (i + 1) * D.col (i + 1) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [h6] at h3
  rw [h5]
  linear_combination h3

end Dat

end PairingMeasurements.Radial
