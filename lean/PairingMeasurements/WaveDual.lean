/-
Two dual sectors: the matrix between the two bases takes the products `z(s)` of the one to the products `z(σ - s)` of the other, also for complex `s`.
-/
import PairingMeasurements.WaveDigamma
import PairingMeasurements.BoxWeights

namespace PairingMeasurements.Wave

open Finset Radial SectorRow

/-- Two sectors with exchanged pairs. -/
structure Two (D D' : Dat) (P P' : ℕ → ℕ → ℝ) : Prop where
  hn : D'.n = D.n
  hal : D'.al = D.sig - D.be - 1
  hbe : D'.be = D.sig - D.al - 1
  hC : D'.C - D'.A = D.al + D.be
  sys : D.Sys (wgt D) P
  sys' : D'.Sys (wgt D') P'
  eq : ∀ i < D.n, ∀ κ < D.n, √(wgt D i) * P κ i = √(wgt D' κ) * P' i κ

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ}

namespace Two

lemma sig_eq (h : Two D D' P P') : D'.sig = D.sig := by
  have h1 := h.hC
  have h2 := h.hal
  have h3 := h.hbe
  unfold Dat.sig at *; linarith

lemma symm (h : Two D D' P P') : Two D' D P' P := by
  have h1 := h.hal
  have h2 := h.hbe
  refine ⟨h.hn.symm, by rw [h.sig_eq]; linarith, by rw [h.sig_eq]; linarith, ?_, h.sys', h.sys, fun i hi κ hκ => (h.eq κ (h.hn ▸ hκ) i (h.hn ▸ hi)).symm⟩
  have : D.sig = 1 + (D.al + D.be + D.C - D.A) / 2 := rfl
  linarith

lemma ell_eq (h : Two D D' P P') (κ : ℕ) : D'.ell κ = D.kay κ := by unfold Dat.ell Dat.kay; rw [h.hal]; ring

lemma kay_eq (h : Two D D' P P') (i : ℕ) : D'.kay i = D.ell i := (h.symm.ell_eq i).symm

end Two

/-- The matrix between the two bases. -/
noncomputable def om (D : Dat) (P : ℕ → ℕ → ℝ) (i κ : ℕ) : ℝ := √(wgt D i) * P κ i

lemma sq_wgt (h : D.Sys (wgt D) P) {i : ℕ} (hi : i < D.n) : √(wgt D i) * √(wgt D i) = wgt D i := Real.mul_self_sqrt (h.weight.pos i hi).le

lemma om_col (h : D.Sys (wgt D) P) {κ κ' : ℕ} (hκ : κ < D.n) (hκ' : κ' < D.n) : ∑ i ∈ range D.n, om D P i κ * om D P i κ' = if κ = κ' then 1 else 0 := by
  rw [← h.orth κ κ' hκ hκ']
  exact sum_congr rfl fun i hi => by unfold om; linear_combination P κ i * P κ' i * sq_wgt h (mem_range.1 hi)

lemma om_row (h : D.Sys (wgt D) P) {i j : ℕ} (hi : i < D.n) (hj : j < D.n) : ∑ κ ∈ range D.n, om D P i κ * om D P j κ = if i = j then 1 else 0 := by
  have h1 := h.complete i j hi hj
  have h2 : ∑ κ ∈ range D.n, om D P i κ * om D P j κ = √(wgt D i) * √(wgt D j) * ∑ κ ∈ range D.n, P κ i * P κ j := by
    rw [mul_sum]; exact sum_congr rfl fun κ _ => by unfold om; ring
  rw [h2]
  by_cases hij : i = j
  · subst hij; rw [sq_wgt h hi, h1]
  · rw [ite_eq_right hij] at h1 ⊢
    rw [(mul_eq_zero.1 h1).resolve_left (h.weight.pos j hj).ne', mul_zero]

/-- The closed form of the coefficients is a product `z` of the dual sector. -/
lemma cf_dual (h : Two D D' P P') {κ : ℕ} (hκ : κ < D.n) (s : ℝ) : D.cf κ (D.n - 1 - κ) s * (D.C + 1 - s) = (D.A + s) * D'.z κ (D.sig - s) := by
  unfold Dat.cf Dat.z
  rw [h.hn, h.hal]
  have e1 : ∏ j ∈ range κ, (D.sig - D.be - 1 + 1 + (j : ℝ) - (D.sig - s)) = ∏ j ∈ range κ, (s - D.be + j) := prod_congr rfl fun j _ => by ring
  obtain ⟨m, hm⟩ : ∃ m, D.n = κ + (m + 1) := ⟨D.n - 1 - κ, by omega⟩
  have hn : (D.n : ℝ) = κ + (m + 1) := by exact_mod_cast hm
  have e2 : ∏ j ∈ Ico κ D.n, (D.sig - D.be - 1 + 1 + (j : ℝ) + (D.sig - s)) = (D.C + 1 - s) * ∏ j ∈ range m, (D.C - s - j) := by
    rw [prod_Ico_eq_prod_range, show D.n - κ = m + 1 by omega, ← prod_range_reflect, prod_range_succ']
    have g : ∀ x : ℕ, x ≤ m → D.sig - D.be - 1 + 1 + ((κ + (m + 1 - 1 - x) : ℕ) : ℝ) + (D.sig - s) = D.C + 1 - s - x := fun x hx => by
      rw [show m + 1 - 1 - x = m - x by omega]; push_cast [Nat.cast_sub hx]
      unfold Dat.sig Dat.A; rw [hn]; ring
    rw [g 0 (by omega), mul_comm]
    congr 1
    · simp
    · refine prod_congr rfl fun x hx => ?_
      have := mem_range.1 hx
      rw [g (x + 1) (by omega)]; push_cast; ring
  rw [e1, e2, show D.n - 1 - κ = m by omega]; ring

lemma z_last {i : ℕ} (hi : i ≠ 0) : D.z i (D.al + 1) = 0 := by
  unfold Dat.z
  rw [prod_eq_zero (mem_range.2 (Nat.pos_of_ne_zero hi)) (by simp), zero_mul]

/-- **The transform of `z(s)`** is a multiple of `z(σ - s)` for the dual sector. -/
theorem transform (h : Two D D' P P') : ∃ K : ℝ, ∀ κ < D.n, ∀ s, (∑ i ∈ range D.n, om D P i κ * (√(wgt D i) * D.z i s)) * (D.C + 1 - s) = K * (D.A + s) * (√(wgt D' κ) * D'.z κ (D.sig - s)) := by
  have coefs : ∀ {D D' : Dat} {P P' : ℕ → ℕ → ℝ}, Two D D' P P' → ∀ κ < D.n, ∃ c : ℝ, ∀ s, (∑ i ∈ range D.n, om D P i κ * (√(wgt D i) * D.z i s)) * (D.C + 1 - s) = c * (D.A + s) * D'.z κ (D.sig - s) :=
    fun {D D' P P'} h κ hκ => by
      obtain ⟨c, hc⟩ := Dat.coef h.sys.weight (h.sys.eig κ hκ)
      refine ⟨c, fun s => ?_⟩
      have h1 : ∑ i ∈ range D.n, om D P i κ * (√(wgt D i) * D.z i s) = ∑ i ∈ range D.n, wgt D i * P κ i * D.z i s :=
        sum_congr rfl fun i hi => by unfold om; linear_combination P κ i * D.z i s * sq_wgt h.sys (mem_range.1 hi)
      rw [h1, hc, mul_assoc, cf_dual h hκ]; ring
  have h0 := D.al_nonneg
  have hn1 : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hCA := D.hC
  have hb' := abs_le.1 D'.hbe
  have hbe' : D.sig - (D.al + 1) = D'.be := by rw [h.hbe]; ring
  have hz' : ∀ κ, 0 < D'.z κ D'.be := fun κ => by
    unfold Dat.z
    refine mul_pos (prod_pos fun j _ => ?_) (prod_pos fun j _ => ?_) <;>
    · have := j.cast_nonneg (α := ℝ); linarith
  have hw' : ∀ κ < D.n, 0 < √(wgt D' κ) := fun κ hκ => Real.sqrt_pos.2 (h.sys'.weight.pos κ (h.hn ▸ hκ))
  -- the dual coefficients
  let g : ℕ → ℝ := fun i => ∑ κ ∈ range D.n, om D P i κ * (√(wgt D' κ) * D'.z κ D'.be)
  have hg : ∀ i < D.n, i ≠ 0 → g i = 0 := fun i hi h1 => by
    obtain ⟨c, hc⟩ := coefs h.symm i (h.hn ▸ hi)
    have h2 := hc D'.be
    have e : ∑ κ ∈ range D'.n, om D' P' κ i * (√(wgt D' κ) * D'.z κ D'.be) = g i := by
      rw [h.hn]
      exact sum_congr rfl fun κ hκ => by
        have h3 := h.eq i hi κ (mem_range.1 hκ)
        unfold om; rw [h3]
    rw [e, show D'.sig - D'.be = D.al + 1 by rw [h.sig_eq, h.hbe]; ring, z_last h1, mul_zero] at h2
    have hCA' := D'.hC
    have hn' : (0 : ℝ) ≤ D'.n := D'.n.cast_nonneg
    exact (mul_eq_zero.1 h2).resolve_right (by linarith)
  have hg0 : ∀ κ < D.n, √(wgt D' κ) * D'.z κ D'.be = om D P 0 κ * g 0 := fun κ hκ => by
    have h1 : ∑ i ∈ range D.n, om D P i κ * g i = √(wgt D' κ) * D'.z κ D'.be := by
      simp only [g, mul_sum]
      rw [sum_comm]
      have : ∀ κ' ∈ range D.n, ∑ i ∈ range D.n, om D P i κ * (om D P i κ' * (√(wgt D' κ') * D'.z κ' D'.be)) = if κ = κ' then √(wgt D' κ') * D'.z κ' D'.be else 0 := fun κ' hκ' => by
        have h2 := om_col h.sys hκ (mem_range.1 hκ')
        simp_rw [← mul_assoc]
        rw [← sum_mul, ← sum_mul, h2]; split_ifs <;> ring
      rw [sum_congr rfl this, sum_ite_eq, ite_eq_left (mem_range.2 hκ)]
    rw [← h1]
    exact sum_eq_single_of_mem 0 (mem_range.2 D.hn) fun i hi h3 => by rw [hg i (mem_range.1 hi) h3, mul_zero]
  have hg1 : g 0 ≠ 0 := fun h1 => by
    have h2 := hg0 0 D.hn
    rw [h1, mul_zero] at h2
    exact (mul_pos (hw' 0 D.hn) (hz' 0)).ne' h2
  have hA : 0 < D.A + (D.al + 1) := by unfold Dat.A; linarith
  refine ⟨D.z 0 (D.al + 1) * (D.C - D.al) / ((D.A + (D.al + 1)) * g 0), fun κ hκ s => ?_⟩
  obtain ⟨c, hc⟩ := coefs h κ hκ
  have h1 := hc (D.al + 1)
  have h2 : ∑ i ∈ range D.n, om D P i κ * (√(wgt D i) * D.z i (D.al + 1)) = om D P 0 κ * D.z 0 (D.al + 1) := by
    rw [sum_eq_single_of_mem 0 (mem_range.2 D.hn) fun i _ h3 => by rw [z_last h3]; ring]
    simp [wgt]
  rw [h2, hbe'] at h1
  have h3 := hg0 κ hκ
  have h4 : c = D.z 0 (D.al + 1) * (D.C - D.al) / ((D.A + (D.al + 1)) * g 0) * √(wgt D' κ) := by
    have h5 := hz' κ
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hA.ne' hg1) h5.ne') ?_
    have e : D.z 0 (D.al + 1) * (D.C - D.al) / ((D.A + (D.al + 1)) * g 0) * √(wgt D' κ) * ((D.A + (D.al + 1)) * g 0 * D'.z κ D'.be) =
        D.z 0 (D.al + 1) * (D.C - D.al) * (√(wgt D' κ) * D'.z κ D'.be) := by
      have := hA.ne'
      field_simp
    rw [e, h3]
    linear_combination -(g 0) * h1
  rw [hc, h4]; ring

/-! ### Complex parameters -/

/-- The product `z_i` for a complex parameter. -/
noncomputable def zc (D : Dat) (i : ℕ) (s : ℂ) : ℂ := (∏ j ∈ range i, (D.al + 1 + j - s)) * ∏ j ∈ Ico i D.n, (D.al + 1 + j + s)

open Polynomial in
lemma aeval_zp (i : ℕ) (s : ℂ) : aeval s (D.zp i) = zc D i s := by
  unfold Dat.zp zc; simp [map_prod]

open Polynomial in
/-- The transform for complex parameters. -/
theorem transform_complex (h : Two D D' P P') : ∃ K : ℝ, ∀ κ < D.n, ∀ s : ℂ,
    (∑ i ∈ range D.n, (om D P i κ : ℂ) * ((√(wgt D i) : ℂ) * zc D i s)) * (D.C + 1 - s) = K * (D.A + s) * ((√(wgt D' κ) : ℂ) * zc D' κ (D.sig - s)) := by
  obtain ⟨K, hK⟩ := transform h
  refine ⟨K, fun κ hκ s => ?_⟩
  have h1 : (∑ i ∈ range D.n, Polynomial.C (om D P i κ * √(wgt D i)) * D.zp i) * (Polynomial.C (D.C + 1) - X) =
      Polynomial.C (K * √(wgt D' κ)) * (Polynomial.C D.A + X) * (D'.zp κ).comp (Polynomial.C D.sig - X) := by
    refine Polynomial.funext fun s => ?_
    have := hK κ hκ s
    simp only [eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_finsetSum, eval_comp, Dat.eval_zp]
    rw [show ∑ i ∈ range D.n, om D P i κ * √(wgt D i) * D.z i s = ∑ i ∈ range D.n, om D P i κ * (√(wgt D i) * D.z i s) from sum_congr rfl fun i _ => by ring, this]; ring
  have h2 := congrArg (aeval s) h1
  simp only [map_mul, map_sub, map_add, map_sum, aeval_C, aeval_X, aeval_comp, aeval_zp, Complex.coe_algebraMap, Complex.ofReal_one] at h2
  rw [show ∑ i ∈ range D.n, (om D P i κ : ℂ) * ((√(wgt D i) : ℂ) * zc D i s) = ∑ i ∈ range D.n, (om D P i κ : ℂ) * (√(wgt D i) : ℂ) * zc D i s from sum_congr rfl fun i _ => by ring, h2]; ring

end PairingMeasurements.Wave
