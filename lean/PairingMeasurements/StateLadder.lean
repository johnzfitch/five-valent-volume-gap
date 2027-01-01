/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the other pair Casimir on an exact wave. By the ladder of the products it acts on the wave as
the multiplication by a function of the size `1 + n² / (1 + i)²` (`tri_ew`).
-/
import PairingMeasurements.WaveSize
import PairingMeasurements.SectorModel

namespace PairingMeasurements.State

open Finset Radial Wave SectorRow
open Box (sg sg_lt)

variable {D : Dat}

/-- The products `r` for complex parameters. -/
noncomputable def rc (D : Dat) (i : ℕ) (s : ℂ) : ℂ := (∏ j ∈ range i, (D.al + j - s)) * ∏ j ∈ Ico (i + 1) D.n, (D.al + 1 + j + s)

open Polynomial in
/-- The ladder for complex parameters. -/
theorem ladder_complex {i : ℕ} (hi : i < D.n) (s : ℂ) :
    (D.vd (D.ell i) : ℂ) * zc D i s - (D.ca (D.ell i) : ℂ) * zc D (i - 1) s - (D.cb (D.ell i) : ℂ) * zc D (i + 1) s =
      (D.sig - s) * (D.sig - s - 1) * zc D i s + (s - D.be) * (D.C - s) * (D.A + s) * rc D i s := by
  let rp : ℝ[X] := (∏ j ∈ range i, (C (D.al + j) - X)) * ∏ j ∈ Ico (i + 1) D.n, (C (D.al + 1 + j) + X)
  have h : C (D.vd (D.ell i)) * D.zp i - C (D.ca (D.ell i)) * D.zp (i - 1) - C (D.cb (D.ell i)) * D.zp (i + 1) =
      (C D.sig - X) * (C D.sig - X - 1) * D.zp i + (X - C D.be) * (C D.C - X) * (C D.A + X) * rp := by
    refine Polynomial.funext fun x => ?_
    have h1 := D.ladder hi x
    have h2 : rp.eval x = D.r i x := by simp [rp, Dat.r, eval_prod]
    unfold Dat.opV at h1
    simp only [eval_sub, eval_mul, eval_add, eval_C, eval_X, eval_one, Dat.eval_zp, h2]
    exact h1
  have h3 := congrArg (aeval s) h
  have h4 : aeval s rp = rc D i s := by simp [rp, rc, map_prod]
  simp only [map_mul, map_sub, map_add, aeval_C, aeval_X, aeval_zp, h4, map_one, Complex.coe_algebraMap] at h3
  exact h3

lemma rc_mul {i : ℕ} (hi : i < D.n) (s : ℂ) : rc D i s * ((D.al + i - s) * (D.al + 1 + i + s)) = (D.al - s) * zc D i s := by
  unfold rc zc
  have h1 : (∏ j ∈ range i, ((D.al : ℂ) + j - s)) * (D.al + i - s) = (D.al - s) * ∏ j ∈ range i, ((D.al : ℂ) + 1 + j - s) := by
    rw [← prod_range_succ, prod_range_succ', mul_comm]
    congr 1
    · push_cast; ring
    · exact prod_congr rfl fun j _ => by push_cast; ring
  rw [prod_eq_prod_Ico_succ_bot hi]
  linear_combination (∏ j ∈ Ico (i + 1) D.n, ((D.al : ℂ) + 1 + j + s)) * (D.al + 1 + i + s) * h1

lemma rc_zero (hn : 0 < D.n) (s : ℂ) : rc D 0 s * (D.al + 1 + s) = zc D 0 s := by
  unfold rc zc
  rw [prod_eq_prod_Ico_succ_bot hn]; simp; ring

/-- The size of the products `r`. -/
lemma rc_bound {Y : ℝ} (hY : 0 ≤ Y) (al be : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Dat, D.al = al → D.be = be → ∀ y, |y| ≤ Y → ∀ i < D.n,
    ‖rc D i (sg D + Complex.I * y)‖ ≤ K / (1 + i) ^ 2 * ‖zc D i (sg D + Complex.I * y)‖ := by
  refine ⟨4 * (1 + (|al| + |be| + 1) + Y), by positivity, fun D hal hbe y hy i hi => ?_⟩
  set s : ℂ := sg D + Complex.I * y with hs
  have hre : s.re = sg D := by simp [hs]
  have g1 := ga_pos D
  have g2 := gb_pos D
  unfold ga at g1; unfold gb at g2
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have d1 : 1 + (i : ℝ) ≤ ‖(D.al : ℂ) + 1 + i + s‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.natCast_re, hre]; linarith
  have hz := norm_nonneg (zc D i s)
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have h := congrArg norm (rc_zero hi s)
    rw [norm_mul] at h
    simp only [Nat.cast_zero, add_zero] at d1 ⊢
    have h1 : ‖rc D 0 s‖ ≤ ‖zc D 0 s‖ := by rw [← h]; exact le_mul_of_one_le_right (norm_nonneg _) d1
    refine h1.trans ?_
    rw [one_pow, div_one]
    refine le_mul_of_one_le_left hz ?_
    linarith [abs_nonneg al, abs_nonneg be]
  · have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hpos
    have d2 : (1 + (i : ℝ)) / 4 ≤ ‖(D.al : ℂ) + i - s‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.natCast_re, hre]; linarith
    have d3 : ‖(D.al : ℂ) - s‖ ≤ 1 + (|al| + |be| + 1) + Y := by
      have e1 : (D.al : ℂ) - s = ((D.al - sg D : ℝ) : ℂ) - Complex.I * y := by rw [hs]; push_cast; ring
      have e2 : D.al - sg D = (al - be + 1) / 2 - 1 := by have := ga_eq D; unfold ga at this; rw [← hal, ← hbe]; linarith
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, e2]
      have : |(al - be + 1) / 2 - 1| ≤ 1 + (|al| + |be| + 1) := by
        rw [abs_le]; constructor <;> linarith [neg_abs_le al, le_abs_self al, neg_abs_le be, le_abs_self be]
      linarith
    have h := congrArg norm (rc_mul hi s)
    rw [norm_mul, norm_mul, norm_mul] at h
    have h1 : ‖rc D i s‖ * ((1 + (i : ℝ)) / 4 * (1 + i)) ≤ (1 + (|al| + |be| + 1) + Y) * ‖zc D i s‖ :=
      (mul_le_mul_of_nonneg_left (mul_le_mul d2 d1 (by positivity) (norm_nonneg _)) (norm_nonneg _)).trans (h.le.trans (mul_le_mul_of_nonneg_right d3 hz))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

/-- The tridiagonal matrix on weighted values. -/
lemma tri_weight (z : ℕ → ℂ) {i : ℕ} (hi : i < D.n) : ∑ j ∈ range D.n, (tri D i j : ℂ) * ((√(wgt D j) : ℂ) * z j) =
    (√(wgt D i) : ℂ) * ((D.vd (D.ell i) : ℂ) * z i - (D.ca (D.ell i) : ℂ) * z (i - 1) - (D.cb (D.ell i) : ℂ) * z (i + 1)) := by
  have hW := wgt_weight D
  rw [tri_sum D _ hi]
  have e1 : (if i = 0 then 0 else (√(D.cb (D.ell (i - 1)) * D.ca (D.ell i)) : ℂ) * ((√(wgt D (i - 1)) : ℂ) * z (i - 1))) =
      (√(wgt D i) : ℂ) * ((D.ca (D.ell i) : ℂ) * z (i - 1)) := by
    rcases i with - | i
    · rw [ite_eq_left rfl, D.ca_zero]; simp
    · rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel]
      have h1 := hW.step i hi
      have h2 := D.ca_pos hi
      have h3 : √(D.cb (D.ell i) * D.ca (D.ell (i + 1))) * √(wgt D i) = √(wgt D (i + 1)) * D.ca (D.ell (i + 1)) := by
        rw [← Real.sqrt_mul (mul_pos (D.cb_pos hi) h2).le, show D.cb (D.ell i) * D.ca (D.ell (i + 1)) * wgt D i = wgt D (i + 1) * D.ca (D.ell (i + 1)) ^ 2 by
          linear_combination -(D.ca (D.ell (i + 1))) * h1, Real.sqrt_mul (hW.pos _ hi).le, Real.sqrt_sq h2.le]
      have h4 := congrArg (fun t : ℝ => (t : ℂ)) h3
      push_cast at h4
      linear_combination z i * h4
  have e2 : (if i + 1 < D.n then (√(D.cb (D.ell i) * D.ca (D.ell (i + 1))) : ℂ) * ((√(wgt D (i + 1)) : ℂ) * z (i + 1)) else 0) =
      (√(wgt D i) : ℂ) * ((D.cb (D.ell i) : ℂ) * z (i + 1)) := by
    split_ifs with h
    · have h1 := hW.step i h
      have h2 := D.cb_pos h
      have h3 : √(D.cb (D.ell i) * D.ca (D.ell (i + 1))) * √(wgt D (i + 1)) = √(wgt D i) * D.cb (D.ell i) := by
        rw [← Real.sqrt_mul (mul_pos h2 (D.ca_pos h)).le, show D.cb (D.ell i) * D.ca (D.ell (i + 1)) * wgt D (i + 1) = wgt D i * D.cb (D.ell i) ^ 2 by
          linear_combination D.cb (D.ell i) * h1, Real.sqrt_mul (hW.pos _ hi).le, Real.sqrt_sq h2.le]
      have h4 := congrArg (fun t : ℝ => (t : ℂ)) h3
      push_cast at h4
      linear_combination z (i + 1) * h4
    · rw [D.cb_last (by omega)]; simp
  rw [e1, e2]; ring

/-- **The other Casimir on a wave.** -/
theorem tri_ew (al be Δ : ℝ) {Y : ℝ} (hY : 0 ≤ Y) : ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Dat, Par al be Δ D → ∀ y, |y| ≤ Y → ∀ i < D.n,
    ‖∑ j ∈ range D.n, (tri D i j : ℂ) * ew D y j‖ ≤ K * (1 + (D.n : ℝ) ^ 2 / (1 + i) ^ 2) * ‖ew D y i‖ := by
  obtain ⟨K, hK, hb⟩ := rc_bound hY al be
  set Q : ℝ := 3 * (1 + |al| + |be| + |Δ| + Y) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; linarith [abs_nonneg al, abs_nonneg be, abs_nonneg Δ]
  refine ⟨Q ^ 2 + Q ^ 3 * K, by positivity, fun D hD y hy i hi => ?_⟩
  set s : ℂ := sg D + Complex.I * y with hs
  set c : ℂ := ((D.z 0 (sg D) * Real.exp (lM D y) : ℝ) : ℂ) * Complex.exp (Complex.I * th D y) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (by exact_mod_cast (mul_pos (z0_pos D 0) (Real.exp_pos _)).ne') (Complex.exp_ne_zero _)
  have hew : ∀ j ≤ D.n, (√(wgt D j) : ℂ) * zc D j s = c * ew D y j := fun j hj => ew_eq D y hj
  have e1 : c * ∑ j ∈ range D.n, (tri D i j : ℂ) * ew D y j =
      (√(wgt D i) : ℂ) * ((D.sig - s) * (D.sig - s - 1) * zc D i s + (s - D.be) * (D.C - s) * (D.A + s) * rc D i s) := by
    rw [← ladder_complex hi s, ← tri_weight (fun j => zc D j s) hi, mul_sum]
    exact sum_congr rfl fun j hj => by rw [hew j (mem_range.1 hj).le]; ring
  have hn1 : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hal := hD.al; have hbe := hD.be; have hCA := hD.CA
  have hA : D.A = al + D.n := by unfold Dat.A; rw [hal]
  have hCe : D.C = al + D.n + Δ := by rw [← hA]; linarith
  have hsig : D.sig = 1 + (al + be + Δ) / 2 := by unfold Dat.sig; rw [hal, hbe, hCA.symm]; ring
  have hsg : sg D = (al + be + 1) / 2 := by unfold sg; rw [hal, hbe]
  have a1 := neg_abs_le al; have a2 := le_abs_self al; have b1 := neg_abs_le be; have b2 := le_abs_self be
  have d1 := neg_abs_le Δ; have d2 := le_abs_self Δ
  have hal0 : 0 ≤ al := by rw [← hal]; exact D.al_nonneg
  have size : ∀ (x t : ℝ) (e : ℝ), (e = 1 ∨ e = -1) → |x| ≤ t - Y → ‖(x : ℂ) + e * (Complex.I * y)‖ ≤ t := fun x t e he hx => by
    refine (norm_add_le _ _).trans ?_
    have : ‖(e : ℂ)‖ = 1 := by rcases he with rfl | rfl <;> simp
    rw [norm_mul, this, norm_mul, Complex.norm_I, one_mul, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have f1 : ‖(D.sig : ℂ) - s‖ ≤ Q := by
    have := size (D.sig - sg D) Q (-1) (Or.inr rfl) (by rw [hsig, hsg, hQ, abs_le]; constructor <;> linarith)
    refine le_of_eq_of_le (congrArg norm ?_) this
    rw [hs]; push_cast; ring
  have f2 : ‖(D.sig : ℂ) - s - 1‖ ≤ Q := by
    have := size (D.sig - sg D - 1) Q (-1) (Or.inr rfl) (by rw [hsig, hsg, hQ, abs_le]; constructor <;> linarith)
    refine le_of_eq_of_le (congrArg norm ?_) this
    rw [hs]; push_cast; ring
  have f3 : ‖s - (D.be : ℂ)‖ ≤ Q := by
    have := size (sg D - D.be) Q 1 (Or.inl rfl) (by rw [hbe, hsg, hQ, abs_le]; constructor <;> linarith)
    refine le_of_eq_of_le (congrArg norm ?_) this
    rw [hs]; push_cast; ring
  have hYn : Y ≤ Y * D.n := le_mul_of_one_le_right hY hn1
  have f4 : ‖(D.C : ℂ) - s‖ ≤ Q * D.n := by
    have := size (D.C - sg D) (Q * D.n) (-1) (Or.inr rfl) (by
      rw [hCe, hsg, hQ, abs_le]
      constructor <;> nlinarith [abs_nonneg al, abs_nonneg be, abs_nonneg Δ])
    refine le_of_eq_of_le (congrArg norm ?_) this
    rw [hs]; push_cast; ring
  have f5 : ‖(D.A : ℂ) + s‖ ≤ Q * D.n := by
    have := size (D.A + sg D) (Q * D.n) 1 (Or.inl rfl) (by
      rw [hA, hsg, hQ, abs_le]
      constructor <;> nlinarith [abs_nonneg al, abs_nonneg be, abs_nonneg Δ])
    refine le_of_eq_of_le (congrArg norm ?_) this
    rw [hs]; push_cast; ring
  have h1 := hb D hal hbe y hy i hi
  rw [← hs] at h1
  have h2 : ‖(D.sig - s) * (D.sig - s - 1) * zc D i s + (s - D.be) * (D.C - s) * (D.A + s) * rc D i s‖ ≤
      (Q ^ 2 + Q ^ 3 * K) * (1 + (D.n : ℝ) ^ 2 / (1 + i) ^ 2) * ‖zc D i s‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul]
    have g1 := mul_le_mul f1 f2 (norm_nonneg _) (by positivity)
    have g2 := mul_le_mul (mul_le_mul f3 f4 (norm_nonneg _) (by positivity)) f5 (norm_nonneg _) (by positivity)
    have g3 := mul_le_mul_of_nonneg_right g1 (norm_nonneg (zc D i s))
    have g4 := mul_le_mul g2 h1 (norm_nonneg _) (by positivity)
    refine (add_le_add g3 g4).trans ?_
    set x : ℝ := (D.n : ℝ) ^ 2 / (1 + i) ^ 2 with hx
    have hx0 : 0 ≤ x := by positivity
    have e : Q * (Q * D.n) * (Q * D.n) * (K / (1 + i) ^ 2 * ‖zc D i s‖) = Q ^ 3 * K * x * ‖zc D i s‖ := by rw [hx]; field_simp
    rw [e, ← add_mul, ← sub_nonneg, ← sub_mul]
    refine mul_nonneg ?_ (norm_nonneg _)
    have : (Q ^ 2 + Q ^ 3 * K) * (1 + x) - (Q * Q + Q ^ 3 * K * x) = Q ^ 2 * x + Q ^ 3 * K := by ring
    rw [this]; positivity
  have h3 := congrArg norm e1
  rw [norm_mul c, norm_mul (√(wgt D i) : ℂ)] at h3
  have h4 := congrArg norm (hew i hi.le)
  rw [norm_mul (√(wgt D i) : ℂ), norm_mul c] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (√(wgt D i) : ℂ))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 hc0)
  rw [h3]
  refine h5.trans (le_of_eq ?_)
  linear_combination ((Q ^ 2 + Q ^ 3 * K) * (1 + (D.n : ℝ) ^ 2 / (1 + i) ^ 2)) * h4

end PairingMeasurements.State
