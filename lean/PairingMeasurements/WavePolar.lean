/-
Modulus and phase of the plane waves, and of their transforms.
-/
import PairingMeasurements.WaveGround

namespace PairingMeasurements.Wave

open Finset Radial SectorRow Box

/-- `½ log (1 + (y/x)²)`. -/
noncomputable def lm (x y : ℝ) : ℝ := Real.log (1 + (y / x) ^ 2) / 2

lemma polar {x : ℝ} (hx : 0 < x) (y : ℝ) : (x : ℂ) + Complex.I * y = x * (Real.exp (lm x y) : ℂ) * Complex.exp (Complex.I * Real.arctan (y / x)) := by
  have h1 : 0 < 1 + (y / x) ^ 2 := by positivity
  have h2 : Real.exp (lm x y) = √(1 + (y / x) ^ 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1]; unfold lm; congr 1; ring
  have h3 : √(1 + (y / x) ^ 2) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
  rw [mul_comm Complex.I (Real.arctan (y / x) : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan, Real.sin_arctan, h2]
  refine Complex.ext ?_ ?_
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    field_simp; ring
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    field_simp; ring

lemma polar_neg {x : ℝ} (hx : 0 < x) (y : ℝ) : (x : ℂ) - Complex.I * y = x * (Real.exp (lm x y) : ℂ) * Complex.exp (-(Complex.I * Real.arctan (y / x))) := by
  have h := polar hx (-y)
  have e : lm x (-y) = lm x y := by unfold lm; rw [neg_div, neg_sq]
  rw [e, neg_div, Real.arctan_neg] at h
  rw [show (x : ℂ) - Complex.I * y = x + Complex.I * ((-y : ℝ) : ℂ) by push_cast; ring, h]
  push_cast; ring_nf

/-- The two shifts of the labels: `x_j = q + j` and `X_j = Q + j`. -/
noncomputable def ga (D : Dat) : ℝ := D.al + 1 - sg D

@[inherit_doc ga]
noncomputable def gb (D : Dat) : ℝ := D.al + 1 + sg D

lemma ga_eq (D : Dat) : ga D = (D.al - D.be + 1) / 2 := by unfold ga sg; ring

lemma ga_pos (D : Dat) : 1 / 2 ≤ ga D := by rw [ga_eq]; linarith [(abs_le.1 D.hbe).2]

lemma gb_pos (D : Dat) : 1 ≤ gb D := by unfold gb; linarith [D.al_nonneg, (sg_lt D).2.2]

/-- The phase. -/
noncomputable def ph (D : Dat) (y : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, (Real.arctan (y / (ga D + j)) + Real.arctan (y / (gb D + j)))

/-- The logarithm of the modulus, relative to `y = 0`. -/
noncomputable def lr (D : Dat) (y : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, (lm (ga D + j) y - lm (gb D + j) y)

/-- The ground state, with the value `1` at the first label. -/
noncomputable def w0 (D : Dat) (i : ℕ) : ℝ := √(wgt D i) * zt D.al (sg D) i

/-- The complex wave. -/
noncomputable def ew (D : Dat) (y : ℝ) (i : ℕ) : ℂ := ((w0 D i * Real.exp (lr D y i) : ℝ) : ℂ) * Complex.exp (-(Complex.I * ph D y i))

/-- The total phase of the factors `X_j`. -/
noncomputable def th (D : Dat) (y : ℝ) : ℝ := ∑ j ∈ range D.n, Real.arctan (y / (gb D + j))

/-- The common modulus. -/
noncomputable def lM (D : Dat) (y : ℝ) : ℝ := ∑ j ∈ range D.n, lm (gb D + j) y

lemma zc_polar (D : Dat) (y : ℝ) {i : ℕ} (hi : i ≤ D.n) :
    zc D i (sg D + Complex.I * y) = ((D.z i (sg D) * Real.exp (lM D y + lr D y i) : ℝ) : ℂ) * Complex.exp (Complex.I * (th D y - ph D y i)) := by
  have p1 : ∀ j : ℕ, 0 < ga D + j := fun j => by have := ga_pos D; positivity
  have p2 : ∀ j : ℕ, 0 < gb D + j := fun j => by have := gb_pos D; positivity
  have e1 : ∏ j ∈ range i, ((D.al : ℂ) + 1 + j - (sg D + Complex.I * y)) =
      ((∏ j ∈ range i, (D.al + 1 + j - sg D) : ℝ) : ℂ) * (Real.exp (∑ j ∈ range i, lm (ga D + j) y) : ℂ) * Complex.exp (-(Complex.I * ((∑ j ∈ range i, Real.arctan (y / (ga D + j)) : ℝ) : ℂ))) := by
    rw [Real.exp_sum, Complex.ofReal_sum, mul_sum, ← sum_neg_distrib, Complex.exp_sum, Complex.ofReal_prod, Complex.ofReal_prod, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have := polar_neg (p1 j) y
    rw [show D.al + 1 + (j : ℝ) - sg D = ga D + j by unfold ga; ring, ← this]
    unfold ga; push_cast; ring
  have e2 : ∏ j ∈ Ico i D.n, ((D.al : ℂ) + 1 + j + (sg D + Complex.I * y)) =
      ((∏ j ∈ Ico i D.n, (D.al + 1 + j + sg D) : ℝ) : ℂ) * (Real.exp (∑ j ∈ Ico i D.n, lm (gb D + j) y) : ℂ) * Complex.exp (Complex.I * ((∑ j ∈ Ico i D.n, Real.arctan (y / (gb D + j)) : ℝ) : ℂ)) := by
    rw [Real.exp_sum, Complex.ofReal_sum, mul_sum, Complex.exp_sum, Complex.ofReal_prod, Complex.ofReal_prod, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have := polar (p2 j) y
    rw [show D.al + 1 + (j : ℝ) + sg D = gb D + j by unfold gb; ring, ← this]
    unfold gb; push_cast; ring
  have s1 : ∑ j ∈ Ico i D.n, lm (gb D + j) y = lM D y - ∑ j ∈ range i, lm (gb D + j) y := by unfold lM; rw [sum_Ico_eq_sub _ hi]
  have s2 : ∑ j ∈ Ico i D.n, Real.arctan (y / (gb D + j)) = th D y - ∑ j ∈ range i, Real.arctan (y / (gb D + j)) := by unfold th; rw [sum_Ico_eq_sub _ hi]
  unfold zc
  rw [e1, e2, s1, s2]
  have f1 : Real.exp (lM D y + lr D y i) = Real.exp (∑ j ∈ range i, lm (ga D + j) y) * Real.exp (lM D y - ∑ j ∈ range i, lm (gb D + j) y) := by
    rw [← Real.exp_add]; congr 1; unfold lr; rw [sum_sub_distrib]; ring
  have f2 : Complex.exp (Complex.I * (th D y - ph D y i)) = Complex.exp (-(Complex.I * ((∑ j ∈ range i, Real.arctan (y / (ga D + j)) : ℝ) : ℂ))) *
      Complex.exp (Complex.I * ((th D y - ∑ j ∈ range i, Real.arctan (y / (gb D + j)) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; unfold ph; rw [sum_add_distrib]; push_cast; ring
  rw [f1, f2]; unfold Dat.z; push_cast; ring

lemma w0_eq (D : Dat) {i : ℕ} (hi : i ≤ D.n) : √(wgt D i) * D.z i (sg D) = D.z 0 (sg D) * w0 D i := by
  rw [z_eq D (sg_lt D).2.2 hi]; unfold w0; ring

lemma z0_pos (D : Dat) (i : ℕ) : 0 < D.z i (sg D) := Positive.z_pos (sg_lt D).1 (sg_lt D).2.1 i

lemma ew_eq (D : Dat) (y : ℝ) {i : ℕ} (hi : i ≤ D.n) : (√(wgt D i) : ℂ) * zc D i (sg D + Complex.I * y) =
    ((D.z 0 (sg D) * Real.exp (lM D y) : ℝ) : ℂ) * Complex.exp (Complex.I * th D y) * ew D y i := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (w0_eq D hi)
  simp only [Complex.ofReal_mul] at h
  rw [zc_polar D y hi]
  unfold ew
  rw [show Complex.exp (Complex.I * (th D y - ph D y i)) = Complex.exp (Complex.I * th D y) * Complex.exp (-(Complex.I * ph D y i)) by rw [← Complex.exp_add]; congr 1; ring, Real.exp_add]
  push_cast
  linear_combination Complex.exp (lM D y) * Complex.exp (lr D y i) * (Complex.exp (Complex.I * th D y) * Complex.exp (-(Complex.I * ph D y i))) * h

lemma ew_neg (D : Dat) (y : ℝ) (i : ℕ) : ew D (-y) i = star (ew D y i) := by
  have h1 : lr D (-y) i = lr D y i := by unfold lr lm; simp only [neg_div, neg_sq]
  have h2 : ph D (-y) i = -ph D y i := by unfold ph; simp only [neg_div, Real.arctan_neg, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  unfold ew
  rw [h1, h2, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  simp

lemma th_neg (D : Dat) (y : ℝ) : th D (-y) = -th D y := by unfold th; simp only [neg_div, Real.arctan_neg, sum_neg_distrib]

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ}

lemma Two.sg_eq (h : Two D D' P P') : sg D' = D.sig - sg D := by unfold sg; rw [h.hal, h.hbe]; ring

/-- The total phase between the two ends. -/
noncomputable def Th (D D' : Dat) (y : ℝ) : ℝ := th D y + th D' y - Real.arctan (y / (D.A + sg D)) - Real.arctan (y / (D.C + 1 - sg D))

/-- **The transform of a wave**: the conjugate wave of the dual sector, with a phase and a real factor whose sign does not depend on the frequency. -/
theorem transform_signed (h : Two D D' P P') : ∃ K : ℝ, ∀ y : ℝ, ∃ t : ℝ, 0 < t ∧ ∀ κ < D.n, ∑ i ∈ range D.n, (om D P i κ : ℂ) * ew D y i = ((K * t : ℝ) : ℂ) * Complex.exp (-(Complex.I * Th D D' y)) * star (ew D' y κ) := by
  obtain ⟨K, hK⟩ := transform_complex h
  refine ⟨K, fun y => ?_⟩
  have h0 := D.al_nonneg
  have hC := D.hC
  have hn : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  obtain ⟨g1, g2, g3⟩ := sg_lt D
  have pA : 0 < D.A + sg D := by unfold Dat.A; linarith
  have pC : 0 < D.C + 1 - sg D := by linarith
  let N : ℝ := D.z 0 (sg D) * Real.exp (lM D y)
  let N' : ℝ := D'.z 0 (sg D') * Real.exp (lM D' (-y))
  have hN : 0 < N := mul_pos (z0_pos D 0) (Real.exp_pos _)
  let u : ℝ := (D.C + 1 - sg D) * Real.exp (lm (D.C + 1 - sg D) y)
  let v : ℝ := (D.A + sg D) * Real.exp (lm (D.A + sg D) y)
  have hu : 0 < u := mul_pos pC (Real.exp_pos _)
  have hN2 : 0 < N' := mul_pos (z0_pos D' 0) (Real.exp_pos _)
  have hv : 0 < v := mul_pos pA (Real.exp_pos _)
  refine ⟨v * N' / (N * u), by positivity, fun κ hκ => ?_⟩
  rw [show K * (v * N' / (N * u)) = K * v * N' / (N * u) by ring]
  have h1 := hK κ hκ (sg D + Complex.I * y)
  have e1 : ∑ i ∈ range D.n, (om D P i κ : ℂ) * ((√(wgt D i) : ℂ) * zc D i (sg D + Complex.I * y)) = (N : ℂ) * Complex.exp (Complex.I * th D y) * ∑ i ∈ range D.n, (om D P i κ : ℂ) * ew D y i := by
    rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [ew_eq D y (mem_range.1 hi).le]; ring
  have e2 : (√(wgt D' κ) : ℂ) * zc D' κ (D.sig - (sg D + Complex.I * y)) = (N' : ℂ) * Complex.exp (-(Complex.I * th D' y)) * star (ew D' y κ) := by
    have h2 := ew_eq D' (-y) (i := κ) (h.hn ▸ hκ.le)
    rw [ew_neg, th_neg] at h2
    rw [show (D.sig : ℂ) - (sg D + Complex.I * y) = sg D' + Complex.I * ((-y : ℝ) : ℂ) by rw [h.sg_eq]; push_cast; ring, h2]
    change ((N' : ℝ) : ℂ) * _ * _ = _
    rw [show Complex.I * ((-th D' y : ℝ) : ℂ) = -(Complex.I * th D' y) by push_cast; ring]
  have e3 : (D.C : ℂ) + 1 - (sg D + Complex.I * y) = (u : ℂ) * Complex.exp (-(Complex.I * Real.arctan (y / (D.C + 1 - sg D)))) := by
    have := polar_neg pC y
    have e : (u : ℂ) = ((D.C + 1 - sg D : ℝ) : ℂ) * (Real.exp (lm (D.C + 1 - sg D) y) : ℂ) := Complex.ofReal_mul _ _
    rw [e, ← this]; push_cast; ring
  have e4 : (D.A : ℂ) + (sg D + Complex.I * y) = (v : ℂ) * Complex.exp (Complex.I * Real.arctan (y / (D.A + sg D))) := by
    have := polar pA y
    have e : (v : ℂ) = ((D.A + sg D : ℝ) : ℂ) * (Real.exp (lm (D.A + sg D) y) : ℂ) := Complex.ofReal_mul _ _
    rw [e, ← this]; push_cast; ring
  rw [e1, e2, e3, e4] at h1
  set T := ∑ i ∈ range D.n, (om D P i κ : ℂ) * ew D y i
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  have x1 : Complex.exp (Complex.I * th D y) * Complex.exp (-(Complex.I * th D y)) = 1 := by rw [← Complex.exp_add]; simp
  have x2 : Complex.exp (-(Complex.I * Real.arctan (y / (D.C + 1 - sg D)))) * Complex.exp (Complex.I * Real.arctan (y / (D.C + 1 - sg D))) = 1 := by rw [← Complex.exp_add]; simp
  have x3 : Complex.exp (-(Complex.I * Th D D' y)) = Complex.exp (-(Complex.I * th D y)) * Complex.exp (-(Complex.I * th D' y)) * Complex.exp (Complex.I * Real.arctan (y / (D.A + sg D))) *
      Complex.exp (Complex.I * Real.arctan (y / (D.C + 1 - sg D))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; unfold Th; push_cast; ring
  rw [x3, show ((K * v * N' / (N * u) : ℝ) : ℂ) = (K : ℂ) * v * N' / ((N : ℂ) * u) by simp only [Complex.ofReal_div, Complex.ofReal_mul]]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hN' hu')]
  generalize Complex.exp (Complex.I * (th D y : ℂ)) = a at *
  generalize Complex.exp (-(Complex.I * (th D y : ℂ))) = a' at *
  generalize Complex.exp (-(Complex.I * ((Real.arctan (y / (D.C + 1 - sg D)) : ℝ) : ℂ))) = c at *
  generalize Complex.exp (Complex.I * ((Real.arctan (y / (D.C + 1 - sg D)) : ℝ) : ℂ)) = c' at *
  linear_combination a' * c' * h1 - T * N * u * (c * c') * x1 - T * N * u * x2

/-- The transform of one wave. -/
theorem transform_wave (h : Two D D' P P') (y : ℝ) : ∃ χ : ℝ, ∀ κ < D.n, ∑ i ∈ range D.n, (om D P i κ : ℂ) * ew D y i = χ * Complex.exp (-(Complex.I * Th D D' y)) * star (ew D' y κ) := by
  obtain ⟨K, hK⟩ := transform_signed h
  obtain ⟨t, -, ht⟩ := hK y
  exact ⟨K * t, ht⟩

end PairingMeasurements.Wave
