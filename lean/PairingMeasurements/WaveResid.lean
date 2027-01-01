/-
The sine waves, and the estimate of the form of `D - m(p)` between a sine wave and an arbitrary vector: only the two ends contribute.
-/
import PairingMeasurements.WavePot

namespace PairingMeasurements.Wave

open Finset Radial SectorRow Box

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ : ℝ}

/-- The transform to the second basis. -/
noncomputable def tv (D : Dat) (P : ℕ → ℕ → ℝ) (v : ℕ → ℂ) (κ : ℕ) : ℂ := ∑ i ∈ range D.n, (om D P i κ : ℂ) * v i

/-- The bilinear form of `D = log (1 + l) + log (1 + k) - L`. -/
noncomputable def B (D : Dat) (P : ℕ → ℕ → ℝ) (L : ℝ) (u v : ℕ → ℂ) : ℂ :=
  ∑ i ∈ range D.n, (Real.log (1 + D.ell i) : ℂ) * (u i * v i) + ∑ κ ∈ range D.n, (Real.log (1 + D.kay κ) : ℂ) * (tv D P u κ * tv D P v κ) - L * ∑ i ∈ range D.n, u i * v i

/-- The part of the squared norm at the two ends. -/
noncomputable def ends (D : Dat) (P : ℕ → ℕ → ℝ) (v : ℕ → ℂ) : ℝ := ∑ i ∈ range D.n, ‖v i‖ ^ 2 / (1 + i) + ∑ κ ∈ range D.n, ‖tv D P v κ‖ ^ 2 / (1 + κ)

/-- The squared norm. -/
noncomputable def nsq (D : Dat) (v : ℕ → ℂ) : ℝ := ∑ i ∈ range D.n, ‖v i‖ ^ 2

/-- The sine wave. -/
noncomputable def us (D : Dat) (y φ : ℝ) (i : ℕ) : ℝ := md D y i * Real.sin (ph D y i - φ)

lemma tv_add (u v : ℕ → ℂ) (κ : ℕ) : tv D P (fun i => u i + v i) κ = tv D P u κ + tv D P v κ := by
  unfold tv; rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring

lemma tv_smul (c : ℂ) (u : ℕ → ℂ) (κ : ℕ) : tv D P (fun i => c * u i) κ = c * tv D P u κ := by
  unfold tv; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring

lemma tv_star (u : ℕ → ℂ) (κ : ℕ) : tv D P (fun i => star (u i)) κ = star (tv D P u κ) := by
  unfold tv; rw [star_sum]; exact sum_congr rfl fun i _ => by rw [star_mul', Complex.star_def, Complex.conj_ofReal]

/-- Parseval, bilinear. -/
lemma tv_parseval (h : D.Sys (wgt D) P) (u v : ℕ → ℂ) : ∑ κ ∈ range D.n, tv D P u κ * tv D P v κ = ∑ i ∈ range D.n, u i * v i := by
  unfold tv
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  have : ∀ j ∈ range D.n, ∑ κ ∈ range D.n, (om D P i κ : ℂ) * u i * ((om D P j κ : ℂ) * v j) = if i = j then u i * v j else 0 := fun j hj => by
    have h3 := congrArg (fun x : ℝ => (x : ℂ)) (om_row h (mem_range.1 hi) (mem_range.1 hj))
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h3
    rw [sum_congr rfl fun κ _ => show (om D P i κ : ℂ) * u i * ((om D P j κ : ℂ) * v j) = (om D P i κ : ℂ) * om D P j κ * (u i * v j) by ring, ← sum_mul, h3]
    split_ifs <;> simp
  rw [sum_congr rfl this, sum_ite_eq, ite_eq_left hi]

/-- The form of a plane wave. -/
lemma B_wave (h : Two D D' P P') (L y : ℝ) (v : ℕ → ℂ) : B D P L (ew D y) v =
    ∑ i ∈ range D.n, potc D y i * ew D y i * v i + ∑ κ ∈ range D.n, potc D' (-y) κ * tv D P (ew D y) κ * tv D P v κ + (tauC D (sg D + Complex.I * y) - L) * ∑ i ∈ range D.n, ew D y i * v i := by
  set s : ℂ := sg D + Complex.I * y with hs
  have hre : s.re = sg D := by simp [hs]
  obtain ⟨g1, g2, -⟩ := sg_lt D
  have hN : ((D.z 0 (sg D) * Real.exp (lM D y) : ℝ) : ℂ) * Complex.exp (Complex.I * th D y) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (mul_pos (z0_pos D 0) (Real.exp_pos _)).ne') (Complex.exp_ne_zero _)
  have h1 : ∀ κ ∈ range D.n, tv D P (fun i => PsiC s (D.ell i) * ew D y i) κ + PsiC (D.sig - s) (D.kay κ) * tv D P (ew D y) κ = tauC D s * tv D P (ew D y) κ := fun κ hκ => by
    have h2 := ground_complex h (mem_range.1 hκ) (s := s) (by rw [hre]; exact g1) (by rw [hre]; exact g2)
    refine mul_left_cancel₀ hN ?_
    have e1 : Fc D P κ s = ((D.z 0 (sg D) * Real.exp (lM D y) : ℝ) : ℂ) * Complex.exp (Complex.I * th D y) * tv D P (ew D y) κ := by
      unfold Fc tv; rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [ew_eq D y (mem_range.1 hi).le]; ring
    have e2 : ∑ i ∈ range D.n, (om D P i κ : ℂ) * (PsiC s (D.ell i) * ((√(wgt D i) : ℂ) * zc D i s)) = ((D.z 0 (sg D) * Real.exp (lM D y) : ℝ) : ℂ) * Complex.exp (Complex.I * th D y) *
        tv D P (fun i => PsiC s (D.ell i) * ew D y i) κ := by
      unfold tv; rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [ew_eq D y (mem_range.1 hi).le]; ring
    rw [e1, e2] at h2
    linear_combination h2
  have h3 := sum_congr rfl fun κ hκ => congrArg (· * tv D P v κ) (h1 κ hκ)
  simp only [add_mul, sum_add_distrib] at h3
  rw [tv_parseval h.sys] at h3
  have h4 : ∑ κ ∈ range D.n, tauC D s * tv D P (ew D y) κ * tv D P v κ = tauC D s * ∑ i ∈ range D.n, ew D y i * v i := by
    rw [← tv_parseval h.sys (ew D y) v, mul_sum]; exact sum_congr rfl fun κ _ => by ring
  rw [h4] at h3
  have h5 : ∑ i ∈ range D.n, potc D y i * ew D y i * v i = ∑ i ∈ range D.n, (Real.log (1 + D.ell i) : ℂ) * (ew D y i * v i) - ∑ i ∈ range D.n, PsiC s (D.ell i) * ew D y i * v i := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by unfold potc; ring
  have h6 : ∑ κ ∈ range D.n, potc D' (-y) κ * tv D P (ew D y) κ * tv D P v κ =
      ∑ κ ∈ range D.n, (Real.log (1 + D.kay κ) : ℂ) * (tv D P (ew D y) κ * tv D P v κ) - ∑ κ ∈ range D.n, PsiC (D.sig - s) (D.kay κ) * tv D P (ew D y) κ * tv D P v κ := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun κ _ => ?_
    unfold potc
    rw [h.ell_eq, show (sg D' : ℂ) + Complex.I * ((-y : ℝ) : ℂ) = D.sig - s by rw [h.sg_eq, hs]; push_cast; ring]; ring
  rw [h5, h6]
  unfold B
  linear_combination h3

/-- The wave with the phase `φ`. -/
noncomputable def zw (D : Dat) (y φ : ℝ) (i : ℕ) : ℂ := Complex.exp (Complex.I * φ) * ew D y i

lemma im_exp (r t : ℝ) : ((r : ℂ) * Complex.exp (Complex.I * t)).im = r * Real.sin t := by
  rw [Complex.im_ofReal_mul, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]

lemma zw_im (D : Dat) (y φ : ℝ) (i : ℕ) : (zw D y φ i).im = -us D y φ i := by
  have : zw D y φ i = (md D y i : ℂ) * Complex.exp (Complex.I * ((φ - ph D y i : ℝ) : ℂ)) := by
    unfold zw ew
    change _ * (((md D y i : ℝ) : ℂ) * _) = _
    rw [show Complex.I * ((φ - ph D y i : ℝ) : ℂ) = Complex.I * φ + -(Complex.I * ph D y i) by push_cast; ring, Complex.exp_add]; ring
  rw [this, im_exp]; unfold us
  rw [show φ - ph D y i = -(ph D y i - φ) by ring, Real.sin_neg]; ring

lemma im_eq (z : ℂ) : ((-z.im : ℝ) : ℂ) = (star z - z) / (2 * Complex.I) := by
  have h : (2 * Complex.I : ℂ) ≠ 0 := by simp
  rw [eq_div_iff h, Complex.star_def]
  refine Complex.ext ?_ ?_
  · simp
  · simp; ring

lemma us_eq (D : Dat) (y φ : ℝ) (i : ℕ) : (us D y φ i : ℂ) = (star (zw D y φ i) - zw D y φ i) / (2 * Complex.I) := by
  rw [← im_eq, zw_im, neg_neg]

lemma zw_star (D : Dat) (y φ : ℝ) (i : ℕ) : star (zw D y φ i) = Complex.exp (Complex.I * ((-φ : ℝ) : ℂ)) * ew D (-y) i := by
  unfold zw
  rw [star_mul', ew_neg, Complex.star_def, ← Complex.exp_conj]; simp

/-- Potentials close to a real one. -/
lemma mix_bound {z a b : ℂ} {p ε : ℝ} (ha : ‖a - p‖ ≤ ε) (hb : ‖b - p‖ ≤ ε) : ‖(a * star z - b * z) / (2 * Complex.I)‖ ≤ |p| * |z.im| + ε * ‖z‖ := by
  have e : (a * star z - b * z) / (2 * Complex.I) = (p : ℂ) * ((-z.im : ℝ) : ℂ) + ((a - p) * star z - (b - p) * z) / (2 * Complex.I) := by rw [im_eq]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  · rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat, mul_one, div_le_iff₀ two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_star]
    nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg z), mul_le_mul_of_nonneg_right hb (norm_nonneg z)]

lemma sum_comb (n : ℕ) (α β : ℂ) {f g h : ℕ → ℂ} (e : ∀ i, h i = α * f i + β * g i) : ∑ i ∈ range n, h i = α * ∑ i ∈ range n, f i + β * ∑ i ∈ range n, g i := by
  rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => e i

lemma tv_comb (α β : ℂ) {u u' w : ℕ → ℂ} (e : ∀ i, w i = α * u i + β * u' i) (κ : ℕ) : tv D P w κ = α * tv D P u κ + β * tv D P u' κ :=
  sum_comb _ _ _ fun i => by rw [e]; ring

lemma B_comb (L : ℝ) (α β : ℂ) {u u' w : ℕ → ℂ} (e : ∀ i, w i = α * u i + β * u' i) (v : ℕ → ℂ) : B D P L w v = α * B D P L u v + β * B D P L u' v := by
  have s1 := sum_comb D.n α β (f := fun i => (Real.log (1 + D.ell i) : ℂ) * (u i * v i)) (g := fun i => (Real.log (1 + D.ell i) : ℂ) * (u' i * v i))
    (h := fun i => (Real.log (1 + D.ell i) : ℂ) * (w i * v i)) fun i => by rw [e]; ring
  have s2 := sum_comb D.n α β (f := fun κ => (Real.log (1 + D.kay κ) : ℂ) * (tv D P u κ * tv D P v κ)) (g := fun κ => (Real.log (1 + D.kay κ) : ℂ) * (tv D P u' κ * tv D P v κ))
    (h := fun κ => (Real.log (1 + D.kay κ) : ℂ) * (tv D P w κ * tv D P v κ)) fun κ => by rw [tv_comb α β e]; ring
  have s3 := sum_comb D.n α β (f := fun i => u i * v i) (g := fun i => u' i * v i) (h := fun i => w i * v i) fun i => by rw [e]; ring
  unfold B
  linear_combination s1 + s2 - L * s3

/-- The form of a sine wave, exactly. -/
lemma B_sine (h : Two D D' P P') (L y φ : ℝ) (m : ℝ) (v : ℕ → ℂ) : B D P L (fun i => us D y φ i) v - m * ∑ i ∈ range D.n, (us D y φ i : ℂ) * v i =
    ∑ i ∈ range D.n, (potc D (-y) i * star (zw D y φ i) - potc D y i * zw D y φ i) / (2 * Complex.I) * v i +
    ∑ κ ∈ range D.n, (potc D' y κ * star (tv D P (zw D y φ) κ) - potc D' (-y) κ * tv D P (zw D y φ) κ) / (2 * Complex.I) * tv D P v κ +
    ∑ i ∈ range D.n, ((tauC D (sg D + Complex.I * ((-y : ℝ) : ℂ)) - L - m) * star (zw D y φ i) - (tauC D (sg D + Complex.I * y) - L - m) * zw D y φ i) / (2 * Complex.I) * v i := by
  have h1 := B_wave h L y v
  have h2 := B_wave h L (-y) v
  rw [neg_neg] at h2
  let a : ℂ := Complex.exp (Complex.I * φ)
  let b : ℂ := Complex.exp (Complex.I * ((-φ : ℝ) : ℂ))
  let c : ℂ := (2 * Complex.I)⁻¹
  have t1 : ∀ κ, tv D P (zw D y φ) κ = a * tv D P (ew D y) κ := fun κ => tv_smul _ _ κ
  have t2 : ∀ κ, star (tv D P (zw D y φ) κ) = b * tv D P (ew D (-y)) κ := fun κ => by
    rw [← tv_star]; simp only [zw_star]; exact tv_smul _ _ κ
  have u1 : ∀ i, (us D y φ i : ℂ) = c * b * ew D (-y) i - c * a * ew D y i := fun i => by rw [us_eq, zw_star]; unfold zw; simp only [a, b, c]; ring
  have u2 : ∀ i, (us D y φ i : ℂ) = c * b * ew D (-y) i + -(c * a) * ew D y i := fun i => by rw [u1]; ring
  rw [B_comb L _ _ u2, h1, h2]
  have s1 := sum_comb D.n (c * b) (-(c * a)) (f := fun i => potc D (-y) i * ew D (-y) i * v i) (g := fun i => potc D y i * ew D y i * v i)
    (h := fun i => (potc D (-y) i * star (zw D y φ i) - potc D y i * zw D y φ i) / (2 * Complex.I) * v i) fun i => by rw [zw_star]; unfold zw; simp only [a, b, c]; ring
  have s2 := sum_comb D.n (c * b) (-(c * a)) (f := fun κ => potc D' y κ * tv D P (ew D (-y)) κ * tv D P v κ) (g := fun κ => potc D' (-y) κ * tv D P (ew D y) κ * tv D P v κ)
    (h := fun κ => (potc D' y κ * star (tv D P (zw D y φ) κ) - potc D' (-y) κ * tv D P (zw D y φ) κ) / (2 * Complex.I) * tv D P v κ) fun κ => by rw [t2, t1]; simp only [a, b, c]; ring
  have s3 := sum_comb D.n (c * b * (tauC D (sg D + Complex.I * ((-y : ℝ) : ℂ)) - L - m)) (-(c * a) * (tauC D (sg D + Complex.I * y) - L - m)) (f := fun i => ew D (-y) i * v i) (g := fun i => ew D y i * v i)
    (h := fun i => ((tauC D (sg D + Complex.I * ((-y : ℝ) : ℂ)) - L - m) * star (zw D y φ i) - (tauC D (sg D + Complex.I * y) - L - m) * zw D y φ i) / (2 * Complex.I) * v i)
    fun i => by rw [zw_star]; unfold zw; simp only [a, b, c]; ring
  have s4 := sum_comb D.n (c * b) (-(c * a)) (f := fun i => ew D (-y) i * v i) (g := fun i => ew D y i * v i) (h := fun i => (us D y φ i : ℂ) * v i) fun i => by rw [u2]; ring
  linear_combination -s1 - s2 - s3 - m * s4

end PairingMeasurements.Wave
