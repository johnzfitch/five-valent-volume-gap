/-
The left end, part 46: the homogeneous solution `R sin (2 n θ)` of the equation at the corner.
-/
import PrescribedMean.LeftSmooth

namespace PrescribedMean.LeftHomog

open Set Filter Topology HalfStrip HalfStrip.Corner
open scoped ContDiff

/-- The distance to the corner. -/
noncomputable def rr (p : ℝ × ℝ) : ℝ := √(p.1 ^ 2 + p.2 ^ 2)

/-- The point as a complex number. -/
noncomputable def zz (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + p.2 * Complex.I

/-- The imaginary part of the power, and the real part. -/
noncomputable def I (k : ℕ) (p : ℝ × ℝ) : ℝ := (zz p ^ k).im
noncomputable def C (k : ℕ) (p : ℝ × ℝ) : ℝ := (zz p ^ k).re

theorem norm_zz (p : ℝ × ℝ) : ‖zz p‖ = rr p := by rw [zz, Complex.norm_add_mul_I, rr]

theorem I_le (k : ℕ) (p : ℝ × ℝ) : |I k p| ≤ rr p ^ k := by rw [← norm_zz, ← norm_pow]; exact Complex.abs_im_le_norm _

theorem C_le (k : ℕ) (p : ℝ × ℝ) : |C k p| ≤ rr p ^ k := by rw [← norm_zz, ← norm_pow]; exact Complex.abs_re_le_norm _

theorem I_succ (k : ℕ) (p : ℝ × ℝ) : I (k + 1) p = p.1 * I k p + p.2 * C k p := by
  simp only [I, C, pow_succ, zz, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im]; ring

theorem C_succ (k : ℕ) (p : ℝ × ℝ) : C (k + 1) p = p.1 * C k p - p.2 * I k p := by
  simp only [I, C, pow_succ, zz, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]; ring

theorem zz_ds (k : ℕ) (s t : ℝ) : HasDerivAt (fun x : ℝ => zz (x, t) ^ (k + 1)) ((k + 1 : ℝ) * zz (s, t) ^ k) s := by
  have h : HasDerivAt (fun x : ℝ => zz (x, t)) 1 s := by
    have := (Complex.ofRealCLM.hasDerivAt (x := s)).add_const ((t : ℂ) * Complex.I)
    simpa [zz] using this
  exact (h.pow (k + 1)).congr_deriv (by push_cast; simp)

theorem zz_dt (k : ℕ) (s t : ℝ) : HasDerivAt (fun x : ℝ => zz (s, x) ^ (k + 1)) ((k + 1 : ℝ) * zz (s, t) ^ k * Complex.I) t := by
  have h : HasDerivAt (fun x : ℝ => zz (s, x)) Complex.I t := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).const_add (s : ℂ)
    simpa [zz] using this
  exact (h.pow (k + 1)).congr_deriv (by push_cast; simp)

theorem I_ds (k : ℕ) (s t : ℝ) : HasDerivAt (fun x => I (k + 1) (x, t)) ((k + 1) * I k (s, t)) s :=
  ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (zz_ds k s t))).congr_deriv (by simp [I, Complex.mul_im])

theorem I_dt (k : ℕ) (s t : ℝ) : HasDerivAt (fun x => I (k + 1) (s, x)) ((k + 1) * C k (s, t)) t :=
  ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (zz_dt k s t))).congr_deriv (by simp [C, Complex.mul_im, Complex.mul_re])

theorem rr_pos {p : ℝ × ℝ} (h : p ≠ 0) : 0 < rr p := by
  refine Real.sqrt_pos.2 ?_
  rcases p with ⟨s, t⟩
  by_contra h1
  refine h ?_
  have h2 : s ^ 2 + t ^ 2 ≤ 0 := not_lt.1 h1
  have : s = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
  have : t = 0 := by nlinarith [sq_nonneg s, sq_nonneg t]
  simp [*]

theorem rr_sq (p : ℝ × ℝ) : rr p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)

theorem rr_ds {s t : ℝ} (h : 0 < rr (s, t)) : HasDerivAt (fun x => rr (x, t)) (s / rr (s, t)) s := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + t ^ 2) (2 * s) s := by simpa using (hasDerivAt_pow 2 s).add_const (t ^ 2)
  exact (h1.sqrt (Real.sqrt_pos.1 h).ne').congr_deriv (by rw [rr]; field_simp)

theorem rr_dt {s t : ℝ} (h : 0 < rr (s, t)) : HasDerivAt (fun x => rr (s, x)) (t / rr (s, t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => s ^ 2 + x ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t).const_add (s ^ 2)
  exact (h1.sqrt (Real.sqrt_pos.1 h).ne').congr_deriv (by rw [rr]; field_simp)

/-- The homogeneous solution, with `n = j + 1`. -/
noncomputable def F0 (j : ℕ) (p : ℝ × ℝ) : ℝ := I (2 * j + 1 + 1) p / rr p ^ (2 * j + 1)

/-- Its derivatives. -/
noncomputable def S0 (j : ℕ) (p : ℝ × ℝ) : ℝ := (2 * j + 2) * I (2 * j + 1) p / rr p ^ (2 * j + 1) - (2 * j + 1) * p.1 * I (2 * j + 1 + 1) p / rr p ^ (2 * j + 3)
noncomputable def T0 (j : ℕ) (p : ℝ × ℝ) : ℝ := (2 * j + 2) * C (2 * j + 1) p / rr p ^ (2 * j + 1) - (2 * j + 1) * p.2 * I (2 * j + 1 + 1) p / rr p ^ (2 * j + 3)

theorem F0_ds (j : ℕ) {s t : ℝ} (h : 0 < rr (s, t)) : HasDerivAt (fun x => F0 j (x, t)) (S0 j (s, t)) s := by
  refine ((I_ds (2 * j + 1) s t).div ((rr_ds h).pow (2 * j + 1)) (pow_pos h _).ne').congr_deriv ?_
  simp only [S0]; push_cast; simp only [Pi.pow_apply]
  field_simp; ring

theorem F0_dt (j : ℕ) {s t : ℝ} (h : 0 < rr (s, t)) : HasDerivAt (fun x => F0 j (s, x)) (T0 j (s, t)) t := by
  refine ((I_dt (2 * j + 1) s t).div ((rr_dt h).pow (2 * j + 1)) (pow_pos h _).ne').congr_deriv ?_
  simp only [T0]; push_cast; simp only [Pi.pow_apply]
  field_simp; ring

/-- The equation. -/
theorem S0_dt (j : ℕ) {s t : ℝ} (h : 0 < rr (s, t)) : HasDerivAt (fun x => S0 j (s, x)) ((4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) * (cw (s, t) * F0 j (s, t))) t := by
  have a1 := ((I_dt (2 * j) s t).const_mul (2 * (j : ℝ) + 2)).div ((rr_dt h).pow (2 * j + 1)) (pow_pos h _).ne'
  have a2 := ((I_dt (2 * j + 1) s t).const_mul ((2 * (j : ℝ) + 1) * s)).div ((rr_dt h).pow (2 * j + 3)) (pow_pos h _).ne'
  refine (a1.sub a2).congr_deriv ?_
  have e1 : cw (s, t) = s * t / rr (s, t) ^ 4 := by rw [cw, show rr (s, t) ^ 4 = (rr (s, t) ^ 2) ^ 2 by ring, rr_sq]
  have e3 := I_succ (2 * j) (s, t)
  have e4 := C_succ (2 * j) (s, t)
  have e5 := rr_sq (s, t)
  rw [e1, F0]
  simp only at e3 e4 e5
  push_cast
  simp only [Pi.pow_apply]
  set r := rr (s, t)
  set c := C (2 * j) (s, t)
  set c1 := C (2 * j + 1) (s, t)
  set i1 := I (2 * j + 1) (s, t)
  set i2 := I (2 * j + 1 + 1) (s, t)
  have key : c * r ^ 2 = t * i1 + s * c1 := by rw [e3, e4, e5]; ring
  have hr : r ≠ 0 := h.ne'
  have g1 : ((2 * (j : ℝ) + 2) * ((2 * j + 1) * c) * r ^ (2 * j + 1) - (2 * j + 2) * i1 * ((2 * j + 1) * r ^ (2 * j) * (t / r))) / (r ^ (2 * j + 1)) ^ 2 =
      (2 * j + 2) * (2 * j + 1) * (c * r ^ 2 - t * i1) / r ^ (2 * j + 3) := by field_simp; ring
  have g2 : ((2 * (j : ℝ) + 1) * s * ((2 * j + 1 + 1) * c1) * r ^ (2 * j + 3) - (2 * j + 1) * s * i2 * ((2 * j + 3) * r ^ (2 * j + 2) * (t / r))) / (r ^ (2 * j + 3)) ^ 2 =
      (2 * j + 2) * (2 * j + 1) * (s * c1) / r ^ (2 * j + 3) - (2 * j + 1) * (2 * j + 3) * s * t * i2 / r ^ (2 * j + 5) := by field_simp; ring
  rw [g1, g2, key]
  field_simp; ring

theorem rr_nonneg (p : ℝ × ℝ) : 0 ≤ rr p := Real.sqrt_nonneg _

theorem fst_le (p : ℝ × ℝ) : |p.1| ≤ rr p := Real.abs_le_sqrt (by nlinarith [sq_nonneg p.2])

theorem snd_le (p : ℝ × ℝ) : |p.2| ≤ rr p := Real.abs_le_sqrt (by nlinarith [sq_nonneg p.1])

theorem F0_le (j : ℕ) {p : ℝ × ℝ} (h : 0 < rr p) : |F0 j p| ≤ rr p := by
  rw [F0, abs_div, abs_of_pos (pow_pos h _), div_le_iff₀ (pow_pos h _)]
  exact (I_le _ _).trans (le_of_eq (by ring))

theorem quot_le {j : ℕ} {r x y a : ℝ} (hr : 0 < r) (hx : |x| ≤ r ^ (2 * j + 1)) (hy : |y| ≤ r ^ (2 * j + 1 + 1)) (ha : |a| ≤ r) :
    |(2 * j + 2) * x / r ^ (2 * j + 1) - (2 * j + 1) * a * y / r ^ (2 * j + 3)| ≤ 4 * j + 3 := by
  have h1 : |(2 * (j : ℝ) + 2) * x / r ^ (2 * j + 1)| ≤ 2 * j + 2 := by
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hr _), abs_of_pos (show (0 : ℝ) < 2 * j + 2 by positivity), div_le_iff₀ (pow_pos hr _)]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have h2 : |(2 * (j : ℝ) + 1) * a * y / r ^ (2 * j + 3)| ≤ 2 * j + 1 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hr _), abs_of_pos (show (0 : ℝ) < 2 * j + 1 by positivity), div_le_iff₀ (pow_pos hr _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul ha hy (abs_nonneg _) hr.le).trans (le_of_eq (by ring))) (by positivity)
  exact (abs_sub _ _).trans (by linarith)

theorem S0_le (j : ℕ) {p : ℝ × ℝ} (h : 0 < rr p) : |S0 j p| ≤ 4 * j + 3 := quot_le h (I_le _ _) (I_le _ _) (fst_le p)

theorem T0_le (j : ℕ) {p : ℝ × ℝ} (h : 0 < rr p) : |T0 j p| ≤ 4 * j + 3 := quot_le h (C_le _ _) (I_le _ _) (snd_le p)

theorem I_axis (k : ℕ) (s : ℝ) : I k (s, 0) = 0 := by
  simp only [I, zz, Complex.ofReal_zero, zero_mul, add_zero]
  rw [← Complex.ofReal_pow, Complex.ofReal_im]

theorem F0_axis (j : ℕ) (s : ℝ) : F0 j (s, 0) = 0 := by rw [F0, I_axis, zero_div]

theorem S0_axis (j : ℕ) (s : ℝ) : S0 j (s, 0) = 0 := by rw [S0, I_axis, I_axis]; simp

theorem F0_axis' (j : ℕ) (t : ℝ) : F0 j (0, t) = 0 := by
  have : I (2 * j + 1 + 1) (0, t) = 0 := by
    simp only [I, zz, Complex.ofReal_zero, zero_add]
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul, mul_pow, Complex.I_sq, show (t : ℂ) ^ 2 * -1 = ((-(t ^ 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [F0, this, zero_div]

theorem S0_one (j : ℕ) : |S0 j (0, 1)| = 2 * j + 2 := by
  have h1 : rr (0, 1) = 1 := by simp [rr]
  have h2 : I (2 * j + 1) (0, 1) = (-1) ^ j := by
    simp only [I, zz, Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul]
    rw [pow_succ, pow_mul, Complex.I_sq, show ((-1 : ℂ)) ^ j = (((-1) ^ j : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul]; simp
  rw [S0, h1, h2]; simp [abs_mul]; positivity

theorem I_smul (k : ℕ) (c s t : ℝ) : I k (c * s, c * t) = c ^ k * I k (s, t) := by
  have : zz (c * s, c * t) = (c : ℂ) * zz (s, t) := by simp only [zz]; push_cast; ring
  rw [I, this, mul_pow, ← Complex.ofReal_pow, Complex.im_ofReal_mul, I]

theorem rr_smul {c : ℝ} (hc : 0 < c) (s t : ℝ) : rr (c * s, c * t) = c * rr (s, t) := by
  rw [rr, rr, show (c * s, c * t).1 ^ 2 + (c * s, c * t).2 ^ 2 = c ^ 2 * ((s, t).1 ^ 2 + (s, t).2 ^ 2) by simp only; ring, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

theorem S0_smul (j : ℕ) {c : ℝ} (hc : 0 < c) {s t : ℝ} (h : 0 < rr (s, t)) : S0 j (c * s, c * t) = S0 j (s, t) := by
  rw [S0, S0, I_smul, I_smul, rr_smul hc]
  have hc' := hc.ne'
  have h' := h.ne'
  simp only [mul_pow]
  field_simp
  ring

theorem cont_zz : Continuous zz := by unfold zz; fun_prop
theorem cont_rr : Continuous rr := by unfold rr; fun_prop
theorem cont_I (k : ℕ) : Continuous (I k) := Complex.continuous_im.comp (cont_zz.pow k)

/-- Near the other axis the derivative is not small. -/
theorem S0_far (j : ℕ) : ∃ x₀ > 0, ∀ s T, 0 < s → 0 < T → s ≤ x₀ * T → 1 ≤ |S0 j (s, T)| := by
  have hr : ∀ x : ℝ, 0 < rr (x, 1) := fun x => rr_pos (by simp)
  have hc : Continuous fun x : ℝ => |S0 j (x, 1)| := by
    unfold S0
    have h1 := cont_I (2 * j + 1); have h2 := cont_I (2 * j + 1 + 1); have h3 := cont_rr
    refine Continuous.abs (Continuous.sub (Continuous.div (by fun_prop) (by fun_prop) fun x => (pow_pos (hr x) _).ne') (Continuous.div (by fun_prop) (by fun_prop) fun x => (pow_pos (hr x) _).ne'))
  have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), 1 < |S0 j (x, 1)| := hc.continuousAt.eventually (lt_mem_nhds (by change 1 < |S0 j (0, 1)|; rw [S0_one]; linarith [show (0 : ℝ) ≤ j by positivity]))
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨e / 2, by positivity, fun s T hs hT h => ?_⟩
  have h3 := S0_smul j hT (hr (s / T))
  rw [mul_one, mul_div_cancel₀ _ hT.ne'] at h3
  rw [h3]
  refine (h2 ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ hT]
  nlinarith

end PrescribedMean.LeftHomog
