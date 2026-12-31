/-
Section 5: the weight on the auxiliary variables and the local inequality (5.3).
-/
import SharpSlope.ExtPoly

namespace SharpSlope

/-! ### Algebra -/

/-- A binary quadratic form that is nonnegative by its determinant. -/
theorem form_nonneg {a b H Hm V D E z z' : ℝ} (hV : V ≠ 0) (hD : D ^ 2 = V + E ^ 2)
    (hJ : 0 < (b - a) * D ^ 2 / V - (H - a))
    (hdet : ((b - a) * D ^ 2 / V - (H - a)) * (H - Hm) ≤ (H - a) * (b - H)) :
    a / V * (D * z' - E * z) ^ 2 + H * z ^ 2 ≤ b / V * (D * z - E * z') ^ 2 + Hm * z' ^ 2 := by
  set J := (b - a) * D ^ 2 / V - (H - a) with hJd
  have key : J * (b / V * (D * z - E * z') ^ 2 + Hm * z' ^ 2 -
      (a / V * (D * z' - E * z) ^ 2 + H * z ^ 2)) =
      (J * z - (b - a) / V * D * E * z') ^ 2 + ((H - a) * (b - H) - J * (H - Hm)) * z' ^ 2 := by
    have hE : E ^ 2 = D ^ 2 - V := by linarith
    have e1 : b / V * (D * z - E * z') ^ 2 + Hm * z' ^ 2 - (a / V * (D * z' - E * z) ^ 2 + H * z ^ 2) =
        J * z ^ 2 - 2 * ((b - a) / V * D * E) * z * z' +
          ((b - a) * E ^ 2 / V + (H - a) - (H - Hm)) * z' ^ 2 := by
      rw [hJd, hE]
      have : b / V * (D * z - E * z') ^ 2 - a / V * (D * z' - E * z) ^ 2 =
          b / V * (D ^ 2 * z ^ 2 - 2 * D * E * z * z' + E ^ 2 * z' ^ 2) -
            a / V * (D ^ 2 * z' ^ 2 - 2 * D * E * z * z' + E ^ 2 * z ^ 2) := by ring
      rw [hE] at this
      field_simp at this ⊢
      linear_combination this
    rw [e1, hJd]
    have e2 : ((b - a) / V * D * E * z') ^ 2 = (b - a) ^ 2 / V ^ 2 * D ^ 2 * (D ^ 2 - V) * z' ^ 2 := by
      rw [← hE]; ring
    rw [sub_sq, e2, hE]
    field_simp; ring
  have h0 : 0 ≤ J * (b / V * (D * z - E * z') ^ 2 + Hm * z' ^ 2 -
      (a / V * (D * z' - E * z) ^ 2 + H * z ^ 2)) := by
    rw [key]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  have := nonneg_of_mul_nonneg_right h0 hJ
  linarith

/-- From (5.7) to (5.5): the determinant in the scaled quantities. -/
theorem det_core {x v e F J W δ A : ℝ} (hx : 0 < x) (he : 0 < e) (hV : x * v < 1) (hv : 0 < v)
    (h : 0 ≤ (W * v ^ 2 - δ) * ((1 + x * v) ^ 2 * J + (1 - x * v) * e * F + W * (1 + x * v) * v * e) +
      4 * v * (F * J) + W * (v ^ 2 * (1 + x * v)) * (e * F + (1 - x * v) * J) +
      (A - x * v) ^ 2 / (1 - x * v) * (δ * (e * F + (1 - x * v) * J + W * v * e))) :
    ((1 - x * v) * (J / e + W * v / 2) + (F + (1 + x * v) * W * v / 2 +
        (1 - x * v) * (J / e + W * v / 2)) * (((1 - x * v) ^ 2 - (A - x * v) ^ 2) / 4) / (x * v)) *
      (x * δ) ≤ (F + (1 + x * v) * W * v / 2) * ((1 - x * v) * (J / e + W * v / 2)) := by
  have h1 : 0 < 1 - x * v := by linarith
  have key : (F + (1 + x * v) * W * v / 2) * ((1 - x * v) * (J / e + W * v / 2)) -
      ((1 - x * v) * (J / e + W * v / 2) + (F + (1 + x * v) * W * v / 2 +
        (1 - x * v) * (J / e + W * v / 2)) * (((1 - x * v) ^ 2 - (A - x * v) ^ 2) / 4) / (x * v)) *
      (x * δ) = (1 - x * v) / (4 * v * e) *
      ((W * v ^ 2 - δ) * ((1 + x * v) ^ 2 * J + (1 - x * v) * e * F + W * (1 + x * v) * v * e) +
      4 * v * (F * J) + W * (v ^ 2 * (1 + x * v)) * (e * F + (1 - x * v) * J) +
      (A - x * v) ^ 2 / (1 - x * v) * (δ * (e * F + (1 - x * v) * J + W * v * e))) := by
    have h2 := h1.ne'
    generalize hw : 1 - x * v = V' at *
    have : x * v = 1 - V' := by linarith
    field_simp
    rw [show x = (1 - V') / v by field_simp; linarith]
    field_simp
    ring
  have := mul_nonneg (div_nonneg h1.le (by positivity : 0 ≤ 4 * v * e)) h
  linarith

/-- The three identities (5.6). `ρ = √h`, `α = ρ² - 1 = nx`, `Y = X C₀ h/x`. -/
theorem scaled_T {X n x v l d q C₀ h : ℝ} (hn : n ≠ 0) (hx : x ≠ 0) (hd : 1 - n * x * d ≠ 0) :
    l * X / (1 - n * x * d) + X * C₀ * h / x * (x * v) * (1 + (q - 1) / 2 * (1 + x * v)) -
        (X + X * C₀ * h / x * (x * v)) =
      n * X * ((l - 1) / n + x * (l * d / (1 - n * x * d)) +
        (1 + x * v) * (C₀ * ((q - 1) / n * h)) * v / 2) := by
  field_simp; ring

theorem scaled_U {X n x v l d q C₀ h : ℝ} (hn : n ≠ 0) (hx : x ≠ 0) (hd : 1 - n * x * d ≠ 0)
    (he : v - n * d ≠ 0) (hv : v ≠ 0) :
    l * X / (1 - n * x * d / (x * v)) + q * (X * C₀ * h / x) * (x * v) -
      (l * X / (1 - n * x * d) + X * C₀ * h / x * (x * v) * (1 + (q - 1) / 2 * (1 + x * v))) =
      (1 - x * v) * (n * X * (l * d / (1 - n * x * d) / (v - n * d) +
        C₀ * ((q - 1) / n * h) * v / 2)) := by
  have e : 1 - n * x * d / (x * v) = (v - n * d) / v := by field_simp
  have hd2 : 1 - n * d * x ≠ 0 := by rwa [mul_right_comm]
  rw [e]
  field_simp; ring

theorem scaled_δ {X n x v l d d' q C₀ g ρ : ℝ} (hn : n ≠ 0) (hx : x ≠ 0) (hd : 1 - n * x * d ≠ 0)
    (hd' : 1 - n * x * d' ≠ 0) (hρ : 0 < ρ) (hα : ρ ^ 2 = 1 + n * x) :
    l * X / (1 - n * x * d) + X * C₀ * (1 + n * x) / x * (x * v) * (1 + (q - 1) / 2 * (1 + x * v)) -
      (l * (X / ρ) / (1 - n * x * d') + X * C₀ * (1 - n * x) / x * (x * v - n * x * x * g) *
        (1 + (q - 1) / 2 * (1 + (x * v - n * x * x * g)))) =
      n * X * (x * (C₀ * ((q - 1) / n * (1 + n * x)) * v ^ 2 - (C₀ * (v * ((q - 1) / n * (v - n) - 2) -
        (1 - n * x) * g * (1 + n * ((q - 1) / n) / 2 * (1 + 2 * x * v - n * x * x * g))) -
        l / ((1 - n * x * d) * ρ) * (1 / (1 + ρ) - (d' - d) / (1 - n * x * d'))))) := by
  have h1 : (1 + ρ) ≠ 0 := by positivity
  have e : l * X / (1 - n * x * d) - l * (X / ρ) / (1 - n * x * d') =
      n * X * (x * (l / ((1 - n * x * d) * ρ) * (1 / (1 + ρ) - (d' - d) / (1 - n * x * d')))) := by
    have : n * x = (ρ - 1) * (1 + ρ) := by linear_combination -hα
    have h2 : n * X * (x * (l / ((1 - n * x * d) * ρ) * (1 / (1 + ρ) - (d' - d) / (1 - n * x * d')))) =
        X * l / ((1 - n * x * d) * ρ) * ((n * x) / (1 + ρ) - (n * x) * (d' - d) / (1 - n * x * d')) := by
      ring
    rw [h2, show n * x / (1 + ρ) = ρ - 1 by rw [this]; field_simp]
    field_simp; ring
  have e2 : ∀ a b c d' : ℝ, a + b - (c + d') = (a - c) + (b - d') := fun a b c d' => by ring
  rw [e2, e]
  field_simp; ring

/-! ### The weights of the local equation -/

/-- `X = c₀ √(t/k)`. -/
noncomputable def wX (k t : ℝ) : ℝ := 3 / 20 * √(t / k)
/-- `Y = t(t-1)/(k^{7/4} s^{1/4})`. -/
noncomputable def wY (k s t : ℝ) : ℝ := t * (t - 1) / (√√k ^ 7 * √√s)
noncomputable def wl (k s : ℝ) : ℝ := √((1 - 1 / s) / (1 - 1 / k))
noncomputable def wq (k s : ℝ) : ℝ := (1 - 1 / k) ^ (-(7 : ℝ) / 4) * (1 - 1 / s) ^ (-(3 : ℝ) / 4)
noncomputable def wβ (s t : ℝ) : ℝ := (1 - 1 / (2 * s)) / (2 * t - 1)
/-- `a = X + YV`. -/
noncomputable def wa (k s t V : ℝ) : ℝ := wX k t + wY k s t * V
/-- `b = lX/(1 - β/V) + qYV`. -/
noncomputable def wb (k s t V : ℝ) : ℝ :=
  wl k s * wX k t / (1 - wβ s t / V) + wq k s * wY k s t * V
/-- (5.1), the auxiliary weight `H`. -/
noncomputable def wH (k s t V : ℝ) : ℝ :=
  wl k s * wX k t / (1 - wβ s t) + wY k s t * V * (1 + (wq k s - 1) / 2 * (1 + V))
/-- `A_i` as a function of `t = k + i`. -/
noncomputable def wA (k s t : ℝ) : ℝ :=
  (t * (t - 1) + (2 * k - 1) * s - k * (k - 1)) / (s * (2 * t - 1))

/-- The scaled variable `z = √(u/√(ks))`. -/
noncomputable def wz (k s u : ℝ) : ℝ := √u / (√√k * √√s)

theorem q4 {k : ℝ} (hk : 0 < k) : 0 < √√k ∧ √√k ^ 2 = √k ∧ √√k ^ 4 = k := by
  have h1 := Real.sqrt_pos.2 hk
  have h2 := Real.sq_sqrt h1.le
  refine ⟨Real.sqrt_pos.2 h1, h2, ?_⟩
  rw [show √√k ^ 4 = (√√k ^ 2) ^ 2 by ring, h2, Real.sq_sqrt hk.le]

theorem wz4 {k s u : ℝ} (hk : 0 < k) (hs : 0 < s) (hu : 0 < u) : wz k s u ^ 4 = u ^ 2 / (k * s) := by
  unfold wz
  rw [div_pow, mul_pow, (q4 hk).2.2, (q4 hs).2.2, show √u ^ 4 = (√u ^ 2) ^ 2 by ring,
    Real.sq_sqrt hu.le]

theorem wzw {k s u : ℝ} (hk : 0 < k) (hs : 0 < s) (hu : 0 < u) :
    (k / u) ^ 2 * wz k s u ^ 4 = k / s := by
  rw [wz4 hk hs hu]; field_simp

theorem wY_eq {k s u : ℝ} (hk : 0 < k) (hs : 0 < s) (hu : 0 < u) :
    wY k s (u + 1) = wX k (u + 1) * (wz k s u / (3 / 20 * √(1 + 1 / k * (k / u)))) *
      (1 + 1 / k * (k / u)) / (k / u) := by
  have e : 1 + 1 / k * (k / u) = (u + 1) / u := by field_simp
  rw [e]
  unfold wY wX wz
  obtain ⟨a1, a2, a3⟩ := q4 hk
  obtain ⟨b1, -, -⟩ := q4 hs
  have ht : 0 < u + 1 := by linarith
  rw [Real.sqrt_div' _ hk.le, Real.sqrt_div' _ hu.le]
  have c1 := Real.sqrt_pos.2 hu
  have c2 := Real.sqrt_pos.2 ht
  have c3 := Real.sq_sqrt hu.le
  have e7 : √√k ^ 7 = k * √√k ^ 3 := by
    rw [show √√k ^ 7 = √√k ^ 4 * √√k ^ 3 by ring, a3]
  generalize √√k = κ at *
  rw [← a2, e7]
  field_simp
  rw [c3]; ring

end SharpSlope
