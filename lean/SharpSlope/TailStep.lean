/-
One transfer relative to the exact solution of the limiting model: the recursions become weighted
averages, and decay and relative error pass from `ω` (the old coefficients) to `ω'` (the new ones).
-/
import Mathlib

namespace SharpSlope

/-- The hypotheses of one relative step. `ζ` are the auxiliary variables, `d, e` the relative factors,
`L = 1/N`. -/
structure RelStep (K r : ℕ) (L c C : ℝ) (d e ω ζ ω' : ℕ → ℝ) : Prop where
  L0 : 0 ≤ L
  d1 : ∀ i ≤ r + 1, 1 ≤ d i
  e0 : ∀ i ≤ r + 1, 0 ≤ e i
  e1 : ∀ i ≤ r + 1, e i ≤ 1
  elast : e (r + 1) = 0
  dδ : ∀ i ≤ r + 1, d i - 1 ≤ C * (L + (i + 1) * L ^ 2)
  eδ : ∀ i ≤ r + 1, 1 - e i ≤ C * (L + (i + 1) * L ^ 2)
  edecay : ∀ i ≤ r, 1 ≤ i → e i ≤ Real.exp (-(c * L))
  z0 : d 0 * ζ 0 = ω 0
  zs : ∀ i < r, (i + 1 + K) * (d (i + 1) * ζ (i + 1)) = K * ω (i + 1) + (i + 1) * (e (i + 1) * ζ i)
  out : ∀ i ≤ r, (K + 1) * ω' i = ((i + 2 * K + 2) * d (i + 1) -
    (i + 1) * (e (i + 1) ^ 2 / d (i + 1))) * ζ i - K * (e (i + 1) / d (i + 1) * ω (i + 1))

namespace RelStep

variable {K r : ℕ} {L c C : ℝ} {d e ω ζ ω' : ℕ → ℝ}

theorem zeta_decay (h : RelStep K r L c C d e ω ζ ω') {c' W : ℝ} (hc : c' ≤ c)
    (hω0 : |ω 0| ≤ W) (hω : ∀ i ≤ r, K * |ω i| ≤ K * (W * Real.exp (-(c' * L * i)))) :
    ∀ i ≤ r, |ζ i| ≤ W * Real.exp (-(c' * L * i)) := by
  have hW : 0 ≤ W := (abs_nonneg _).trans hω0
  have gen : ∀ d x B : ℝ, 1 ≤ d → |d * x| ≤ B → |x| ≤ B := fun d x B hd hx => by
    rw [abs_mul, abs_of_pos (by linarith)] at hx
    nlinarith [abs_nonneg x]
  intro i
  induction i with
  | zero =>
    intro _
    refine gen (d 0) _ _ (h.d1 0 (by omega)) ?_
    rw [h.z0]; simpa using hω0
  | succ i ih =>
    intro hi
    have a := ih (by omega)
    refine gen (d (i + 1)) _ _ (h.d1 _ (by omega)) ?_
    have hn : (0 : ℝ) < i + 1 + K := by positivity
    have e0 := h.e0 (i + 1) (by omega)
    have e1 : e (i + 1) * Real.exp (-(c' * L * i)) ≤ Real.exp (-(c' * L * (i + 1 : ℕ))) := by
      refine (mul_le_mul_of_nonneg_right (h.edecay _ hi (by omega)) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hc h.L0]
    have e2 : |e (i + 1) * ζ i| ≤ W * Real.exp (-(c' * L * (i + 1 : ℕ))) := by
      rw [abs_mul, abs_of_nonneg e0]
      calc _ ≤ e (i + 1) * (W * Real.exp (-(c' * L * i))) := mul_le_mul_of_nonneg_left a e0
        _ = W * (e (i + 1) * Real.exp (-(c' * L * i))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hW
    have e3 := hω (i + 1) hi
    have e4 : (i + 1 + K) * |d (i + 1) * ζ (i + 1)| ≤
        K * |ω (i + 1)| + (i + 1) * |e (i + 1) * ζ i| := by
      rw [← abs_of_pos hn, ← abs_mul, h.zs i (by omega)]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ K),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)]
    have e5 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
    refine le_of_mul_le_mul_left ?_ hn
    linarith

/-- The first coefficient of `out` is `2K + 1` up to the perturbation. -/
theorem coef (h : RelStep K r L c C d e ω ζ ω') {i : ℕ} (hi : i ≤ r) {δ : ℝ}
    (hδ : C * (L + ((i + 1 : ℕ) + 1) * L ^ 2) ≤ δ) :
    0 ≤ ((i + 2 * K + 2) * d (i + 1) - (i + 1) * (e (i + 1) ^ 2 / d (i + 1))) - (2 * K + 1) ∧
    ((i + 2 * K + 2) * d (i + 1) - (i + 1) * (e (i + 1) ^ 2 / d (i + 1))) - (2 * K + 1) ≤
      (4 * i + 2 * K + 5) * δ ∧
    0 ≤ 1 - e (i + 1) / d (i + 1) ∧ 1 - e (i + 1) / d (i + 1) ≤ 2 * δ := by
  have a1 := h.d1 (i + 1) (by omega)
  have a2 := h.e0 (i + 1) (by omega)
  have a3 := h.e1 (i + 1) (by omega)
  have a4 := (h.dδ (i + 1) (by omega)).trans hδ
  have a5 := (h.eδ (i + 1) (by omega)).trans hδ
  generalize d (i + 1) = D at *
  generalize e (i + 1) = E at *
  have hD : 0 < D := by linarith
  have b1 : E / D ≤ 1 := by rw [div_le_one hD]; linarith
  have b2 : 1 - 2 * δ ≤ E / D := by rw [le_div_iff₀ hD]; nlinarith
  have b3 : E ^ 2 / D ≤ 1 := by rw [div_le_one hD]; nlinarith
  have b4 : 1 - 3 * δ ≤ E ^ 2 / D := by
    have b0 : 0 ≤ E / D := by positivity
    rw [show E ^ 2 / D = E * (E / D) by ring]
    nlinarith
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have c1 := mul_le_mul_of_nonneg_left b3 (by linarith : (0 : ℝ) ≤ i + 1)
  have c2 := mul_le_mul_of_nonneg_left b4 (by linarith : (0 : ℝ) ≤ i + 1)
  have c3 := mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℝ) ≤ i + 2 * K + 2)
  have c4 := mul_le_mul_of_nonneg_left a4 (by linarith : (0 : ℝ) ≤ i + 2 * K + 2)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end RelStep

/-- The polynomial factor is absorbed by half of the decay. -/
theorem absorb {c : ℝ} (hc : 0 < c) {B Λ : ℝ} (hB : 0 ≤ B) (hΛ : 0 ≤ Λ) : ∃ W : ℝ, 0 ≤ W ∧
    ∀ y : ℝ, 0 ≤ y → 1 + B * ((y + Λ) + (y + Λ) ^ 2) ≤ W * Real.exp (c / 2 * y) := by
  refine ⟨(1 + B * (Λ + Λ ^ 2)) + B * (1 + 2 * Λ) * (2 / c) + 2 * B * (2 / c) ^ 2, by positivity,
    fun y hy => ?_⟩
  have h := Real.quadratic_le_exp_of_nonneg (x := c / 2 * y) (by positivity)
  set E := Real.exp (c / 2 * y)
  have hx : 0 ≤ c / 2 * y := by positivity
  have h1 : 1 ≤ E := by nlinarith [sq_nonneg (c / 2 * y)]
  have h2 : y ≤ 2 / c * E := by
    have : c / 2 * y ≤ E := by nlinarith [sq_nonneg (c / 2 * y)]
    calc y = 2 / c * (c / 2 * y) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have h3 : y ^ 2 ≤ 2 * (2 / c) ^ 2 * E := by
    have : (c / 2 * y) ^ 2 ≤ 2 * E := by nlinarith
    calc y ^ 2 = (2 / c) ^ 2 * (c / 2 * y) ^ 2 := by field_simp
      _ ≤ (2 / c) ^ 2 * (2 * E) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + B * (Λ + Λ ^ 2))
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ B * (1 + 2 * Λ))
  have h6 := mul_le_mul_of_nonneg_left h3 hB
  linarith

/-- **The decay** passes through one step, at half the rate. -/
theorem step_decay (K : ℕ) {C Λ c' W : ℝ} (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hc' : 0 < c') :
    ∃ W' : ℝ, 0 ≤ W' ∧ ∀ (r : ℕ) (L c : ℝ) (d e ω ζ ω' : ℕ → ℝ), RelStep K r L c C d e ω ζ ω' →
      L ≤ Λ → c' ≤ c → |ω 0| ≤ W →
      (∀ i ≤ r, K * |ω i| ≤ K * (W * Real.exp (-(c' * L * i)))) →
      ∀ i ≤ r, |ω' i| ≤ W' * Real.exp (-(c' / 2 * L * i)) := by
  obtain ⟨V, hV0, hV⟩ := absorb hc' (B := 2 * C * (2 * K + 5)) (by positivity) hΛ
  refine ⟨|W| * (3 * V), by positivity, fun r L c d e ω ζ ω' h hL hc h0 hω i hi => ?_⟩
  have hW : 0 ≤ W := (abs_nonneg _).trans h0
  have hz := h.zeta_decay hc h0 hω i hi
  obtain ⟨k1, k2, k3, k4⟩ := h.coef hi le_rfl
  have L0 := h.L0
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hK0 : (0 : ℝ) ≤ K := by positivity
  set ψ := Real.exp (-(c' * L * i)) with hψ
  have hψ0 : 0 < ψ := Real.exp_pos _
  -- the term with the old coefficient
  have t2 : |K * (e (i + 1) / d (i + 1) * ω (i + 1))| ≤ K * (W * ψ) := by
    rw [abs_mul, abs_of_nonneg hK0, abs_mul]
    rcases hi.eq_or_lt with rfl | hi'
    · rw [h.elast]; simp only [zero_div, abs_zero, zero_mul, mul_zero]; positivity
    · have h1 := hω (i + 1) hi'
      have h2 : Real.exp (-(c' * L * (i + 1 : ℕ))) ≤ ψ := by
        refine Real.exp_le_exp.2 ?_
        push_cast; nlinarith [mul_nonneg hc'.le L0]
      have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hW) hK0
      have h4 : |e (i + 1) / d (i + 1)| ≤ 1 := by
        have a := h.e0 (i + 1) (by omega)
        have b := h.d1 (i + 1) (by omega)
        rw [abs_of_nonneg (by positivity)]; linarith
      calc K * (|e (i + 1) / d (i + 1)| * |ω (i + 1)|) ≤ K * (1 * |ω (i + 1)|) := by gcongr
        _ ≤ _ := by rw [one_mul]; exact h1.trans h3
  set Q := ((i + 2 * K + 2) * d (i + 1) - (i + 1) * (e (i + 1) ^ 2 / d (i + 1)))
  have t1 : |Q * ζ i| ≤ (2 * K + 1 + (4 * i + 2 * K + 5) *
      (C * (L + ((i + 1 : ℕ) + 1) * L ^ 2))) * (W * ψ) := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul (by linarith) hz (abs_nonneg _) (by linarith)
  have t3 : (K + 1) * |ω' i| ≤ (3 * K + 1 + (4 * i + 2 * K + 5) *
      (C * (L + ((i + 1 : ℕ) + 1) * L ^ 2))) * (W * ψ) := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < K + 1), ← abs_mul,
      h.out i hi]
    refine (abs_sub _ _).trans ?_
    linarith
  -- the polynomial factor
  have p1 : (4 * i + 2 * K + 5) * (C * (L + ((i + 1 : ℕ) + 1) * L ^ 2)) ≤
      2 * C * (2 * K + 5) * ((L * i + Λ) + (L * i + Λ) ^ 2) := by
    have x1 : (4 * i + 2 * K + 5 : ℝ) ≤ (2 * K + 5) * (i + 1) := by nlinarith
    have x2 : (i + 1) * L ≤ L * i + Λ := by linarith
    have x3 : L + ((i + 1 : ℕ) + 1) * L ^ 2 ≤ 2 * (L + L * ((i + 1) * L)) := by
      push_cast; nlinarith [mul_nonneg hi0 (sq_nonneg L), sq_nonneg L]
    have x4 : (0 : ℝ) ≤ (i + 1) * L := by positivity
    calc _ ≤ ((2 * K + 5) * (i + 1)) * (C * (2 * (L + L * ((i + 1) * L)))) := by gcongr
      _ = 2 * C * (2 * K + 5) * ((i + 1) * L + ((i + 1) * L) ^ 2) := by ring
      _ ≤ _ := by gcongr
  have p2 := hV (L * i) (by positivity)
  set X := Real.exp (c' / 2 * (L * i)) with hX
  have p3 : X * ψ = Real.exp (-(c' / 2 * L * i)) := by
    rw [hX, hψ, ← Real.exp_add]; congr 1; ring
  have p4 : 3 * K + 1 + (4 * i + 2 * K + 5) * (C * (L + ((i + 1 : ℕ) + 1) * L ^ 2)) ≤
      (K + 1) * (3 * (V * X)) := by
    have y0 : 0 ≤ 2 * C * (2 * K + 5) * ((L * i + Λ) + (L * i + Λ) ^ 2) := by positivity
    have y1 : 1 ≤ V * X := by linarith
    nlinarith
  rw [abs_of_nonneg hW, ← p3]
  have p5 := mul_le_mul_of_nonneg_right p4 (by positivity : 0 ≤ W * ψ)
  refine le_of_mul_le_mul_left (t3.trans (p5.trans (le_of_eq ?_))) (by positivity : (0 : ℝ) < K + 1)
  ring

theorem RelStep.zeta_error {K r : ℕ} {L c C : ℝ} {d e ω ζ ω' : ℕ → ℝ}
    (h : RelStep K r L c C d e ω ζ ω') {W M : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hζ : ∀ i ≤ r, |ζ i| ≤ W) (h0 : |ω 0 - 1| ≤ M * L)
    (hω : ∀ i ≤ r, K * |ω i - 1| ≤ K * (M * ((i + 1) * L))) :
    ∀ i ≤ r, |ζ i - 1| ≤ (M + 4 * C + W + 1) * ((i + 1) * L) := by
  have L0 := h.L0
  have big : ∀ i ≤ r, 1 ≤ (i + 1) * L → |ζ i - 1| ≤ (M + 4 * C + W + 1) * ((i + 1) * L) := by
    intro i hi hx
    have h1 : |ζ i - 1| ≤ W + 1 := (abs_sub _ _).trans (by rw [abs_one]; linarith [hζ i hi])
    have h2 := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ M + 4 * C + W + 1)
    linarith
  have hδ : ∀ i : ℕ, ((i : ℝ) + 1) * L ≤ 1 → C * (L + (i + 1) * L ^ 2) ≤ 2 * C * L := by
    intro i hx
    have := mul_le_mul_of_nonneg_left hx (mul_nonneg hC L0)
    linarith
  have gen : ∀ d x B : ℝ, 1 ≤ d → |d * x| ≤ B → |x| ≤ B := fun d x B hd hx => by
    rw [abs_mul, abs_of_pos (by linarith)] at hx
    nlinarith [abs_nonneg x]
  intro i
  induction i with
  | zero =>
    intro hi
    rcases le_total 1 (((0 : ℕ) + 1) * L) with hx | hx
    · exact big 0 hi hx
    · refine gen (d 0) _ _ (h.d1 0 (by omega)) ?_
      have a := (h.dδ 0 (by omega)).trans (hδ 0 hx)
      have a1 := h.d1 0 (by omega)
      rw [show d 0 * (ζ 0 - 1) = (ω 0 - 1) - (d 0 - 1) by linear_combination h.z0]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by linarith : 0 ≤ d 0 - 1)]
      have := mul_nonneg (by linarith : 0 ≤ 2 * C + W + 1) L0
      push_cast; linarith
  | succ i ih =>
    intro hi
    rcases le_total 1 (((i + 1 : ℕ) + 1) * L) with hx | hx
    · exact big _ hi hx
    · have a := ih (by omega)
      have a1 := h.d1 (i + 1) (by omega)
      have a2 := (h.dδ (i + 1) (by omega)).trans (hδ _ hx)
      have a3 := (h.eδ (i + 1) (by omega)).trans (hδ _ hx)
      have a4 := h.e0 (i + 1) (by omega)
      have a5 := h.e1 (i + 1) (by omega)
      have a6 := hω (i + 1) hi
      have hs := h.zs i (by omega)
      have hi0 : (0 : ℝ) ≤ i := by positivity
      have hK0 : (0 : ℝ) ≤ K := by positivity
      refine gen (d (i + 1)) _ _ a1 ?_
      have hn : (0 : ℝ) < i + 1 + K := by positivity
      have e4 : (i + 1 + K) * |d (i + 1) * (ζ (i + 1) - 1)| ≤ K * |ω (i + 1) - 1| +
          (i + 1) * |ζ i - 1| + ((i + 1 + K) * (d (i + 1) - 1) + (i + 1) * (1 - e (i + 1))) := by
        rw [← abs_of_pos hn, ← abs_mul]
        rw [show (i + 1 + K) * (d (i + 1) * (ζ (i + 1) - 1)) = K * (ω (i + 1) - 1) +
          (i + 1) * (e (i + 1) * (ζ i - 1)) - ((i + 1 + K) * (d (i + 1) - 1) +
            (i + 1) * (1 - e (i + 1))) by linear_combination hs]
        refine (abs_sub _ _).trans ?_
        have n1 : 0 ≤ (i + 1 + K) * (d (i + 1) - 1) + (i + 1) * (1 - e (i + 1)) :=
          add_nonneg (mul_nonneg hn.le (by linarith)) (mul_nonneg (by linarith) (by linarith))
        rw [abs_of_nonneg n1, abs_of_pos hn]
        refine add_le_add ((abs_add_le _ _).trans ?_) le_rfl
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hK0, abs_of_nonneg a4,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)]
        have : e (i + 1) * |ζ i - 1| ≤ |ζ i - 1| := by nlinarith [abs_nonneg (ζ i - 1)]
        have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
        linarith
      have b1 := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
      have b2 := mul_le_mul_of_nonneg_left a2 hn.le
      have b3 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1)
      refine le_of_mul_le_mul_left ?_ hn
      push_cast at *
      have c1 : 0 ≤ (M + W + 1) * L * ((i : ℝ) + 1) := by positivity
      have c2 : 0 ≤ C * L * K * ((i : ℝ) + 1) := by positivity
      have c3 : 0 ≤ (W + 1) * L * K * ((i : ℝ) + 2) := by positivity
      have c4 : 0 ≤ C * L * K := by positivity
      linarith

/-- **The relative error** passes through one step. -/
theorem step_error (K : ℕ) {C W W' M : ℝ} (hC : 0 ≤ C) (hW : 0 ≤ W) (hW' : 0 ≤ W') (hM : 0 ≤ M) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ (r : ℕ) (L c : ℝ) (d e ω ζ ω' : ℕ → ℝ), RelStep K r L c C d e ω ζ ω' →
      (∀ i ≤ r, |ζ i| ≤ W) → (∀ i ≤ r, |ω' i| ≤ W') → |ω 0 - 1| ≤ M * L →
      (∀ i ≤ r, K * |ω i - 1| ≤ K * (M * ((i + 1) * L))) →
      ∀ i ≤ r, |ω' i - 1| ≤ M' * ((i + 1) * L) := by
  refine ⟨(2 * K + 5) * (3 * C) * W + (2 * K + 1) * (M + 4 * C + W + 1) + 2 * K * M + 6 * K * C +
    W' + 1, by positivity, fun r L c d e ω ζ ω' h hζ hω' h0 hω i hi => ?_⟩
  have L0 := h.L0
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hK0 : (0 : ℝ) ≤ K := by positivity
  set R := (2 * K + 5) * (3 * C) * W + (2 * K + 1) * (M + 4 * C + W + 1) + 2 * K * M + 6 * K * C
    with hR
  have hR0 : 0 ≤ R := by positivity
  have hx0 : 0 ≤ (i + 1) * L := by positivity
  rcases le_total 1 ((i + 1) * L) with hx | hx
  · have h1 : |ω' i - 1| ≤ W' + 1 := (abs_sub _ _).trans (by rw [abs_one]; linarith [hω' i hi])
    have h2 := mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ R + W' + 1)
    linarith
  · have hz := h.zeta_error hC hW hM hζ h0 hω i hi
    have hδ : C * (L + ((i + 1 : ℕ) + 1) * L ^ 2) ≤ 3 * C * L := by
      have := mul_le_mul_of_nonneg_left hx (mul_nonneg hC L0)
      have h2 : 0 ≤ C * L * (i * L) := by positivity
      push_cast; linarith
    obtain ⟨k1, k2, k3, k4⟩ := h.coef hi hδ
    have o := h.out i hi
    set Q := ((i + 2 * K + 2) * d (i + 1) - (i + 1) * (e (i + 1) ^ 2 / d (i + 1)))
    have t2 : K * |e (i + 1) / d (i + 1) * (ω (i + 1) - 1)| ≤ K * (2 * M * ((i + 1) * L)) := by
      rcases hi.eq_or_lt with rfl | hi'
      · rw [h.elast]; simp only [zero_div, abs_zero, zero_mul, mul_zero]; positivity
      · have h1 := hω (i + 1) hi'
        have h4 : |e (i + 1) / d (i + 1)| ≤ 1 := by
          have a := h.e0 (i + 1) (by omega)
          have b := h.d1 (i + 1) (by omega)
          rw [abs_of_nonneg (by positivity)]; linarith
        rw [abs_mul]
        calc K * (|e (i + 1) / d (i + 1)| * |ω (i + 1) - 1|) ≤ K * (1 * |ω (i + 1) - 1|) := by
              gcongr
          _ ≤ K * (M * (((i + 1 : ℕ) + 1) * L)) := by rw [one_mul]; exact h1
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ hK0
            have : 0 ≤ M * (i * L) := by positivity
            push_cast; linarith
    have t1 : |(Q - (2 * K + 1)) * ζ i| ≤ (2 * K + 5) * (3 * C) * W * ((i + 1) * L) := by
      rw [abs_mul, abs_of_nonneg k1]
      have x1 : (4 * i + 2 * K + 5 : ℝ) ≤ (2 * K + 5) * (i + 1) := by nlinarith
      calc _ ≤ (((2 * K + 5) * (i + 1)) * (3 * C * L)) * W := by
            refine mul_le_mul (k2.trans ?_) (hζ i hi) (abs_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_right x1 (by positivity)
        _ = _ := by ring
    have t3 : (K + 1) * |ω' i - 1| ≤ |(Q - (2 * K + 1)) * ζ i| + (2 * K + 1) * |ζ i - 1| +
        K * |e (i + 1) / d (i + 1) * (ω (i + 1) - 1)| + K * (1 - e (i + 1) / d (i + 1)) := by
      rw [← abs_of_pos (by positivity : (0 : ℝ) < K + 1), ← abs_mul]
      rw [show (K + 1) * (ω' i - 1) = (Q - (2 * K + 1)) * ζ i + (2 * K + 1) * (ζ i - 1) +
        -(K * (e (i + 1) / d (i + 1) * (ω (i + 1) - 1))) + K * (1 - e (i + 1) / d (i + 1)) by
          linear_combination o]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_))) (le_of_eq ?_))
      · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * K + 1)]
      · rw [abs_neg, abs_mul, abs_of_nonneg hK0]
      · exact abs_of_nonneg (mul_nonneg hK0 k3)
    have t4 := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 * K + 1)
    have t5 := mul_le_mul_of_nonneg_left k4 hK0
    have t6 : (K + 1) * |ω' i - 1| ≤ R * ((i + 1) * L) := by
      have : 0 ≤ K * C * (i * L) := by positivity
      rw [hR]; linarith
    have t7 : |ω' i - 1| ≤ (K + 1) * |ω' i - 1| := by nlinarith [abs_nonneg (ω' i - 1)]
    have t8 : 0 ≤ (W' + 1) * ((i + 1) * L) := by positivity
    linarith

end SharpSlope
