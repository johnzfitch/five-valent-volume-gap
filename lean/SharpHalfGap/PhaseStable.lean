/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 3.2-3.4, the stability that replaces the
continuous angle equation: in the coordinates `Z`, `U = Y - ω D Z` one step of the recurrence is a
rotation by `ω μ` up to a relative error `O(μ (μ + |D| + D²))`. This holds in both directions, and with
an inhomogeneous term.
-/
import SharpHalfGap.PhaseShoot
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Exp

namespace SharpHalfGap

open Finset

/-- The vector `Z + i U`. -/
noncomputable def cv (Z U : ℝ) : ℂ := ⟨Z, U⟩

lemma abs_le_cv (Z U : ℝ) : |Z| ≤ ‖cv Z U‖ ∧ |U| ≤ ‖cv Z U‖ :=
  ⟨Complex.abs_re_le_norm (cv Z U), Complex.abs_im_le_norm (cv Z U)⟩

lemma cv_le (Z U : ℝ) : ‖cv Z U‖ ≤ |Z| + |U| := Complex.norm_le_abs_re_add_abs_im (cv Z U)

/-- The size of the correction in one step. -/
def gg' (m D : ℝ) : ℝ := m * (m + |D| + D ^ 2)

/-- The constant of the stability estimates. -/
def cW (W : ℝ) : ℝ := 5 * (1 + W) ^ 3

lemma norm_rot_le (t : ℝ) (v : ℂ) : ‖(⟨1, t⟩ : ℂ) * v‖ ≤ (1 + t ^ 2) * ‖v‖ := by
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
  nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]

section Step

variable {w W m D : ℝ}

lemma cW_bounds (hw : 0 ≤ w) (hW : w ≤ W) : w ≤ (1 + W) ^ 3 ∧ w ^ 2 ≤ (1 + W) ^ 3 ∧
    w ^ 3 ≤ (1 + W) ^ 3 ∧ 1 ≤ (1 + W) ^ 3 := by
  have h0 : 0 ≤ W := hw.trans hW
  have h1 : w ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hw hW 2
  have h2 : w ^ 3 ≤ W ^ 3 := pow_le_pow_left₀ hw hW 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]

/-- A remainder with the two coordinates bounded. -/
lemma cv_bound_of {a b x y : ℝ} (h1 : |a| ≤ x) (h2 : |b| ≤ y) : ‖cv a b‖ ≤ x + y :=
  (cv_le a b).trans (add_le_add h1 h2)

lemma step_common (hw : 0 ≤ w) (hW : w ≤ W) (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    w ^ 2 * m ^ 2 + w ^ 2 * m * (|D| + m) * 2 + 2 * (w ^ 3 * m * |D| * (|D| + m)) +
      w ^ 2 * m * |D| ≤ cW W * gg' m D := by
  obtain ⟨-, h2, h3, -⟩ := cW_bounds hw hW
  have hD := abs_nonneg D
  have hD2 : |D| ^ 2 = D ^ 2 := sq_abs D
  set q := (1 + W) ^ 3 with hq
  have a1 : w ^ 2 * (m ^ 2 + 2 * (m * (|D| + m)) + m * |D|) ≤
      q * (m ^ 2 + 2 * (m * (|D| + m)) + m * |D|) := mul_le_mul_of_nonneg_right h2 (by positivity)
  have a2 : w ^ 3 * (2 * (m * |D| * (|D| + m))) ≤ q * (2 * (m * |D| * (|D| + m))) :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have hq0 : 0 ≤ q := (sq_nonneg w).trans h2
  have a3 : m * |D| * m ≤ m * |D| := mul_le_of_le_one_right (by positivity) hm1
  have a4 : m ^ 2 + 2 * (m * (|D| + m)) + m * |D| + 2 * (m * |D| * (|D| + m)) ≤ 5 * gg' m D := by
    unfold gg'
    rw [← hD2]
    nlinarith [mul_nonneg hm (sq_nonneg |D|), mul_nonneg hm hm]
  have a5 := mul_le_mul_of_nonneg_left a4 hq0
  rw [cW, ← hq]
  linarith

/-- One step forward. -/
lemma step_fwd {U Z e f Y U' Z' : ℝ} (hw : 0 ≤ w) (hW : w ≤ W) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hY : Y = U + w * (D + m) * Z + e) (hU : U' = U + w * m * Z + w ^ 2 * D * m * Y + e - w * D * f)
    (hZ : Z' = Z - w * m * Y + f) :
    ‖cv Z' U'‖ ≤ (1 + cW W * gg' m D) * ‖cv Z U‖ + cW W * ((1 + |D|) * (|e| + |f|)) := by
  obtain ⟨h1, h2, h3, h4⟩ := cW_bounds hw hW
  obtain ⟨hZn, hUn⟩ := abs_le_cv Z U
  set N := ‖cv Z U‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hD := abs_nonneg D
  have he := abs_nonneg e
  have hf := abs_nonneg f
  have hDm : |D + m| ≤ |D| + m := (abs_add_le D m).trans (by rw [abs_of_nonneg hm])
  have e1 : cv Z' U' = (⟨1, w * m⟩ : ℂ) * cv Z U +
      cv (-(w ^ 2 * m * (D + m) * Z)) (w ^ 2 * D * m * (U + w * (D + m) * Z)) +
      cv (-(w * m * e) + f) (e + w ^ 2 * D * m * e - w * D * f) := by
    apply Complex.ext <;> simp [cv, hZ, hU, hY] <;> ring
  have r1 : |-(w ^ 2 * m * (D + m) * Z)| ≤ w ^ 2 * m * (|D| + m) * N := by
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 * m)]
    gcongr
  have r2 : |w ^ 2 * D * m * (U + w * (D + m) * Z)| ≤
      w ^ 2 * m * |D| * N + w ^ 3 * m * |D| * (|D| + m) * N := by
    have : |U + w * (D + m) * Z| ≤ N + w * (|D| + m) * N := by
      refine (abs_add_le _ _).trans (add_le_add hUn ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg hw]; gcongr
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg (sq_nonneg w)]
    calc _ ≤ w ^ 2 * |D| * m * (N + w * (|D| + m) * N) := by gcongr
      _ = _ := by ring
  have r3 : |-(w * m * e) + f| ≤ (1 + W) ^ 3 * (|e| + |f|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg hm]
    have : w * m ≤ (1 + W) ^ 3 := (mul_le_of_le_one_right hw hm1).trans h1
    nlinarith [mul_le_mul_of_nonneg_right this he, mul_le_mul_of_nonneg_right h4 hf]
  have r4 : |e + w ^ 2 * D * m * e - w * D * f| ≤ 2 * (1 + W) ^ 3 * ((1 + |D|) * (|e| + |f|)) := by
    have a1 : |w ^ 2 * D * m * e| ≤ (1 + W) ^ 3 * (|D| * |e|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hm, abs_of_nonneg (sq_nonneg w)]
      have : w ^ 2 * m ≤ (1 + W) ^ 3 := (mul_le_of_le_one_right (sq_nonneg w) hm1).trans h2
      calc _ = w ^ 2 * m * (|D| * |e|) := by ring
        _ ≤ _ := by gcongr
    have a2 : |w * D * f| ≤ (1 + W) ^ 3 * (|D| * |f|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw, mul_assoc]; gcongr
    have a3 := abs_sub (e + w ^ 2 * D * m * e) (w * D * f)
    have a4 := abs_add_le e (w ^ 2 * D * m * e)
    have a5 := mul_le_mul_of_nonneg_right h4 he
    have q0 : 0 ≤ (1 + W) ^ 3 := by linarith
    nlinarith [mul_nonneg q0 (mul_nonneg hD he), mul_nonneg q0 (mul_nonneg hD hf),
      mul_nonneg q0 he, mul_nonneg q0 hf]
  have s := step_common (D := D) hw hW hm hm1
  have t1 := norm_rot_le (w * m) (cv Z U)
  have t2 := cv_bound_of r1 r2
  have t3 := cv_bound_of r3 r4
  have q0 : 0 ≤ (1 + W) ^ 3 := by linarith
  have t4 : (1 + W) ^ 3 * (|e| + |f|) + 2 * (1 + W) ^ 3 * ((1 + |D|) * (|e| + |f|)) ≤
      cW W * ((1 + |D|) * (|e| + |f|)) := by
    have : |e| + |f| ≤ (1 + |D|) * (|e| + |f|) := by nlinarith
    have := mul_le_mul_of_nonneg_left this q0
    have h5 : 0 ≤ (1 + W) ^ 3 * ((1 + |D|) * (|e| + |f|)) := by positivity
    unfold cW; linarith
  have t5 := mul_le_mul_of_nonneg_right s hN0
  have t6 : 0 ≤ w ^ 2 * m * (|D| + m) * N := by positivity
  have t7 : 0 ≤ w ^ 3 * m * |D| * (|D| + m) * N := by positivity
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [← hN] at t1
  linarith

/-- One step backward. -/
lemma step_bwd {U Z e f Y' U' Z' : ℝ} (hw : 0 ≤ w) (hW : w ≤ W) (hm : 0 ≤ m) (hm1 : m ≤ 1)
    (hY : Y' = U' + w * D * Z') (hZ : Z = Z' + w * m * Y' - f)
    (hU : U = Y' - e - w * (D + m) * Z) :
    ‖cv Z U‖ ≤ (1 + cW W * gg' m D) * ‖cv Z' U'‖ + cW W * ((1 + |D|) * (|e| + |f|)) := by
  obtain ⟨h1, h2, h3, h4⟩ := cW_bounds hw hW
  obtain ⟨hZn, hUn⟩ := abs_le_cv Z' U'
  set N := ‖cv Z' U'‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hD := abs_nonneg D
  have he := abs_nonneg e
  have hf := abs_nonneg f
  have hDm : |D + m| ≤ |D| + m := (abs_add_le D m).trans (by rw [abs_of_nonneg hm])
  have e1 : cv Z U = (⟨1, -(w * m)⟩ : ℂ) * cv Z' U' +
      cv (w ^ 2 * m * D * Z') (-(w ^ 2 * m * (D + m) * (U' + w * D * Z'))) +
      cv (-f) (-e + w * (D + m) * f) := by
    apply Complex.ext <;> simp [cv, hZ, hU, hY] <;> ring
  have r1 : |w ^ 2 * m * D * Z'| ≤ w ^ 2 * m * |D| * N := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 * m)]
    gcongr
  have r2 : |-(w ^ 2 * m * (D + m) * (U' + w * D * Z'))| ≤
      w ^ 2 * m * (|D| + m) * N + w ^ 3 * m * |D| * (|D| + m) * N := by
    have : |U' + w * D * Z'| ≤ N + w * |D| * N := by
      refine (abs_add_le _ _).trans (add_le_add hUn ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg hw]; gcongr
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 * m)]
    calc _ ≤ w ^ 2 * m * (|D| + m) * (N + w * |D| * N) := by gcongr
      _ = _ := by ring
  have r3 : |-f| ≤ (1 + W) ^ 3 * (|e| + |f|) := by
    rw [abs_neg]; nlinarith
  have r4 : |-e + w * (D + m) * f| ≤ (1 + W) ^ 3 * ((1 + |D|) * (|e| + |f|)) := by
    have a2 : |w * (D + m) * f| ≤ (1 + W) ^ 3 * ((1 + |D|) * |f|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw, mul_assoc]
      have : |D + m| ≤ 1 + |D| := by linarith
      gcongr
    have a4 := abs_add_le (-e) (w * (D + m) * f)
    rw [abs_neg] at a4
    have a5 := mul_le_mul_of_nonneg_right h4 he
    have q0 : 0 ≤ (1 + W) ^ 3 := by linarith
    nlinarith [mul_nonneg q0 (mul_nonneg hD he)]
  have s := step_common (D := D) hw hW hm hm1
  have t1 := norm_rot_le (-(w * m)) (cv Z' U')
  have t2 := cv_bound_of r1 r2
  have t3 := cv_bound_of r3 r4
  have q0 : 0 ≤ (1 + W) ^ 3 := by linarith
  have t4 : (1 + W) ^ 3 * (|e| + |f|) + (1 + W) ^ 3 * ((1 + |D|) * (|e| + |f|)) ≤
      cW W * ((1 + |D|) * (|e| + |f|)) := by
    have : |e| + |f| ≤ (1 + |D|) * (|e| + |f|) := by nlinarith
    have := mul_le_mul_of_nonneg_left this q0
    have h5 : 0 ≤ (1 + W) ^ 3 * ((1 + |D|) * (|e| + |f|)) := by positivity
    unfold cW; linarith
  have t5 := mul_le_mul_of_nonneg_right s hN0
  have t6 : 0 ≤ w ^ 2 * m * (|D| + m) * N := by positivity
  have t7 : 0 ≤ w ^ 3 * m * |D| * (|D| + m) * N := by positivity
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [← hN] at t1
  linarith

end Step

/-! ### The sums over the steps -/

lemma gronwall_fwd {a g h : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) {k n : ℕ} (hkn : k ≤ n)
    (ha : ∀ i, 0 ≤ a i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i)
    (H : ∀ i, k ≤ i → i < n → a (i + 1) ≤ (1 + C * g i) * a i + h i) :
    a n ≤ Real.exp (C * ∑ i ∈ Ico k n, g i) * (a k + ∑ i ∈ Ico k n, h i) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have ih := ih fun i h1 h2 => H i h1 (by omega)
    have H := H n hn (by omega)
    have e1 := Real.add_one_le_exp (C * g n)
    have e2 : 1 ≤ Real.exp (C * ∑ i ∈ Ico k n, g i + C * g n) :=
      Real.one_le_exp (add_nonneg (mul_nonneg hC (sum_nonneg fun i _ => hg i)) (mul_nonneg hC (hg n)))
    have e3 := Real.exp_add (C * ∑ i ∈ Ico k n, g i) (C * g n)
    have h1 := mul_le_mul (show 1 + C * g n ≤ Real.exp (C * g n) by linarith) ih (ha n)
      (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_right e2 (hh n)
    rw [sum_Ico_succ_top hn, sum_Ico_succ_top hn, mul_add C, e3]
    rw [e3] at h2
    linarith

lemma gronwall_bwd {a g h : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C) {k n : ℕ} (hkn : k ≤ n)
    (ha : ∀ i, 0 ≤ a i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i)
    (H : ∀ i, k ≤ i → i < n → a i ≤ (1 + C * g i) * a (i + 1) + h i) :
    a k ≤ Real.exp (C * ∑ i ∈ Ico k n, g i) * (a n + ∑ i ∈ Ico k n, h i) := by
  induction n, hkn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have ih := ih fun i h1 h2 => H i h1 (by omega)
    have H := H n hn (by omega)
    have e1 := Real.add_one_le_exp (C * g n)
    have e2 : 1 ≤ Real.exp (C * g n) := Real.one_le_exp (mul_nonneg hC (hg n))
    have h3 : 0 ≤ ∑ i ∈ Ico k n, h i := sum_nonneg fun i _ => hh i
    have h1 : a n + ∑ i ∈ Ico k n, h i ≤
        Real.exp (C * g n) * (a (n + 1) + (∑ i ∈ Ico k n, h i + h n)) := by
      have h4 := mul_le_mul_of_nonneg_right (show 1 + C * g n ≤ Real.exp (C * g n) by linarith)
        (ha (n + 1))
      have h5 := mul_le_mul_of_nonneg_right e2 (add_nonneg h3 (hh n))
      linarith
    rw [sum_Ico_succ_top hn, sum_Ico_succ_top hn, mul_add C, Real.exp_add, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)

lemma gg'_nonneg {m D : ℝ} (hm : 0 ≤ m) : 0 ≤ gg' m D := by unfold gg'; positivity

lemma cW_nonneg {W : ℝ} (hW : 0 ≤ W) : 0 ≤ cW W := by unfold cW; positivity

variable {ρ μ D Z Y e f : ℕ → ℝ} {w W : ℝ} {k n : ℕ}

/-- **Stability to the right**, with inhomogeneous terms `e`, `f`. -/
theorem stab_fwd (hw : 0 ≤ w) (hW : w ≤ W) (hkn : k ≤ n) (hD : ∀ i, D (i + 1) = D i + ρ i - μ i)
    (hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1)
    (hY : ∀ i, k ≤ i → i < n → Y (i + 1) = Y i + w * ρ i * Z i + e i)
    (hZ : ∀ i, k ≤ i → i < n → Z (i + 1) = Z i - w * μ i * Y (i + 1) + f i) :
    ‖cv (Z n) (Y n - w * D n * Z n)‖ ≤ Real.exp (cW W * ∑ i ∈ Ico k n, gg' (μ i) (D (i + 1))) *
      (‖cv (Z k) (Y k - w * D k * Z k)‖ +
        ∑ i ∈ Ico k n, cW W * ((1 + |D (i + 1)|) * (|e i| + |f i|))) := by
  have hc := cW_nonneg (hw.trans hW)
  refine gronwall_fwd (a := fun i => ‖cv (Z i) (Y i - w * D i * Z i)‖) hc hkn
    (fun i => norm_nonneg _) (fun i => gg'_nonneg (hμ i).1)
    (fun i => mul_nonneg hc (by positivity)) fun i h1 h2 => ?_
  refine step_fwd (Y := Y (i + 1)) hw hW (hμ i).1 (hμ i).2 ?_ ?_ (hZ i h1 h2)
  · rw [hY i h1 h2, hD]; ring
  · rw [hZ i h1 h2]
    have := hY i h1 h2
    have hD := hD i
    have e1 : D i = D (i + 1) - ρ i + μ i := by rw [hD]; ring
    rw [e1]
    linear_combination this

/-- **Stability to the left.** -/
theorem stab_bwd (hw : 0 ≤ w) (hW : w ≤ W) (hkn : k ≤ n) (hD : ∀ i, D (i + 1) = D i + ρ i - μ i)
    (hμ : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1)
    (hY : ∀ i, k ≤ i → i < n → Y (i + 1) = Y i + w * ρ i * Z i + e i)
    (hZ : ∀ i, k ≤ i → i < n → Z (i + 1) = Z i - w * μ i * Y (i + 1) + f i) :
    ‖cv (Z k) (Y k - w * D k * Z k)‖ ≤ Real.exp (cW W * ∑ i ∈ Ico k n, gg' (μ i) (D (i + 1))) *
      (‖cv (Z n) (Y n - w * D n * Z n)‖ +
        ∑ i ∈ Ico k n, cW W * ((1 + |D (i + 1)|) * (|e i| + |f i|))) := by
  have hc := cW_nonneg (hw.trans hW)
  refine gronwall_bwd (a := fun i => ‖cv (Z i) (Y i - w * D i * Z i)‖) hc hkn
    (fun i => norm_nonneg _) (fun i => gg'_nonneg (hμ i).1)
    (fun i => mul_nonneg hc (by positivity)) fun i h1 h2 => ?_
  refine step_bwd (Y' := Y (i + 1)) (f := f i) (e := e i) hw hW (hμ i).1 (hμ i).2 (by ring) ?_ ?_
  · have := hZ i h1 h2; linear_combination -this
  · have := hY i h1 h2
    have hD := hD i
    have e1 : D i = D (i + 1) - ρ i + μ i := by rw [hD]; ring
    rw [e1]
    linear_combination -this

/-- The change between `Y` and `U`. -/
lemma cv_shear_le {Z Y w D : ℝ} (hw : 0 ≤ w) :
    ‖cv Z (Y - w * D * Z)‖ ≤ (1 + w * |D|) * ‖cv Z Y‖ ∧
      ‖cv Z Y‖ ≤ (1 + w * |D|) * ‖cv Z (Y - w * D * Z)‖ := by
  have key : ∀ (y t : ℝ), ‖cv Z (y + t * Z)‖ ≤ (1 + |t|) * ‖cv Z y‖ := fun y t => by
    have e : cv Z (y + t * Z) = cv Z y + cv 0 (t * Z) := by apply Complex.ext <;> simp [cv]
    have h1 := cv_le 0 (t * Z)
    have h2 := (abs_le_cv Z y).1
    rw [abs_zero, zero_add, abs_mul] at h1
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg t)
    rw [e]
    linarith [norm_add_le (cv Z y) (cv 0 (t * Z))]
  have ha : |w * D| = w * |D| := by rw [abs_mul, abs_of_nonneg hw]
  constructor
  · have := key Y (-(w * D))
    rwa [abs_neg, ha, show Y + -(w * D) * Z = Y - w * D * Z by ring] at this
  · have := key (Y - w * D * Z) (w * D)
    rwa [ha, show Y - w * D * Z + w * D * Z = Y by ring] at this

end SharpHalfGap
