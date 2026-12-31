/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): Hilbert's
inequality `|∑_{u ≠ v} x_u y_v / (u - v)| ≤ π ‖x‖ ‖y‖`, by the Fourier coefficients of `π - ξ`.
-/
import Mathlib

namespace LowerDegrees

open Finset intervalIntegral

/-- A bilinear bound in the symmetric form gives the one with the product of the norms. -/
theorem spin_scale {B X Y C : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → |B| ≤ C / 2 * (t * X + Y / t)) : B ^ 2 ≤ C ^ 2 * (X * Y) := by
  have key : ∀ e : ℝ, 0 < e → |B| ≤ C * √((X + e) * (Y + e)) := fun e he => by
    have hX' : 0 < X + e := by linarith
    have hY' : 0 < Y + e := by linarith
    have p1 := Real.sqrt_pos.2 hX'
    have p2 := Real.sqrt_pos.2 hY'
    have q1 := Real.sq_sqrt hX'.le
    have q2 := Real.sq_sqrt hY'.le
    refine (h (√(Y + e) / √(X + e)) (by positivity)).trans ?_
    have h1 : √(Y + e) / √(X + e) * X ≤ √(X + e) * √(Y + e) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ p1]; nlinarith
    have h2 : Y / (√(Y + e) / √(X + e)) ≤ √(X + e) * √(Y + e) := by
      rw [div_div_eq_mul_div, div_le_iff₀ p2]; nlinarith
    rw [Real.sqrt_mul hX'.le]
    calc _ ≤ C / 2 * (√(X + e) * √(Y + e) + √(X + e) * √(Y + e)) := by gcongr
      _ = _ := by ring
  have h1 : |B| ≤ C * √(X * Y) := by
    have hc : Filter.Tendsto (fun e : ℝ => C * √((X + e) * (Y + e))) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (C * √((X + 0) * (Y + 0)))) :=
      ((by fun_prop : Continuous fun e : ℝ => C * √((X + e) * (Y + e))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [add_zero, add_zero] at hc
    exact ge_of_tendsto hc (Filter.eventually_of_mem self_mem_nhdsWithin fun e he => key e he)
  rw [← sq_abs]
  calc |B| ^ 2 ≤ (C * √(X * Y)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hX hY)]

theorem spin_int_sin (n : ℤ) : ∫ x in (0 : ℝ)..(2 * Real.pi), (Real.pi - x) * Real.sin (n * x) =
    if n = 0 then 0 else 2 * Real.pi / n := by
  split_ifs with h
  · simp [h]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
  have hd : ∀ x ∈ Set.uIcc 0 (2 * Real.pi), HasDerivAt
      (fun x : ℝ => -(Real.pi - x) * Real.cos (n * x) / n - Real.sin (n * x) / n ^ 2)
      ((Real.pi - x) * Real.sin (n * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := by simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => -(Real.pi - x)) 1 x := by
      convert (hasDerivAt_id x).sub_const Real.pi using 1
      funext y; rw [id, neg_sub]
    have h3 := ((h2.mul h1.cos).div_const (n : ℝ)).sub (h1.sin.div_const ((n : ℝ) ^ 2))
    convert h3 using 1
    field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have s : Real.sin (n * (2 * Real.pi)) = 0 := by
    rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi _
  rw [s, Real.cos_int_mul_two_pi]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero]
  field_simp; ring

theorem spin_int_cos (n : ℤ) : ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (n * x) =
    if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · simp [h]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
  have s : Real.sin (n * (2 * Real.pi)) = 0 := by
    rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi _
  rw [integral_comp_mul_left (fun x => Real.cos x) hn, integral_cos, s]
  simp

variable {α β : Type*} [Fintype α] [Fintype β]

theorem spin_int_norm {p : α → ℤ} (hp : Function.Injective p) (x : α → ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ((∑ u, x u * Real.cos (p u * t)) ^ 2 +
      (∑ u, x u * Real.sin (p u * t)) ^ 2) = 2 * Real.pi * ∑ u, x u ^ 2 := by
  classical
  have e : ∀ t : ℝ, (∑ u, x u * Real.cos (p u * t)) ^ 2 + (∑ u, x u * Real.sin (p u * t)) ^ 2 =
      ∑ u, ∑ v, x u * x v * Real.cos (((p u - p v : ℤ) : ℝ) * t) := fun t => by
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    push_cast
    rw [sub_mul, Real.cos_sub]; ring
  simp_rw [e]
  rw [integral_finsetSum fun u _ => (by fun_prop : Continuous _).intervalIntegrable _ _, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_finsetSum fun u _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  simp_rw [integral_const_mul, spin_int_cos, sub_eq_zero]
  rw [sum_eq_single u]
  · rw [ite_eq_left rfl]; ring
  · intro v _ hv
    rw [ite_eq_right fun h => hv (hp h).symm, mul_zero]
  · exact fun h => absurd (mem_univ u) h

/-- **Hilbert's inequality**, symmetric form. -/
theorem spin_hilbert_add {p : α → ℤ} (hp : Function.Injective p) {q : β → ℤ} (hq : Function.Injective q)
    (x : α → ℝ) (y : β → ℝ) :
    |∑ u, ∑ v, if p u = q v then 0 else x u * y v / ((p u : ℝ) - q v)| ≤
      Real.pi / 2 * (∑ u, x u ^ 2 + ∑ v, y v ^ 2) := by
  have hpi := Real.pi_pos
  set F : ℝ → ℝ := fun t => (Real.pi - t) * ∑ u, ∑ v, x u * y v * Real.sin (((p u - q v : ℤ) : ℝ) * t)
    with hF
  set G : ℝ → ℝ := fun t => Real.pi / 2 * (((∑ u, x u * Real.cos (p u * t)) ^ 2 +
      (∑ u, x u * Real.sin (p u * t)) ^ 2) + ((∑ u, y u * Real.cos (q u * t)) ^ 2 +
      (∑ u, y u * Real.sin (q u * t)) ^ 2)) with hG
  have h1 : ∫ t in (0 : ℝ)..(2 * Real.pi), F t =
      2 * Real.pi * ∑ u, ∑ v, if p u = q v then 0 else x u * y v / ((p u : ℝ) - q v) := by
    have e : ∀ t, F t = ∑ u, ∑ v, x u * y v * ((Real.pi - t) * Real.sin (((p u - q v : ℤ) : ℝ) * t)) :=
      fun t => by
      rw [hF]; dsimp only
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun v _ => by ring
    simp_rw [e]
    rw [integral_finsetSum fun u _ => (by fun_prop : Continuous _).intervalIntegrable _ _, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum fun u _ => (by fun_prop : Continuous _).intervalIntegrable _ _, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [integral_const_mul, spin_int_sin]
    simp only [sub_eq_zero]
    split_ifs
    · ring
    · push_cast; ring
  have h2 : ∫ t in (0 : ℝ)..(2 * Real.pi), G t =
      Real.pi / 2 * (2 * Real.pi * ∑ u, x u ^ 2 + 2 * Real.pi * ∑ v, y v ^ 2) := by
    rw [hG, integral_const_mul, integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), spin_int_norm hp, spin_int_norm hq]
  have h3 : ∀ t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), ‖F t‖ ≤ G t := fun t ht => by
    have e : ∑ u, ∑ v, x u * y v * Real.sin (((p u - q v : ℤ) : ℝ) * t) =
        (∑ u, x u * Real.sin (p u * t)) * (∑ v, y v * Real.cos (q v * t)) -
          (∑ u, x u * Real.cos (p u * t)) * ∑ v, y v * Real.sin (q v * t) := by
      rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      push_cast
      rw [sub_mul, Real.sin_sub]; ring
    rw [hF, hG]
    dsimp only
    rw [e, Real.norm_eq_abs, abs_mul]
    set a := ∑ u, x u * Real.sin (p u * t)
    set b := ∑ v, y v * Real.cos (q v * t)
    set c := ∑ u, x u * Real.cos (p u * t)
    set d := ∑ v, y v * Real.sin (q v * t)
    have k1 : |Real.pi - t| ≤ Real.pi := abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have k2 : |a * b - c * d| ≤ 1 / 2 * ((c ^ 2 + a ^ 2) + (b ^ 2 + d ^ 2)) :=
      abs_le.2 ⟨by nlinarith [sq_nonneg (a + b), sq_nonneg (c - d)],
        by nlinarith [sq_nonneg (a - b), sq_nonneg (c + d)]⟩
    calc _ ≤ Real.pi * (1 / 2 * ((c ^ 2 + a ^ 2) + (b ^ 2 + d ^ 2))) :=
          mul_le_mul k1 k2 (abs_nonneg _) hpi.le
      _ = _ := by ring
  have h4 := norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (MeasureTheory.ae_of_all _ h3) ((by rw [hG]; fun_prop : Continuous G).intervalIntegrable _ _)
  rw [h1, h2, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)] at h4
  refine le_of_mul_le_mul_left (h4.trans (le_of_eq (by ring))) (by positivity : 0 < 2 * Real.pi)

/-- **Hilbert's inequality.** -/
theorem spin_hilbert {p : α → ℤ} (hp : Function.Injective p) {q : β → ℤ} (hq : Function.Injective q)
    (x : α → ℝ) (y : β → ℝ) :
    |∑ u, ∑ v, if p u = q v then 0 else x u * y v / ((p u : ℝ) - q v)| ≤
      Real.pi * (√(∑ u, x u ^ 2) * √(∑ v, y v ^ 2)) := by
  have hpi := Real.pi_pos
  have hX : 0 ≤ ∑ u, x u ^ 2 := by positivity
  have hY : 0 ≤ ∑ v, y v ^ 2 := by positivity
  have := spin_scale (B := ∑ u, ∑ v, if p u = q v then 0 else x u * y v / ((p u : ℝ) - q v)) hX hY hpi.le
    fun t ht => by
    have hs := Real.sqrt_pos.2 ht
    have hs2 := Real.sq_sqrt ht.le
    have h := spin_hilbert_add hp hq (fun u => √t * x u) fun v => y v / √t
    have e1 : ∑ u, (√t * x u) ^ 2 = t * ∑ u, x u ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun u _ => by rw [mul_pow, hs2]
    have e2 : ∑ v, (y v / √t) ^ 2 = (∑ v, y v ^ 2) / t := by
      rw [sum_div]; exact sum_congr rfl fun u _ => by rw [div_pow, hs2]
    have e3 : ∀ u v, √t * x u * (y v / √t) = x u * y v := fun u v => by field_simp
    simp only [e3] at h
    rwa [e1, e2] at h
  rw [← sq_abs] at this
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (this.trans (le_of_eq ?_))
  rw [mul_pow, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]

end LowerDegrees
