/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4, the upper bound: the solutions of the two ends for every frequency,
multiplied by the value of the scalar mode at that end (zero if the end is not free), and the potential away from the ends.
-/
import FreeEnd.UpperDom
import FreeEnd.Parts

namespace FreeEnd.Upper

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology

/-! ### The left end -/

open Classical in
theorem left_data {m dn : ℕ} (hmn : Even dn → 2 * m ≤ dn) (R : ℕ) : ∃ (P : ℝ × ℝ → ℝ) (C : ℝ), IsLeft m (dn / 2) (Even dn) P ∧
    ContDiffOn ℝ 2 P (Ioi 0 ×ˢ Icc 0 Real.pi) ∧ 0 ≤ C ∧ (∀ p ∈ strip, |P p| ≤ C) ∧ ∀ s, 1 ≤ s → ∀ t ∈ Ioo 0 Real.pi,
      |dt P (s, t) - (if leftFree m dn R then 1 else 0) * (R / 2 * Real.cos (R / 2 * t))| ≤ C * Real.exp (-s) := by
  by_cases hR : leftFree m dn R
  · obtain ⟨P, h1, h2, C, hC⟩ := left_exists hmn hR
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 Real.pi)
      (h1.1.mono (prod_mono Icc_subset_Ici_self le_rfl))
    refine ⟨P, |B| + |C| + 1, h1, h2, by positivity, fun p hp => ?_, fun s hs t ht => ?_⟩
    · rcases le_or_gt p.1 1 with h | h
      · have := hB p ⟨⟨le_of_lt hp.1, h⟩, hp.2.1.le, hp.2.2.le⟩
        rw [Real.norm_eq_abs] at this
        linarith [le_abs_self B, abs_nonneg C]
      · have e1 := (hC p.1 h.le p.2 hp.2).1
        have e2 := Real.abs_sin_le_one (R / 2 * p.2)
        have e3 : C * Real.exp (-p.1) ≤ |C| := by
          refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _) ?_)
          exact Real.exp_le_one_iff.2 (by linarith)
        have e4 := abs_sub_abs_le_abs_sub (P (p.1, p.2)) (Real.sin (R / 2 * p.2))
        have e5 : |P p| = |P (p.1, p.2)| := rfl
        linarith [abs_nonneg B]
    · rw [ite_eq_left hR, one_mul]
      refine ((hC s hs t ht).2).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      linarith [le_abs_self C, abs_nonneg B]
  · refine ⟨0, 0, ⟨continuousOn_const, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, ⟨1, one_pos, 0, fun p _ => by simp⟩, fun s t _ _ => ?_⟩,
      contDiffOn_const, le_rfl, fun _ _ => by simp, fun s _ t _ => ?_⟩
    · simp
    · rw [ite_eq_right hR]; simp [dt]

/-! ### The right end -/

theorem dt_near_zero {A : ℝ × ℝ → ℝ} (hA : ContDiff ℝ 2 A) {r : ℝ} (h : ∀ t ∈ Icc 0 Real.pi, A (0, t) = Real.sin (r * t)) :
    ∃ C, 0 ≤ C ∧ ∀ U ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 Real.pi, |dt A (U, t) - r * Real.cos (r * t)| ≤ C * U := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 Real.pi)
    (mixed_continuous hA).continuousOn
  have hdt : ∀ p, dt A p = fderiv ℝ A p (0, 1) := fun p => (hasDerivAt_snd hA p.1 p.2).deriv
  refine ⟨|C|, abs_nonneg _, fun U hU t ht => ?_⟩
  have e0 : dt A (0, t) = r * Real.cos (r * t) := by
    have e1 : (fun x => A (0, x)) =ᶠ[𝓝 t] fun x => Real.sin (r * x) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx using h x ⟨hx.1.le, hx.2.le⟩
    have e2 : HasDerivAt (fun x => Real.sin (r * x)) (Real.cos (r * t) * (r * 1)) t := ((hasDerivAt_id t).const_mul r).sin
    unfold dt
    rw [e1.deriv_eq, e2.deriv]; ring
  have e3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => fderiv ℝ A (u, t) (0, 1)) (f' := fun u => mixed A (u, t)) (C := |C|)
    (s := Icc 0 1) (x := 0) (y := U) (fun u _ => (hasDerivAt_fst hA u t).hasDerivWithinAt)
    (fun u hu => (hC (u, t) ⟨hu, ht.1.le, ht.2.le⟩).trans (le_abs_self C)) (convex_Icc _ _) (left_mem_Icc.2 zero_le_one) hU
  rwa [← hdt, ← hdt, e0, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hU.1] at e3

/-- The solution of the right end times a number `v` that is zero if the end is not free. -/
theorem right_data {lam : ℤ} {R : ℕ} (hR0 : 0 < R) (hpar : ((R : ℤ) - lam) % 2 = 0) {v : ℝ} (hv : ¬rightFree lam R → v = 0) :
    ∃ (A : ℝ × ℝ → ℝ) (C : ℝ), IsRight lam A ∧
    (∀ U, 0 ≤ U → A (U, 0) = 0) ∧ (Even lam → ∀ U, 0 ≤ U → A (U, Real.pi) = 0) ∧ 0 ≤ C ∧
      (∀ U, 0 ≤ U → ∀ t ∈ Icc 0 Real.pi, |A (U, t)| ≤ C / √(1 + U)) ∧ ∀ U ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 Real.pi,
        |dt A (U, t) - v * (R / 2 * Real.cos (R / 2 * t))| ≤ C * U := by
  by_cases hR : rightFree lam R
  · obtain ⟨A, h1, h2, h3, h4, C, h5⟩ := right_exists hR0 hpar hR
    obtain ⟨C', hC', h6⟩ := dt_near_zero h1.1 h4
    have e1 : ∀ U t, dt (fun p => v * A p) (U, t) = v * dt A (U, t) := fun U t => deriv_const_mul_field (v := fun x => A (U, x)) v
    refine ⟨fun p => v * A p, |v| * (|C| + C'), ⟨contDiff_const.mul h1.1, fun U t hU ht => ?_⟩, fun U hU => by simp only [h2 U hU, mul_zero],
      fun h U hU => by simp only [h3 h U hU, mul_zero], by positivity, fun U hU t ht => ?_, fun U hU t ht => ?_⟩
    · have e2 := h1.2 U t hU ht
      have e3 : (fun u => deriv (fun x => v * A (u, x)) t) = fun u => v * deriv (fun x => A (u, x)) t := funext fun u => deriv_const_mul_field (v := fun x => A (u, x)) v
      simp only [e3]
      rw [deriv_const_mul_field (v := fun u => deriv (fun x => A (u, x)) t) v]
      linear_combination v * e2
    · rw [abs_mul, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ((h5 U hU t ht).trans ?_) (abs_nonneg _)
      gcongr; linarith [le_abs_self C]
    · rw [e1, ← mul_sub, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((h6 U hU t ht).trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C]) hU.1
  · refine ⟨0, 0, ⟨contDiff_const, fun U t _ _ => by simp⟩, fun _ _ => rfl, fun _ _ _ => rfl, le_rfl, fun _ _ _ _ => by simp, fun U _ t _ => ?_⟩
    rw [hv hR]; simp [dt]

/-! ### The potential -/

theorem pot_decay (m n : ℝ) : ∃ C, 0 ≤ C ∧ ∀ p : ℝ × ℝ, 1 ≤ p.1 → |potential m n 0 0 p| ≤ C * Real.exp (-p.1) := by
  refine ⟨9 * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|), by positivity, fun p hp => ?_⟩
  set X := Real.cosh p.1 with hX
  have h0 : 3 / 2 ≤ X := by
    have h1 : Real.cosh 1 ≤ X := by rw [hX, Real.cosh_le_cosh, abs_one]; exact hp.trans (le_abs_self _)
    rw [Real.cosh_eq] at h1
    linarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9]
  have hexp : Real.exp p.1 / 2 ≤ X := by rw [hX, Real.cosh_eq]; linarith [Real.exp_pos (-p.1)]
  have hs0 : 0 ≤ Real.sinh p.1 := Real.sinh_nonneg_iff.2 (by linarith)
  have hs : Real.sinh p.1 ≤ X := (Real.sinh_lt_cosh _).le
  have h1 := Real.neg_one_le_cos p.2
  have h2 := Real.cos_le_one p.2
  have key : ∀ x y : ℝ, X / 3 ≤ y → |x / y ^ 2| ≤ |x| * (9 / X ^ 2) := fun x y hy => by
    rw [abs_div, abs_of_nonneg (sq_nonneg y), div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc (y ^ 2)⁻¹ ≤ ((X / 3) ^ 2)⁻¹ := by gcongr
      _ = _ := by field_simp; norm_num
  have e : potential m n 0 0 p = Real.sinh p.1 * Real.sin p.2 / 2 *
      ((1 - 4 * m ^ 2) / (X - Real.cos p.2) ^ 2 + (4 * n ^ 2 - 1) / (X + Real.cos p.2) ^ 2) := by unfold potential; ring
  rw [e, abs_mul, abs_div, abs_mul, abs_of_nonneg hs0, abs_two]
  have hX0 : 0 < X := by linarith
  calc _ ≤ X * 1 / 2 * (|1 - 4 * m ^ 2| * (9 / X ^ 2) + |4 * n ^ 2 - 1| * (9 / X ^ 2)) := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact (abs_add_le _ _).trans (add_le_add (key _ _ (by linarith)) (key _ _ (by linarith)))
    _ = 9 * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|) * (1 / (2 * X)) := by field_simp
    _ ≤ _ := by
        gcongr
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)

/-- The part of the potential that depends on `c`, for `c² e^s ≤ y ≤ 3`. -/
theorem pot_small (m n lam c : ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) {y : ℝ} (hy : c ^ 2 * Real.exp p.1 ≤ y) (hy3 : y ≤ 3) :
    |potential m n lam c p - potential m n 0 0 p| ≤ (|lam| + 3) * y := by
  have hs0 : 0 ≤ Real.sinh p.1 := Real.sinh_nonneg_iff.2 hp
  have hs : Real.sinh p.1 ≤ Real.exp p.1 := by rw [Real.sinh_eq]; linarith [Real.exp_pos p.1, Real.exp_pos (-p.1)]
  have hX : Real.cosh p.1 ≤ Real.exp p.1 := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.2 (by linarith : -p.1 ≤ p.1)]
  have h1 := Real.abs_sin_le_one p.2
  have h2 := Real.abs_cos_le_one p.2
  have h3 := Real.cosh_pos p.1
  have hy0 : 0 ≤ c ^ 2 * Real.exp p.1 := by positivity
  have e : potential m n lam c p - potential m n 0 0 p =
      (Real.sinh p.1 * c ^ 2) * Real.sin p.2 * (lam + c ^ 2 * Real.cosh p.1 * Real.cos p.2) / 2 := by unfold potential; ring
  rw [e, abs_div, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : 0 ≤ Real.sinh p.1 * c ^ 2)]
  have e1 : Real.sinh p.1 * c ^ 2 ≤ y := (by rw [mul_comm]; gcongr : _ ≤ c ^ 2 * Real.exp p.1).trans hy
  have e2 : c ^ 2 * Real.cosh p.1 ≤ 3 := ((by gcongr : _ ≤ c ^ 2 * Real.exp p.1).trans hy).trans hy3
  have e3 : |lam + c ^ 2 * Real.cosh p.1 * Real.cos p.2| ≤ |lam| + 3 := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c ^ 2 * Real.cosh p.1)]
    exact (mul_le_of_le_one_right (by positivity) h2).trans e2
  have hy1 : 0 ≤ y := hy0.trans hy
  calc _ ≤ y * 1 * (|lam| + 3) / 1 := by gcongr; norm_num
    _ = _ := by ring

theorem deriv_cutoff_bound : ∃ D, 0 ≤ D ∧ ∀ a x : ℝ, |deriv (cutoff a) x| ≤ D := by
  have hc : Continuous (deriv (cutoff 0)) := (contDiff_cutoff 0 (n := 1)).continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc 0 1))
  refine ⟨|D|, abs_nonneg _, fun a x => ?_⟩
  have e : cutoff a = fun x => cutoff 0 (x - a) := by ext x; unfold cutoff; congr 1; ring
  rw [e, deriv_comp_sub_const (f := cutoff 0)]
  rcases lt_or_ge (x - a) 0 with h | h
  · have : cutoff 0 =ᶠ[𝓝 (x - a)] fun _ => 1 := (eventually_lt_nhds h).mono fun y hy => cutoff_one (le_of_lt hy)
    rw [this.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
  rcases lt_or_ge 1 (x - a) with h' | h'
  · rw [deriv_cutoff_zero (by linarith), abs_zero]; exact abs_nonneg _
  · exact (hD _ ⟨h, h'⟩).trans (le_abs_self D)

theorem deriv_cutoff_left {a x : ℝ} (h : x < a) : deriv (cutoff a) x = 0 := by
  have : cutoff a =ᶠ[𝓝 x] fun _ => 1 := (eventually_lt_nhds h).mono fun y hy => cutoff_one (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

end FreeEnd.Upper
