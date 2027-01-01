/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the sines and the cosines with half-odd frequencies are complete on `(0, π)`: Parseval's equation for
square integrable functions.
-/
import LevelCrossing.ThirdNear
import FreeEnd.LowerBasis

namespace LevelCrossing.ThirdBasis

open MeasureTheory Set Filter Topology FreeEnd

/-- The interval of the angle. -/
noncomputable abbrev nu : Measure ℝ := volume.restrict (Ioo 0 Real.pi)

/-- The half-odd frequencies. -/
noncomputable def fr (j : ℕ) : ℝ := j + 1 / 2

/-- The mode: the cosine or the sine. -/
noncomputable def ang (l : Bool) (j : ℕ) (t : ℝ) : ℝ := if l then Real.cos (fr j * t) else Real.sin (fr j * t)

theorem ang_cont (l : Bool) (j : ℕ) : Continuous (ang l j) := by unfold ang; split_ifs <;> fun_prop

theorem ang_le (l : Bool) (j : ℕ) (t : ℝ) : |ang l j t| ≤ 1 := by
  unfold ang; split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

theorem fr_ge (j : ℕ) : 1 / 2 ≤ fr j := by unfold fr; have := Nat.cast_nonneg (α := ℝ) j; linarith

theorem int_cos {k : ℝ} (hk : k ≠ 0) : ∫ t in (0 : ℝ)..Real.pi, Real.cos (k * t) = Real.sin (k * Real.pi) / k := by
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hk]; simp [div_eq_inv_mul]

theorem to_int (f : ℝ → ℝ) : ∫ t, f t ∂nu = ∫ t in (0 : ℝ)..Real.pi, f t := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

theorem ang_orth (l : Bool) (i j : ℕ) : ∫ t, ang l i t * ang l j t ∂nu = if i = j then Real.pi / 2 else 0 := by
  have hs : ∀ n : ℤ, Real.sin (n * Real.pi) = 0 := Real.sin_int_mul_pi
  have h1 : fr i + fr j ≠ 0 := by have := fr_ge i; have := fr_ge j; linarith
  have s1 : Real.sin ((fr i + fr j) * Real.pi) = 0 := by
    have := hs (i + j + 1); push_cast at this; rw [← this]; unfold fr; congr 1; ring
  have s2 : Real.sin ((fr i - fr j) * Real.pi) = 0 := by
    have := hs (i - j); push_cast at this; rw [← this]; unfold fr; congr 1; ring
  have e : ∀ t, ang l i t * ang l j t = 1 / 2 * Real.cos ((fr i - fr j) * t) + (if l then 1 / 2 else -(1 / 2)) * Real.cos ((fr i + fr j) * t) := fun t => by
    have a1 := Real.cos_sub (fr i * t) (fr j * t)
    have a2 := Real.cos_add (fr i * t) (fr j * t)
    rw [sub_mul, add_mul, a1, a2]
    unfold ang
    cases l <;> simp <;> ring
  rw [to_int]
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, int_cos h1, s1, zero_div, mul_zero, add_zero]
  by_cases h : i = j
  · subst h
    simp; ring
  · have h3 : fr i - fr j ≠ 0 := by unfold fr; intro h4; exact h (by exact_mod_cast (show (i : ℝ) = j by linarith))
    rw [int_cos h3, s2, if_neg h]; ring

theorem memLp_ang (l : Bool) (j : ℕ) : MemLp (ang l j) 2 nu :=
  MemLp.of_bound (ang_cont l j).aestronglyMeasurable 1 (.of_forall fun t => ang_le l j t)

/-- The normalised mode in `L²`. -/
noncomputable def vec (l : Bool) (j : ℕ) : Lp ℝ 2 nu := √(2 / Real.pi) • (memLp_ang l j).toLp _

theorem inner_vec (l : Bool) (j : ℕ) (x : Lp ℝ 2 nu) : inner ℝ x (vec l j) = √(2 / Real.pi) * ∫ t, x t * ang l j t ∂nu := by
  rw [vec, real_inner_smul_right, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_ang l j).coeFn_toLp] with t h
  rw [h, RCLike.inner_apply, conj_trivial, mul_comm]

theorem orth (l : Bool) : Orthonormal ℝ (vec l) := by
  have h : ∀ i j, inner ℝ (vec l i) (vec l j) = if i = j then (1 : ℝ) else 0 := fun i j => by
    rw [inner_vec]
    have h1 : ∫ t, vec l i t * ang l j t ∂nu = √(2 / Real.pi) * ∫ t, ang l i t * ang l j t ∂nu := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_ang l i).coeFn_toLp, Lp.coeFn_smul (√(2 / Real.pi)) ((memLp_ang l i).toLp _)] with t h h'
      rw [vec, h', Pi.smul_apply, h, smul_eq_mul]; ring
    rw [h1, ang_orth, ← mul_assoc, Real.mul_self_sqrt (by have := Real.pi_pos; positivity)]
    split_ifs
    · have := Real.pi_ne_zero; field_simp
    · ring
  refine ⟨fun i => ?_, fun i j hij => (h i j).trans (if_neg hij)⟩
  have h2 := h i i
  rw [if_pos rfl, real_inner_self_eq_norm_sq] at h2
  nlinarith [norm_nonneg (vec l i)]

theorem parseval_cont (l : Bool) {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun j => (∫ t, f t * ang l j t ∂nu) ^ 2) (Real.pi / 2 * ∫ t, f t ^ 2 ∂nu) := by
  have hpi := Real.pi_pos
  have hc : ∀ g : ℝ → ℝ, ∫ x in (0 : ℝ)..1, g (Real.pi * x) = Real.pi⁻¹ * ∫ t, g t ∂nu := fun g => by
    rw [intervalIntegral.integral_comp_mul_left g hpi.ne', to_int]; simp
  classical
  have hd : Lower.Basis.del (l = true) (l = false) = 1 := by unfold Lower.Basis.del; cases l <;> simp
  have h := Lower.Basis.parseval (l = true) (l = false) (f := fun x => f (Real.pi * x)) (by fun_prop)
  rw [hc fun t => f t ^ 2, hd] at h
  have h2 := h.mul_left (Real.pi ^ 2 / 2)
  convert h2 using 1
  · funext j
    have e : ∀ x, f (Real.pi * x) * Upper.md (l = true) (j + (1 : ℕ) / 2) x = (fun t => f t * ang l j t) (Real.pi * x) := fun x => by
      unfold Upper.md ang fr
      push_cast
      cases l
      · simp only [Bool.false_eq_true, if_false]; congr 2; ring
      · simp only [if_true]; congr 2; ring
    simp only [e]
    rw [hc fun t => f t * ang l j t, if_neg (by omega)]
    field_simp
  · field_simp

theorem norm_split (x : Lp ℝ 2 nu) : ‖x‖ ^ 2 = ∫ t, x t ^ 2 ∂nu := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun t => by simp [_root_.sq])

/-- **Parseval's equation** on `L²(0, π)`. -/
theorem parseval (l : Bool) {f : ℝ → ℝ} (hf : MemLp f 2 nu) : HasSum (fun j => (∫ t, f t * ang l j t ∂nu) ^ 2) (Real.pi / 2 * ∫ t, f t ^ 2 ∂nu) := by
  have hpi := Real.pi_pos
  have hq : √(2 / Real.pi) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have hin : ∀ (g : ℝ → ℝ) (hg : MemLp g 2 nu) (j : ℕ), inner ℝ (hg.toLp g) (vec l j) = √(2 / Real.pi) * ∫ t, g t * ang l j t ∂nu := fun g hg j => by
    rw [inner_vec]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with t h
    rw [h]
  have hno : ∀ (g : ℝ → ℝ) (hg : MemLp g 2 nu), ‖hg.toLp g‖ ^ 2 = ∫ t, g t ^ 2 ∂nu := fun g hg => by
    rw [norm_split]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with t h
    rw [h]
  have full : ∀ v : Lp ℝ 2 nu, (∀ j, inner ℝ v (vec l j) = 0) → v = 0 := fun v hv => by
    have hcl : IsClosed {g : Lp ℝ 2 nu | inner ℝ v g = 0} := isClosed_eq (by fun_prop) continuous_const
    have hall : ∀ g : Lp ℝ 2 nu, inner ℝ v g = 0 := by
      intro g
      refine (BoundedContinuousFunction.toLp_denseRange (E := ℝ) (p := 2) (𝕜 := ℝ) (μ := nu) (by norm_num)).induction_on
        (p := fun g => inner ℝ v g = 0) g hcl fun u => ?_
      have hu : MemLp u 2 nu := u.memLp_top.mono_exponent le_top
      obtain ⟨S, h1, h2, h3⟩ := ThirdNear.split (orth l) (hu.toLp u)
      have h4 := (parseval_cont l u.continuous).mul_left (2 / Real.pi)
      have h5 : ‖hu.toLp u - S‖ ^ 2 = 0 := by
        have h6 := h3.unique (h4.congr_fun fun j => by rw [hin, mul_pow, hq])
        rw [hno] at h6
        have : 2 / Real.pi * (Real.pi / 2 * ∫ t, u t ^ 2 ∂nu) = ∫ t, u t ^ 2 ∂nu := by field_simp
        linarith
      have h7 : hu.toLp u = S := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5))
      have h8 : BoundedContinuousFunction.toLp 2 nu ℝ u = hu.toLp u := by
        refine Lp.ext ?_
        filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ) nu u, hu.coeFn_toLp] with t a b
        rw [a, b]
      rw [h8, h7]
      exact ThirdNear.orth_sum h1 hv
    exact inner_self_eq_zero.1 (hall v)
  obtain ⟨S, h1, h2, h3⟩ := ThirdNear.split (orth l) (hf.toLp f)
  rw [full _ h2, norm_zero, hno] at h3
  have h4 := h3.mul_left (Real.pi / 2)
  convert h4 using 1
  · funext j
    rw [hin, mul_pow, hq]; field_simp
  · ring

end LevelCrossing.ThirdBasis
