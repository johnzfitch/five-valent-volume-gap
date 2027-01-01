/-
The lower bound of `form_limit`, part 13: a frequency outside the list of the left end has a moment at `s = b` that tends to zero, if `b`
tends to infinity more slowly than `L`.
-/
import FreeEnd.LowerLimit
import FreeEnd.LowerMass
import FreeEnd.LowerSum

namespace FreeEnd.Lower.Left

open MeasureTheory Set HalfStrip FreeEnd.Upper FreeEnd.Lower.Energy FreeEnd.Lower.Local FreeEnd.Lower.Sum Filter Topology

variable {m dn : ℕ} {lam : ℤ} {X : ℝ}

theorem mom_le (R : ℕ) {f : ℝ → ℝ} {M : ℝ} (h : ∀ t ∈ Icc 0 Real.pi, |f t| ≤ M) : |mom R f| ≤ Real.pi * M := by
  have hpi := Real.pi_pos
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi) (f := fun t => f t * Real.sin (R / 2 * t)) (C := M)
    fun t ht => by
      rw [uIoc_of_le hpi.le] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have h2 := h t ⟨ht.1.le, ht.2⟩
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h2
  rw [sub_zero, abs_of_pos hpi, Real.norm_eq_abs, mul_comm] at h1
  exact h1

theorem mom_sub (R : ℕ) {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 Real.pi)) (hg : ContinuousOn g (Icc 0 Real.pi)) :
    mom R f - mom R g = mom R fun t => f t - g t := by
  have hs : ContinuousOn (fun t : ℝ => Real.sin (R / 2 * t)) (Icc 0 Real.pi) := by fun_prop
  have i1 : IntervalIntegrable (fun t => f t * Real.sin (R / 2 * t)) volume 0 Real.pi := (hf.mul hs).intervalIntegrable_of_Icc Real.pi_pos.le
  have i2 : IntervalIntegrable (fun t => g t * Real.sin (R / 2 * t)) volume 0 Real.pi := (hg.mul hs).intervalIntegrable_of_Icc Real.pi_pos.le
  unfold mom
  rw [← intervalIntegral.integral_sub i1 i2]
  exact intervalIntegral.integral_congr fun t _ => by ring

/-- The other frequencies are orthogonal to the list. -/
theorem mom_list {R : ℕ} (hR0 : 0 < R) (hRd : R % 2 = dn % 2) (hR : ¬leftFree m dn R) (a : ℕ → ℝ) :
    mom R (fun t => ∑ j ∈ Finset.range m, a j * Real.sin (((dn : ℝ) / 2 - m + 1 + 2 * j) * t)) = 0 := by
  unfold mom
  simp_rw [Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum fun j _ => (by fun_prop : Continuous _).intervalIntegrable _ _]
  refine Finset.sum_eq_zero fun j hj => ?_
  set N : ℤ := (dn : ℤ) - 2 * m + 2 + 4 * j with hN
  have hne : R ≠ N.natAbs := fun h => hR ⟨j, Finset.mem_range.1 hj, by rw [h, Int.natCast_natAbs]⟩
  have h1 := orth_sin (R := R) (R' := N.natAbs) hR0 (by omega)
  rw [ite_eq_right hne] at h1
  have h2 : ∀ t : ℝ, Real.sin (((dn : ℝ) / 2 - m + 1 + 2 * j) * t) = Real.sin ((N : ℝ) / 2 * t) := fun t => by
    congr 1; rw [hN]; push_cast; ring
  have h3 : ((N.natAbs : ℕ) : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h3] at h1
  simp_rw [h2]
  rcases abs_choice (N : ℝ) with h | h <;> rw [h] at h1
  · rw [show (fun t => a j * Real.sin ((N : ℝ) / 2 * t) * Real.sin (R / 2 * t)) =
      fun t => a j * (Real.sin (R / 2 * t) * Real.sin (N / 2 * t)) from funext fun t => by ring,
      intervalIntegral.integral_const_mul, h1, mul_zero]
  · rw [show (fun t => a j * Real.sin ((N : ℝ) / 2 * t) * Real.sin (R / 2 * t)) =
      fun t => -a j * (Real.sin (R / 2 * t) * Real.sin (-N / 2 * t)) from funext fun t => by
        rw [show -(N : ℝ) / 2 * t = -(N / 2 * t) by ring, Real.sin_neg]; ring,
      intervalIntegral.integral_const_mul, h1, mul_zero]

/-- **The left traces.** -/
theorem left_trace (hmn : Even dn → 2 * m ≤ dn) {R : ℕ} (hR0 : 0 < R) (hRd : R % 2 = dn % 2) (hR : ¬leftFree m dn R) {c : ℕ → ℝ}
    {F : ℕ → ℝ × ℝ → ℝ} (h : ∀ k, Good m dn lam X (c k) (F k)) (hL : Tendsto (fun k => len (c k)) atTop atTop) {b : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) (hbL : Tendsto (fun k => √(b k / len (c k)) + c k ^ 2 * Real.exp (b k)) atTop (𝓝 0))
    (hb4 : ∀ k, b k ≤ len (c k) + 4) : Tendsto (fun k => mom R fun t => F k (b k, t)) atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, P, hP, hl⟩ := Limit.exists_limit (fun k => h (ns k)) (hL.comp hns)
  have hj : Tendsto (fun k => ns (ψ k)) atTop atTop := hns.comp hψ.tendsto_atTop
  refine ⟨ψ, ?_⟩
  have hPl := Limit.isLeft (fun k => h (ns (ψ k))) (hL.comp hj) hP hl
  obtain ⟨a, C₁, hC₁⟩ := left_unique hmn hPl
  obtain ⟨D, hD0, hD⟩ := Mass.increment m dn lam X
  obtain ⟨C, hC0, hC⟩ := corner' m dn lam X
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- a fixed abscissa
  obtain ⟨S, hS1, hS⟩ : ∃ S : ℝ, 1 ≤ S ∧ Real.pi * ((|C₁| + D) * Real.exp (-S)) < ε / 3 := by
    have h1 : Tendsto (fun S : ℝ => Real.pi * ((|C₁| + D) * Real.exp (-S))) atTop (𝓝 0) := by
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (|C₁| + D)).const_mul Real.pi
      simpa using this
    obtain ⟨S, h2, h3⟩ := ((eventually_ge_atTop (1 : ℝ)).and (h1.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity))).exists
    exact ⟨S, h2, h3⟩
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have cP : ContinuousOn (fun t => P (S, t)) (Icc 0 Real.pi) := hP.comp (by fun_prop) fun t ht => ⟨hS0, ht⟩
  have cF : ∀ k s, ContinuousOn (fun t => F k (s, t)) (Icc 0 Real.pi) := fun k s => by
    have := (h k).core.1.continuous
    exact (by fun_prop : Continuous fun t => F k (s, t)).continuousOn
  have t1 : |mom R fun t => P (S, t)| ≤ Real.pi * (|C₁| * Real.exp (-S)) := by
    have e := mom_sub R cP (g := fun t => ∑ j ∈ Finset.range m, a j * Real.sin (((dn : ℝ) / 2 - m + 1 + 2 * j) * t)) (by fun_prop)
    rw [mom_list hR0 hRd hR, sub_zero] at e
    rw [e]
    exact mom_le R fun t ht => (hC₁ S hS1 t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have t2 : Tendsto (fun k => mom R fun t => F (ns (ψ k)) (S, t)) atTop (𝓝 (mom R fun t => P (S, t))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * S ^ (1 / 4 : ℝ)) (.of_forall fun k => ?_) ?_
      intervalIntegrable_const (.of_forall fun t ht => ?_)
    · have := (h (ns (ψ k))).core.1.continuous
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [(hL.comp hj).eventually_ge_atTop S] with k hk
      refine .of_forall fun t ht => ?_
      rw [uIoc_of_le hpi.le] at ht
      have h2 := hC _ _ (h (ns (ψ k))) S ⟨hS0, by simp only [Function.comp] at hk; linarith⟩ t ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h2
    · rw [uIoc_of_le hpi.le] at ht
      exact (hl (S, t) ⟨hS0, ht.1.le, ht.2⟩).mul_const _
  have t3 : Tendsto (fun k => Real.pi * (D * (√(b (ns (ψ k)) / len (c (ns (ψ k)))) + c (ns (ψ k)) ^ 2 * Real.exp (b (ns (ψ k)))))) atTop (𝓝 0) := by
    have := ((hbL.comp hj).const_mul D).const_mul Real.pi
    simpa using this
  filter_upwards [Metric.tendsto_nhds.1 t2 (ε / 3) (by positivity), t3.eventually_lt_const (show (0 : ℝ) < ε / 3 by positivity),
    (hb.comp hj).eventually_ge_atTop S] with k k1 k2 k3
  simp only [Function.comp] at k3
  rw [Real.dist_eq] at k1 ⊢
  rw [sub_zero]
  have hL1 := (h (ns (ψ k))).len_pos
  have k4 : |(mom R fun t => F (ns (ψ k)) (b (ns (ψ k)), t)) - mom R fun t => F (ns (ψ k)) (S, t)| ≤
      Real.pi * (D * (√(b (ns (ψ k)) / len (c (ns (ψ k)))) + (Real.exp (-S) + c (ns (ψ k)) ^ 2 * Real.exp (b (ns (ψ k)))))) := by
    rw [mom_sub R (cF _ _) (cF _ _)]
    refine mom_le R fun t ht => (hD _ _ (h (ns (ψ k))) S _ hS1 k3 (hb4 _) t ht).trans ?_
    refine mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt ?_) le_rfl) hD0
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have e1 := abs_add_le ((mom R fun t => F (ns (ψ k)) (b (ns (ψ k)), t)) - mom R fun t => F (ns (ψ k)) (S, t))
    ((mom R fun t => F (ns (ψ k)) (S, t)) - mom R fun t => P (S, t))
  have e2 := abs_add_le ((mom R fun t => F (ns (ψ k)) (b (ns (ψ k)), t)) - mom R fun t => P (S, t)) (mom R fun t => P (S, t))
  rw [sub_add_sub_cancel] at e1
  rw [sub_add_cancel] at e2
  have e3 : Real.pi * (D * (√(b (ns (ψ k)) / len (c (ns (ψ k)))) + (Real.exp (-S) + c (ns (ψ k)) ^ 2 * Real.exp (b (ns (ψ k)))))) =
    Real.pi * (D * (√(b (ns (ψ k)) / len (c (ns (ψ k)))) + c (ns (ψ k)) ^ 2 * Real.exp (b (ns (ψ k))))) + Real.pi * (D * Real.exp (-S)) := by ring
  have e4 : Real.pi * ((|C₁| + D) * Real.exp (-S)) = Real.pi * (|C₁| * Real.exp (-S)) + Real.pi * (D * Real.exp (-S)) := by ring
  linarith

end FreeEnd.Lower.Left
