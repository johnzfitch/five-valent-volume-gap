/-
"The Sharp Five-Valent Gap at Common Spin One Half", the proof of Lemma 3.2: Gronwall's inequality and the
existence of solutions for scalar equations `β(x) = ∫_0^x f(s, β(s)) ds` whose Lipschitz constant in `β` is
only integrable in `s`.
-/
import Mathlib

namespace SharpHalfGap

open MeasureTheory Set Filter Topology

/-- `exp` of an absolutely continuous function. -/
lemma ac_exp {K : ℝ → ℝ} {a b : ℝ} (hK : AbsolutelyContinuousOnInterval K a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (K x)) a b := by
  obtain ⟨C, hC⟩ := hK.exists_bound
  have hl : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (Real.exp (K x)) (Real.exp (K y)) ≤
      Real.exp C * dist (K x) (K y) := by
    have key : ∀ x y : ℝ, x ≤ C → y ≤ C → Real.exp x - Real.exp y ≤ Real.exp C * |x - y| := fun x y hx hy => by
      rcases le_total x y with h | h
      · have := Real.exp_le_exp.2 h
        have : 0 ≤ Real.exp C * |x - y| := by positivity
        linarith
      · have h1 := Real.add_one_le_exp (y - x)
        have h2 : Real.exp y = Real.exp x * Real.exp (y - x) := by rw [← Real.exp_add]; congr 1; ring
        rw [abs_of_nonneg (by linarith), h2]
        have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
        have h4 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hx) (sub_nonneg.2 h)
        nlinarith
    intro x hx y hy
    have h1 := (le_abs_self _).trans (hC x hx)
    have h2 := (le_abs_self _).trans (hC y hy)
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    have a1 := key _ _ h1 h2
    have a2 := key _ _ h2 h1
    rw [abs_sub_comm] at a2
    constructor <;> linarith
  rw [absolutelyContinuousOnInterval_iff] at hK ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hK (ε / Real.exp C) (by positivity)
  refine ⟨δ, hδ, fun E hE hs => ?_⟩
  have h1 := h E hE hs
  rw [lt_div_iff₀' (Real.exp_pos _), Finset.mul_sum] at h1
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) h1
  have := hE.1 i hi
  exact hl _ this.1 _ this.2

section Gronwall

variable {u k : ℝ → ℝ} {A T : ℝ}

lemma prim_ac {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    AbsolutelyContinuousOnInterval (fun x => ∫ s in 0..x, f s) 0 x := by
  have h : IntervalIntegrable f volume 0 x := hf.mono_set (by
    rw [uIcc_of_le hx.1, uIcc_of_le (hx.1.trans hx.2)]; exact Icc_subset_Icc le_rfl hx.2)
  exact h.absolutelyContinuousOnInterval_intervalIntegral (by simp)

/-- **Gronwall's inequality** with an integrable coefficient. -/
theorem gronwall_int (hu : ContinuousOn u (Icc 0 T)) (hk : IntervalIntegrable k volume 0 T)
    (hk0 : ∀ x ∈ Icc 0 T, 0 ≤ k x) (h : ∀ x ∈ Icc 0 T, u x ≤ A + ∫ s in 0..x, k s * u s) :
    ∀ x ∈ Icc 0 T, u x ≤ A * Real.exp (∫ s in 0..x, k s) := by
  intro x hx
  have hT : 0 ≤ T := hx.1.trans hx.2
  have hku : IntervalIntegrable (fun s => k s * u s) volume 0 T :=
    hk.mul_continuousOn (by rwa [uIcc_of_le hT])
  have acK := prim_ac hk hx
  have acV := prim_ac hku hx
  have ac1 : AbsolutelyContinuousOnInterval (fun x => A + ∫ s in 0..x, k s * u s) 0 x := by
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => A) 0 x := by
      have := (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral (f := fun _ => (0 : ℝ))
        (a := 0) (b := x) (c := 0) (by simp) (by simp))
      rw [absolutelyContinuousOnInterval_iff] at this ⊢
      intro ε hε
      exact ⟨1, one_pos, fun E _ _ => by simpa using hε⟩
    exact hc.add acV
  have ac2 : AbsolutelyContinuousOnInterval (fun x => Real.exp (-∫ s in 0..x, k s)) 0 x := ac_exp acK.neg
  have ftc := (ac1.mul ac2).integral_deriv_eq_sub
  have hsub : uIcc 0 x ⊆ Icc 0 T := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
  have hle : ∫ t in 0..x, deriv ((fun x => A + ∫ s in 0..x, k s * u s) *
      fun x => Real.exp (-∫ s in 0..x, k s)) t ≤ 0 := by
    have : 0 ≤ ∫ t in 0..x, -deriv ((fun x => A + ∫ s in 0..x, k s * u s) *
        fun x => Real.exp (-∫ s in 0..x, k s)) t := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hx.1 ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      have h0 : (0 : ℝ) ∈ uIcc 0 T := by simp
      filter_upwards [hk.ae_hasDerivAt_integral, hku.ae_hasDerivAt_integral] with t h1 h2 ht
      have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.trans hx.2⟩
      have ht2 : t ∈ uIcc 0 T := by rwa [uIcc_of_le hT]
      have d := ((h2 ht2 0 h0).const_add A).mul ((h1 ht2 0 h0).neg.exp)
      have d' := d.deriv
      simp only [Pi.neg_apply] at d'
      rw [d']
      have a1 := h t ht'
      have a2 := mul_le_mul_of_nonneg_left a1 (hk0 t ht')
      have a3 := Real.exp_pos (-∫ s in 0..t, k s)
      simp only [Pi.zero_apply]
      nlinarith
    rw [intervalIntegral.integral_neg] at this
    linarith
  rw [ftc] at hle
  simp only [Pi.mul_apply, intervalIntegral.integral_same, neg_zero, Real.exp_zero, add_zero, mul_one] at hle
  have h1 : (A + ∫ s in 0..x, k s * u s) * Real.exp (-∫ s in 0..x, k s) ≤ A := by linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
  exact (h x hx).trans h1

/-- `∫ k e^{2K} = (e^{2K} - 1)/2`. -/
lemma int_k_exp (hk : IntervalIntegrable k volume 0 T) {x : ℝ} (hx : x ∈ Icc 0 T) :
    ∫ s in 0..x, k s * Real.exp (2 * ∫ t in 0..s, k t) = (Real.exp (2 * ∫ t in 0..x, k t) - 1) / 2 := by
  have hT : 0 ≤ T := hx.1.trans hx.2
  have ac := ac_exp ((prim_ac hk hx).const_mul 2)
  have ftc := ac.integral_deriv_eq_sub
  rw [intervalIntegral.integral_same, mul_zero, Real.exp_zero] at ftc
  rw [← ftc, eq_div_iff two_ne_zero, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hk.ae_hasDerivAt_integral] with t h1 ht
  have ht2 : t ∈ uIcc 0 T := by
    rw [uIoc_of_le hx.1] at ht
    rw [uIcc_of_le hT]; exact ⟨ht.1.le, ht.2.trans hx.2⟩
  have d := ((h1 ht2 0 (by simp)).const_mul 2).exp
  rw [d.deriv]; ring

end Gronwall

end SharpHalfGap
