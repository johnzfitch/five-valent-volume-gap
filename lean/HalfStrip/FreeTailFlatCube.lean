/-
The flattening operator in one variable: `F_δ g = (1 + δ J)⁻³ g`, as the power series `∑ (n+1)(n+2)/2 (-δ)ⁿ Jⁿ g`. It is a contraction, and it has the
symbol `(ζ/(δ + ζ))³`.
-/
import HalfStrip.FreeTailFlatStep

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology FourierTransform
open scoped Interval ENNReal ContDiff

variable {a c v δ : ℝ} {g u : ℝ → ℝ}

noncomputable def a3 (δ : ℝ) (n : ℕ) : ℝ := (n + 1) * (n + 2) / 2 * (-δ) ^ n
noncomputable def a2 (δ : ℝ) (n : ℕ) : ℝ := (n + 1) * (-δ) ^ n
noncomputable def a1 (δ : ℝ) (n : ℕ) : ℝ := (-δ) ^ n
noncomputable def a0 (n : ℕ) : ℝ := if n = 0 then 1 else 0

theorem coef_le (n : ℕ) : ((n : ℝ) + 1) * (n + 2) / 2 ≤ 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem a3_le (δ : ℝ) (n : ℕ) : |a3 δ n| ≤ (4 * |δ|) ^ n := by
  rw [a3, abs_mul, abs_pow, abs_neg, mul_pow, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (coef_le n) (by positivity)

theorem a2_le (δ : ℝ) (n : ℕ) : |a2 δ n| ≤ (4 * |δ|) ^ n := by
  rw [a2, abs_mul, abs_pow, abs_neg, mul_pow, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (coef_le n)) (by positivity)
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem a1_le (δ : ℝ) (n : ℕ) : |a1 δ n| ≤ (4 * |δ|) ^ n := by
  rw [a1, abs_pow, abs_neg]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg δ]) _

/-- The flattening operator at fixed `v`. -/
noncomputable def F3 (c v a δ : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := S (jk c v) a (a3 δ) g
noncomputable def F2 (c v a δ : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := S (jk c v) a (a2 δ) g
noncomputable def F1 (c v a δ : ℝ) (g : ℝ → ℝ) : ℝ → ℝ := S (jk c v) a (a1 δ) g

theorem F3_eq (hg : Loc a g) (U : ℝ) : F3 c v a δ g U + δ * V (jk c v) a (F3 c v a δ g) U = F2 c v a δ g U :=
  S_add_V (jk_cont c v) (abs_jk_le c v) hg (a3_le δ) (by simp [a3, a2]) (fun n => by simp only [a3, a2]; push_cast; ring) U

theorem F2_eq (hg : Loc a g) (U : ℝ) : F2 c v a δ g U + δ * V (jk c v) a (F2 c v a δ g) U = F1 c v a δ g U :=
  S_add_V (jk_cont c v) (abs_jk_le c v) hg (a2_le δ) (by simp [a2, a1]) (fun n => by simp only [a2, a1]; push_cast; ring) U

theorem F1_eq (hg : Loc a g) (U : ℝ) : F1 c v a δ g U + δ * V (jk c v) a (F1 c v a δ g) U = g U := by
  have h := S_add_V (jk_cont c v) (abs_jk_le c v) hg (a1_le δ) (A' := a0) (by simp [a0, a1]) (fun n => by simp only [a0, a1]; simp; ring) U
  rw [F1, h, S, tsum_eq_single 0 (fun n hn => by simp [a0, hn])]
  simp [a0]

theorem loc3 (hg : Loc a g) : Loc a (F3 c v a δ g) := hg.S (jk_cont c v) (abs_jk_le c v) (a3_le δ)
theorem loc2 (hg : Loc a g) : Loc a (F2 c v a δ g) := hg.S (jk_cont c v) (abs_jk_le c v) (a2_le δ)
theorem loc1 (hg : Loc a g) : Loc a (F1 c v a δ g) := hg.S (jk_cont c v) (abs_jk_le c v) (a1_le δ)

/-- The flattening operator is a contraction on `L²(a, B)`. -/
theorem contraction3 (hδ : 0 ≤ δ) (hg : Loc a g) {B : ℝ} (h2 : IntegrableOn (fun U => g U ^ 2) (Ioc a B)) :
    IntegrableOn (fun U => F3 c v a δ g U ^ 2) (Ioc a B) ∧ ∫ U in Ioc a B, F3 c v a δ g U ^ 2 ≤ ∫ U in Ioc a B, g U ^ 2 := by
  have s1 := contraction hδ (loc1 (c := c) (v := v) (δ := δ) hg) hg (F1_eq hg) h2
  have s2 := contraction hδ (loc2 (c := c) (v := v) (δ := δ) hg) (loc1 hg) (F2_eq hg) s1.1
  have s3 := contraction hδ (loc3 (c := c) (v := v) (δ := δ) hg) (loc2 hg) (F3_eq hg) s2.1
  exact ⟨s3.1, s3.2.trans (s2.2.trans s1.2)⟩

theorem memLp_step (hδ : 0 ≤ δ) (hu : Loc a u) (hg : Loc a g) (hu0 : ∀ U ≤ a, u U = 0) (h : ∀ U, u U + δ * V (jk c v) a u U = g U)
    (h2 : MemLp g 2) : MemLp u 2 := by
  have hg2 := h2.integrable_sq
  have hk := fun n : ℕ => contraction hδ hu hg h (B := n) hg2.integrableOn
  have h3 : IntegrableOn (fun U => u U ^ 2) (Ioi a) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (∫ U, g U ^ 2) a (fun n : ℕ => (hk n).1) tendsto_natCast_atTop_atTop ?_
    filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
    rw [intervalIntegral.integral_of_le (Nat.ceil_le.1 hn)]
    simp only [norm_pow, Real.norm_eq_abs, sq_abs]
    exact (hk n).2.trans (setIntegral_le_integral hg2 (Eventually.of_forall fun U => sq_nonneg _))
  refine (memLp_two_iff_integrable_sq hu.meas.aestronglyMeasurable).2 ((integrableOn_iff_integrable_of_support_subset fun U hU => ?_).1 h3)
  by_contra hc
  exact hU (by simp [hu0 U (not_lt.1 hc)])

theorem exists_L2 (h2 : MemLp g 2) : ∃ A : L2, A =ᵐ[volume] fun U => (g U : ℂ) := ⟨h2.ofReal.toLp _, h2.ofReal.coeFn_toLp⟩

/-- The flattening operator has the symbol `(ζ/(δ + ζ))³`. -/
theorem isMul_F3 (ha : 0 ≤ a) (hδ : 0 < δ) (hg : Loc a g) (hg0 : ∀ U ≤ a, g U = 0) (h2 : MemLp g 2) :
    IsMul (flat δ (wall c v)) g (F3 c v a δ g) := by
  have l1 := loc1 (c := c) (v := v) (δ := δ) hg
  have l2 := loc2 (c := c) (v := v) (δ := δ) hg
  have l3 := loc3 (c := c) (v := v) (δ := δ) hg
  have z1 : ∀ U ≤ a, F1 c v a δ g U = 0 := fun U h => S_of_le h (hg0 U h)
  have z2 : ∀ U ≤ a, F2 c v a δ g U = 0 := fun U h => S_of_le h (hg0 U h)
  have z3 : ∀ U ≤ a, F3 c v a δ g U = 0 := fun U h => S_of_le h (hg0 U h)
  have m1 := memLp_step hδ.le l1 hg z1 (F1_eq hg) h2
  have m2 := memLp_step hδ.le l2 l1 z2 (F2_eq hg) m1
  have m3 := memLp_step hδ.le l3 l2 z3 (F3_eq hg) m2
  obtain ⟨A0, h0⟩ := exists_L2 h2
  obtain ⟨A1, h1⟩ := exists_L2 m1
  obtain ⟨A2, h2'⟩ := exists_L2 m2
  obtain ⟨A3, h3⟩ := exists_L2 m3
  have e1 := mult_step ha hδ l1.meas z1 m1 hg.meas hg0 h2 (F1_eq hg) h1 h0
  have e2 := mult_step ha hδ l2.meas z2 m2 l1.meas z1 m1 (F2_eq hg) h2' h1
  have e3 := mult_step ha hδ l3.meas z3 m3 l2.meas z2 m2 (F3_eq hg) h3 h2'
  refine ⟨A0, A3, h0, h3, ?_⟩
  filter_upwards [e1, e2, e3] with ξ e1 e2 e3
  rw [e3, e2, e1, flat]
  ring

/-- Causality. -/
theorem F3_congr {g' : ℝ → ℝ} {B : ℝ} (h : ∀ U ≤ B, g U = g' U) {U : ℝ} (hU : U ≤ B) : F3 c v a δ g U = F3 c v a δ g' U := by
  have key : ∀ n : ℕ, ∀ U ≤ B, (V (jk c v) a)^[n] g U = (V (jk c v) a)^[n] g' U := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      intro U hU
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      rw [ih y (hy.2.trans hU)]
  exact tsum_congr fun n => by rw [key n U hU]

/-- Plancherel's formula for a multiplier and its adjoint. -/
theorem adjoint_mul {m : ℝ → ℂ} {g u ψ φ : ℝ → ℝ} (h : IsMul m g u) (h' : IsMul (fun ξ => starRingEnd ℂ (m ξ)) ψ φ) :
    ∫ U, u U * ψ U = ∫ U, g U * φ U := by
  obtain ⟨G, W, hG, hW, h1⟩ := h
  obtain ⟨Ψ, Φ, hΨ, hΦ, h2⟩ := h'
  have e : inner ℂ W Ψ = inner ℂ G Φ := by
    rw [← Lp.inner_fourier_eq W Ψ, ← Lp.inner_fourier_eq G Φ, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with ξ h1 h2
    rw [h1, h2]
    simp only [RCLike.inner_apply, map_mul]
    ring
  rw [L2.inner_def, L2.inner_def] at e
  have e1 : ∫ U, inner ℂ (W U) (Ψ U) = ∫ U, ((u U * ψ U : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hW, hΨ] with U h1 h2
    rw [h1, h2]
    simp [mul_comm]
  have e2 : ∫ U, inner ℂ (G U) (Φ U) = ∫ U, ((g U * φ U : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hG, hΦ] with U h1 h2
    rw [h1, h2]
    simp [mul_comm]
  rw [e1, e2, integral_complex_ofReal, integral_complex_ofReal] at e
  exact_mod_cast e

end HalfStrip.FreeTail.Flat
