/-
Tools for the density at infinity: weak limits in a closed graph, and bounded operators on `H`: the multiplication by a bounded function and
the integral operators that act at fixed `s` in the variable `t` (Schur's test).
-/
import HalfStrip.LocalOp
import HalfStrip.LocalSchur
import Mathlib.Analysis.InnerProductSpace.Dual

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal

/-- The measure of the `t`-interval. -/
noncomputable abbrev nu : Measure ℝ := volume.restrict (Ioo 0 Real.pi)

/-- The measure of the strip. -/
noncomputable abbrev mu : Measure (ℝ × ℝ) := volume.restrict strip

theorem mu_eq : mu = (volume.restrict (Ioi 0)).prod nu := by rw [Measure.prod_restrict]; rfl

theorem ae_mem_strip : ∀ᵐ p ∂mu, p ∈ strip := ae_restrict_mem measurableSet_strip

/-- A closed subspace contains the weak limits of its sequences. -/
theorem mem_of_weak {K : Submodule ℝ (H × H)} (hK : IsClosed (K : Set (H × H))) {p : ℕ → H × H} {q : H × H}
    (hp : ∀ᶠ k in atTop, p k ∈ K) (h1 : ∀ u : H, Tendsto (fun k => inner ℝ u (p k).1) atTop (𝓝 (inner ℝ u q.1)))
    (h2 : ∀ u : H, Tendsto (fun k => inner ℝ u (p k).2) atTop (𝓝 (inner ℝ u q.2))) : q ∈ K := by
  by_contra hq
  obtain ⟨f, a, hf, ha⟩ := geometric_hahn_banach_closed_point K.convex hK hq
  let f1 := (InnerProductSpace.toDual ℝ H).symm (f.comp (ContinuousLinearMap.inl ℝ H H))
  let f2 := (InnerProductSpace.toDual ℝ H).symm (f.comp (ContinuousLinearMap.inr ℝ H H))
  have e : ∀ x : H × H, f x = inner ℝ f1 x.1 + inner ℝ f2 x.2 := fun x => by
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    rw [← map_add]; simp
  have hl : Tendsto (fun k => f (p k)) atTop (𝓝 (f q)) := by
    simp_rw [e]; exact (h1 f1).add (h2 f2)
  have := le_of_tendsto hl (hp.mono fun k hk => (hf _ hk).le)
  linarith

theorem inner_eq (u v : H) : inner ℝ u v = ∫ p, u p * v p ∂mu := by
  rw [L2.inner_def]
  exact integral_congr_ae (.of_forall fun p => by simp [mul_comm])

/-- The multiplication by a bounded function. -/
theorem exists_mul {a : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (ha : AEStronglyMeasurable a mu) (hb : ∀ᵐ p ∂mu, |a p| ≤ C) :
    ∃ M : H →L[ℝ] H, (∀ u : H, M u =ᵐ[mu] fun p => a p * u p) ∧ ‖M‖ ≤ C := by
  refine exists_clm (fun h p => a p * h p) hC (fun h hh => ha.mul hh.aestronglyMeasurable) (fun h h' _ _ => .of_forall fun p => mul_add _ _ _)
    (fun x h _ => .of_forall fun p => mul_left_comm _ _ _) (fun h h' hh => hh.mono fun p hp => by simp only [hp]) fun h hh => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (hb.mono fun p hp => ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [← sq_abs]; gcongr

/-- Cauchy-Schwarz with a kernel. -/
theorem sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {k f : α → ℝ≥0∞} (hk : AEMeasurable k ν)
    (hf : AEMeasurable f ν) : (∫⁻ x, k x * f x ∂ν) ^ 2 ≤ (∫⁻ x, k x ∂ν) * ∫⁻ x, k x * f x ^ 2 ∂ν := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two (f := fun x => k x ^ (1 / 2 : ℝ))
    (g := fun x => k x ^ (1 / 2 : ℝ) * f x) (hk.pow_const _) ((hk.pow_const _).mul hf)
  have e2 : ∀ x, (k x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = k x := fun x => by rw [← ENNReal.rpow_mul]; norm_num
  have e1 : ∀ x, ((fun x => k x ^ (1 / 2 : ℝ)) * fun x => k x ^ (1 / 2 : ℝ) * f x) x = k x * f x := fun x => by
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have e3 : ∀ x, (k x ^ (1 / 2 : ℝ) * f x) ^ (2 : ℝ) = k x * f x ^ 2 := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
  simp only [e1, e2, e3] at h1
  calc (∫⁻ x, k x * f x ∂ν) ^ 2 ≤ ((∫⁻ x, k x ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ x, k x * f x ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
      rw [← ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

section Fibre

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {ρ : Measure α} {τ : Measure β} [SFinite ρ] [SFinite τ]

omit [SFinite ρ] in
theorem fib_congr {h h' : α × β → ℝ} (hh : h =ᵐ[ρ.prod τ] h') :
    ∀ᵐ p ∂ρ.prod τ, ∀ᵐ y ∂τ, h (p.1, y) = h' (p.1, y) :=
  Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hh)

/-- Schur's test at fixed first variable. -/
theorem fib_bound {k : (α × β) × β → ℝ} (hk : Measurable k) {A B : ℝ≥0∞}
    (h1 : ∀ᵐ p ∂ρ.prod τ, ∫⁻ y, ENNReal.ofReal |k (p, y)| ∂τ ≤ A)
    (h2 : ∀ᵐ x ∂ρ, ∀ᵐ y ∂τ, ∫⁻ t, ENNReal.ofReal |k ((x, t), y)| ∂τ ≤ B) {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, (∫⁻ y, ENNReal.ofReal |k (p, y)| * f (p.1, y) ∂τ) ^ 2 ∂ρ.prod τ ≤ A * B * ∫⁻ p, f p ^ 2 ∂ρ.prod τ := by
  have m1 : Measurable fun x : (α × β) × β => ENNReal.ofReal |k x| := by fun_prop
  calc _ ≤ ∫⁻ p, A * ∫⁻ y, ENNReal.ofReal |k (p, y)| * f (p.1, y) ^ 2 ∂τ ∂ρ.prod τ := by
        refine lintegral_mono_ae (h1.mono fun p hp => ?_)
        refine (sq_lintegral_mul_le (by fun_prop) (by fun_prop)).trans ?_
        gcongr
    _ = A * ∫⁻ p, ∫⁻ y, ENNReal.ofReal |k (p, y)| * f (p.1, y) ^ 2 ∂τ ∂ρ.prod τ := lintegral_const_mul _ (by fun_prop)
    _ ≤ A * (B * ∫⁻ p, f p ^ 2 ∂ρ.prod τ) := by
        gcongr
        rw [lintegral_prod _ (by fun_prop), lintegral_prod _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_mono_ae (h2.mono fun x hx => ?_)
        rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_mono_ae (hx.mono fun y hy => ?_)
        change ∫⁻ t, ENNReal.ofReal |k ((x, t), y)| * f (x, y) ^ 2 ∂τ ≤ _
        rw [lintegral_mul_const _ (by fun_prop)]
        gcongr
    _ = _ := (mul_assoc _ _ _).symm

/-- The integral operator with the kernel `k`, at fixed first variable, is bounded if both integrals of `|k|` are bounded. -/
theorem exists_fib {k : (α × β) × β → ℝ} (hk : Measurable k) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∀ᵐ p ∂ρ.prod τ, ∫⁻ y, ENNReal.ofReal |k (p, y)| ∂τ ≤ ENNReal.ofReal A)
    (h2 : ∀ᵐ x ∂ρ, ∀ᵐ y ∂τ, ∫⁻ t, ENNReal.ofReal |k ((x, t), y)| ∂τ ≤ ENNReal.ofReal B) :
    ∃ T : Lp ℝ 2 (ρ.prod τ) →L[ℝ] Lp ℝ 2 (ρ.prod τ),
      (∀ u : Lp ℝ 2 (ρ.prod τ), T u =ᵐ[ρ.prod τ] fun p => ∫ y, k (p, y) * u (p.1, y) ∂τ) ∧ ‖T‖ ≤ √(A * B) := by
  have key : ∀ h : α × β → ℝ, MemLp h 2 (ρ.prod τ) → ∃ h', Measurable h' ∧ h =ᵐ[ρ.prod τ] h' ∧
      ∫⁻ p, (∫⁻ y, ENNReal.ofReal |k (p, y)| * ENNReal.ofReal |h' (p.1, y)| ∂τ) ^ 2 ∂ρ.prod τ ≤
        ENNReal.ofReal (√(A * B) ^ 2) * ∫⁻ p, ENNReal.ofReal (h p ^ 2) ∂ρ.prod τ := fun h hh => by
    refine ⟨hh.aestronglyMeasurable.mk h, hh.aestronglyMeasurable.measurable_mk, hh.aestronglyMeasurable.ae_eq_mk, ?_⟩
    have hm := hh.aestronglyMeasurable.measurable_mk
    refine (fib_bound hk h1 h2 (f := fun p => ENNReal.ofReal |hh.aestronglyMeasurable.mk h p|) (by fun_prop)).trans_eq ?_
    rw [Real.sq_sqrt (by positivity), ENNReal.ofReal_mul hA]
    congr 1
    refine lintegral_congr_ae (hh.aestronglyMeasurable.ae_eq_mk.mono fun p hp => ?_)
    simp only
    rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← hp]
  have hint : ∀ h : α × β → ℝ, MemLp h 2 (ρ.prod τ) → ∀ᵐ p ∂ρ.prod τ, Integrable (fun y => k (p, y) * h (p.1, y)) τ := fun h hh => by
    obtain ⟨h', m, e, b⟩ := key h hh
    have hfin : ∫⁻ p, (∫⁻ y, ENNReal.ofReal |k (p, y)| * ENNReal.ofReal |h' (p.1, y)| ∂τ) ^ 2 ∂ρ.prod τ ≠ ⊤ := by
      refine (b.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)).ne
      rw [← eLpNorm_two_sq hh.aestronglyMeasurable]; exact ENNReal.pow_lt_top hh.eLpNorm_lt_top
    filter_upwards [ae_lt_top (by fun_prop) hfin, fib_congr e] with p hp he
    have : Integrable (fun y => k (p, y) * h' (p.1, y)) τ := by
      refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      simp only [norm_mul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
      exact lt_top_iff_ne_top.2 fun h0 => by simp [h0] at hp
    exact this.congr (he.mono fun y hy => by simp only [hy])
  refine exists_clm (fun h p => ∫ y, k (p, y) * h (p.1, y) ∂τ) (Real.sqrt_nonneg _) (fun h hh => ?_) (fun h h' hh hh' => ?_)
    (fun a h _ => .of_forall fun p => ?_) (fun h h' hh => ?_) (fun h hh => ?_)
  · obtain ⟨h', m, e, -⟩ := key h hh
    have h3 : StronglyMeasurable fun p => ∫ y, k (p, y) * h' (p.1, y) ∂τ := by
      refine StronglyMeasurable.integral_prod_right (f := fun p y => k (p, y) * h' (p.1, y)) ?_
      exact (show Measurable fun x : (α × β) × β => k x * h' (x.1.1, x.2) by fun_prop).stronglyMeasurable
    refine h3.aestronglyMeasurable.congr ((fib_congr e).mono fun p hp => ?_)
    exact integral_congr_ae (hp.mono fun y hy => by simp only [hy])
  · filter_upwards [hint h hh, hint h' hh'] with p h3 h4
    rw [← integral_add h3 h4]; simp only [mul_add]
  · simp only
    rw [← integral_const_mul]; simp only [mul_left_comm]
  · exact (fib_congr hh).mono fun p hp => integral_congr_ae (hp.mono fun y hy => by simp only [hy])
  · obtain ⟨h', m, e, b⟩ := key h hh
    refine le_trans (lintegral_mono_ae ((fib_congr e).mono fun p hp => ?_)) b
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _)]
    gcongr
    have := enorm_integral_le_lintegral_enorm (μ := τ) fun y => k (p, y) * h (p.1, y)
    simp only [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)] at this
    exact this.trans_eq (lintegral_congr_ae (hp.mono fun y hy => by simp only [hy]))

end Fibre

end HalfStrip.Tail
