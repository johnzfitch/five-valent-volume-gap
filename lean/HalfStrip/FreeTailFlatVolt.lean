/-
Causal convolution operators on a half-line: `V g(U) = ∫_{a < y ≤ U} κ(U - y) g(y) dy` with `|κ| ≤ 1`, the bounds of its powers, and the power series
`∑ Aₙ Vⁿ g` for `|Aₙ| ≤ Dⁿ`.
-/
import HalfStrip.FreeTailFlatBessel

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology
open scoped Interval

/-- The causal convolution with the kernel `κ` from `a`. -/
noncomputable def V (κ : ℝ → ℝ) (a : ℝ) (g : ℝ → ℝ) (U : ℝ) : ℝ := ∫ y in Ioc a U, κ (U - y) * g y

/-- Measurable functions that are integrable on `(a, B]` for all `B`. -/
structure Loc (a : ℝ) (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  int : ∀ B, IntegrableOn g (Ioc a B)

variable {κ : ℝ → ℝ} {a : ℝ} {g : ℝ → ℝ}

theorem V_of_le {U : ℝ} (h : U ≤ a) : V κ a g U = 0 := by
  simp [V, Ioc_eq_empty (not_lt.2 h)]

theorem Loc.integrand (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (U B : ℝ) : IntegrableOn (fun y => κ (U - y) * g y) (Ioc a B) :=
  (hg.int B).bdd_mul (c := 1) (hκ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (Eventually.of_forall fun _ => h1 _)

theorem abs_V_le (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (U : ℝ) : |V κ a g U| ≤ ∫ y in Ioc a U, |g y| := by
  rw [V, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg.int U).abs (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h1 _)

theorem measurable_V (hκ : Continuous κ) (hg : Measurable g) : Measurable (V κ a g) := by
  have e : V κ a g = fun U => ∫ y, {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ p.1}.indicator (fun p => κ (p.1 - p.2) * g p.2) (U, y) := by
    funext U
    rw [V, ← integral_indicator measurableSet_Ioc]
    rfl
  rw [e]
  have hs : MeasurableSet {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd measurable_fst)
  have := hκ.measurable
  exact ((by fun_prop : Measurable fun p : ℝ × ℝ => κ (p.1 - p.2) * g p.2).indicator hs).stronglyMeasurable.integral_prod_right'.measurable

theorem mono_absInt (hg : Loc a g) {U B : ℝ} (h : U ≤ B) : ∫ y in Ioc a U, |g y| ≤ ∫ y in Ioc a B, |g y| :=
  setIntegral_mono_set (hg.int B).abs (Eventually.of_forall fun _ => abs_nonneg _) (Ioc_subset_Ioc_right h).eventuallyLE

theorem integrableOn_of_bound {f : ℝ → ℝ} (hf : Measurable f) {B C : ℝ} (h : ∀ x ∈ Ioc a B, |f x| ≤ C) : IntegrableOn f (Ioc a B) :=
  IntegrableOn.of_bound (by simp) hf.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall h))

theorem Loc.V (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) : Loc a (V κ a g) :=
  ⟨measurable_V hκ hg.meas, fun _ => integrableOn_of_bound (measurable_V hκ hg.meas) fun _ hx => (abs_V_le h1 hg _).trans (mono_absInt hg hx.2)⟩

theorem Loc.iter (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (n : ℕ) : Loc a ((Flat.V κ a)^[n] g) := by
  induction n with
  | zero => exact hg
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.V hκ h1

/-- The integral of `(U - a)ⁿ/n!`. -/
theorem integral_pow_fact {B : ℝ} (h : a ≤ B) (n : ℕ) : ∫ y in Ioc a B, (y - a) ^ n / n.factorial = (B - a) ^ (n + 1) / (n + 1).factorial := by
  rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun x => x ^ n), integral_pow]
  rw [sub_self, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ]
  push_cast
  field_simp

theorem int_iter_le (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (n : ℕ) {B : ℝ} (h : a ≤ B) :
    ∫ y in Ioc a B, |(V κ a)^[n] g y| ≤ (∫ y in Ioc a B, |g y|) * ((B - a) ^ n / n.factorial) := by
  induction n generalizing B with
  | zero => simp
  | succ n ih =>
    rw [← integral_pow_fact h, ← integral_const_mul]
    refine setIntegral_mono_on ((hg.iter hκ h1 _).int B).abs ((by fun_prop : Continuous _).integrableOn_Ioc) measurableSet_Ioc fun y hy => ?_
    rw [Function.iterate_succ_apply']
    refine (abs_V_le h1 (hg.iter hκ h1 n) y).trans ((ih hy.1.le).trans ?_)
    exact mul_le_mul_of_nonneg_right (mono_absInt hg hy.2) (div_nonneg (pow_nonneg (sub_nonneg.2 hy.1.le) _) (Nat.cast_nonneg _))

theorem iter_succ_le (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (n : ℕ) {U B : ℝ} (hB : a ≤ B) (h : U ≤ B) :
    |(V κ a)^[n + 1] g U| ≤ (∫ y in Ioc a B, |g y|) * ((B - a) ^ n / n.factorial) := by
  rw [Function.iterate_succ_apply']
  exact ((abs_V_le h1 (hg.iter hκ h1 n) U).trans (mono_absInt (hg.iter hκ h1 n) h)).trans (int_iter_le hκ h1 hg n hB)

/-- The power series `∑ Aₙ Vⁿ g`. -/
noncomputable def S (κ : ℝ → ℝ) (a : ℝ) (A : ℕ → ℝ) (g : ℝ → ℝ) (U : ℝ) : ℝ := ∑' n, A n * (V κ a)^[n] g U

theorem summable_bd (D X L : ℝ) : Summable fun n : ℕ => D ^ (n + 1) * (X * (L ^ n / n.factorial)) := by
  have := (Real.summable_pow_div_factorial (D * L)).mul_left (D * X)
  refine this.congr fun n => ?_
  rw [mul_pow, pow_succ]
  ring

variable {A : ℕ → ℝ} {D : ℝ}

theorem term_le (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (hA : ∀ n, |A n| ≤ D ^ n) (n : ℕ) {U B : ℝ} (hB : a ≤ B) (h : U ≤ B) :
    |A (n + 1) * (V κ a)^[n + 1] g U| ≤ D ^ (n + 1) * ((∫ y in Ioc a B, |g y|) * ((B - a) ^ n / n.factorial)) := by
  rw [abs_mul]
  exact mul_le_mul (hA _) (iter_succ_le hκ h1 hg n hB h) (abs_nonneg _) ((abs_nonneg _).trans (hA _))

theorem summable_S (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (hA : ∀ n, |A n| ≤ D ^ n) (U : ℝ) :
    Summable fun n => A n * (V κ a)^[n] g U := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_norm_bounded (summable_bd D (∫ y in Ioc a (max a U), |g y|) (max a U - a)) fun n =>
    term_le hκ h1 hg hA n (le_max_left _ _) (le_max_right _ _)

theorem S_eq (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (hA : ∀ n, |A n| ≤ D ^ n) (U : ℝ) :
    S κ a A g U = A 0 * g U + ∑' n, A (n + 1) * (V κ a)^[n + 1] g U := by
  rw [S, (summable_S hκ h1 hg hA U).tsum_eq_zero_add]
  rfl

theorem S_sub_le (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (hA : ∀ n, |A n| ≤ D ^ n) {U B : ℝ} (hB : a ≤ B) (h : U ≤ B) :
    |S κ a A g U - A 0 * g U| ≤ ∑' n : ℕ, D ^ (n + 1) * ((∫ y in Ioc a B, |g y|) * ((B - a) ^ n / n.factorial)) := by
  rw [S_eq hκ h1 hg hA, add_sub_cancel_left]
  exact tsum_of_norm_bounded (f := fun n => A (n + 1) * (V κ a)^[n + 1] g U) (summable_bd D (∫ y in Ioc a B, |g y|) (B - a)).hasSum fun n => term_le hκ h1 hg hA n hB h

theorem S_of_le {U : ℝ} (h : U ≤ a) (hg : g U = 0) : S κ a A g U = 0 := by
  refine (tsum_congr fun n => ?_).trans tsum_zero
  cases n with
  | zero => simp [hg]
  | succ n => rw [Function.iterate_succ_apply', V_of_le h, mul_zero]

theorem Loc.S (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (hA : ∀ n, |A n| ≤ D ^ n) : Loc a (S κ a A g) := by
  have hm : Measurable (Flat.S κ a A g) := Measurable.tsum fun n => (hg.iter hκ h1 n).meas.const_mul _
  refine ⟨hm, fun B => ?_⟩
  have h := integrableOn_of_bound (a := a) (hm.sub (hg.meas.const_mul (A 0))) (B := B) fun x hx =>
    S_sub_le hκ h1 hg hA (hx.1.le.trans hx.2) hx.2
  refine (h.add ((hg.int B).const_mul (A 0))).congr (Eventually.of_forall fun x => ?_)
  simp

/-- The operator commutes with the series. -/
theorem hasSum_V_S (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (hA : ∀ n, |A n| ≤ D ^ n) (U : ℝ) :
    HasSum (fun n => A n * (V κ a)^[n + 1] g U) (V κ a (S κ a A g) U) := by
  rcases le_or_gt U a with h | h
  · simp only [Function.iterate_succ_apply', V_of_le h, mul_zero]
    exact hasSum_zero
  have hD : ∀ n, 0 ≤ D ^ n := fun n => (abs_nonneg _).trans (hA n)
  have key := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioc a U)) (F := fun n y => κ (U - y) * (A n * (V κ a)^[n] g y))
    (fun n => ?_) ?_
  · convert key using 1
    · funext n
      rw [Function.iterate_succ_apply', V, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      ring
    · rw [V]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [S, tsum_mul_left]
  · have := ((hg.iter hκ h1 n).integrand hκ h1 U U).const_mul (A n)
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only
    ring
  · have hs := (Real.summable_pow_div_factorial (D * (U - a))).mul_left (∫ y in Ioc a U, |g y|)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hs
    calc ∫ y in Ioc a U, ‖κ (U - y) * (A n * (V κ a)^[n] g y)‖ ≤ ∫ y in Ioc a U, D ^ n * |(V κ a)^[n] g y| := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (((hg.iter hκ h1 n).int U).abs.const_mul _)
            (Eventually.of_forall fun y => ?_)
          simp only [Real.norm_eq_abs, abs_mul]
          exact (mul_le_of_le_one_left (by positivity) (h1 _)).trans (mul_le_mul_of_nonneg_right (hA n) (abs_nonneg _))
      _ ≤ D ^ n * ((∫ y in Ioc a U, |g y|) * ((U - a) ^ n / n.factorial)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (int_iter_le hκ h1 hg n h.le) (hD n)
      _ = _ := by rw [mul_pow]; ring

/-- `(1 + δ V) ∑ Aₙ Vⁿ g = ∑ A'ₙ Vⁿ g`. -/
theorem S_add_V (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) (hA : ∀ n, |A n| ≤ D ^ n) {A' : ℕ → ℝ} {δ : ℝ}
    (h0 : A' 0 = A 0) (hs : ∀ n, A' (n + 1) = A (n + 1) + δ * A n) (U : ℝ) :
    S κ a A g U + δ * V κ a (S κ a A g) U = S κ a A' g U := by
  have e1 := (summable_nat_add_iff 1).2 (summable_S hκ h1 hg hA U)
  have e2 := (hasSum_V_S hκ h1 hg hA U).mul_left δ
  have e3 := e1.hasSum.add e2
  have e4 : HasSum (fun n => A' (n + 1) * (V κ a)^[n + 1] g U) (∑' n, A (n + 1) * (V κ a)^[n + 1] g U + δ * V κ a (S κ a A g) U) := by
    refine e3.congr_fun fun n => ?_
    simp only [hs]
    ring
  have e5 := (hasSum_nat_add_iff (f := fun n => A' n * (V κ a)^[n] g U) 1).1 e4
  rw [S_eq hκ h1 hg hA, S, e5.tsum_eq]
  simp [h0]
  ring

end HalfStrip.FreeTail.Flat
