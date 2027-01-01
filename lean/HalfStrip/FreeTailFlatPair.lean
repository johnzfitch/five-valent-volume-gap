/-
The operator `J` on functions of `(U, v)`: it maps a pair `(f, k)` with `4 f_{Uv} - U v f + λ f = k` to such a pair.
-/
import HalfStrip.FreeTailFlatPrim

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology
open scoped Interval

variable {a c lam : ℝ} {f k : ℝ × ℝ → ℝ}

/-- The operator `J`, at fixed `v`. -/
noncomputable def JJ (c a : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := V (jk c p.2) a (fun y => f (y, p.2)) p.1

theorem JJ_iter (n : ℕ) (f : ℝ × ℝ → ℝ) (U v : ℝ) : (JJ c a)^[n] f (U, v) = (V (jk c v) a)^[n] (fun y => f (y, v)) U := by
  induction n generalizing U with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', JJ]
    simp only [ih]

/-- A pair that solves the equation, without the global norms. -/
structure PT (c lam a : ℝ) (f k : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn f (univ ×ˢ Icc (-c) c)
  meas : Measurable f
  meas' : Measurable k
  left : ∀ p : ℝ × ℝ, p.1 ≤ a → f p = 0 ∧ k p = 0
  int : ∀ B, IntegrableOn k (box a B c c)
  prim : ∀ U v, a ≤ U → v ∈ Icc (-c) c → f (U, v) = 1 / 4 * ∫ p in box a U c v, (k p + p.1 * p.2 * f p - lam * f p)

theorem measurable_JJ (hf : Measurable f) : Measurable (JJ c a f) := by
  have hj := (continuous_jk c).measurable
  have e : JJ c a f = fun p => ∫ y, {z : (ℝ × ℝ) × ℝ | a < z.2 ∧ z.2 ≤ z.1.1}.indicator (fun z => jk c z.1.2 (z.1.1 - z.2) * f (z.2, z.1.2)) (p, y) := by
    funext p
    rw [JJ, V, ← integral_indicator measurableSet_Ioc]
    rfl
  rw [e]
  have hs : MeasurableSet {z : (ℝ × ℝ) × ℝ | a < z.2 ∧ z.2 ≤ z.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd (by fun_prop))
  have h1 : Measurable fun z : (ℝ × ℝ) × ℝ => (z.1.2, z.1.1 - z.2) := by fun_prop
  have h2 : Measurable fun z : (ℝ × ℝ) × ℝ => (z.2, z.1.2) := by fun_prop
  exact (((hj.comp h1).mul (hf.comp h2)).indicator hs).stronglyMeasurable.integral_prod_right'.measurable

theorem restrict_box (a B c v : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (box a B c v) = (volume.restrict (Ioc a B)).prod (volume.restrict (Ioo (-c) v)) := by
  rw [Measure.prod_restrict, Measure.volume_eq_prod]

/-- Almost every slice of `k` is locally integrable. -/
theorem ae_loc (hm : Measurable k) (h : ∀ B, IntegrableOn k (box a B c c)) :
    ∀ᵐ v ∂volume.restrict (Ioo (-c) c), Loc a fun y => k (y, v) := by
  have h1 : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∀ n : ℕ, IntegrableOn (fun y => k (y, v)) (Ioc a n) := by
    rw [ae_all_iff]
    intro n
    have := h n
    rw [IntegrableOn, restrict_box] at this
    exact this.prod_left_ae
  filter_upwards [h1] with v hv
  refine ⟨hm.comp (by fun_prop), fun B => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge B
  exact (hv n).mono_set (Ioc_subset_Ioc_right hn)

theorem ae_box {Q : ℝ → Prop} {v : ℝ} (hv : v ≤ c) (h : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), Q v) (B : ℝ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict (box a B c v), Q p.2 := by
  rw [restrict_box]
  exact Measure.quasiMeasurePreserving_snd.ae (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hv) le_rfl) h)

theorem PT.locf (h : PT c lam a f k) {v : ℝ} (hv : v ∈ Icc (-c) c) : Loc a fun y => f (y, v) := by
  refine ⟨h.meas.comp (by fun_prop), fun B => ?_⟩
  have h1 : ContinuousOn (fun y => f (y, v)) (Icc a B) := h.cont.comp (by fun_prop) fun y _ => ⟨mem_univ _, hv⟩
  exact h1.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem box_subset (a U c : ℝ) {v : ℝ} (hv : v ≤ c) : box a U c v ⊆ Icc a U ×ˢ Icc (-c) c :=
  prod_mono Ioc_subset_Icc_self fun _ hx => ⟨hx.1.le, hx.2.le.trans hv⟩

theorem integrableOn_box {F : ℝ × ℝ → ℝ} (h : ContinuousOn F (univ ×ˢ Icc (-c) c)) (U : ℝ) {v : ℝ} (hv : v ≤ c) : IntegrableOn F (box a U c v) :=
  ((h.mono (prod_mono_left (subset_univ _))).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (box_subset a U c hv)

/-- The right side of the equation. -/
def rhs (lam : ℝ) (f k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := k p + p.1 * p.2 * f p - lam * f p

theorem integrable_rhs (hf : ContinuousOn f (univ ×ˢ Icc (-c) c)) (hk : ∀ B, IntegrableOn k (box a B c c)) (U : ℝ) {v : ℝ} (hv : v ≤ c) :
    IntegrableOn (rhs lam f k) (box a U c v) := by
  have h1 := (hk U).mono_set (prod_mono_right (Ioo_subset_Ioo_right hv))
  have h2 : ContinuousOn (fun p : ℝ × ℝ => p.1 * p.2 * f p) (univ ×ˢ Icc (-c) c) := (by fun_prop : Continuous _).continuousOn.mul hf
  exact (h1.add (integrableOn_box h2 U hv)).sub ((integrableOn_box hf U hv).const_mul lam)

/-- `J` is bounded on the box, with the bound for its powers. -/
theorem iter_box (hm : Measurable k) (h : ∀ B, IntegrableOn k (box a B c c)) (n : ℕ) {B : ℝ} (hB : a ≤ B) :
    IntegrableOn ((JJ c a)^[n] k) (box a B c c) ∧
      ∫ p in box a B c c, |(JJ c a)^[n] k p| ≤ (B - a) ^ n / n.factorial * ∫ p in box a B c c, |k p| := by
  have hms : ∀ n, Measurable ((JJ c a)^[n] k) := fun n => by
    induction n with
    | zero => exact hm
    | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_JJ ih
  have hk : Integrable k ((volume.restrict (Ioc a B)).prod (volume.restrict (Ioo (-c) c))) := by
    rw [← restrict_box]
    exact h B
  have hX := hk.integral_norm_prod_right
  have hs : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), IntegrableOn (fun y => (JJ c a)^[n] k (y, v)) (Ioc a B) ∧
      ∫ y in Ioc a B, |(JJ c a)^[n] k (y, v)| ≤ (B - a) ^ n / n.factorial * ∫ y in Ioc a B, |k (y, v)| := by
    filter_upwards [ae_loc hm h] with v hv
    simp only [JJ_iter]
    refine ⟨(hv.iter (continuous_jk_right c v) (abs_jk_le c v) n).int B, ?_⟩
    rw [mul_comm]
    exact int_iter_le (continuous_jk_right c v) (abs_jk_le c v) hv n hB
  have hi : Integrable ((JJ c a)^[n] k) ((volume.restrict (Ioc a B)).prod (volume.restrict (Ioo (-c) c))) := by
    rw [integrable_prod_iff' (hms n).aestronglyMeasurable]
    refine ⟨hs.mono fun v h => h.1, (hX.const_mul ((B - a) ^ n / n.factorial)).mono' ?_ (hs.mono fun v h => ?_)⟩
    · exact (hms n).norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact h.2
  refine ⟨by rw [IntegrableOn, restrict_box]; exact hi, ?_⟩
  rw [restrict_box, integral_prod_symm _ hi.abs, integral_prod_symm _ hk.abs, ← integral_const_mul]
  exact integral_mono_ae hi.abs.integral_prod_right (hk.abs.integral_prod_right.const_mul _) (hs.mono fun v h => h.2)

theorem JJ_cont (h : PT c lam a f k) (hc : 0 < c) : ContinuousOn (JJ c a f) (univ ×ˢ Icc (-c) c) := by
  have hcc : -c ≤ c := by linarith
  set g : ℝ × ℝ → ℝ := fun p => f (p.1, projIcc (-c) c hcc p.2)
  have hg : Continuous g := h.cont.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, (projIcc (-c) c hcc p.2).2⟩
  have hj := continuous_jk c
  have h1 : Continuous fun p : ℝ × ℝ => ∫ y in a..p.1, jk c p.2 (p.1 - y) * g (y, p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (p : ℝ × ℝ) y => jk c p.2 (p.1 - y) * g (y, p.2))
      (by fun_prop) continuous_fst
  refine h1.continuousOn.congr fun p hp => ?_
  have e : ∀ y, g (y, p.2) = f (y, p.2) := fun y => by simp only [g]; rw [projIcc_of_mem hcc hp.2]
  simp only [e]
  rcases le_total a p.1 with h2 | h2
  · rw [intervalIntegral.integral_of_le h2]
    rfl
  · rw [JJ, V_of_le h2, intervalIntegral.integral_of_ge h2, setIntegral_congr_fun measurableSet_Ioc (g := fun _ => 0)]
    · simp
    · intro y hy
      simp only
      rw [(h.left (y, p.2) hy.2).1, mul_zero]

end HalfStrip.FreeTail.Flat
