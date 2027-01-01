/-
The operator `J` and the equation `4 f_{Uv} = m` in integrated form: for a double primitive `P m` of `m`,
`J (P m) = P (J m + (v/4) J₁ (P m))`, where `J₁` has the kernel `x j(x, v)`.
-/
import HalfStrip.FreeTailFlatVolt

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology
open scoped Interval

variable {a c : ℝ}

/-- Fubini for a bounded kernel. -/
theorem swap_bdd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {S : Set α} {T : Set β}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hμ : μ S ≠ ⊤) {h : β → ℝ} (hh : IntegrableOn h T ν) {G : α × β → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ p ∈ S, ∀ q ∈ T, |G (p, q)| ≤ C) :
    ∫ p in S, ∫ q in T, G (p, q) * h q ∂ν ∂μ = ∫ q in T, (∫ p in S, G (p, q) ∂μ) * h q ∂ν := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  have hi : Integrable (Function.uncurry fun p q => G (p, q) * h q) ((μ.restrict S).prod (ν.restrict T)) := by
    refine Integrable.bdd_mul (c := C) (hh.comp_snd (μ.restrict S)) hG.aestronglyMeasurable ?_
    rw [Measure.prod_restrict]
    exact (ae_restrict_iff' (hS.prod hT)).2 (Eventually.of_forall fun z hz => hC _ hz.1 _ hz.2)
  rw [integral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall fun q => integral_mul_const _ _)

theorem ms_and {α : Type*} [MeasurableSpace α] {f₁ f₂ g₁ g₂ : α → ℝ} (h1 : Measurable f₁) (h2 : Measurable f₂) (h3 : Measurable g₁)
    (h4 : Measurable g₂) : MeasurableSet {z | f₁ z ≤ f₂ z ∧ g₁ z < g₂ z} :=
  (measurableSet_le h1 h2).inter (measurableSet_lt h3 h4)

theorem tri {s U : ℝ} (hs : a < s) (θ : ℝ → ℝ) : ∫ y in Ioc a U, (if s ≤ y then θ y else 0) = if s ≤ U then ∫ y in s..U, θ y else 0 := by
  have e : ∀ y, (if s ≤ y then θ y else 0) = (Ici s).indicator θ y := fun y => by simp [indicator]
  simp_rw [e]
  rw [setIntegral_indicator measurableSet_Ici]
  split_ifs with h
  · rw [intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc]
    congr 2
    ext y
    simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.trans_le h.1, h.2⟩, h.1⟩⟩
  · rw [show Ioc a U ∩ Ici s = ∅ from ?_, setIntegral_empty]
    ext y
    simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 => h (h2.trans h1.2)

/-- The primitive of a kernel. -/
noncomputable def Pk (κ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ z in (0 : ℝ)..x, κ z

/-- The box. -/
abbrev box (a U c v : ℝ) : Set (ℝ × ℝ) := Ioc a U ×ˢ Ioo (-c) v

/-- The double primitive. -/
noncomputable def P2 (a c : ℝ) (m : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ q in box a p.1 c p.2, m q

theorem measurableSet_box (a U c v : ℝ) : MeasurableSet (box a U c v) := measurableSet_Ioc.prod measurableSet_Ioo

theorem volume_box (a U c v : ℝ) : volume (box a U c v) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (by simp)

theorem P2_eq {m : ℝ × ℝ → ℝ} {y U v v₀ : ℝ} (hy : y ≤ U) (hv : v ≤ v₀) :
    P2 a c m (y, v) = ∫ q in box a U c v₀, (if q.1 ≤ y ∧ q.2 < v then 1 else 0) * m q := by
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 ≤ y ∧ q.2 < v} :=
    (measurableSet_le measurable_fst measurable_const).inter (measurableSet_lt measurable_snd measurable_const)
  have e : ∀ q : ℝ × ℝ, (if q.1 ≤ y ∧ q.2 < v then (1 : ℝ) else 0) * m q = {q : ℝ × ℝ | q.1 ≤ y ∧ q.2 < v}.indicator m q := fun q => by
    simp [indicator]
  simp_rw [e]
  rw [setIntegral_indicator hm, P2]
  congr 2
  ext q
  simp only [mem_prod, mem_Ioc, mem_Ioo, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨⟨h1, h2.trans hy⟩, h3, h4.trans_le hv⟩, h2, h4⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
    exact ⟨⟨h1, h5⟩, h3, h6⟩

/-- A continuous kernel applied to a double primitive. -/
theorem V_P2 {κ : ℝ → ℝ} (hκ : Continuous κ) {m : ℝ × ℝ → ℝ} {U U' v v₀ : ℝ} (hm : IntegrableOn m (box a U c v₀)) (hU : U' ≤ U) (hv : v ≤ v₀) :
    V κ a (fun y => P2 a c m (y, v)) U' = ∫ q in box a U c v₀, (if q.1 ≤ U' ∧ q.2 < v then Pk κ (U' - q.1) else 0) * m q := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := U' - a)).exists_bound_of_continuousOn hκ.continuousOn
  have hκm := hκ.measurable
  have hs : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.2.1 ≤ z.1 ∧ z.2.2 < v} :=
    ms_and (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h := swap_bdd (μ := (volume : Measure ℝ)) (ν := (volume : Measure (ℝ × ℝ))) (S := Ioc a U') (T := box a U c v₀) measurableSet_Ioc (measurableSet_box _ _ _ _) (by simp) hm
    (G := fun z => if z.2.1 ≤ z.1 ∧ z.2.2 < v then κ (U' - z.1) else 0) (Measurable.ite hs (by fun_prop) measurable_const) (C := max C 0)
    (fun y hy q _ => by
      simp only
      split_ifs
      · exact (hC _ ⟨by linarith [hy.2], by linarith [hy.1]⟩).trans (le_max_left _ _)
      · simp)
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_) (h.trans (setIntegral_congr_fun (measurableSet_box _ _ _ _) fun q hq => ?_))
  · simp only
    rw [P2_eq (hy.2.trans hU) hv, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    split_ifs <;> ring
  · simp only
    congr 1
    by_cases h2 : q.2 < v
    · simp only [h2, and_true]
      rw [tri hq.1.1 (fun y => κ (U' - y)), intervalIntegral.integral_comp_sub_left (fun x => κ x), sub_self]
      rfl
    · simp [h2]

/-- The integral of a convolution. -/
theorem integral_V {κ : ℝ → ℝ} (hκ : Continuous κ) {h : ℝ → ℝ} {U : ℝ} (hh : IntegrableOn h (Ioc a U)) :
    ∫ x in Ioc a U, V κ a h x = ∫ y in Ioc a U, Pk κ (U - y) * h y := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := U - a)).exists_bound_of_continuousOn hκ.continuousOn
  have hκm := hκ.measurable
  have h1 := swap_bdd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) (S := Ioc a U) (T := Ioc a U) measurableSet_Ioc measurableSet_Ioc (by simp) hh
    (G := fun z => if z.2 ≤ z.1 then κ (z.1 - z.2) else 0) (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) measurable_const)
    (C := max C 0)
    (fun x hx y hy => by
      simp only
      split_ifs with h
      · exact (hC _ ⟨by linarith, by linarith [hy.1, hx.2]⟩).trans (le_max_left _ _)
      · simp)
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_) (h1.trans (setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_))
  · simp only [V]
    rw [show Ioc a x = Ioc a U ∩ Iic x by ext y; simp only [mem_Ioc, mem_inter_iff, mem_Iic]; grind [hx.2], ← setIntegral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [indicator, mem_Iic]
    split_ifs <;> simp
  · simp only
    rw [tri hy.1 (fun x => κ (x - y)), ite_eq_left hy.2, intervalIntegral.integral_comp_sub_right (fun x => κ x), sub_self]
    rfl

/-- The kernel `x j(x, v)`. -/
noncomputable def xj (c v x : ℝ) : ℝ := x * jk c v x

theorem continuous_xj (c : ℝ) : Continuous fun p : ℝ × ℝ => xj c p.1 p.2 := by
  have := continuous_jk c
  unfold xj
  fun_prop

theorem continuous_jk_right (c v : ℝ) : Continuous (jk c v) := by
  have := continuous_jk c
  fun_prop

theorem continuous_xj_right (c v : ℝ) : Continuous (xj c v) := by
  have := continuous_xj c
  fun_prop

theorem continuous_Pk_xj (c : ℝ) : Continuous fun p : ℝ × ℝ => Pk (xj c p.1) p.2 := by
  have h := continuous_xj c
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (p : ℝ × ℝ) z => xj c p.1 z) (by fun_prop) continuous_snd

/-- The kernel of the last term. -/
noncomputable def Gx (c : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if z.2.1 ≤ z.1.1 ∧ z.2.2 < z.1.2 then z.1.2 / 4 * Pk (xj c z.1.2) (z.1.1 - z.2.1) else 0

theorem measurable_gen {F : ℝ × ℝ → ℝ} (hF : Measurable F) : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
    if z.2.1 ≤ z.1.1 ∧ z.2.2 < z.1.2 then z.1.2 / 4 * F (z.1.2, z.1.1 - z.2.1) else 0 := by
  have hs : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.2.1 ≤ z.1.1 ∧ z.2.2 < z.1.2} := ms_and (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h1 : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) => (z.1.2, z.1.1 - z.2.1) := by fun_prop
  have h2 := hF.comp h1
  exact Measurable.ite hs (by fun_prop) measurable_const

theorem measurable_Gx (c : ℝ) : Measurable (Gx c) :=
  measurable_gen (F := fun p => Pk (xj c p.1) p.2) (continuous_Pk_xj c).measurable

theorem bound_Gx (a c U : ℝ) {v : ℝ} (hv : v ≤ c) : ∃ C, ∀ p ∈ box a U c v, ∀ q ∈ box a U c v, |Gx c (p, q)| ≤ C := by
  have hL := continuous_Pk_xj c
  have hK : IsCompact (Icc (-c) c ×ˢ Icc 0 (U - a)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ => p.1 / 4 * Pk (xj c p.1) p.2) (by fun_prop)
  refine ⟨max C 0, fun p hp q hq => ?_⟩
  rw [Gx]
  split_ifs with h
  · exact (hC (p.2, p.1 - q.1) ⟨⟨hp.2.1.le, hp.2.2.le.trans hv⟩, sub_nonneg.2 h.1, by linarith [hp.1.2, hq.1.1]⟩).trans (le_max_left _ _)
  · simp

theorem integral_Gx {U v : ℝ} (hv : v ≤ c) {q : ℝ × ℝ} (hq : q ∈ box a U c v) :
    ∫ p in box a U c v, Gx c (p, q) = Pk (jk c v) (U - q.1) - Pk (jk c q.2) (U - q.1) := by
  obtain ⟨C, hC⟩ := bound_Gx a c U hv
  have hi : IntegrableOn (fun p : ℝ × ℝ => Gx c (p, q)) (box a U c v) :=
    IntegrableOn.of_bound (volume_box _ _ _ _).lt_top ((measurable_Gx c).comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p, q))).aestronglyMeasurable C
      ((ae_restrict_iff' (measurableSet_box _ _ _ _)).2 (Eventually.of_forall fun p hp => hC p hp q hq))
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hi)]
  have e : ∀ x : ℝ, ∫ s in Ioo (-c) v, Gx c ((x, s), q) = if q.1 ≤ x then jk c v (x - q.1) - jk c q.2 (x - q.1) else 0 := by
    intro x
    simp only [Gx]
    by_cases hx : q.1 ≤ x
    · simp only [hx, true_and, ite_true]
      have e1 : ∀ s, (if q.2 < s then s / 4 * Pk (xj c s) (x - q.1) else 0) = (Ioi q.2).indicator (fun s => s / 4 * Pk (xj c s) (x - q.1)) s :=
        fun s => by simp [indicator]
      simp_rw [e1]
      rw [setIntegral_indicator measurableSet_Ioi, jk_sub hq.2.1.le hq.2.2.le hv, intervalIntegral.integral_of_le hq.2.2.le,
        integral_Ioc_eq_integral_Ioo]
      congr 2
      ext s
      simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hq.2.1.trans h.1, h.2⟩, h.1⟩⟩
    · simp [hx]
  simp_rw [e]
  have c1 := continuous_jk_right c v
  have c2 := continuous_jk_right c q.2
  rw [tri hq.1.1 (fun x => jk c v (x - q.1) - jk c q.2 (x - q.1)), ite_eq_left hq.1.2,
    intervalIntegral.integral_comp_sub_right (fun x => jk c v x - jk c q.2 x), sub_self,
    intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  rfl

/-- The last term of the formula. -/
theorem integral_xj {m : ℝ × ℝ → ℝ} {U v : ℝ} (hm : IntegrableOn m (box a U c v)) (hv : v ≤ c) :
    ∫ p in box a U c v, p.2 / 4 * V (xj c p.2) a (fun y => P2 a c m (y, p.2)) p.1 =
      ∫ q in box a U c v, (Pk (jk c v) (U - q.1) - Pk (jk c q.2) (U - q.1)) * m q := by
  obtain ⟨C, hC⟩ := bound_Gx a c U hv
  have h1 := swap_bdd (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure (ℝ × ℝ))) (measurableSet_box a U c v) (measurableSet_box a U c v)
    (volume_box _ _ _ _) hm (measurable_Gx c) hC
  refine Eq.trans (setIntegral_congr_fun (measurableSet_box _ _ _ _) fun p hp => ?_)
    (h1.trans (setIntegral_congr_fun (measurableSet_box _ _ _ _) fun q hq => ?_))
  · rw [V_P2 (continuous_xj_right c p.2) hm hp.1.2 hp.2.2.le, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [Gx]
    split_ifs <;> ring
  · rw [integral_Gx hv hq]

end HalfStrip.FreeTail.Flat
