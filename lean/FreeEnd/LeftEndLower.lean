/-
The left end, part 21: the first order operator `ll m P = (sin t P_t - sinh s P_s) / 2 + (m - 1/2) tanh x P` maps the class for `m` to the class
for `m - 1`. Only first derivatives of `P` are used: the equation for `ll m P` is read off from differences on rectangles.
-/
import FreeEnd.LeftEndNull

namespace FreeEnd.LeftEnd

open Set HalfStrip HalfStrip.Corner MeasureTheory Filter Topology

noncomputable def Dt (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t => P (p.1, t)) p.2

noncomputable def Ds (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => P (s, p.2)) p.1

/-- The lowering operator. -/
noncomputable def ll (m : ℝ) (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 2 * (Real.sin p.2 * Dt P p - Real.sinh p.1 * Ds P p) + (m - 1 / 2) * tX p * P p

theorem line_t {s t : ℝ} (h : ((s, t) : ℝ × ℝ) ∈ Om) : ∀ᶠ x in 𝓝 t, ((s, x) : ℝ × ℝ) ∈ Om :=
  Filter.mem_of_superset (Ioo_mem_nhds h.2.1 h.2.2) fun _ hx => ⟨h.1, hx⟩

theorem line_s {s t : ℝ} (h : ((s, t) : ℝ × ℝ) ∈ Om) : ∀ᶠ x in 𝓝 s, ((x, t) : ℝ × ℝ) ∈ Om :=
  Filter.mem_of_superset (Ioi_mem_nhds (show 0 < s from h.1)) fun _ hx => ⟨hx, h.2⟩

/-- The first derivatives of a solution and their mixed derivatives. -/
structure Rg (m n : ℝ) (P : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn P Om
  ct : ContinuousOn (Dt P) Om
  cs : ContinuousOn (Ds P) Om
  dt : ∀ p ∈ Om, HasDerivAt (fun t => P (p.1, t)) (Dt P p) p.2
  ds : ∀ p ∈ Om, HasDerivAt (fun s => P (s, p.2)) (Ds P p) p.1
  dst : ∀ p ∈ Om, HasDerivAt (fun s => Dt P (s, p.2)) (cc m n p * P p) p.1
  dts : ∀ p ∈ Om, HasDerivAt (fun t => Ds P (p.1, t)) (cc m n p * P p) p.2

theorem Sl.prim {m n : ℝ} {P : ℝ × ℝ → ℝ} (hP : Sl m n P) : ∀ p ∈ Om, HasDerivAt (fun t => P (p.1, t)) (sprim (fun p => cc m n p * P p) p) p.2 ∧
    HasDerivAt (fun s => P (s, p.2)) (tprimC (fun p => cc m n p * P p) p) p.1 := by
  obtain ⟨γ, hγ, hb⟩ := hP.bd
  rintro ⟨s, t⟩ hp
  have G := gd_of m n hP.cont hγ hb (s + 1)
  have hs : s ∈ Ioo 0 (s + 1) := ⟨hp.1, by linarith⟩
  exact ⟨(G.deriv_dprim_t hs hp.2).congr_of_eventuallyEq ((line_t hp).mono fun x hx => hP.eq s x hx),
    (G.deriv_dprim_s hs hp.2).congr_of_eventuallyEq ((line_s hp).mono fun x hx => hP.eq x t hx)⟩

theorem Sl.reg {m n : ℝ} {P : ℝ × ℝ → ℝ} (hP : Sl m n P) : Rg m n P := by
  obtain ⟨γ, hγ, hb⟩ := hP.bd
  have hpr := hP.prim
  have e1 : ∀ p ∈ Om, Dt P p = sprim (fun p => cc m n p * P p) p := fun p hp => (hpr p hp).1.deriv
  have e2 : ∀ p ∈ Om, Ds P p = tprimC (fun p => cc m n p * P p) p := fun p hp => (hpr p hp).2.deriv
  have loc : ∀ f : ℝ × ℝ → ℝ, (∀ A, ContinuousOn f (Ioo 0 A ×ˢ Ioo 0 Real.pi)) → ContinuousOn f Om := fun f hf p hp =>
    ((hf (p.1 + 1)).continuousAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hp.1, by linarith⟩, hp.2⟩)).continuousWithinAt
  refine ⟨hP.cont, (loc _ fun A => (gd_of m n hP.cont hγ hb A).cont_s).congr e1, (loc _ fun A => (gd_of m n hP.cont hγ hb A).cont_t).congr e2,
    fun p hp => by rw [e1 p hp]; exact (hpr p hp).1, fun p hp => by rw [e2 p hp]; exact (hpr p hp).2, ?_, ?_⟩
  · rintro ⟨s, t⟩ hp
    have hs : s ∈ Ioo 0 (s + 1) := ⟨hp.1, by linarith⟩
    exact ((gd_of m n hP.cont hγ hb (s + 1)).deriv_s hs hp.2).congr_of_eventuallyEq ((line_s hp).mono fun x hx => e1 (x, t) hx)
  · rintro ⟨s, t⟩ hp
    have hs : s ∈ Ioo 0 (s + 1) := ⟨hp.1, by linarith⟩
    exact ((gd_of m n hP.cont hγ hb (s + 1)).deriv_t hs hp.2).congr_of_eventuallyEq ((line_t hp).mono fun x hx => e2 (s, x) hx)

/-- The bounds of the first derivatives at the sides. -/
theorem Sl.bd1 {m n : ℝ} {P : ℝ × ℝ → ℝ} (hP : Sl m n P) : ∃ γ : ℝ, 0 < γ ∧ ∀ S T, T < Real.pi → ∃ C, 0 ≤ C ∧ ∀ p ∈ box S T,
    |P p| ≤ C * (p.1 * p.2) ^ γ ∧ p.1 * |Ds P p| ≤ C * (p.1 * p.2) ^ γ ∧ p.2 * |Dt P p| ≤ C * (p.1 * p.2) ^ γ := by
  obtain ⟨γ, hγ, hb⟩ := hP.bd
  refine ⟨γ, hγ, fun S T hT => ?_⟩
  obtain ⟨C₁, h1, H1⟩ := cc_cw m n S T hT
  obtain ⟨C₂, h2, H2⟩ := hb S T hT
  have key : ∀ p ∈ box S T, |cc m n p * P p| ≤ C₁ * C₂ * cw p * (p.1 * p.2) ^ γ := fun p hp => by
    have := cw_nonneg (p := p) hp.1.1.le hp.2.1.le
    rw [abs_mul]
    calc _ ≤ (C₁ * cw p) * (C₂ * (p.1 * p.2) ^ γ) := mul_le_mul (H1 p hp) (H2 p hp) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨C₂ + C₁ * C₂, by positivity, fun p hp => ?_⟩
  obtain ⟨s, t⟩ := p
  have hs : 0 < s := hp.1.1
  have ht : 0 < t := hp.2.1
  have h0 : 0 ≤ (s * t) ^ γ := by positivity
  have h12 : 0 ≤ C₁ * C₂ := by positivity
  have hO := box_om hT hp
  refine ⟨(H2 _ hp).trans (by simp only; gcongr; linarith), ?_, ?_⟩
  · have k := tprim_le h12 hγ key hp
    rw [show Ds P (s, t) = _ from (hP.prim _ hO).2.deriv]
    simp only
    rw [le_div_iff₀ hs] at k
    nlinarith
  · have k := tprim_le (h := fun q => cc m n q.swap * P q.swap) (S := T) (T := S) h12 hγ (fun p hp => by
      have := key p.swap ⟨hp.2, hp.1⟩
      have e : cw p.swap = cw p := by simp only [cw, Prod.fst_swap, Prod.snd_swap]; rw [mul_comm, add_comm]
      rw [e] at this
      simpa [mul_comm p.2] using this) (s := t) (t := s) ⟨hp.2, hp.1⟩
    rw [show Dt P (s, t) = _ from (hP.prim _ hO).1.deriv]
    simp only
    rw [le_div_iff₀ ht, mul_comm t s] at k
    have e : tprimC (fun q => cc m n q.swap * P q.swap) (t, s) = sprim (fun p => cc m n p * P p) (s, t) := rfl
    rw [e] at k
    nlinarith

/-! ### The derivatives of the coefficients -/

noncomputable def cct (m n : ℝ) (p : ℝ × ℝ) : ℝ := Real.sinh p.1 * (Real.cos p.2 *
  ((m ^ 2 - 1 / 4) / (Real.cosh p.1 - Real.cos p.2) ^ 2 - (n ^ 2 - 1 / 4) / (Real.cosh p.1 + Real.cos p.2) ^ 2) +
  (1 - Real.cos p.2 ^ 2) * (-2 * (m ^ 2 - 1 / 4) / (Real.cosh p.1 - Real.cos p.2) ^ 3 - 2 * (n ^ 2 - 1 / 4) / (Real.cosh p.1 + Real.cos p.2) ^ 3))

noncomputable def ccs (m n : ℝ) (p : ℝ × ℝ) : ℝ := Real.sin p.2 * (Real.cosh p.1 *
  ((m ^ 2 - 1 / 4) / (Real.cosh p.1 - Real.cos p.2) ^ 2 - (n ^ 2 - 1 / 4) / (Real.cosh p.1 + Real.cos p.2) ^ 2) +
  (Real.cosh p.1 ^ 2 - 1) * (-2 * (m ^ 2 - 1 / 4) / (Real.cosh p.1 - Real.cos p.2) ^ 3 + 2 * (n ^ 2 - 1 / 4) / (Real.cosh p.1 + Real.cos p.2) ^ 3))

noncomputable def tXt (p : ℝ × ℝ) : ℝ := Real.sinh p.1 ^ 2 * Real.sin p.2 / (Real.cosh p.1 - Real.cos p.2) ^ 2

noncomputable def tXs (p : ℝ × ℝ) : ℝ := -(Real.sinh p.1 * Real.sin p.2 ^ 2) / (Real.cosh p.1 - Real.cos p.2) ^ 2

noncomputable def tXst (p : ℝ × ℝ) : ℝ := 2 * Real.sinh p.1 * Real.sin p.2 * (1 - Real.cosh p.1 * Real.cos p.2) / (Real.cosh p.1 - Real.cos p.2) ^ 3

section

variable {s t : ℝ} (h : ((s, t) : ℝ × ℝ) ∈ Om)
include h

theorem de_ne : Real.cosh s - Real.cos t ≠ 0 ∧ Real.cosh s + Real.cos t ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts h
  exact ⟨by linarith, by linarith⟩

theorem cc_t (m n : ℝ) : HasDerivAt (fun t => cc m n (s, t)) (cct m n (s, t)) t := by
  obtain ⟨a1, a2⟩ := de_ne h
  have d1 := ((Real.hasDerivAt_cos t).const_sub (Real.cosh s)).pow 2
  have d2 := ((Real.hasDerivAt_cos t).const_add (Real.cosh s)).pow 2
  have := ((Real.hasDerivAt_sin t).const_mul (Real.sinh s)).mul
    (((hasDerivAt_const t (m ^ 2 - 1 / 4)).div d1 (pow_ne_zero 2 a1)).sub ((hasDerivAt_const t (n ^ 2 - 1 / 4)).div d2 (pow_ne_zero 2 a2)))
  refine this.congr_deriv ?_
  simp only [cct, Pi.pow_apply, Pi.sub_apply, Pi.div_apply, ← Real.sin_sq t]
  field_simp
  push_cast
  ring

theorem cc_s (m n : ℝ) : HasDerivAt (fun s => cc m n (s, t)) (ccs m n (s, t)) s := by
  obtain ⟨a1, a2⟩ := de_ne h
  have d1 := ((Real.hasDerivAt_cosh s).sub_const (Real.cos t)).pow 2
  have d2 := ((Real.hasDerivAt_cosh s).add_const (Real.cos t)).pow 2
  have := ((Real.hasDerivAt_sinh s).mul_const (Real.sin t)).mul
    (((hasDerivAt_const s (m ^ 2 - 1 / 4)).div d1 (pow_ne_zero 2 a1)).sub ((hasDerivAt_const s (n ^ 2 - 1 / 4)).div d2 (pow_ne_zero 2 a2)))
  refine this.congr_deriv ?_
  simp only [ccs, Pi.pow_apply, Pi.sub_apply, Pi.div_apply, ← Real.sinh_sq s]
  field_simp
  push_cast
  ring

theorem tX_t' : HasDerivAt (fun t => tX (s, t)) (tXt (s, t)) t := by
  obtain ⟨a1, a2⟩ := de_ne h
  obtain ⟨h1, h2, -⟩ := om_facts h
  refine (tX_t h).congr_deriv ?_
  simp only [tX, tXt]; rw [Real.sinh_sq]; field_simp; rw [Real.sin_sq]; ring

theorem tX_s' : HasDerivAt (fun s => tX (s, t)) (tXs (s, t)) s := by
  obtain ⟨a1, a2⟩ := de_ne h
  obtain ⟨h1, h2, -⟩ := om_facts h
  refine (tX_s h).congr_deriv ?_
  simp only [tX, tXs]; rw [Real.sin_sq]; field_simp; rw [Real.sinh_sq]; ring

theorem tXs_t : HasDerivAt (fun t => tXs (s, t)) (tXst (s, t)) t := by
  obtain ⟨a1, a2⟩ := de_ne h
  have := (((((Real.hasDerivAt_sin t).pow 2)).const_mul (Real.sinh s)).neg).div (((Real.hasDerivAt_cos t).const_sub (Real.cosh s)).pow 2) (pow_ne_zero 2 a1)
  refine this.congr_deriv ?_
  simp only [tXst, Pi.pow_apply, Pi.neg_apply]
  field_simp
  push_cast
  simp only [pow_one]
  linear_combination (2 * Real.sinh s * Real.sin t * (Real.cosh s - Real.cos t)) * Real.sin_sq_add_cos_sq t

/-- The algebra. -/
theorem low_alg (m n P Pt Ps : ℝ) :
    1 / 2 * (Real.cos t * (cc m n (s, t) * P) + Real.sin t * (cct m n (s, t) * P + cc m n (s, t) * Pt)) -
      1 / 2 * (Real.cosh s * (cc m n (s, t) * P) + Real.sinh s * (ccs m n (s, t) * P + cc m n (s, t) * Ps)) +
      (m - 1 / 2) * (tXst (s, t) * P + tXs (s, t) * Pt + (tXt (s, t) * Ps + tX (s, t) * (cc m n (s, t) * P))) =
    cc (m - 1) n (s, t) * (1 / 2 * (Real.sin t * Pt - Real.sinh s * Ps) + (m - 1 / 2) * tX (s, t) * P) := by
  obtain ⟨a1, a2⟩ := de_ne h
  simp only [cc, cct, ccs, tX, tXt, tXs, tXst]
  field_simp
  ring

end

theorem coef_cont (m n : ℝ) : ContinuousOn (cct m n) Om ∧ ContinuousOn (ccs m n) Om ∧ ContinuousOn tX Om ∧ ContinuousOn tXt Om ∧ ContinuousOn tXs Om ∧
    ContinuousOn tXst Om := by
  have a1 : ∀ k : ℕ, ∀ p ∈ Om, (Real.cosh p.1 - Real.cos p.2) ^ k ≠ 0 := fun k p hp => pow_ne_zero _ (de_ne (s := p.1) (t := p.2) hp).1
  have a2 : ∀ k : ℕ, ∀ p ∈ Om, (Real.cosh p.1 + Real.cos p.2) ^ k ≠ 0 := fun k p hp => pow_ne_zero _ (de_ne (s := p.1) (t := p.2) hp).2
  have d1 : ∀ (k : ℕ) (f : ℝ × ℝ → ℝ), Continuous f → ContinuousOn (fun p : ℝ × ℝ => f p / (Real.cosh p.1 - Real.cos p.2) ^ k) Om := fun k f hf =>
    hf.continuousOn.div (by fun_prop) (a1 k)
  have d2 : ∀ (k : ℕ) (f : ℝ × ℝ → ℝ), Continuous f → ContinuousOn (fun p : ℝ × ℝ => f p / (Real.cosh p.1 + Real.cos p.2) ^ k) Om := fun k f hf =>
    hf.continuousOn.div (by fun_prop) (a2 k)
  refine ⟨?_, ?_, ?_, d1 2 _ (by fun_prop), d1 2 _ (by fun_prop), d1 3 _ (by fun_prop)⟩
  · unfold cct
    exact ContinuousOn.mul (by fun_prop) (ContinuousOn.add (ContinuousOn.mul (by fun_prop) ((d1 2 _ (by fun_prop)).sub (d2 2 _ (by fun_prop))))
      (ContinuousOn.mul (by fun_prop) ((d1 3 _ (by fun_prop)).sub (d2 3 _ (by fun_prop)))))
  · unfold ccs
    exact ContinuousOn.mul (by fun_prop) (ContinuousOn.add (ContinuousOn.mul (by fun_prop) ((d1 2 _ (by fun_prop)).sub (d2 2 _ (by fun_prop))))
      (ContinuousOn.mul (by fun_prop) ((d1 3 _ (by fun_prop)).add (d2 3 _ (by fun_prop)))))
  · have := d1 1 (fun p => 1 - Real.cosh p.1 * Real.cos p.2) (by fun_prop)
    exact this.congr fun p _ => by simp only [pow_one, tX]

theorem Rg.ll_cont {m n : ℝ} {P : ℝ × ℝ → ℝ} (hR : Rg m n P) : ContinuousOn (ll m P) Om := by
  have c1 : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) Om := by fun_prop
  have c2 : ContinuousOn (fun p : ℝ × ℝ => Real.sinh p.1) Om := by fun_prop
  exact (continuousOn_const.mul ((c1.mul hR.ct).sub (c2.mul hR.cs))).add ((continuousOn_const.mul (coef_cont m n).2.2.1).mul hR.cont)

/-- The second differences of `ll m P`. -/
theorem Rg.ll_rect {m n : ℝ} {P : ℝ × ℝ → ℝ} (hR : Rg m n P) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hO : Icc a b ×ˢ Icc c d ⊆ Om) :
    ll m P (b, d) - ll m P (a, d) - ll m P (b, c) + ll m P (a, c) = ∫ p in Ioc a b ×ˢ Ioc c d, cc (m - 1) n p * ll m P p := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := coef_cont m n
  have kc := cc_cont' m n
  have c1 : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) Om := by fun_prop
  have c2 : ContinuousOn (fun p : ℝ × ℝ => Real.sinh p.1) Om := by fun_prop
  have c3 : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) Om := by fun_prop
  have c4 : ContinuousOn (fun p : ℝ × ℝ => Real.cosh p.1) Om := by fun_prop
  have hh := kc.mul hR.cont
  set g1 : ℝ × ℝ → ℝ := fun p => Real.cos p.2 * (cc m n p * P p) + Real.sin p.2 * (cct m n p * P p + cc m n p * Dt P p) with hg1
  set g2 : ℝ × ℝ → ℝ := fun p => Real.cosh p.1 * (cc m n p * P p) + Real.sinh p.1 * (ccs m n p * P p + cc m n p * Ds P p) with hg2
  set g3 : ℝ × ℝ → ℝ := fun p => tXst p * P p + tXs p * Dt P p + (tXt p * Ds P p + tX p * (cc m n p * P p)) with hg3
  have q1 : ContinuousOn g1 Om := (c3.mul hh).add (c1.mul ((k1.mul hR.cont).add (kc.mul hR.ct)))
  have q2 : ContinuousOn g2 Om := (c4.mul hh).add (c2.mul ((k2.mul hR.cont).add (kc.mul hR.cs)))
  have q3 : ContinuousOn g3 Om := ((k6.mul hR.cont).add (k5.mul hR.ct)).add ((k4.mul hR.cs).add (k3.mul hh))
  have r1 := rect_st (f := fun p => Real.sin p.2 * Dt P p) (k := g1) (g := fun p => Real.sin p.2 * (cc m n p * P p)) hab hcd
    (fun p hp => (hR.dst p (hO hp)).const_mul (Real.sin p.2))
    (fun p hp => (Real.hasDerivAt_sin p.2).mul ((cc_t (s := p.1) (t := p.2) (hO hp) m n).mul (hR.dt p (hO hp)))) ((c1.mul hh).mono hO) (q1.mono hO)
  have r2 := rect_ts (f := fun p => Real.sinh p.1 * Ds P p) (k := g2) (g := fun p => Real.sinh p.1 * (cc m n p * P p)) hab hcd
    (fun p hp => (hR.dts p (hO hp)).const_mul (Real.sinh p.1))
    (fun p hp => (Real.hasDerivAt_sinh p.1).mul ((cc_s (s := p.1) (t := p.2) (hO hp) m n).mul (hR.ds p (hO hp)))) ((c2.mul hh).mono hO) (q2.mono hO)
  have r3 := rect_st (f := fun p => tX p * P p) (k := g3) (g := fun p => tXs p * P p + tX p * Ds P p) hab hcd
    (fun p hp => (tX_s' (s := p.1) (t := p.2) (hO hp)).mul (hR.ds p (hO hp)))
    (fun p hp => ((tXs_t (s := p.1) (t := p.2) (hO hp)).mul (hR.dt p (hO hp))).add ((tX_t' (s := p.1) (t := p.2) (hO hp)).mul (hR.dts p (hO hp))))
    (((k5.mul hR.cont).add (k3.mul hR.cs)).mono hO) (q3.mono hO)
  have hsub : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d := prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have ii : ∀ f : ℝ × ℝ → ℝ, ContinuousOn f Om → IntegrableOn f (Ioc a b ×ˢ Ioc c d) := fun f hf =>
    ((hf.mono hO).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
  have e : ∫ p in Ioc a b ×ˢ Ioc c d, cc (m - 1) n p * ll m P p = ∫ p in Ioc a b ×ˢ Ioc c d, (1 / 2 * g1 p - 1 / 2 * g2 p + (m - 1 / 2) * g3 p) :=
    setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp => (low_alg (s := p.1) (t := p.2) (hO (hsub hp)) m n (P p) (Dt P p) (Ds P p)).symm
  have i1 : IntegrableOn (fun p => 1 / 2 * g1 p) (Ioc a b ×ˢ Ioc c d) := (ii _ q1).const_mul _
  have i2 : IntegrableOn (fun p => 1 / 2 * g2 p) (Ioc a b ×ˢ Ioc c d) := (ii _ q2).const_mul _
  have i3 : IntegrableOn (fun p => (m - 1 / 2) * g3 p) (Ioc a b ×ˢ Ioc c d) := (ii _ q3).const_mul _
  have i4 : IntegrableOn (fun p => 1 / 2 * g1 p - 1 / 2 * g2 p) (Ioc a b ×ˢ Ioc c d) := i1.sub i2
  rw [e, integral_add i4 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, ← r1, ← r2, ← r3]
  simp only [ll]; ring

/-- **The lowering operator maps the class for `m` to the class for `m - 1`.** -/
theorem Sl.lower {m n : ℝ} {P : ℝ × ℝ → ℝ} (hP : Sl m n P) : Sl (m - 1) n (ll m P) := by
  have hR := hP.reg
  obtain ⟨γ, hγ, hb⟩ := hP.bd1
  have hbd : ∀ S T, T < Real.pi → ∃ C, 0 ≤ C ∧ ∀ p ∈ box S T, |ll m P p| ≤ C * (p.1 * p.2) ^ γ := fun S T hT => by
    obtain ⟨C, hC, H⟩ := hb S T hT
    have hcS := Real.cosh_pos S
    refine ⟨1 / 2 * (C + Real.cosh S * C) + |m - 1 / 2| * C, by positivity, fun p hp => ?_⟩
    obtain ⟨b1, b2, b3⟩ := H p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts (s := p.1) (t := p.2) (box_om hT hp)
    have k1 : |Real.sin p.2 * Dt P p| ≤ C * (p.1 * p.2) ^ γ := by
      rw [abs_mul, abs_of_pos h2]
      exact (mul_le_mul_of_nonneg_right (Real.sin_le hp.2.1.le) (abs_nonneg _)).trans b3
    have k2 : |Real.sinh p.1 * Ds P p| ≤ Real.cosh S * (C * (p.1 * p.2) ^ γ) := by
      rw [abs_mul, abs_of_pos h1]
      refine (mul_le_mul_of_nonneg_right (sinh_bounds hp.1.1.le hp.1.2).2.1 (abs_nonneg _)).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b2 hcS.le
    have k3 : |(m - 1 / 2) * tX p * P p| ≤ |m - 1 / 2| * (C * (p.1 * p.2) ^ γ) := by
      rw [abs_mul, abs_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 (tXY_le (s := p.1) (t := p.2)).1)).trans b1) (abs_nonneg _)
    have k4 : |1 / 2 * (Real.sin p.2 * Dt P p - Real.sinh p.1 * Ds P p)| ≤ 1 / 2 * (C * (p.1 * p.2) ^ γ + Real.cosh S * (C * (p.1 * p.2) ^ γ)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add k1 k2)) (by norm_num)
    rw [ll]
    refine (abs_add_le _ _).trans ((add_le_add k4 k3).trans (le_of_eq (by ring)))
  refine ⟨hR.ll_cont, fun s t ht => ?_, γ, hγ, hbd⟩
  have hs : 0 < s := ht.1
  obtain ⟨C, hC, H⟩ := hbd s t ht.2.2
  exact dprim_of_rect hγ hs ht.2.1 (fun a ha c hc => hR.ll_rect ha.2.le hc.2.le (om_box ht.2.2 ha.1 hc.1))
    ((gd_of (m - 1) n hR.ll_cont hγ hbd (s + 1)).int s (by linarith) t ht.2.2) ⟨C, H⟩

end FreeEnd.LeftEnd
