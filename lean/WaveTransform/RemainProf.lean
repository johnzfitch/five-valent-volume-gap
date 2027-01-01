/-
Theorem 8.1, part 8: smooth profiles with compact support in `(0, ∞)`: they are dense, and `κ` is smooth, constant below `Y` and zero far away.
-/
import WaveTransform.RemainForm

namespace WaveTransform.RProf

open Set Filter Topology MeasureTheory PrescribedMean RKer RLim
open scoped ContDiff

/-- `h` is the smooth function `η` with support in `(c, e)`, `0 < c < e`. -/
structure Prof (h : X) (η : ℝ → ℝ) (c e : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  pos : 0 < c
  lt : c < e
  zero : ∀ x, x ∉ Ioo c e → η x = 0
  ae : h =ᵐ[mu] η

def Pr : Set X := {h | ∃ η c e, Prof h η c e}

theorem Prof.memLp {h : X} {η : ℝ → ℝ} {c e : ℝ} (P : Prof h η c e) : MemLp η 2 volume := by
  refine P.smooth.continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := c) (b := e)) fun x hx => P.zero x fun h => hx (Ioo_subset_Icc_self h))

theorem dense : Dense Pr := by
  -- the span is the set itself
  let V : Submodule ℝ X :=
    { carrier := Pr
      zero_mem' := ⟨0, 1, 2, contDiff_const, one_pos, by norm_num, fun _ _ => rfl, Lp.coeFn_zero _ _ _⟩
      add_mem' := by
        rintro a b ⟨η, c, e, P⟩ ⟨η', c', e', P'⟩
        refine ⟨η + η', min c c', max e e', P.smooth.add P'.smooth, lt_min P.pos P'.pos, (min_le_left _ _).trans_lt (P.lt.trans_le (le_max_left _ _)), fun x hx => ?_, ?_⟩
        · rw [Pi.add_apply, P.zero x fun h => hx ⟨(min_le_left _ _).trans_lt h.1, h.2.trans_le (le_max_left _ _)⟩,
            P'.zero x fun h => hx ⟨(min_le_right _ _).trans_lt h.1, h.2.trans_le (le_max_right _ _)⟩, add_zero]
        · exact (Lp.coeFn_add a b).trans (P.ae.add P'.ae)
      smul_mem' := by
        rintro k a ⟨η, c, e, P⟩
        refine ⟨k • η, c, e, P.smooth.const_smul k, P.pos, P.lt, fun x hx => ?_, ?_⟩
        · rw [Pi.smul_apply, P.zero x hx, smul_zero]
        · exact (Lp.coeFn_smul k a).trans (P.ae.const_smul k) }
  change Dense (V : Set X)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  have hloc : LocallyIntegrableOn g (Ioi 0) volume := by
    intro x hx
    refine ⟨Ioo (x - 1) (x + 1) ∩ Ioi 0, inter_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))) self_mem_nhdsWithin, ?_⟩
    have h1 : MemLp g 2 (volume.restrict (Ioo (x - 1) (x + 1) ∩ Ioi 0)) := (Lp.memLp g).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
    have : IsFiniteMeasure (volume.restrict (Ioo (x - 1) (x + 1) ∩ Ioi 0)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_left).trans_lt measure_Ioo_lt_top⟩
    exact h1.integrable one_le_two
  have key := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ζ h1 h2 h3 => by
    obtain ⟨c, e, hc, hce, hsub⟩ : ∃ c e : ℝ, 0 < c ∧ c < e ∧ tsupport ζ ⊆ Ioo c e := by
      by_cases hn : (tsupport ζ).Nonempty
      · obtain ⟨a, ha, hm⟩ := h2.isCompact.exists_isLeast hn
        obtain ⟨b, hb, hM⟩ := h2.isCompact.exists_isGreatest hn
        have ha0 : 0 < a := h3 ha
        exact ⟨a / 2, b + 1, by linarith, by linarith [hm hb], fun x hx => ⟨by linarith [hm hx], by linarith [hM hx]⟩⟩
      · rw [not_nonempty_iff_eq_empty] at hn
        exact ⟨1, 2, one_pos, by norm_num, by rw [hn]; exact empty_subset _⟩
    have hz : ∀ x, x ∉ Ioo c e → ζ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)
    have hm : MemLp ζ 2 mu := (h1.continuous.memLp_of_hasCompactSupport h2).mono_measure Measure.restrict_le_self
    have h4 : hm.toLp ζ ∈ V := ⟨ζ, c, e, h1, hc, hce, hz, hm.coeFn_toLp⟩
    have h5 := (Submodule.mem_orthogonal V g).1 hg _ h4
    rw [L2.inner_def] at h5
    have h6 : ∫ x, ζ x • g x = ∫ x in Ioi (0 : ℝ), ζ x • g x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [hz x fun h => hx (hc.trans h.1), zero_smul]
    refine h6.trans ((integral_congr_ae ?_).trans h5)
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]; simp only [smul_eq_mul]; exact mul_comm _ _
  exact (ae_restrict_iff' measurableSet_Ioi).2 key

variable {h : X} {η : ℝ → ℝ} {c e d : ℝ}

theorem Prof.phi_cont (P : Prof h η c e) : Continuous fun x => Real.exp (-(d * x)) * η x := by have := P.smooth.continuous; fun_prop

theorem Prof.phi_zero (P : Prof h η c e) (s : Set ℝ) (hs : ∀ x ∈ s, x ∉ Ioo c e) : ∫ x in s, Real.exp (-(d * x)) * η x = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [P.zero x (hs x hx), mul_zero]

theorem Prof.kap_eq (P : Prof h η c e) (Y y : ℝ) : kap d Y h y = ∫ x in (y - Y)..e, Real.exp (-(d * x)) * η x := by
  have hz : ∀ x, x ∉ Ioo c e → Real.exp (-(d * x)) * η x = 0 := fun x hx => by rw [P.zero x hx, mul_zero]
  have h1 : kap d Y h y = ∫ x in Ioi (y - Y), Real.exp (-(d * x)) * η x := by
    have e1 : kap d Y h y = ∫ x, (Ioi (y - Y)).indicator (fun x => Real.exp (-(d * x)) * η x) x ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [P.ae] with x hx
      simp only [indicator]; rw [hx]
    rw [e1]
    refine Eq.trans ?_ (integral_indicator (μ := volume) measurableSet_Ioi)
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (f := (Ioi (y - Y)).indicator fun x => Real.exp (-(d * x)) * η x) fun x hx => ?_
    simp only [indicator]; split_ifs
    · exact hz x fun h => hx (P.pos.trans h.1)
    · rfl
  rw [h1]
  rcases le_total (y - Y) e with hy | hy
  · have h2 := intervalIntegral.integral_of_le (μ := volume) (f := fun x => Real.exp (-(d * x)) * η x) hy
    rw [h2]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun x => Real.exp (-(d * x)) * η x) measurableSet_Ioi Ioc_subset_Ioi_self fun x hx => hz x fun h => hx.2 ⟨hx.1, h.2.le⟩
  · rw [intervalIntegral.integral_of_ge hy, P.phi_zero _ fun x hx h => absurd h.2 (not_lt.2 (hy.trans (le_of_lt (mem_Ioi.1 hx)))),
      P.phi_zero _ fun x hx h => absurd h.2 (not_lt.2 hx.1.le), neg_zero]

/-- `-κ'`. -/
noncomputable def qq (d Y : ℝ) (η : ℝ → ℝ) (y : ℝ) : ℝ := Real.exp (-(d * (y - Y))) * η (y - Y)

theorem Prof.kap_deriv (P : Prof h η c e) (Y y : ℝ) : HasDerivAt (kap d Y h) (-qq d Y η y) y := by
  have h1 : kap d Y h = fun y => -∫ x in e..(y - Y), Real.exp (-(d * x)) * η x := by funext y; rw [P.kap_eq, intervalIntegral.integral_symm]
  rw [h1]
  have h2 := (P.phi_cont (d := d)).integral_hasStrictDerivAt e (y - Y)
  have h3 : HasDerivAt (fun y : ℝ => y - Y) 1 y := (hasDerivAt_id y).sub_const Y
  have := (h2.hasDerivAt.comp y h3).neg
  rw [mul_one] at this; exact this

theorem Prof.qq_smooth (P : Prof h η c e) (Y : ℝ) : ContDiff ℝ ∞ (qq d Y η) := by
  have h1 : ContDiff ℝ ∞ fun y : ℝ => η (y - Y) := P.smooth.comp (by fun_prop)
  exact (by fun_prop : ContDiff ℝ ∞ fun y : ℝ => Real.exp (-(d * (y - Y)))).mul h1

theorem Prof.kap_smooth (P : Prof h η c e) (Y : ℝ) : ContDiff ℝ ∞ (kap d Y h) := by
  have h1 : deriv (kap d Y h) = fun y => -qq d Y η y := funext fun y => (P.kap_deriv Y y).deriv
  rw [contDiff_infty_iff_deriv, h1]
  exact ⟨fun y => (P.kap_deriv Y y).differentiableAt, (P.qq_smooth Y).neg⟩

theorem Prof.qq_zero (P : Prof h η c e) (Y : ℝ) {y : ℝ} (hy : y ∉ Ioo (Y + c) (Y + e)) : qq d Y η y = 0 := by
  rw [qq, P.zero _ fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩, mul_zero]

theorem Prof.kap_far (P : Prof h η c e) (Y : ℝ) {y : ℝ} (hy : Y + e ≤ y) : kap d Y h y = 0 := by
  rw [P.kap_eq, intervalIntegral.integral_of_ge (by linarith), P.phi_zero _ fun x hx h => absurd h.2 (not_lt.2 hx.1.le), neg_zero]

theorem Prof.kap_near (P : Prof h η c e) (Y : ℝ) {y : ℝ} (hy : y ≤ Y + c) : kap d Y h y = kap d Y h (Y + c) := by
  rw [P.kap_eq, P.kap_eq, ← intervalIntegral.integral_add_adjacent_intervals ((P.phi_cont (d := d)).intervalIntegrable (y - Y) (Y + c - Y)) ((P.phi_cont (d := d)).intervalIntegrable _ _),
    intervalIntegral.integral_of_le (by linarith), P.phi_zero _ fun x hx h => absurd h.1 (not_lt.2 (by linarith [hx.2])), zero_add]

/-- The square integral of the shifted profile. -/
theorem Prof.shift_sq (P : Prof h η c e) (Y : ℝ) : ∫ y, η (y - Y) ^ 2 = ‖h‖ ^ 2 := by
  rw [integral_sub_right_eq_self (fun y => η y ^ 2) Y, ← real_inner_self_eq_norm_sq, L2.inner_def,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun x hx => by rw [P.zero x fun h => hx (P.pos.trans h.1)]; simp]
  refine integral_congr_ae ?_
  filter_upwards [P.ae] with x hx
  rw [hx]; simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end WaveTransform.RProf
