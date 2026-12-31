/-
"The Sharp Five-Valent Gap at Common Spin One Half", the general part of the proof of Lemma 3.2: the angle
exists, `angle(x) - ω x` has a limit, and it depends on the frequency and on the coefficient as stated there.
-/
import SharpHalfGap.LemmaAngle

namespace SharpHalfGap

open MeasureTheory Set Filter Topology

variable {c c' E E' : ℝ → ℝ} {w w' W : ℝ}

/-- `β = θ - ω x`. -/
lemma sol_ang_iff {θ : ℝ → ℝ} : Sol (angRhs c E w) θ ↔ Sol (betRhs c E w) fun x => θ x - w * x := by
  have e : ∀ s, angRhs c E w s (θ s) = w + betRhs c E w s (θ s - w * s) := fun s => by
    unfold angRhs betRhs; rw [add_sub_cancel]; ring
  have ic : ∀ x, IntervalIntegrable (fun _ : ℝ => w) volume 0 x := fun x => intervalIntegrable_const
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.sub (by fun_prop), fun x hx => ?_⟩
    obtain ⟨i, h⟩ := h2 x hx
    have i2 : IntervalIntegrable (fun s => betRhs c E w s (θ s - w * s)) volume 0 x :=
      (i.sub (ic x)).congr fun s _ => by rw [e]; ring
    refine ⟨i2, ?_⟩
    dsimp only
    rw [h, intervalIntegral.integral_congr (fun s _ => e s), intervalIntegral.integral_add (ic x) i2,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  · rintro ⟨h1, h2⟩
    refine ⟨(h1.add (show ContinuousOn (fun x => w * x) (Ici 0) by fun_prop)).congr fun x _ => by
      simp, fun x hx => ?_⟩
    obtain ⟨i, h⟩ := h2 x hx
    refine ⟨((ic x).add i).congr fun s _ => (e s).symm, ?_⟩
    rw [intervalIntegral.integral_congr (fun s _ => e s), intervalIntegral.integral_add (ic x) i, ← h,
      intervalIntegral.integral_const, smul_eq_mul]; ring

namespace Coef

lemma en_meas (hE : Coef E) : Measurable (en E) := by
  have := hE.meas; unfold en; fun_prop

lemma int_one (hE : Coef E) : IntegrableOn (fun x => (1 + x) * en E x) (Ioi 0) := by
  refine Integrable.mono' hE.int ((by have := hE.en_meas; fun_prop : Measurable _).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))
  have hx : (0 : ℝ) < x := hx
  have := en_nonneg E x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg hx.le (by linarith : 0 ≤ 1 + x)) this]

lemma int_en (hE : Coef E) : IntegrableOn (en E) (Ioi 0) := by
  refine Integrable.mono' hE.int_one hE.en_meas.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))
  have hx : (0 : ℝ) < x := hx
  have := en_nonneg E x
  rw [Real.norm_eq_abs, abs_of_nonneg this]; nlinarith

omit c c' E E' w w' W in
lemma ii {f : ℝ → ℝ} (h : IntegrableOn f (Ioi 0)) {x : ℝ} (hx : 0 ≤ x) : IntervalIntegrable f volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  exact h.mono_set Ioc_subset_Ioi_self

lemma integral_le {f : ℝ → ℝ} (h : IntegrableOn f (Ioi 0)) (h0 : ∀ x, 0 < x → 0 ≤ f x) {x : ℝ} (hx : 0 ≤ x) :
    ∫ s in 0..x, f s ≤ ∫ s in Ioi 0, f s := by
  rw [intervalIntegral.integral_of_le hx]
  exact setIntegral_mono_set h ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall h0))
    (Eventually.of_forall fun s (hs : s ∈ Ioc 0 x) => hs.1)

lemma exists_angle (hE : Coef E) (hc : Trig c c') (w : ℝ) : ∃ θ, Sol (angRhs c E w) θ := by
  have hW : 0 ≤ cA |w| := cA_nonneg (abs_nonneg w)
  have i := hE.int_en.const_mul (cA |w|)
  obtain ⟨β, hβ⟩ := exists_sol (f := betRhs c E w) (k := fun s => cA |w| * en E s) (g := fun s => cA |w| * en E s)
    i (fun s _ => mul_nonneg hW (en_nonneg E s)) i (fun y hy => by
      have := hE.meas; have := hc.cont
      have : Measurable fun s => betRhs c E w s (y s) := by
        unfold betRhs
        have a1 : Measurable fun s => Real.sin (2 * (w * s + y s)) := by fun_prop
        have a2 : Measurable fun s => c (w * s + y s) := (by fun_prop : Continuous _).measurable
        fun_prop
      exact this.aestronglyMeasurable)
    (fun s _ => betRhs_abs hc le_rfl s 0)
    (fun s hs y y' => (betRhs_sub hc le_rfl le_rfl hs.le y y').trans (le_of_eq (by simp)))
  refine ⟨fun x => β x + w * x, sol_ang_iff.2 ?_⟩
  simpa using hβ

lemma angle_sol (hE : Coef E) (hc : Trig c c') (w : ℝ) : Sol (angRhs c E w) (angle c E w) := by
  have h := hE.exists_angle hc w
  unfold angle; rw [dite_eq_left h]; exact h.choose_spec

/-- `β = θ - ω x` for the angle. -/
lemma bet_sol (hE : Coef E) (hc : Trig c c') (w : ℝ) :
    Sol (betRhs c E w) fun x => angle c E w x - w * x := sol_ang_iff.1 (hE.angle_sol hc w)

/-- **Uniqueness.** -/
theorem angle_unique (hE : Coef E) (hc : Trig c c') {θ : ℝ → ℝ} (h : Sol (angRhs c E w) θ) {x : ℝ}
    (hx : 0 ≤ x) : θ x = angle c E w x := by
  have hW : 0 ≤ cA |w| := cA_nonneg (abs_nonneg w)
  have h1 := sol_compare (sol_ang_iff.1 h) (hE.bet_sol hc w) (T := x) (k := fun s => cA |w| * en E s) (r := fun _ => 0)
    (ii (hE.int_en.const_mul _) hx) (fun s _ => mul_nonneg hW (en_nonneg E s)) (by simp) (fun _ _ => le_rfl)
    (fun s hs => (betRhs_sub hc le_rfl le_rfl hs.1.le _ _).trans (le_of_eq (by simp))) x ⟨hx, le_rfl⟩
  simp only [intervalIntegral.integral_zero, zero_mul, sub_sub_sub_cancel_right] at h1
  linarith [abs_nonpos_iff.1 h1]

/-- The Gronwall factor. -/
noncomputable def gr (E : ℝ → ℝ) (W : ℝ) : ℝ := Real.exp (cA W * ∫ s in Ioi 0, en E s)

lemma gr_le (hE : Coef E) (hW : 0 ≤ W) {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (∫ s in 0..x, cA W * en E s) ≤ gr E W := by
  unfold gr
  rw [intervalIntegral.integral_const_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (integral_le hE.int_en (fun s _ => en_nonneg E s) hx)
    (cA_nonneg hW))

/-- The dependence on the frequency is Lipschitz, uniformly on the half-line. -/
theorem angle_lip (hE : Coef E) (hc : Trig c c') (hw : |w| ≤ W) (hw' : |w'| ≤ W) {x : ℝ} (hx : 0 ≤ x) :
    |(angle c E w x - w * x) - (angle c E w' x - w' * x)| ≤
      cA W * (∫ s in Ioi 0, (1 + s) * en E s) * gr E W * |w - w'| := by
  have h0 : 0 ≤ W := (abs_nonneg w).trans hw
  have hW := cA_nonneg h0
  have h1 := sol_compare (hE.bet_sol hc w) (hE.bet_sol hc w') (T := x) (k := fun s => cA W * en E s)
    (r := fun s => cA W * |w - w'| * ((1 + s) * en E s))
    (ii (hE.int_en.const_mul _) hx) (fun s _ => mul_nonneg hW (en_nonneg E s))
    (ii (hE.int_one.const_mul _) hx)
    (fun s hs => by have := hs.1; have := en_nonneg E s; positivity)
    (fun s hs => betRhs_sub hc hw hw' hs.1.le _ _) x ⟨hx, le_rfl⟩
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have i0 : ∀ s, 0 < s → 0 ≤ (1 + s) * en E s := fun s hs => by have := en_nonneg E s; positivity
  have a1 := integral_le hE.int_one i0 hx
  have a2 := hE.gr_le h0 hx
  have a3 : 0 ≤ ∫ s in 0..x, (1 + s) * en E s := intervalIntegral.integral_nonneg hx fun s hs => by
    have := hs.1; have := en_nonneg E s; positivity
  calc _ ≤ cA W * |w - w'| * (∫ s in Ioi 0, (1 + s) * en E s) * gr E W := by
        have := a3.trans a1; gcongr
    _ = _ := by ring

/-- Two coefficients. -/
theorem angle_coef (hE : Coef E) (hE' : Coef E') (hc : Trig c c') (hw : |w| ≤ W) {x : ℝ} (hx : 0 ≤ x) :
    |angle c E w x - angle c E' w x| ≤
      cA W * (∫ s in 0..x, (|E s - E' s| + |E s ^ 2 - E' s ^ 2|)) * gr E' W := by
  have h0 : 0 ≤ W := (abs_nonneg w).trans hw
  have hW := cA_nonneg h0
  have i1 : IntervalIntegrable (fun s => |E s - E' s| + |E s ^ 2 - E' s ^ 2|) volume 0 x := by
    refine ((ii hE.int_en hx).add (ii hE'.int_en hx)).mono_fun' ?_ ?_
    · have := hE.meas; have := hE'.meas
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      unfold en
      have a := abs_sub (E s) (E' s)
      have b := abs_sub (E s ^ 2) (E' s ^ 2)
      rw [abs_of_nonneg (sq_nonneg (E s)), abs_of_nonneg (sq_nonneg (E' s))] at b
      linarith
  have h1 := sol_compare (hE.bet_sol hc w) (hE'.bet_sol hc w) (T := x) (k := fun s => cA W * en E' s)
    (r := fun s => cA W * (|E s - E' s| + |E s ^ 2 - E' s ^ 2|))
    (ii (hE'.int_en.const_mul _) hx) (fun s _ => mul_nonneg hW (en_nonneg E' s))
    (i1.const_mul _) (fun s _ => by positivity)
    (fun s hs => by
      have a := betRhs_coef hc hw E E' s (angle c E w s - w * s)
      have b := betRhs_sub (E := E') hc hw hw hs.1.le (angle c E w s - w * s) (angle c E' w s - w * s)
      rw [sub_self, abs_zero, mul_zero, zero_mul, add_zero] at b
      have := abs_add_le (betRhs c E w s (angle c E w s - w * s) - betRhs c E' w s (angle c E w s - w * s))
        (betRhs c E' w s (angle c E w s - w * s) - betRhs c E' w s (angle c E' w s - w * s))
      rw [sub_add_sub_cancel] at this
      linarith) x ⟨hx, le_rfl⟩
  rw [sub_sub_sub_cancel_right, intervalIntegral.integral_const_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (hE'.gr_le h0 hx) (mul_nonneg hW ?_))
  exact intervalIntegral.integral_nonneg hx fun s _ => by positivity

/-- **The limits exist**, with the tail of the coefficient as the rate. -/
theorem angle_limit (hE : Coef E) (hc : Trig c c') (hw : |w| ≤ W) : ∃ δ : ℝ,
    Tendsto (fun x => angle c E w x - w * x) atTop (𝓝 δ) ∧
      ∀ x, 0 ≤ x → |angle c E w x - w * x - δ| ≤ cA W * ∫ s in Ioi x, en E s := by
  have h0 : 0 ≤ W := (abs_nonneg w).trans hw
  have hW := cA_nonneg h0
  have hs := hE.bet_sol hc w
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun s => betRhs c E w s (angle c E w s - w * s) := ⟨_, rfl⟩
  have hb : ∀ s, |f s| ≤ cA W * en E s := fun s => by rw [hf]; exact betRhs_abs hc hw s _
  have hif : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' (hE.int_en.const_mul (cA W)) ?_ (Eventually.of_forall hb)
    have hcβ : AEMeasurable (fun s => angle c E w s - w * s) (volume.restrict (Ioi 0)) :=
      (hs.1.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
    have hm := hE.meas
    have a0 : AEMeasurable (fun s => w * s + (angle c E w s - w * s)) (volume.restrict (Ioi 0)) :=
      (by fun_prop : Measurable fun s : ℝ => w * s).aemeasurable.add hcβ
    have a1 : AEMeasurable (fun s => Real.sin (2 * (w * s + (angle c E w s - w * s)))) (volume.restrict (Ioi 0)) :=
      (by fun_prop : Measurable fun y => Real.sin (2 * y)).comp_aemeasurable a0
    have a2 : AEMeasurable (fun s => c (w * s + (angle c E w s - w * s))) (volume.restrict (Ioi 0)) :=
      hc.cont.measurable.comp_aemeasurable a0
    rw [hf]; unfold betRhs
    have a3 := hm.aemeasurable (μ := volume.restrict (Ioi 0))
    exact (((a3.const_mul (w ^ 2)).mul a1).add (((a3.pow_const 2).const_mul (w ^ 3)).mul a2)).aestronglyMeasurable
  have hl := intervalIntegral_tendsto_integral_Ioi 0 hif tendsto_id
  refine ⟨∫ s in Ioi 0, f s, hl.congr' ?_, fun x hx => ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with x hx
    rw [hf]; exact ((hs.2 x hx).2).symm
  · have e : angle c E w x - w * x = ∫ s in 0..x, f s := by rw [hf]; exact (hs.2 x hx).2
    have e2 : ∫ s in Ioi 0, f s = (∫ s in 0..x, f s) + ∫ s in Ioi x, f s := by
      rw [intervalIntegral.integral_of_le hx, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hif.mono_set Ioc_subset_Ioi_self) (hif.mono_set (Ioi_subset_Ioi hx)), Ioc_union_Ioi_eq_Ioi hx]
    rw [e, e2, sub_add_cancel_left, abs_neg, ← integral_const_mul]
    exact norm_integral_le_of_norm_le ((hE.int_en.mono_set (Ioi_subset_Ioi hx)).const_mul (cA W))
      (Eventually.of_forall fun s => (Real.norm_eq_abs (f s)).trans_le (hb s))

end Coef

end SharpHalfGap
