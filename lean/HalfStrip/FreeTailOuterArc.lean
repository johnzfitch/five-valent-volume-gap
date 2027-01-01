/-
The outer part of a tail, 11: the superposition of the waves along the arcs `x² + v² = z + c²`, `x > 0`, `z > 0`, solves the equation.
-/
import HalfStrip.FreeTailOuterGreen

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- The symbol without the cut-off at `x = 0`. -/
noncomputable def arcF (c lam : ℝ) (B : ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  B (q.1 ^ 2 + q.2 ^ 2 - c ^ 2) * Complex.exp (Complex.I * (lam / 2 * Real.arctan (q.2 / q.1) : ℝ))

theorem arctan_eq_ang {c x v : ℝ} (hx : 0 < x) : Real.arctan (v / x) = ang c v (x ^ 2 + v ^ 2 - c ^ 2) := by
  rw [Real.arctan_eq_arcsin, ang]
  congr 1
  have e : 1 + (v / x) ^ 2 = (x ^ 2 + v ^ 2) / x ^ 2 := by field_simp
  rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hx.le, sub_add_cancel]
  have : 0 < √(x ^ 2 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp

/-- The waves along the arcs. -/
theorem exists_arc (c lam : ℝ) {B : ℝ → ℂ} (hB : ContDiff ℝ ∞ B) {η N : ℝ} (hη : 0 < η) (h0 : ∀ z, z ∉ Icc η N → B z = 0) :
    ∃ h : ℝ × ℝ → ℂ, Sm h ∧ (∀ v ∈ Icc (-c) c, ∀ x, h (x, v) = if 0 < x then
      B (x ^ 2 + v ^ 2 - c ^ 2) * Complex.exp (Complex.I * (lam / 2 * ang c v (x ^ 2 + v ^ 2 - c ^ 2) : ℝ)) else 0) ∧
      ∀ v ∈ Ioo (-c) c, ∀ x, ZS lam h (x, v) = 0 := by
  set r := √η / 2 with hr
  have hη' : 0 < √η := Real.sqrt_pos.mpr hη
  have hr0 : 0 < r := by positivity
  set κ : ℝ → ℝ := fun x => Real.smoothTransition ((x - r) / r) with hκ
  have κ0 : ∀ x, x ≤ r → κ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr0.le)
  have κ1 : ∀ x, √η ≤ x → κ x = 1 := fun x hx => Real.smoothTransition.one_of_one_le (by rw [one_le_div hr0]; linarith)
  have κs : ContDiff ℝ ∞ κ := Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const r)
  set h : ℝ × ℝ → ℂ := fun q => (κ q.1 : ℂ) * arcF c lam B q with hh
  have zc : Continuous fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2 - c ^ 2 := by fun_prop
  have near0 : ∀ q : ℝ × ℝ, (q.1 < r ∨ q.1 ^ 2 + q.2 ^ 2 - c ^ 2 < η) → h =ᶠ[𝓝 q] fun _ => 0 := by
    rintro q (hq | hq)
    · filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hq] with p hp
      rw [hh]; simp only; rw [κ0 _ (le_of_lt hp)]; simp
    · filter_upwards [(isOpen_Iio.preimage zc).mem_nhds hq] with p hp
      rw [hh]; simp only; rw [arcF, h0 _ fun hp' => absurd hp'.1 (not_le.mpr hp)]; simp
  have fs : ∀ q : ℝ × ℝ, 0 < q.1 → ContDiffAt ℝ ∞ (arcF c lam B) q := by
    intro q hq
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => B (q.1 ^ 2 + q.2 ^ 2 - c ^ 2)) q :=
      (hB.comp (((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).sub contDiff_const)).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => lam / 2 * Real.arctan (q.2 / q.1)) q :=
      contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp q (contDiffAt_snd.div contDiffAt_fst hq.ne'))
    exact h1.mul (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp q h2)).cexp
  have hs : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.mpr fun q => by
    by_cases hq : q.1 < r ∨ q.1 ^ 2 + q.2 ^ 2 - c ^ 2 < η
    · exact contDiffAt_const.congr_of_eventuallyEq (near0 q hq)
    · rw [not_or, not_lt, not_lt] at hq
      exact ((Complex.ofRealCLM.contDiff.comp (κs.comp contDiff_fst)).contDiffAt).mul (fs q (hr0.trans_le hq.1))
  have hsupp : HasCompactSupport h := by
    refine HasCompactSupport.intro (K := Icc (-√(N + c ^ 2)) (√(N + c ^ 2)) ×ˢ Icc (-√(N + c ^ 2)) (√(N + c ^ 2))) (isCompact_Icc.prod isCompact_Icc) fun q hq => ?_
    rw [hh]; simp only
    rw [arcF, h0 _ fun hz => hq ?_]
    · simp
    · exact ⟨abs_le.mp (Real.abs_le_sqrt (by nlinarith [hz.2, sq_nonneg q.2])), abs_le.mp (Real.abs_le_sqrt (by nlinarith [hz.2, sq_nonneg q.1]))⟩
  have val : ∀ v ∈ Icc (-c) c, ∀ x, h (x, v) = if 0 < x then arcF c lam B (x, v) else 0 := by
    intro v hv x
    have hv2 : v ^ 2 ≤ c ^ 2 := by nlinarith [hv.1, hv.2]
    split_ifs with hx
    · by_cases hz : x ^ 2 + v ^ 2 - c ^ 2 < η
      · rw [hh]; simp only [arcF]; rw [h0 _ fun hp' => absurd hp'.1 (not_le.mpr hz)]; simp
      · rw [hh]; simp only
        rw [κ1 x (Real.sqrt_le_iff.mpr ⟨hx.le, by linarith [not_lt.mp hz]⟩)]; simp
    · rw [hh]; simp only; rw [κ0 x (by linarith)]; simp
  refine ⟨h, ⟨hs, hsupp⟩, fun v hv x => ?_, fun v hv x => ?_⟩
  · rw [val v hv x]; split_ifs with hx
    · rw [arcF, arctan_eq_ang (c := c) hx]
    · rfl
  · have S : Sm h := ⟨hs, hsupp⟩
    by_cases hq : x < r ∨ x ^ 2 + v ^ 2 - c ^ 2 < η
    · have e := near0 (x, v) hq
      have e1 : fderiv ℝ h (x, v) = 0 := by rw [e.fderiv_eq]; simp
      rw [ZS, dv, dx, e1, e.eq_of_nhds]; simp
    · rw [not_or, not_lt, not_lt] at hq
      have hx : 0 < x := hr0.trans_le hq.1
      have hs2 : x ^ 2 + v ^ 2 ≠ 0 := by positivity
      set E := Complex.exp (Complex.I * (lam / 2 * Real.arctan (v / x) : ℝ)) with hE
      have hBd := fun z => (hB.differentiable (by simp) z).hasDerivAt
      have d1 : HasDerivAt (fun x => arcF c lam B (x, v)) (((2 * x : ℝ) • deriv B (x ^ 2 + v ^ 2 - c ^ 2)) * E +
          B (x ^ 2 + v ^ 2 - c ^ 2) * (E * (Complex.I * (lam / 2 * (-v / (x ^ 2 + v ^ 2)) : ℝ)))) x := by
        have a1 : HasDerivAt (fun x : ℝ => x ^ 2 + v ^ 2 - c ^ 2) (2 * x) x := by simpa using ((hasDerivAt_pow 2 x).add_const (v ^ 2)).sub_const (c ^ 2)
        have a2 : HasDerivAt (fun x : ℝ => lam / 2 * Real.arctan (v / x)) (lam / 2 * (-v / (x ^ 2 + v ^ 2))) x := by
          refine (((((hasDerivAt_inv hx.ne').const_mul v).arctan).const_mul (lam / 2)).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
          · field_simp
          · simp only [div_eq_mul_inv]
        exact ((hBd _).scomp x a1).mul ((a2.ofReal_comp.const_mul Complex.I).cexp)
      have d2 : HasDerivAt (fun v => arcF c lam B (x, v)) (((2 * v : ℝ) • deriv B (x ^ 2 + v ^ 2 - c ^ 2)) * E +
          B (x ^ 2 + v ^ 2 - c ^ 2) * (E * (Complex.I * (lam / 2 * (x / (x ^ 2 + v ^ 2)) : ℝ)))) v := by
        have a1 : HasDerivAt (fun v : ℝ => x ^ 2 + v ^ 2 - c ^ 2) (2 * v) v := by simpa using ((hasDerivAt_pow 2 v).const_add (x ^ 2)).sub_const (c ^ 2)
        have a2 : HasDerivAt (fun v : ℝ => lam / 2 * Real.arctan (v / x)) (lam / 2 * (x / (x ^ 2 + v ^ 2))) v := by
          refine ((((hasDerivAt_id v).div_const x).arctan).const_mul (lam / 2)).congr_deriv ?_
          simp only [id]; field_simp
        exact ((hBd _).scomp v a1).mul ((a2.ofReal_comp.const_mul Complex.I).cexp)
      have vI : v ∈ Icc (-c) c := ⟨hv.1.le, hv.2.le⟩
      have g1 : dx h (x, v) = _ := (S.hasDerivAt_x x v).unique (d1.congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        rw [val v vI y, ite_eq_left (mem_Ioi.mp hy)]))
      have g2 : dv h (x, v) = _ := (S.hasDerivAt_v x v).unique (d2.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hv.1 hv.2] with w hw
        rw [val w ⟨hw.1.le, hw.2.le⟩ x, ite_eq_left hx]))
      rw [ZS, g1, g2, val v vI x, ite_eq_left hx, arcF]
      simp only [Complex.real_smul, ← hE]
      have hs3 : (x : ℂ) ^ 2 + (v : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hs2
      push_cast
      field_simp
      ring_nf
      simp only [Complex.I_sq]
      ring

end HalfStrip.FreeTail.Outer
