/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemmas 3.1 and 3.2.
-/
import SharpHalfGap.LemmaEnd
import SharpHalfGap.LemmaApproxR
import SharpHalfGap.PhaseTail
import SharpHalfGap.Phase

namespace SharpHalfGap

open MeasureTheory Set Filter Topology

/-- `cos²`. -/
noncomputable def cosSq (θ : ℝ) : ℝ := Real.cos θ ^ 2

/-- `sin²`. -/
noncomputable def sinSq (θ : ℝ) : ℝ := Real.sin θ ^ 2

/-- `θ`, the angle from the left end: `θ' = ω + ω² D sin 2θ + ω³ D² cos² θ`, `θ(0) = 0`. -/
noncomputable def thetaM (d M : ℕ) (w x : ℝ) : ℝ := angle cosSq (coefD d M) w x

/-- `φ`, the angle from the right end: the same equation with `D(L - y)` and `sin²`. -/
noncomputable def phiM (d M : ℕ) (w y : ℝ) : ℝ := angle sinSq (coefR d M) w y

/-- `Ψ_M(ω) = θ(L/2) + φ(L/2)`. -/
noncomputable def psiM (d M : ℕ) (w : ℝ) : ℝ := thetaM d M w (lenL d M / 2) + phiM d M w (lenL d M / 2)

/-- `δ_L(ω) = lim (θ_a(x) - ω x)`. -/
noncomputable def deltaL (d : ℕ) (w : ℝ) : ℝ := endPhase cosSq (coefA d) w

/-- `δ_R(ω) = lim (φ_b(y) - ω y)`. -/
noncomputable def deltaR (d : ℕ) (w : ℝ) : ℝ := endPhase sinSq (coefB d) w

lemma trigL : Trig cosSq fun x => -Real.sin (2 * x) := trig_cos
lemma trigR : Trig sinSq fun x => Real.sin (2 * x) := trig_sin

variable {d M : ℕ}

lemma coefD_ae (d M : ℕ) : ∀ᵐ x : ℝ, |coefD d M x| ≤ 2 + 2 * hn M ∧ (x ∉ Ioo 0 (lenL d M) → coefD d M x = 0) := by
  have h0 : 0 ≤ hn M := by unfold hn; positivity
  filter_upwards [ae_off (uF d M)] with x hx
  have hout : x ∉ Ioo 0 (lenL d M) → coefD d M x = 0 := fun h => coefD_outside (by
    by_contra hc; push Not at hc; exact h hc)
  refine ⟨?_, hout⟩
  by_cases h : x ∈ Ioo 0 (lenL d M)
  · rcases lt_or_ge x (uF d M 0) with h1 | h1
    · rw [coefD_first ⟨h.1, h1⟩, abs_neg, abs_of_pos h.1]
      linarith [(uF_zero_nonneg d M).2]
    · rcases exists_cell (v := uF d M) M.zero_le h1 h.2.le with ⟨i, -, hi, hx'⟩ | ⟨i, -, -, hx'⟩
      · rw [coefD_cell' hi hx']
        have a1 := abs_dF_crude d M (show i + 1 ≤ M by omega)
        have a2 := phMu_le d M i
        have a3 : (1 : ℝ) / ((i : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [i.cast_nonneg (α := ℝ)]
        have a4 := uF_succ d M i
        have := abs_le.1 a1
        rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2]
      · exact absurd hx' (hx i)
  · rw [hout h, abs_zero]; positivity

lemma coef_bdd {E : ℝ → ℝ} (hm : Measurable E) {B L : ℝ}
    (h : ∀ᵐ x : ℝ, |E x| ≤ B ∧ (x ∉ Ioo 0 L → E x = 0)) : Coef E := by
  refine ⟨hm, ?_⟩
  have i : Integrable ((Ioo (0 : ℝ) L).indicator fun _ => (1 + L) ^ 2 * (B + B ^ 2)) := by
    rw [integrable_indicator_iff measurableSet_Ioo]; exact integrableOn_const (by simp)
  refine Integrable.mono' i.integrableOn (by unfold en; fun_prop : Measurable _).aestronglyMeasurable
    (ae_restrict_of_ae ?_)
  filter_upwards [h] with x hx
  have h0 := en_nonneg E x
  by_cases hx' : x ∈ Ioo 0 L
  · rw [indicator_of_mem hx', Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : en E x ≤ B + B ^ 2 := by
      unfold en
      have := pow_le_pow_left₀ (abs_nonneg _) hx.1 2
      rw [sq_abs] at this; linarith [hx.1]
    have h2 : (1 + x) ^ 2 ≤ (1 + L) ^ 2 := pow_le_pow_left₀ (by linarith [hx'.1]) (by linarith [hx'.2]) 2
    exact mul_le_mul h2 h1 h0 (by positivity)
  · rw [indicator_of_notMem hx']
    unfold en; rw [hx.2 hx']; simp

lemma coefD_coef (d M : ℕ) : Coef (coefD d M) := coef_bdd (coefD_measurable d M) (coefD_ae d M)

lemma coefR_coef (d M : ℕ) : Coef (coefR d M) := by
  refine coef_bdd (B := 2 + 2 * hn M) (L := lenL d M) (coefR_measurable d M) ?_
  have := (Measure.measurePreserving_sub_left volume (lenL d M)).quasiMeasurePreserving.ae (coefD_ae d M)
  filter_upwards [this] with x hx
  refine ⟨hx.1, fun h => hx.2 fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩⟩

lemma lenL_pos (hM : 1 ≤ M) : 0 < lenL d M := by
  have h1 := (uF_zero_nonneg d M).1
  have h2 := uF_strictMono d M (show 0 < M by omega)
  unfold lenL; linarith

/-- The constants in Lemma 3.1. -/
theorem approx_all (hd : d = 1 ∨ d = 2) : ∃ K : ℝ, ∀ M : ℕ, 1 ≤ M →
    (IntervalIntegrable (errF (coefD d M) (coefA d)) volume 0 (lenL d M / 2) ∧
      ∫ x in 0..lenL d M / 2, errF (coefD d M) (coefA d) x ≤ K * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1))) ∧
    (IntervalIntegrable (errF (coefR d M) (coefB d)) volume 0 (lenL d M / 2) ∧
      ∫ x in 0..lenL d M / 2, errF (coefR d M) (coefB d) x ≤ K * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1))) := by
  have hg : ∀ M : ℕ, 1 ≤ M → 0 < Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1) := fun M hM => by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    exact (log_sqrt_facts (by linarith)).2.2.2
  obtain ⟨K1, h1⟩ := all_of_large (M₀ := 1000) hg fun M hM => (left_approx hd hM).2
  obtain ⟨K2, h2⟩ := all_of_large (M₀ := 1000) hg fun M hM => (right_approx hd hM).2
  refine ⟨max K1 K2, fun M hM => ?_⟩
  have hL := (lenL_pos (d := d) hM).le
  refine ⟨⟨(coefD_coef d M).errF_int (coefA_coef d) (by linarith), (h1 M hM).trans ?_⟩,
    (coefR_coef d M).errF_int (coefB_coef (by omega)) (by linarith), (h2 M hM).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hg M hM).le
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hg M hM).le

/-- (3.7): `L = ℓ_d + O(1/p)`. -/
theorem lenL_sub_ell (hd : d = 1 ∨ d = 2) (hM : 1 ≤ M) : |lenL d M - phaseEll d M| ≤ 4 / ((M : ℝ) + 1) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : (0 : ℝ) < (M : ℝ) + 1 := by linarith
  have g1 := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant M
  have g2 := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' M
  unfold Real.eulerMascheroniSeq at g1
  unfold Real.eulerMascheroniSeq' at g2
  rw [ite_eq_right (by omega), ← hn_eq] at g2
  rw [← hn_eq] at g1
  have s := (log_unit_step (show (0 : ℝ) < M by linarith)).2
  have s2 : 1 / (M : ℝ) ≤ 2 * (1 / (M + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ (by linarith) hp]; linarith
  have e4 : 4 / ((M : ℝ) + 1) = 4 * (1 / (M + 1)) := by ring
  have hpos : 0 < 1 / ((M : ℝ) + 1) := by positivity
  rw [e4]
  rcases hd with rfl | rfl
  · obtain ⟨b1, b2⟩ := tail_sum_bounds M
    have hU : lenL 1 M = hn M - ∑ i ∈ Finset.range M, 1 / ((M : ℝ) + 2 + i) := by
      rw [lenL, uF_first, fU, hn, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => fMu_eq M i
    rw [hU]; unfold phaseEll; push_cast
    rw [abs_le]; constructor <;> linarith
  · have hU : lenL 2 M = hn M + 1 / 2 * (1 / ((M : ℝ) + 1)) := by
      unfold lenL
      rw [uF_eq_vL, Finset.sum_eq_zero, sub_zero]
      · simp [vL, hL]; ring
      · intro i _; simp [mI, phMu]
    rw [hU]; unfold phaseEll; push_cast
    rw [abs_le]; constructor <;> linarith

/-- The uniform statement of Lemma 3.2. -/
theorem match_all (hd : d = 1 ∨ d = 2) {W : ℝ} (hW : 0 ≤ W) : ∃ K : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ w : ℝ, |w| ≤ W →
    |psiM d M w - (w * phaseEll d M + deltaL d w + deltaR d w)| ≤
      K * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1)) ∧
    DifferentiableAt ℝ (psiM d M) w ∧ |deriv (psiM d M) w - lenL d M| ≤ K := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨K₁, h1⟩ := approx_all hd
  obtain ⟨A, A0, hA⟩ := one_end (coefA_coef d) trigL (fun y hy => coefA_abs (by linarith)) K₁ hW
  obtain ⟨B, B0, hB⟩ := one_end (coefB_coef hd1) trigR (fun y hy => by
    rw [abs_of_nonneg (coefB_le_log hd1 (by linarith)).1]; exact coefB_exp hd1 hy) K₁ hW
  refine ⟨A + B + 8 * W, fun M hM w hw => ?_⟩
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hp : 2 ≤ (M : ℝ) + 1 := by linarith
  obtain ⟨⟨-, a1⟩, -, b1⟩ := h1 M hM
  obtain ⟨l1, l2⟩ := lenL_bounds hd hM
  have hT : 0 ≤ lenL d M / 2 := by linarith [lenL_pos (d := d) hM]
  obtain ⟨a2, a3⟩ := hA _ _ _ (coefD_coef d M) hp hT (by linarith) (by linarith) a1 w hw
  obtain ⟨b2, b3⟩ := hB _ _ _ (coefR_coef d M) hp hT (by linarith) (by linarith) b1 w hw
  have hell := lenL_sub_ell hd hM
  obtain ⟨n1, n2, -, n4⟩ := log_sqrt_facts hp
  have da := (coefD_coef d M).angle_deriv trigL w hT
  have db := (coefR_coef d M).angle_deriv trigR w hT
  have hdp : HasDerivAt (psiM d M) (deriv (fun w => angle cosSq (coefD d M) w (lenL d M / 2) - w * (lenL d M / 2)) w +
      deriv (fun w => angle sinSq (coefR d M) w (lenL d M / 2) - w * (lenL d M / 2)) w + lenL d M) w := by
    have h := (da.hasDerivAt.add db.hasDerivAt).add ((hasDerivAt_id w).mul_const (lenL d M))
    rw [one_mul] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply, id]; unfold psiM thetaM phiM; ring
  refine ⟨?_, hdp.differentiableAt, ?_⟩
  · have e : psiM d M w - (w * phaseEll d M + deltaL d w + deltaR d w) =
        (angle cosSq (coefD d M) w (lenL d M / 2) - w * (lenL d M / 2) - endPhase cosSq (coefA d) w) +
        (angle sinSq (coefR d M) w (lenL d M / 2) - w * (lenL d M / 2) - endPhase sinSq (coefB d) w) +
        w * (lenL d M - phaseEll d M) := by unfold psiM thetaM phiM deltaL deltaR; ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have h3 : |w * (lenL d M - phaseEll d M)| ≤ 8 * W * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1)) := by
      rw [abs_mul]
      have : 4 / ((M : ℝ) + 1) ≤ 8 * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1)) := by
        rw [show 4 / ((M : ℝ) + 1) = 4 * (1 / (M + 1)) by ring]; linarith
      calc _ ≤ W * (8 * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1))) :=
            mul_le_mul hw (hell.trans this) (abs_nonneg _) hW
        _ = _ := by ring
    linarith
  · rw [hdp.deriv, add_sub_cancel_right]
    exact (abs_add_le _ _).trans (by linarith)

end SharpHalfGap
