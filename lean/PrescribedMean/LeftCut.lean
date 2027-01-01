/-
The left end, part 47: the homogeneous solution, cut off on a logarithmic scale.
-/
import PrescribedMean.LeftHomog
import PrescribedMean.LeftTrialZero

namespace PrescribedMean.LeftCut

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner LeftDom LeftSmooth LeftHomog
open scoped ContDiff

/-- The properties of the cutoff function. -/
structure Eta (η : ℝ → ℝ) (D : ℝ) : Prop where
  sm : ContDiff ℝ 2 η
  nn : ∀ x, 0 ≤ η x
  le : ∀ x, η x ≤ 1
  one : ∀ x ∈ Icc (-1 : ℝ) (-(1 / 2)), η x = 1
  zero : ∀ x, x ≤ -(5 / 4) ∨ -(1 / 4) ≤ x → η x = 0
  dn : 0 ≤ D
  d1 : ∀ x, |deriv η x| ≤ D
  d2 : ∀ x, |deriv (deriv η) x| ≤ D

theorem exists_eta : ∃ η D, Eta η D := by
  obtain ⟨β, b1, b2, b3, b4, b5, D, hD, b6, b7⟩ := LeftTrialZero.exists_bump (a := -(5 / 4)) (b := -1) (c := -(1 / 2)) (d := -(1 / 4)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨β, D, b1, b2, b3, b4, b5, hD, b6, b7⟩

variable {η : ℝ → ℝ} {D L : ℝ} {j : ℕ}

/-- The function. -/
noncomputable def Fc (η : ℝ → ℝ) (j : ℕ) (L : ℝ) (p : ℝ × ℝ) : ℝ := F0 j p * η (Real.log (rr p) / L)

theorem F0_zero {p : ℝ × ℝ} (h : rr p = 0) : F0 j p = 0 := by rw [F0, h]; simp

theorem fc_small (h : Eta η D) (hL : 0 < L) {p : ℝ × ℝ} (hp : rr p < Real.exp (-(5 / 4) * L)) : Fc η j L p = 0 := by
  rcases (rr_nonneg p).eq_or_lt with h0 | h0
  · rw [Fc, F0_zero h0.symm, zero_mul]
  · rw [Fc, h.zero _ (Or.inl ?_), mul_zero]
    rw [div_le_iff₀ hL, ← Real.log_exp (-(5 / 4) * L)]
    exact Real.log_le_log h0 hp.le

theorem fc_large (h : Eta η D) (hL : 0 < L) {p : ℝ × ℝ} (hp : Real.exp (-(1 / 4) * L) ≤ rr p) : Fc η j L p = 0 := by
  rw [Fc, h.zero _ (Or.inr ?_), mul_zero]
  rw [le_div_iff₀ hL, ← Real.log_exp (-(1 / 4) * L)]
  exact Real.log_le_log (Real.exp_pos _) hp

theorem fc_le (h : Eta η D) (hL : 0 < L) (p : ℝ × ℝ) : |Fc η j L p| ≤ rr p ∧ |Fc η j L p| ≤ Real.exp (-(1 / 4) * L) := by
  have h1 : |Fc η j L p| ≤ rr p := by
    rcases (rr_nonneg p).eq_or_lt with h0 | h0
    · rw [Fc, F0_zero h0.symm, zero_mul, abs_zero]; exact rr_nonneg p
    · rw [Fc, abs_mul, abs_of_nonneg (h.nn _)]
      calc _ ≤ rr p * 1 := mul_le_mul (F0_le j h0) (h.le _) (h.nn _) h0.le
        _ = _ := mul_one _
  refine ⟨h1, ?_⟩
  rcases le_total (Real.exp (-(1 / 4) * L)) (rr p) with h2 | h2
  · rw [fc_large h hL h2, abs_zero]; exact (Real.exp_pos _).le
  · exact h1.trans h2

theorem fc_smooth (h : Eta η D) (hL : 0 < L) : ContDiff ℝ 2 (Fc η j L) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p = 0
  · have h0 : rr p < Real.exp (-(5 / 4) * L) := by rw [hp]; simp [rr, Real.exp_pos]
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt cont_rr continuous_const).mem_nhds h0] with q hq using fc_small h hL hq
  · have h0 := rr_pos hp
    have h1 : ContDiffAt ℝ 2 rr p := by
      unfold rr
      exact ContDiffAt.sqrt (by fun_prop) (Real.sqrt_pos.1 h0).ne'
    have h2 : ContDiffAt ℝ 2 (LeftHomog.I (2 * j + 1 + 1)) p := by
      have a : ContDiff ℝ 2 zz := by
        unfold zz
        exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
      exact (Complex.imCLM.contDiff.comp (a.pow (2 * j + 1 + 1))).contDiffAt
    exact (h2.div (h1.pow _) (pow_pos h0 _).ne').mul (h.sm.contDiffAt.comp p ((h1.log h0.ne').div_const L))

theorem ell_ds {f : ℝ → ℝ} (hf : Differentiable ℝ f) {s t : ℝ} (h : 0 < rr (s, t)) :
    HasDerivAt (fun x => f (Real.log (rr (x, t)) / L)) (deriv f (Real.log (rr (s, t)) / L) * (s / rr (s, t) ^ 2 / L)) s := by
  refine ((hf _).hasDerivAt.comp s (((rr_ds h).log h.ne').div_const L)).congr_deriv ?_
  field_simp

theorem ell_dt {f : ℝ → ℝ} (hf : Differentiable ℝ f) {s t : ℝ} (h : 0 < rr (s, t)) :
    HasDerivAt (fun x => f (Real.log (rr (s, x)) / L)) (deriv f (Real.log (rr (s, t)) / L) * (t / rr (s, t) ^ 2 / L)) t := by
  refine ((hf _).hasDerivAt.comp t (((rr_dt h).log h.ne').div_const L)).congr_deriv ?_
  field_simp

/-- The commutator. -/
theorem comm (h : Eta η D) (hL : 1 ≤ L) {p : ℝ × ℝ} (hp : p ≠ 0) :
    |Fm (Fc η j L) p - (4 * ((j + 1 : ℕ) : ℝ) ^ 2 - 1) * (cw p * Fc η j L p)| ≤ (8 * j + 9) * D / (rr p * L) := by
  have hL0 : 0 < L := by linarith
  have h1 : Differentiable ℝ η := h.sm.differentiable (by norm_num)
  have h2 : Differentiable ℝ (deriv η) := (h.sm.deriv' (n := 1)).differentiable (by norm_num)
  have hr := rr_pos hp
  obtain ⟨s, t⟩ := p
  set r := rr (s, t) with hrd
  set x := Real.log r / L with hx
  have key := fm_of (fc_smooth (j := j) h hL0) isOpen_compl_singleton
    (S := fun q => S0 j q * η (Real.log (rr q) / L) + F0 j q * (deriv η (Real.log (rr q) / L) * (q.1 / rr q ^ 2 / L)))
    (fun q hq => (F0_ds j (rr_pos hq)).mul (ell_ds h1 (rr_pos hq))) hp
    (((S0_dt j hr).mul (ell_dt h1 hr)).add ((F0_dt j hr).mul ((ell_dt h2 hr).mul (((hasDerivAt_const t s).div ((rr_dt hr).pow 2) (pow_pos hr 2).ne').div_const L))))
  rw [key]
  have e : ∀ A : ℝ, A = S0 j (s, t) * (deriv η x * (t / r ^ 2 / L)) + T0 j (s, t) * (deriv η x * (s / r ^ 2 / L)) + F0 j (s, t) * (deriv (deriv η) x * (t / r ^ 2 / L) * (s / r ^ 2 / L))
      - F0 j (s, t) * (deriv η x * (2 * s * t / r ^ 4 / L)) → |A| ≤ (8 * j + 9) * D / (r * L) := fun A hA => by
    have q1 : |s / r ^ 2 / L| ≤ 1 / (r * L) := by
      rw [abs_div, abs_div, abs_of_pos hL0, abs_of_pos (pow_pos hr 2), div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right (fst_le (s, t)) (show 0 ≤ r * L by positivity)
      simp only at this; rw [← hrd] at this; linarith
    have q2 : |t / r ^ 2 / L| ≤ 1 / (r * L) := by
      rw [abs_div, abs_div, abs_of_pos hL0, abs_of_pos (pow_pos hr 2), div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right (snd_le (s, t)) (show 0 ≤ r * L by positivity)
      simp only at this; rw [← hrd] at this; linarith
    have q0 : 0 ≤ 1 / (r * L) := by positivity
    have D0 := h.dn
    have G0 : (0 : ℝ) ≤ 4 * j + 3 := by positivity
    have w1 : |S0 j (s, t) * (deriv η x * (t / r ^ 2 / L))| ≤ (4 * j + 3) * (D * (1 / (r * L))) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (S0_le j hr) (mul_le_mul (h.d1 x) q2 (abs_nonneg _) D0) (by positivity) G0
    have w2 : |T0 j (s, t) * (deriv η x * (s / r ^ 2 / L))| ≤ (4 * j + 3) * (D * (1 / (r * L))) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (T0_le j hr) (mul_le_mul (h.d1 x) q1 (abs_nonneg _) D0) (by positivity) G0
    have w3 : |F0 j (s, t) * (deriv (deriv η) x * (t / r ^ 2 / L) * (s / r ^ 2 / L))| ≤ D * (1 / (r * L)) := by
      rw [abs_mul, abs_mul, abs_mul]
      calc _ ≤ r * (D * (1 / (r * L)) * (1 / (r * L))) := mul_le_mul (F0_le j hr) (mul_le_mul (mul_le_mul (h.d2 x) q2 (abs_nonneg _) D0) q1 (abs_nonneg _) (by positivity)) (by positivity) hr.le
        _ = D * (1 / (r * L)) * (1 / L) := by field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one hL0).2 hL)
    have w4 : |F0 j (s, t) * (deriv η x * (2 * s * t / r ^ 4 / L))| ≤ 2 * (D * (1 / (r * L))) := by
      have e2 : 2 * s * t / r ^ 4 / L = 2 * L * (s / r ^ 2 / L) * (t / r ^ 2 / L) := by field_simp
      rw [e2, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * L by positivity)]
      calc _ ≤ r * (D * (2 * L * (1 / (r * L)) * (1 / (r * L)))) := mul_le_mul (F0_le j hr) (mul_le_mul (h.d1 x) (mul_le_mul (mul_le_mul_of_nonneg_left q1 (by positivity)) q2 (abs_nonneg _) (by positivity)) (by positivity) D0) (by positivity) hr.le
        _ = _ := by field_simp
    rw [hA]
    refine (abs_sub _ _).trans ?_
    have a1 := abs_add_le (S0 j (s, t) * (deriv η x * (t / r ^ 2 / L)) + T0 j (s, t) * (deriv η x * (s / r ^ 2 / L))) (F0 j (s, t) * (deriv (deriv η) x * (t / r ^ 2 / L) * (s / r ^ 2 / L)))
    have a2 := abs_add_le (S0 j (s, t) * (deriv η x * (t / r ^ 2 / L))) (T0 j (s, t) * (deriv η x * (s / r ^ 2 / L)))
    have e3 : (8 * (j : ℝ) + 9) * D / (r * L) = (4 * j + 3) * (D * (1 / (r * L))) + (4 * j + 3) * (D * (1 / (r * L))) + D * (1 / (r * L)) + 2 * (D * (1 / (r * L))) := by ring
    rw [e3]; linarith
  refine e _ ?_
  simp only [Fc, Pi.pow_apply, ← hrd, ← hx]
  field_simp
  ring

end PrescribedMean.LeftCut
