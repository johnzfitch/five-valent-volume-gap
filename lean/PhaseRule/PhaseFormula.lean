/-
The logarithmic derivative of `Q` off the real axis in digamma functions, and its symmetries.
-/
import PhaseRule.Defs
import PhaseRule.PhaseDigamma

namespace PhaseRule.PhaseAux

open Complex Filter Topology ComplexConjugate

/-- The logarithmic derivative of `𝒢`. -/
noncomputable def logG (D : Fin 3 → ℝ) (z : ℂ) : ℂ := 2 * digamma (1 + z) - 1 / 2 * ∑ i, digamma ((1 + D i + z) / 2)

lemma ne_neg_of_im {s : ℂ} (hs : s.im ≠ 0) (m : ℕ) : s ≠ -m := fun h => hs (by rw [h]; simp)

lemma im_one_add {z : ℂ} (hz : z.im ≠ 0) : (1 + z).im ≠ 0 := by simpa using hz

lemma im_half {z : ℂ} (hz : z.im ≠ 0) (d : ℝ) : ((1 + d + z) / 2).im ≠ 0 := by
  rw [show ((1 + d + z) / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * (1 + d + z) by push_cast; ring, im_ofReal_mul]
  simpa using hz

lemma hasDerivAt_half (d : ℝ) (z : ℂ) : HasDerivAt (fun z : ℂ => (1 + d + z) / 2) (1 / 2) z :=
  ((hasDerivAt_id' z).const_add _).div_const 2

variable (D : Fin 3 → ℝ)

lemma analyticAt_calG {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ (calG D) z := by
  have h1 : AnalyticAt ℂ (fun z => Gamma (1 + z)) z :=
    AnalyticAt.comp (g := Gamma) (f := fun z : ℂ => 1 + z) (analyticAt_Gamma (ne_neg_of_im (im_one_add hz))) (by fun_prop)
  have h2 : ∀ i ∈ Finset.univ, AnalyticAt ℂ (fun z => Gamma ((1 + D i + z) / 2)) z := fun i _ =>
    AnalyticAt.comp (g := Gamma) (f := fun z : ℂ => (1 + D i + z) / 2) (analyticAt_Gamma (ne_neg_of_im (im_half hz (D i)))) (by fun_prop)
  exact (h1.pow 2).div (Finset.analyticAt_fun_prod _ h2)
    (Finset.prod_ne_zero_iff.2 fun i _ => Gamma_ne_zero (ne_neg_of_im (im_half hz (D i))))

lemma calG_ne_zero {z : ℂ} (hz : z.im ≠ 0) : calG D z ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (Gamma_ne_zero (ne_neg_of_im (im_one_add hz))))
    (Finset.prod_ne_zero_iff.2 fun i _ => Gamma_ne_zero (ne_neg_of_im (im_half hz (D i))))

lemma logDeriv_calG {z : ℂ} (hz : z.im ≠ 0) : logDeriv (calG D) z = logG D z := by
  have hn1 := ne_neg_of_im (im_one_add hz)
  have hn2 := fun i => ne_neg_of_im (im_half hz (D i))
  have h1 : DifferentiableAt ℂ (fun z => Gamma (1 + z)) z :=
    (differentiableAt_Gamma _ hn1).comp (f := fun z : ℂ => 1 + z) z (by fun_prop)
  have h2 : ∀ i ∈ Finset.univ, DifferentiableAt ℂ (fun z => Gamma ((1 + D i + z) / 2)) z := fun i _ =>
    (differentiableAt_Gamma _ (hn2 i)).comp (f := fun z : ℂ => (1 + D i + z) / 2) z (by fun_prop)
  have h3 : ∀ i ∈ Finset.univ, Gamma ((1 + D i + z) / 2) ≠ 0 := fun i _ => Gamma_ne_zero (hn2 i)
  have h4 := logDeriv_fun_div (f := fun z => Gamma (1 + z) ^ 2) (g := fun z => ∏ i, Gamma ((1 + D i + z) / 2)) z
    (pow_ne_zero _ (Gamma_ne_zero hn1)) (Finset.prod_ne_zero_iff.2 h3) (h1.pow 2) (DifferentiableAt.fun_finsetProd h2)
  have h5 : calG D = fun z => Gamma (1 + z) ^ 2 / ∏ i, Gamma ((1 + D i + z) / 2) := rfl
  rw [h5, h4, logDeriv_fun_pow h1, logDeriv_fun_prod h3 h2, ((hasDerivAt_id' z).const_add 1).logDeriv_Gamma hn1, logG, Finset.mul_sum]
  congr 1
  · push_cast; ring
  · exact Finset.sum_congr rfl fun i _ => (hasDerivAt_half (D i) z).logDeriv_Gamma (hn2 i)

lemma neg_im_ne {z : ℂ} (hz : z.im ≠ 0) : (-z).im ≠ 0 := by simpa using hz

lemma analyticAt_calG_neg {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ (fun z => calG D (-z)) z :=
  AnalyticAt.comp (g := calG D) (f := fun z : ℂ => -z) (analyticAt_calG D (neg_im_ne hz)) (by fun_prop)

lemma analyticAt_bigQ {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ (bigQ D) z :=
  (analyticAt_calG D hz).div (analyticAt_calG_neg D hz) (calG_ne_zero D (neg_im_ne hz))

lemma bigQ_ne_zero {z : ℂ} (hz : z.im ≠ 0) : bigQ D z ≠ 0 := div_ne_zero (calG_ne_zero D hz) (calG_ne_zero D (neg_im_ne hz))

lemma analyticAt_logDeriv_bigQ {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ (logDeriv (bigQ D)) z :=
  (analyticAt_bigQ D hz).deriv.div (analyticAt_bigQ D hz) (bigQ_ne_zero D hz)

lemma logDeriv_bigQ {z : ℂ} (hz : z.im ≠ 0) : logDeriv (bigQ D) z = logG D z + logG D (-z) := by
  have h5 : bigQ D = fun z => calG D z / calG D (-z) := rfl
  rw [h5, logDeriv_fun_div (f := calG D) (g := fun z => calG D (-z)) z (calG_ne_zero D hz) (calG_ne_zero D (neg_im_ne hz)) (analyticAt_calG D hz).differentiableAt
    (analyticAt_calG_neg D hz).differentiableAt, logDeriv_comp_neg, logDeriv_calG D hz, logDeriv_calG D (neg_im_ne hz), sub_neg_eq_add]

lemma logG_conj (z : ℂ) : logG D (conj z) = conj (logG D z) := by
  have h1 : (1 + conj z) = conj (1 + z) := by simp
  have h2 : ∀ i, (1 + D i + conj z) / 2 = conj ((1 + D i + z) / 2) := fun i => by simp [map_ofNat]
  simp only [logG, h1, h2, digamma_conj]
  simp [map_ofNat]

lemma re_logDeriv_bigQ (r : ℝ) {p : ℝ} (hp : p ≠ 0) :
    phaseDeriv D r p = (logG D (r + p * I) + logG D (-r + p * I)).re := by
  have hz : ((r : ℂ) + p * I).im ≠ 0 := by simpa using hp
  have h1 : (-((r : ℂ) + p * I)) = conj (-(r : ℂ) + p * I) := by simp; ring
  rw [phaseDeriv, logDeriv_bigQ D hz, h1, logG_conj, add_re, add_re, conj_re]

lemma phaseDeriv_neg (r p : ℝ) : phaseDeriv D r (-p) = phaseDeriv D r p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have h1 : ((r : ℂ) + ((-p : ℝ) : ℂ) * I) = conj ((r : ℂ) + p * I) := by simp
  have h2 : (-(r : ℂ) + ((-p : ℝ) : ℂ) * I) = conj (-(r : ℂ) + p * I) := by simp
  rw [re_logDeriv_bigQ D r hp, re_logDeriv_bigQ D r (neg_ne_zero.2 hp), h1, h2, logG_conj, logG_conj, ← map_add, conj_re]

/-- One half of the asymptotic formula: `Re (𝒢'/𝒢)(x + ip) = (log p + 3 log 2) / 2 + o(1)`. -/
lemma tendsto_re_logG (x : ℝ) : Tendsto (fun p : ℝ => (logG D (x + p * I)).re - 1 / 2 * Real.log p) atTop (𝓝 (3 / 2 * Real.log 2)) := by
  have h1 := (tendsto_re_digamma (1 + x)).const_mul 2
  have h2 : ∀ i, Tendsto (fun p : ℝ => (digamma ((((1 + D i + x) / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ) * I)).re - Real.log (p / 2)) atTop (𝓝 0) :=
    fun i => (tendsto_re_digamma ((1 + D i + x) / 2)).comp (tendsto_id.atTop_div_const two_pos)
  have h3 := (h1.sub ((tendsto_finsetSum Finset.univ fun i _ => h2 i).const_mul (1 / 2))).add_const (3 / 2 * Real.log 2)
  simp only [Finset.sum_const_zero, mul_zero, sub_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  have h4 : ((1 + x : ℝ) : ℂ) + p * I = 1 + (x + p * I) := by push_cast; ring
  have h5 : ∀ i, (((1 + D i + x) / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ) * I = (1 + D i + (x + p * I)) / 2 := fun i => by push_cast; ring
  have h6 : (logG D (x + p * I)).re = 2 * (digamma (1 + (x + p * I))).re - 1 / 2 * ∑ i, (digamma ((1 + D i + (x + p * I)) / 2)).re := by
    rw [logG, sub_re, ← re_sum, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, show (1 / ((2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      re_ofReal_mul, re_ofReal_mul]
  simp only [h4, h5, h6, Finset.sum_sub_distrib, Real.log_div hp.ne' two_ne_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

/-- `φ_r'(p) = log p + 3 log 2 + o(1)`, for all differences and frequencies. -/
theorem tendsto_phaseDeriv (r : ℝ) : Tendsto (fun p => phaseDeriv D r p - Real.log p) atTop (𝓝 (3 * Real.log 2)) := by
  have h1 := (tendsto_re_logG D r).add (tendsto_re_logG D (-r))
  rw [show 3 / 2 * Real.log 2 + 3 / 2 * Real.log 2 = 3 * Real.log 2 by ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  rw [re_logDeriv_bigQ D r hp.ne', add_re]
  push_cast
  ring

end PhaseRule.PhaseAux
