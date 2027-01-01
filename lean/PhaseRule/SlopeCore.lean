/-
"One Equation for the Five-Spin Strip" (`phase.tex`), Section 6, and "Six Coefficients of One Level" (`six.tex`), Section 2: the derivative of the
phase of a pattern in digamma functions at the six positive arguments `(1 + |D_i ± r|) / 2`, and its value at `p = 0`.
-/
import PhaseRule.Phase
import PhaseRule.MainDefs

namespace PhaseRule.Slope

open Complex Filter Topology ComplexConjugate

/-- The reflection `Re ψ(x + iv) = Re ψ(1 - x + iv)` for integral and half-odd `x`. -/
theorem re_digamma_reflect {x v : ℝ} {k : ℤ} (hx : 2 * x = k) (hv : v ≠ 0) :
    (digamma (x + v * I)).re = (digamma ((1 - x : ℝ) + v * I)).re := by
  have h1 : ∀ n : ℤ, (x + v * I : ℂ) ≠ n := fun n h => hv (by simpa using congrArg im h)
  have h2 : ((1 - x : ℝ) + v * I : ℂ) = conj (1 - (x + v * I)) := by
    apply Complex.ext <;> simp
  have h3 : conj (cot (Real.pi * (x + v * I))) = -cot (Real.pi * (x + v * I)) := by
    have hx' : (2 * x : ℂ) = k := by exact_mod_cast hx
    rw [← cot_conj, show conj (Real.pi * (x + v * I) : ℂ) = k * Real.pi - Real.pi * (x + v * I) by
      rw [← hx']; simp only [map_mul, map_add, conj_ofReal, conj_I]; ring, cot, cot, sin_sub, cos_sub, sin_int_mul_pi]
    have hc : cos (k * Real.pi) ≠ 0 := fun h => by
      have := sin_sq_add_cos_sq (k * Real.pi : ℂ)
      rw [h, sin_int_mul_pi] at this
      norm_num at this
    rw [zero_mul, zero_mul, add_zero, zero_sub, div_neg, mul_div_mul_left _ _ hc]
  have h4 : (cot (Real.pi * (x + v * I))).re = 0 := by
    have := congrArg re h3
    rw [conj_re, neg_re] at this
    linarith
  rw [h2, PhaseAux.digamma_conj, conj_re, digamma_one_sub h1, add_re, re_ofReal_mul, h4]
  simp

/-- A function with `F(x) = F(1 - x)` for integral and half-odd `x`, at the two arguments of a signed difference `e / 2`. -/
theorem pair_abs {F : ℝ → ℝ} (hF : ∀ (x : ℝ) (k : ℤ), 2 * x = k → F x = F (1 - x)) (e : ℤ) (R : ℕ) (h : (e - R) % 2 = 0) :
    F ((1 + (e : ℝ) / 2 + R / 2) / 2) + F ((1 + (e : ℝ) / 2 - R / 2) / 2) =
      F ((1 + ((e.natAbs : ℝ) + R) / 2) / 2) + F ((1 + |(e.natAbs : ℝ) - R| / 2) / 2) := by
  obtain ⟨c, hc⟩ : ∃ c, e = R + 2 * c := ⟨(e - R) / 2, by omega⟩
  have hc' : (e : ℝ) = R + 2 * c := by exact_mod_cast hc
  have key : ∀ t : ℝ, (∃ k : ℤ, t = 2 * k) → F ((1 + t / 2) / 2) = F ((1 + |t| / 2) / 2) := by
    rintro t ⟨k, hk⟩
    rcases abs_choice t with ht | ht <;> rw [ht]
    rw [hF ((1 + t / 2) / 2) (1 + k) (by push_cast; rw [hk]; ring)]
    congr 1; ring
  have hR : (0 : ℝ) ≤ R := R.cast_nonneg
  have ha : ((e.natAbs : ℕ) : ℝ) = |(e : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [ha]
  rw [show (1 + (e : ℝ) / 2 + R / 2) / 2 = (1 + ((e : ℝ) + R) / 2) / 2 by ring,
    show (1 + (e : ℝ) / 2 - R / 2) / 2 = (1 + ((e : ℝ) - R) / 2) / 2 by ring,
    key ((e : ℝ) + R) ⟨R + c, by push_cast; rw [hc']; ring⟩, key ((e : ℝ) - R) ⟨c, by rw [hc']; ring⟩]
  rcases le_total 0 (e : ℝ) with he | he
  · rw [abs_of_nonneg he, abs_of_nonneg (add_nonneg he hR)]
  · rw [abs_of_nonpos he, show (-(e : ℝ) - R) = -(e + R) by ring, abs_neg, show |(e : ℝ) - R| = -e + R by
      rw [abs_of_nonpos (by linarith)]; ring, add_comm]

/-- Twice the three signed differences. -/
def signedD (m dn : ℕ) (lam : ℤ) : Fin 3 → ℤ := ![2 * m + dn, 2 * m - dn, lam]

lemma triple_eq (m dn : ℕ) (lam : ℤ) (i : Fin 3) : triple m dn lam i = (signedD m dn lam i : ℝ) / 2 := by
  fin_cases i <;> simp [triple, signedD] <;> ring

lemma signedD_parity {m dn : ℕ} {lam : ℤ} {R : ℕ} (hpar : (lam - dn) % 2 = 0) (hR : R % 2 = dn % 2) (i : Fin 3) :
    (signedD m dn lam i - R) % 2 = 0 := by
  fin_cases i <;> simp [signedD] <;> omega

/-- The derivative of the phase as a holomorphic function near `p = 0`, for the doubled absolute differences `t`. -/
noncomputable def holo (t : Fin 3 → ℕ) (R : ℕ) (z : ℂ) : ℂ :=
  2 * (digamma (((R : ℝ) / 2 : ℝ) + z * I) + digamma (((R : ℝ) / 2 + 1 : ℝ) + z * I)) -
    1 / 2 * ∑ i, (digamma (((1 + ((t i : ℝ) + R) / 2) / 2 : ℝ) + z * (I / 2)) + digamma (((1 + |(t i : ℝ) - R| / 2) / 2 : ℝ) + z * (I / 2)))

/-- Display (11) of `six.tex`: the derivative of the phase at the six positive arguments. -/
theorem phaseDeriv_eq_holo {m dn : ℕ} {lam : ℤ} {R : ℕ} (hpar : (lam - dn) % 2 = 0) (hR : R % 2 = dn % 2) {p : ℝ} (hp : 0 < p) :
    phaseDeriv (triple m dn lam) (R / 2) p = (holo (fun i => (signedD m dn lam i).natAbs) R p).re := by
  have h1 : (digamma (1 - ((R / 2 : ℝ) : ℂ) + p * I)).re = (digamma (((R : ℝ) / 2 : ℝ) + p * I)).re := by
    rw [re_digamma_reflect (x := (R : ℝ) / 2) (k := R) (by push_cast; ring) hp.ne']
    push_cast; rfl
  have h2 : ∀ i, (digamma ((1 + (triple m dn lam i : ℂ) + ((R / 2 : ℝ) : ℂ) + p * I) / 2)).re +
      (digamma ((1 + (triple m dn lam i : ℂ) - ((R / 2 : ℝ) : ℂ) + p * I) / 2)).re =
      (digamma (((1 + (((signedD m dn lam i).natAbs : ℝ) + R) / 2) / 2 : ℝ) + p * (I / 2))).re +
        (digamma (((1 + |((signedD m dn lam i).natAbs : ℝ) - R| / 2) / 2 : ℝ) + p * (I / 2))).re := fun i => by
    have h3 := pair_abs (F := fun x => (digamma (x + (p / 2 : ℝ) * I)).re)
      (fun x k hk => re_digamma_reflect hk (by positivity)) (signedD m dn lam i) R (signedD_parity hpar hR i)
    have e1 : ((p / 2 : ℝ) : ℂ) * I = p * (I / 2) := by push_cast; ring
    simp only [e1] at h3
    rw [← h3, triple_eq]
    congr 3 <;> push_cast <;> ring
  rw [phaseDeriv_eq _ _ hp, holo]
  have h5 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  have h6 : ∀ z : ℂ, (1 / 2 * z).re = 1 / 2 * z.re := fun z => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  simp only [add_re, sub_re, h5, h6, re_sum, h1, Finset.sum_add_distrib]
  rw [show (1 + ((R / 2 : ℝ) : ℂ) + p * I) = (((R : ℝ) / 2 + 1 : ℝ) : ℂ) + p * I by push_cast; ring]
  have h7 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h2 i
  simp only [Finset.sum_add_distrib] at h7
  linear_combination (-1 / 2) * h7

lemma args_pos (t R : ℕ) : (0 : ℝ) < (1 + ((t : ℝ) + R) / 2) / 2 ∧ (0 : ℝ) < (1 + |(t : ℝ) - R| / 2) / 2 := by
  constructor <;> positivity

lemma analyticAt_digamma_line {x : ℝ} (hx : 0 < x) (c : ℂ) : AnalyticAt ℂ (fun z : ℂ => digamma (x + z * c)) 0 := by
  refine AnalyticAt.comp (g := digamma) (f := fun z : ℂ => (x : ℂ) + z * c) ?_ (by fun_prop)
  exact PhaseAux.analyticAt_digamma (PhaseAux.ne_neg_of_re_pos (by simpa using hx))

lemma analyticAt_holo (t : Fin 3 → ℕ) {R : ℕ} (hR0 : 0 < R) : AnalyticAt ℂ (holo t R) 0 := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR0
  refine (analyticAt_const.mul ((analyticAt_digamma_line (by positivity) _).add (analyticAt_digamma_line (by positivity) _))).sub
    (analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_digamma_line (args_pos (t i) R).1 _).add (analyticAt_digamma_line (args_pos (t i) R).2 _)))

/-- `φ_r'(0)` at the six positive arguments. -/
theorem slope_eq {m dn : ℕ} {lam : ℤ} {R : ℕ} (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    slope m dn lam R = (holo (fun i => (signedD m dn lam i).natAbs) R 0).re := by
  refine Tendsto.limUnder_eq ?_
  have h1 : Tendsto (fun p : ℝ => (holo (fun i => (signedD m dn lam i).natAbs) R p).re) (𝓝[>] 0)
      (𝓝 (holo (fun i => (signedD m dn lam i).natAbs) R 0).re) := by
    have h2 := (analyticAt_holo (fun i => (signedD m dn lam i).natAbs) hR0).continuousAt.tendsto
    have h3 : Tendsto (fun p : ℝ => (p : ℂ)) (𝓝[>] 0) (𝓝 0) := (continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    exact (continuous_re.tendsto _).comp (h2.comp h3)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (phaseDeriv_eq_holo hpar hR hp).symm

end PhaseRule.Slope
