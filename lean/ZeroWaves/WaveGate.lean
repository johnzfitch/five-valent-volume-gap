/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the real part of `x` vanishes at zero energy, at the free frequencies because `x(0) = 0`, at the others because of
the phase.
-/
import ZeroWaves.WaveFree
import ZeroWaves.WaveFam

namespace ZeroWaves.Gate

open Finset Complex PhaseRule PhaseRule.Connection ZeroWaves.Coeff ZeroWaves.Series ZeroWaves.Ser ZeroWaves.Ident ZeroWaves.Free Filter Topology
open scoped ComplexConjugate

theorem psum_geo {e : ℕ → ℂ} {K : ℝ} (h : ∀ j, ‖e j‖ ≤ K ^ j) {ξ : ℂ} (hK : 0 ≤ K) (hξ : K * ‖ξ‖ ≤ 1 / 2) : ‖psum e ξ‖ ≤ 2 := by
  refine tsum_of_norm_bounded hasSum_geometric_two fun j => ?_
  rw [norm_mul, norm_pow]
  calc _ ≤ K ^ j * ‖ξ‖ ^ j := by gcongr; exact h j
    _ = (K * ‖ξ‖) ^ j := (mul_pow _ _ _).symm
    _ ≤ _ := by gcongr

/-- **Boundedness at a free frequency.** -/
theorem cc_bounded {E : End} (hE : E.Adm) {j₁ : ℕ} (hF : E.Freq (2 * (j₁ + 1))) (hf : E.Free (2 * (j₁ + 1))) (j : ℕ) :
    ∃ M, ∀ σ : ℝ, σ ≠ 0 → |σ| ≤ 1 → ‖cc (pa E) (zm (2 * (j₁ + 1)) σ) j‖ ≤ M := by
  obtain ⟨i₀, hi, hp⟩ := position hE hF hf
  set R : ℕ := 2 * (j₁ + 1) with hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have hRC : (R : ℂ) = 2 * (j₁ + 1) := by rw [hR]; push_cast; ring
  set ε : ℝ → ℂ := fun σ => ((-(σ / R) : ℝ) : ℂ) * I with hε
  have ez : ∀ σ : ℝ, zm R σ = ε σ - (j₁ + 1 : ℕ) := fun σ => by
    simp only [zm, hε]; push_cast; linear_combination (-1 / 2 : ℂ) * hRC
  have e0 : ∀ σ, (ε σ).re = 0 := fun σ => by simp [hε]
  have e1 : ∀ σ : ℝ, σ ≠ 0 → (ε σ).im ≠ 0 := fun σ hσ => by
    simp only [hε, im_ofReal_mul, I_im, mul_one]; exact neg_ne_zero.2 (div_ne_zero hσ (by linarith))
  have e2 : ∀ σ : ℝ, σ ≠ 0 → ε σ ≠ 0 := fun σ hσ h => e1 σ hσ (by rw [h, zero_im])
  have e3 : ∀ σ : ℝ, |σ| ≤ 1 → ‖ε σ‖ ≤ 1 := fun σ hσ => by
    simp only [hε, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_neg, abs_div, Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) hR1).trans hσ
  have him : ∀ σ : ℝ, σ ≠ 0 → (zm R σ).im ≠ 0 := fun σ hσ => by rw [ez, sub_im, natCast_im, sub_zero]; exact e1 σ hσ
  have hA : ∀ σ : ℝ, |σ| ≤ 1 → ‖ε σ / 2 - i₀‖ ≤ 1 + i₀ := fun σ hσ => by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_natCast, norm_div]
    simp only [RCLike.norm_ofNat]
    linarith [e3 σ hσ, norm_nonneg (ε σ)]
  have hz : ∀ σ : ℝ, |σ| ≤ 1 → ‖zm R σ‖ ≤ 1 + (j₁ + 1) := fun σ hσ => by
    rw [ez]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_natCast]; push_cast
    linarith [e3 σ hσ]
  have hj₁ : (0 : ℝ) ≤ j₁ := j₁.cast_nonneg
  -- the bound of `ψ` on a small circle
  suffices h : ∃ s M, 0 < s ∧ s < 1 / 10 ∧ ∀ σ : ℝ, σ ≠ 0 → |σ| ≤ 1 → ∀ ξ, ‖ξ‖ = s → ‖psi E (zm R σ) ξ‖ ≤ M by
    obtain ⟨s, M, h1, h2, h3⟩ := h
    exact ⟨M / s ^ j, fun σ hσ hσ' => (Ident.ident E (him σ hσ)).2.2 s M h1 h2 (h3 σ hσ hσ') j⟩
  cases E with
  | left m dn =>
    set β : ℝ := 1 + (1 + (j₁ + 1)) + m + dn / 2 with hβ
    set K : ℝ := (1 + i₀ + 1) * (β + 1) * (j₁ + 2) with hK
    have hK0 : 0 < K := by positivity
    have hK1 : 1 ≤ K := by
      have : 1 ≤ (1 + (i₀ : ℝ) + 1) * (β + 1) := by nlinarith [(i₀.cast_nonneg : (0 : ℝ) ≤ i₀), (by positivity : 0 ≤ β)]
      nlinarith
    set s : ℝ := 1 / (20 * K) with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 / 20 := by rw [hs]; gcongr; linarith
    have hKs : K * s = 1 / 20 := by rw [hs]; field_simp
    have hcont : ContinuousOn (fun p : ℝ × ℂ => (1 + p.2) ^ (-zm R p.1 - m - 1 / 2 : ℂ) * (1 - p.2) ^ (m + 1 / 2 : ℂ)) (Set.Icc (-1) 1 ×ˢ Metric.sphere 0 s) := by
      intro p hp
      have h1 := small (q := p.2) (by have := hp.2; rw [mem_sphere_zero_iff_norm] at this; linarith)
      refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (ContinuousAt.cpow (by fun_prop) ?_ h1.1) (ContinuousAt.cpow (by fun_prop) (by fun_prop) h1.2.1))
      unfold zm; fun_prop
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) s)).exists_bound_of_continuousOn hcont
    refine ⟨s, M * 2, hs0, by linarith, fun σ hσ hσ' ξ hξ => ?_⟩
    have h1 := hM (σ, ξ) ⟨abs_le.1 hσ', by simpa using hξ⟩
    have h2 := small (q := ξ) (by linarith)
    rw [psi, norm_mul]
    refine mul_le_mul h1 ?_ (norm_nonneg _) ((norm_nonneg _).trans h1)
    refine psum_geo (K := K) (fun j => ?_) hK0.le ?_
    · have h3 := gauss_bound hi (ez σ) (e0 σ) (e2 σ hσ) (e3 σ hσ') rfl (B := (1 + zm R σ + m + (dn / 2 : ℝ)) / 2) (hA σ hσ') (β := β) ?_ j
      · have h4 := hp (ε σ)
        simp only at h4
        rw [← ez] at h4
        have h5 : gco m (dn / 2) (zm R σ) j = gaussCoeff (ε σ / 2 - i₀) ((1 + zm R σ + m + (dn / 2 : ℝ)) / 2) (1 + zm R σ) j := by
          rw [gco, h4, gaussCoeff, gaussCoeff]; ring
        rw [h5]; exact h3
      · rw [norm_div]
        simp only [RCLike.norm_ofNat]
        have : ‖1 + zm R σ + m + (dn / 2 : ℝ)‖ ≤ β := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ (hz σ hσ'))) ?_)) ?_)
          · rw [norm_one]
          · rw [Complex.norm_natCast]
          · rw [norm_real, Real.norm_of_nonneg (by positivity)]
        have := norm_nonneg (1 + zm R σ + m + (dn / 2 : ℝ))
        linarith
    · have h6 : 9 / 10 ≤ ‖1 + ξ‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-ξ)
        rw [norm_one, norm_neg, sub_neg_eq_add] at this
        linarith
      rw [norm_div, norm_mul, norm_pow, hξ]
      simp only [RCLike.norm_ofNat]
      calc _ ≤ K * (4 * s / (9 / 10) ^ 2) := by gcongr
        _ = 4 * (K * s) / (9 / 10) ^ 2 := by ring
        _ ≤ _ := by rw [hKs]; norm_num
  | right lam =>
    set K : ℝ := (1 + i₀ + 1) * 1 * (j₁ + 2) with hK
    have hK0 : 0 < K := by positivity
    have hK1 : 1 ≤ K := by nlinarith [(i₀.cast_nonneg : (0 : ℝ) ≤ i₀)]
    set s : ℝ := 1 / (20 * K) with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 / 20 := by rw [hs]; gcongr; linarith
    have hKs : K * s = 1 / 20 := by rw [hs]; field_simp
    refine ⟨s, Real.exp 1 * 2, hs0, by linarith, fun σ hσ hσ' ξ hξ => ?_⟩
    rw [psi, norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_div, norm_neg, norm_div, hξ]
      simp only [RCLike.norm_ofNat]; linarith
    · refine psum_geo (K := K) (fun j => ?_) hK0.le ?_
      · have h3 := kummer_bound hi (ez σ) (e0 σ) (e2 σ hσ) (e3 σ hσ') rfl (hA σ hσ') j
        have h4 := hp (ε σ)
        simp only at h4
        rw [← ez] at h4
        rw [kco, h4]; exact h3
      · rw [norm_div, hξ]
        simp only [RCLike.norm_ofNat]
        calc _ = K * s / 4 := by ring
          _ ≤ _ := by rw [hKs]; norm_num

/-- The coefficients at zero energy vanish if the coefficient at the pole does. -/
theorem ee_all_zero {a : ℕ → ℂ} {R : ℕ} (h : ∀ j, 2 * (j + 1) = R → ee a R 0 (j + 1) = 0) (j : ℕ) : ee a R 0 j = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [ee_zero]
    | succ j =>
      by_cases h1 : 2 * (j + 1) = R
      · exact h j h1
      · rw [ee_succ, ite_eq_right h1, sum_eq_zero fun i hi => by rw [ih i (mem_range.1 hi), mul_zero], zero_div]

theorem ee_free {E : End} (hE : E.Adm) {R : ℕ} (hF : E.Freq R) (hf : E.Free R) (j : ℕ) : ee (pa E) R 0 j = 0 := by
  refine ee_all_zero (fun j₁ h1 => ?_) j
  subst h1
  obtain ⟨M, hM⟩ := cc_bounded hE hF hf (j₁ + 1)
  have h0 : (0 : ℂ) ∈ St := by simp [St]
  have hc : ContinuousAt (fun ζ => ee (pa E) (2 * (j₁ + 1)) ζ (j₁ + 1)) 0 := ((ee_diff hF.1 (j₁ + 1)).differentiableAt (isOpen_St.mem_nhds h0)).continuousAt
  have h1 : Tendsto (fun σ : ℝ => ee (pa E) (2 * (j₁ + 1)) σ (j₁ + 1)) (𝓝[≠] 0) (𝓝 (ee (pa E) (2 * (j₁ + 1)) 0 (j₁ + 1))) := by
    have h2 : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      have := (continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [ofReal_zero] at this
    exact hc.tendsto.comp h2
  refine tendsto_nhds_unique h1 (squeeze_zero_norm' (a := fun σ : ℝ => |σ| * M) ?_ ?_)
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with σ h3 h4
    rw [ee_eq _ (Or.inl (by exact_mod_cast h3)), norm_mul, norm_real, Real.norm_eq_abs]
    gcongr
    exact hM σ h3 (by simpa using (Metric.mem_ball.1 h4).le)
  · have : Tendsto (fun σ : ℝ => |σ| * M) (𝓝 0) (𝓝 (|0| * M)) := (Continuous.tendsto (by fun_prop) 0)
    rw [abs_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds

/-! ### The other frequencies -/

theorem cc_real {a : ℕ → ℂ} (ha : ∀ j, conj (a j) = a j) {z : ℂ} (hz : conj z = z) (j : ℕ) : conj (cc a z j) = cc a z j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => rw [cc_zero, map_one]
    | succ j =>
      rw [cc_succ, map_div₀, map_sum, den, map_mul, map_add, hz, conj_natCast]
      congr 1
      exact sum_congr rfl fun i hi => by rw [map_mul, ha, ih i (mem_range.1 hi)]

theorem zm_zero (R : ℕ) : zm R 0 = -(R / 2) := by simp [zm]
theorem zp_zero (R : ℕ) : zp R 0 = R / 2 := by simp [zp]

/-- The coefficients at zero energy: a multiple of the decaying solution. -/
theorem ee_shift {a : ℕ → ℂ} {j₀ : ℕ} (hj : 0 < j₀) (l : ℕ) :
    ee a (2 * j₀) 0 (j₀ + l) = ee a (2 * j₀) 0 j₀ * cc a (zp (2 * j₀) 0) l := by
  have hR : 0 < 2 * j₀ := by omega
  have hlow : ∀ i, i < j₀ → ee a (2 * j₀) 0 i = 0 := fun i hi => by rw [ee_eq i (Or.inr (by omega)), zero_mul]
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    cases l with
    | zero => rw [cc_zero, mul_one, add_zero]
    | succ l =>
      have h1 := ee_rec (a := a) hR (ζ := 0) (by simp) (j₀ + l)
      have hz : zp (2 * j₀) 0 = j₀ := by rw [zp_zero]; push_cast; ring
      have hz' : zm (2 * j₀) 0 = -j₀ := by rw [zm_zero]; push_cast; ring
      have hd : den (zp (2 * j₀) 0) (l + 1) ≠ 0 := by
        rw [hz, den]; exact_mod_cast (by positivity : (l + 1) * (l + 1 + j₀) ≠ 0)
      have e1 : den (zm (2 * j₀) 0) (j₀ + l + 1) = den (zp (2 * j₀) 0) (l + 1) := by
        rw [hz, hz', den, den]; push_cast; ring
      rw [e1, show j₀ + l + 1 = j₀ + (l + 1) by ring, sum_range_add, sum_eq_zero fun i hi => by rw [hlow i (mem_range.1 hi), mul_zero], zero_add] at h1
      refine mul_left_cancel₀ hd ?_
      rw [h1, mul_left_comm, cc_rec hd, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [ih i (mem_range.1 hi), show j₀ + (l + 1) - (j₀ + i) = l + 1 - i by omega]; ring

/-- The coefficient at the pole is purely imaginary. -/
theorem ee_pole {a : ℕ → ℂ} (ha : ∀ j, conj (a j) = a j) {j₀ : ℕ} (hj : 0 < j₀) : ∃ ρ : ℝ, ee a (2 * j₀) 0 j₀ = ρ * I := by
  obtain ⟨j, rfl⟩ : ∃ j, j₀ = j + 1 := ⟨j₀ - 1, by omega⟩
  have hz : conj (zm (2 * (j + 1)) 0) = zm (2 * (j + 1)) 0 := by rw [zm_zero, map_neg, map_div₀, conj_natCast, conj_ofNat]
  have h1 : conj (∑ i ∈ range (j + 1), a (j + 1 - i) * cc a (zm (2 * (j + 1)) 0) i) = ∑ i ∈ range (j + 1), a (j + 1 - i) * cc a (zm (2 * (j + 1)) 0) i := by
    rw [map_sum]; exact sum_congr rfl fun i _ => by rw [map_mul, ha, cc_real ha hz]
  obtain ⟨r, hr⟩ := conj_eq_iff_real.1 h1
  refine ⟨2 * r, ?_⟩
  rw [ee_succ, ite_eq_left rfl, hr]
  have : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
  push_cast; field_simp

open ZeroWaves.H ZeroWaves.Fam ZeroWaves.Prod in
/-- **The real part vanishes at zero energy.** -/
theorem gate {E : End} (hE : E.Adm) {R : ℕ} (hF : E.Freq R) {θ : ℝ → ℝ} (hθ : ¬E.Free R → exp (2 * θ 0 * I) = 1) : Fam.Gate (pa E) R θ := by
  intro y hy t
  have hx : HH (pa E) R (cx θ) l0 0 y t = exp (I * θ 0) * TT R 0 (ee (pa E) R 0) (cc (pa E) (zp R 0)) y t := by
    simp [HH, l0, T1, lv, cx]
  rw [hx]
  have hz : (∀ j, ee (pa E) R 0 j = 0) → (exp (I * θ 0) * TT R 0 (ee (pa E) R 0) (cc (pa E) (zp R 0)) y t).re = 0 := fun h => by
    simp [TT, fn, psum, h]
  by_cases hf : E.Free R
  · exact hz (ee_free hE hF hf)
  by_cases he : ∃ j₀, R = 2 * j₀
  swap
  · exact hz (ee_all_zero fun j h => (he ⟨j + 1, h.symm⟩).elim)
  obtain ⟨j₀, rfl⟩ := he
  have hj : 0 < j₀ := by have := hF.1; omega
  obtain ⟨ρ, hρ⟩ := ee_pole (conj_pa E) hj
  have hl0 : (0 : ℂ) ∈ St := by simp [St]
  obtain ⟨S, h1, h2, h3⟩ := conv_lv hF.1 hy hl0
  have h2 := h2 0
  have h3 := h3 0
  simp only [lv] at h2 h3
  set P := fn (zp (2 * j₀) 0) (cc (pa E) (zp (2 * j₀) 0)) (Prod.pt y t) with hP
  have hzr : zp (2 * j₀) 0 = j₀ := by rw [zp_zero]; push_cast; ring
  have hzm : zm (2 * j₀) 0 = -j₀ := by rw [zm_zero]; push_cast; ring
  have hzc : conj (zp (2 * j₀) 0) = zp (2 * j₀) 0 := by rw [hzr, conj_natCast]
  have e1 : fn (zm (2 * j₀) 0) (ee (pa E) (2 * j₀) 0) (Prod.pt y t) = ρ * I * P := by
    have hlow : ∀ i ∈ range j₀, ee (pa E) (2 * j₀) 0 i * exp (-Prod.pt y t) ^ i = 0 := fun i hi => by
      rw [ee_eq i (Or.inr (by have := mem_range.1 hi; omega)), zero_mul, zero_mul]
    have h4 : psum (ee (pa E) (2 * j₀) 0) (exp (-Prod.pt y t)) = ρ * I * exp (-Prod.pt y t) ^ j₀ * psum (cc (pa E) (zp (2 * j₀) 0)) (exp (-Prod.pt y t)) := by
      have hs := h2.summable (u := exp (-Prod.pt y t)) (by rwa [norm_exp_pt])
      rw [psum, ← hs.sum_add_tsum_nat_add j₀, sum_eq_zero hlow, zero_add, psum, ← tsum_mul_left]
      refine tsum_congr fun l => ?_
      rw [add_comm l j₀, ee_shift hj, hρ, pow_add]; ring
    rw [hP, fn, fn, h4, hzr, hzm, ← exp_nat_mul]
    have : exp (-(-(j₀ : ℂ) / 2) * Prod.pt y t) * exp (j₀ * -Prod.pt y t) = exp (-((j₀ : ℂ) / 2) * Prod.pt y t) := by rw [← exp_add]; congr 1; ring
    linear_combination ρ * I * psum (cc (pa E) (j₀ : ℂ)) (exp (-Prod.pt y t)) * this
  have e2 : fn (zp (2 * j₀) 0) (cc (pa E) (zp (2 * j₀) 0)) (pc y t) = conj P := by
    have hc : pc y t = conj (Prod.pt y t) := by rw [pc, Prod.pt, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]; ring
    rw [hP, fn, fn, hc, map_mul, ← exp_conj, ← psum_conj (fun j => cc_real (conj_pa E) hzc j), ← exp_conj, map_mul, map_neg, map_neg, map_div₀, hzc, conj_ofNat]
  have e3 : (exp (I * θ 0)).im = 0 := by
    have h5 : exp (I * θ 0) ^ 2 = 1 := by rw [← exp_nat_mul, ← hθ hf]; congr 1; push_cast; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h5.trans (one_pow 2).symm) with h | h <;> simp [h]
  rw [TT, e1, e2, show exp (I * θ 0) * (ρ * I * P * conj P) = ((ρ * normSq P : ℝ) : ℂ) * (exp (I * θ 0) * I) by rw [mul_assoc _ P, mul_conj]; push_cast; ring,
    re_ofReal_mul, mul_I_re, e3]
  simp

end ZeroWaves.Gate
