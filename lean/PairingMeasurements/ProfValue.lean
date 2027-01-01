/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: half the digamma sum minus `log M` is `-γ + o(1 / log M)` on the states for the common spin one (`value_lim`).
-/
import PairingMeasurements.ProfGrid
import PairingMeasurements.ProfSum
import ConservedQuantity.MeanCorr
import ConservedQuantity.ShareMain

namespace PairingMeasurements.Prof

open VolumeGap ConservedQuantity ConservedQuantity.MeanC ThreePairings PairingMeasurements Filter Topology PhaseRule

/-- **The value of the digamma sum.** -/
theorem value_lim (i : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ →
    ∃ e : ℝ, act (digammaSum (spins 2 0 b)) ψ = (e : ℂ) • ψ ∧ |bigL 0 b * (e / 2 - bigL 0 b + Real.eulerMascheroniConstant)| < ε := by
  obtain ⟨r, hr⟩ := Share.exists_record_of (S := 2) 0 (m := 0) (dn := 0) (lam := 0) two_pos rfl (by simp) (by simp) i
  have hr2 : r.1 = 2 := by obtain ⟨r1, r2, r3⟩ := hr.1; omega
  obtain ⟨η, hη, C₁, hval⟩ := digamma_value two_pos even_two hr
  obtain ⟨A, hA, hfreq⟩ := freq_bound 2 0 0 0 r
  have hq : (0 : ℝ) < (1 + (r.1 / 2 : ℝ)) / 2 := by positivity
  obtain ⟨C₂, hC₂, hmm⟩ := mm_near hq
  have hcast : Tendsto (fun b : ℕ => (b : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hLt : Tendsto (fun b : ℕ => Real.log ((b : ℝ) + 1)) atTop atTop := Real.tendsto_log_atTop.comp hcast
  have hsmall : Tendsto (fun b : ℕ => |C₁| / 2 * (Real.log ((b : ℝ) + 1) * ((b : ℝ) + 1) ^ (-η)) + C₂ * A ^ 2 / Real.log ((b : ℝ) + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x * x ^ (-η)) atTop (𝓝 0) := by
      refine (isLittleO_log_rpow_atTop hη).tendsto_div_nhds_zero.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.rpow_neg hx.le, div_eq_mul_inv]
    have h2 := ((h1.comp hcast).const_mul (|C₁| / 2)).add (hLt.const_div_atTop (C₂ * A ^ 2))
    simpa using h2
  filter_upwards [hval, hsmall.eventually (gt_mem_nhds hε), eventually_ge_atTop 1] with b b3 b4 b6 ψ hψ
  obtain ⟨p, hp, hval⟩ := b3
  have hb1 : (1 : ℝ) < (b : ℝ) + 1 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast b6
    linarith
  rw [Share.bigL_eq]
  set L := Real.log ((b : ℝ) + 1) with hL
  have hLpos : 0 < L := Real.log_pos hb1
  obtain ⟨s, hs, hsψ⟩ : ∃ s ∈ ({1, -1} : Set ℝ), IsUnitEigen (spins 2 0 b) (s * q 2 0 b i) ψ := by
    rcases hψ with h | h
    · exact ⟨1, by simp, by rwa [one_mul]⟩
    · exact ⟨-1, by simp, by rwa [neg_one_mul]⟩
  obtain ⟨e, he, hee⟩ := hval s hs ψ hsψ
  refine ⟨e, he, ?_⟩
  have h1 := hmm p hp.1
  have e1 : ((1 + (r.1 / 2 : ℝ) + Complex.I * p) / 2 : ℂ) = (((1 + (r.1 / 2 : ℝ)) / 2 : ℝ) : ℂ) + Complex.I * p / 2 := by push_cast; ring
  rw [e1] at hee
  have hd : psi ((1 + (r.1 / 2 : ℝ)) / 2) = -Real.eulerMascheroniConstant := by rw [hr2, ← psi_one]; norm_num
  rw [hd] at h1
  set m := (logDeriv Complex.Gamma ((((1 + (r.1 / 2 : ℝ)) / 2 : ℝ) : ℂ) + Complex.I * p / 2)).re with hm
  have hpL : p * L ≤ A := hfreq _ _ hp
  have h2 : L * (C₂ * p ^ 2) ≤ C₂ * A ^ 2 / L := by
    rw [le_div_iff₀ hLpos]
    have h3 : (p * L) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (mul_nonneg hp.1.1.le hLpos.le) hpL 2
    calc L * (C₂ * p ^ 2) * L = C₂ * (p * L) ^ 2 := by ring
      _ ≤ C₂ * A ^ 2 := mul_le_mul_of_nonneg_left h3 hC₂
  have h5 : |e / 2 - L + Real.eulerMascheroniConstant| ≤ |C₁| / 2 * ((b : ℝ) + 1) ^ (-η) + C₂ * p ^ 2 := by
    have h6 : 0 ≤ ((b : ℝ) + 1) ^ (-η) := Real.rpow_nonneg (by linarith) _
    have h7 := abs_le.1 hee
    have h8 := abs_le.1 h1
    have h9 := mul_le_mul_of_nonneg_right (le_abs_self C₁) h6
    rw [abs_le]
    constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]
  rw [abs_mul, abs_of_pos hLpos]
  refine lt_of_le_of_lt ?_ b4
  calc L * |e / 2 - L + Real.eulerMascheroniConstant| ≤ L * (|C₁| / 2 * ((b : ℝ) + 1) ^ (-η) + C₂ * p ^ 2) := mul_le_mul_of_nonneg_left h5 hLpos.le
    _ = |C₁| / 2 * (L * ((b : ℝ) + 1) ^ (-η)) + L * (C₂ * p ^ 2) := by ring
    _ ≤ _ := by linarith

end PairingMeasurements.Prof
