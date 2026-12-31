/-
"A Uniform Volume Gap at Equal Weights", Section 8, Proposition 8.1 (the lower estimate in the outer range).
-/
import UniformGap.Corner
import UniformGap.OuterFinal

namespace UniformGap

open VolumeGap Finset

variable (c : Spins)

/-! ### FROZEN statements -/

variable {c}

/-- **Proposition 8.1.** `N_i` contains the simultaneous addition where it applies. -/
theorem outer (hc : c.Pairing) (hout : c.A < |c.Q - c.h|) :
    ∃ (α β : ℝ → ℝ) (b : ℤ × ℤ → ℝ), c.TgtSigns α β ∧
      (∀ i ∈ c.low, CoeffBound α β i (b i) ∧ b i ≤ 3 * ex i ∧
        c.M / 8192 + c.X₂ i / 64 ≤ c.W α β i ∧ c.B * c.K / 10 ^ 10 ≤ c.rho i * c.W α β i ∧
        (c.h < c.A / 2 → b i ^ 2 * c.N i / (c.K ^ 2 * c.W α β i) ≤ 10 ^ 10 * √c.h) ∧
        (c.A / 2 ≤ c.h → b i ^ 2 * c.N i / (c.K ^ 2 * c.W α β i) ≤ 10 ^ 10 * (1 + c.chi))) ∧
      (c.A / 2 ≤ c.h → c.Q ≤ 12 * (c.A + c.h) → c.CornerHyp α β b) ∧
      (c.A / 2 ≤ c.h → 12 * (c.A + c.h) < c.Q → ∀ i ∈ c.low,
        c.B * c.K / 10 ^ 10 * (1 + c.chi) ≤ c.rho i * c.W α β i) := by
  classical
  have hA : c.A = c.P + 1 / 2 := rfl
  have hP1 := (P_spec hc).1
  have hB := (pairing_basic hc).1
  obtain ⟨-, -, -, -, -, -, -, -, hM1, hM2⟩ := scales hc
  have hσ := oSig_cases' c
  have hout' := hout
  rw [oSig_abs] at hout'
  obtain ⟨T, S, hT0, hTP, hPS, hTS, hQ, hS⟩ :=
    exists_stop hσ (one_le_h hc) (one_le_Q hc) (by linarith : 0 < c.P) (by linarith)
  obtain ⟨L, hL0, hLA, hsm, hbig⟩ := exists_round hT0 hTP
  have hL0' : (0 : ℝ) ≤ L := by exact_mod_cast hL0
  have key := fun i (hi : i ∈ c.low) => out_site_all hc hout hT0 hTP hPS hTS hQ hS hL0' hLA hsm hbig hi
  refine ⟨oAlpha c L, oBeta c L, oB c L, out_signs hL0', fun i hi => ?_, fun hh _ => ⟨out_signs hL0', fun i hi => ?_⟩,
    fun h1 h2 i hi => (key i hi).2.2.2.2.2.2.2 h1 h2⟩
  · obtain ⟨k1, k2, k3, k4, k5, -⟩ := key i hi
    refine ⟨k1, k2, k3, k4, fun h => ?_, fun h => ?_⟩
    · rwa [ite_eq_left h] at k5
    · rwa [ite_eq_right (not_lt.2 h)] at k5
  · obtain ⟨k1, k2, k3, -, k5, k6, k7, -⟩ := key i hi
    have hx : 0 < ex i := by linarith [(low_facts hc hi).2.2.2.2.1, (pairing_basic hc).2.1]
    rw [ite_eq_right (not_lt.2 hh)] at k5
    refine ⟨k1, by linarith, by linarith, k5.trans ?_, fun _ => by linarith, fun h => ?_⟩
    · have : 0 ≤ min c.A c.Q / c.B := by
        have := one_le_Q hc
        exact div_nonneg (le_min (by linarith) (by linarith)) (by linarith)
      linarith
    · obtain ⟨k8, k9⟩ := k7 (by linarith)
      have e1 : c.A ^ 4 / (512 * ex i ^ 3) ≤ c.X i / 256 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      linarith

end UniformGap
