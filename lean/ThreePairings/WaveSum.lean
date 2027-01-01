/-
"The Three Pairings on One State" (`pairings.tex`): the sum law `X₂₃ + X₃₄ = 1` on the eigenvectors at the fixed levels, from the first order of the operator
`D = log (1 + l₂₃) + log (1 + l₃₄) - L` in the sectors (`sum_of_order`).
-/
import ThreePairings.WaveMean
import ThreePairings.WordMain
import PairingMeasurements.Defs

namespace ThreePairings.Wave

open Matrix VolumeGap ConservedQuantity Set Filter Topology ThreePairings.Word PairingMeasurements

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- `D = τ_h + O(L^{-1/2})` on the sectors of the states: the part `k = 0` of `PairingMeasurements.order_one`. -/
def DOrder (S : ℕ) (d : Fin 4 → ℕ) (i : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
    ‖act (opD (spins S d b) (bigL d b) 0 - ∑ H ∈ sectors S, (tau d 0 H : ℂ) • sector (spins S d b) H) ψ‖ ≤ C / √(bigL d b)

/-- The operator `D` and the sum of the two exponents. -/
lemma opD_eq (b : ℕ) (hL : bigL d b ≠ 0) (ψ : Sp (spins S d b)) :
    act (opD (spins S d b) (bigL d b) 0) ψ = (bigL d b : ℂ) • (G S d b 0 idc ψ + G S d b 1 idc ψ - ψ) := by
  have hL' : (bigL d b : ℂ) ≠ 0 := by exact_mod_cast hL
  have e0 : (bigL d b : ℂ) • G S d b 0 idc ψ = act (logFun (spins S d b) 1 2 fun x => x) ψ := by
    rw [← G_smul]
    unfold G F logFun act
    congr 3
    funext l
    simp only [Pi.smul_apply, smul_eq_mul, idc]
    change (bigL d b : ℂ) * ((Real.log (1 + l) / bigL d b : ℝ) : ℂ) = _
    rw [Complex.ofReal_div]; field_simp
  have e1 : (bigL d b : ℂ) • (G S d b 1 idc ψ - ψ) = act (logFun (spins S d b) 2 3 fun x => ((x - bigL d b : ℝ) : ℂ)) ψ := by
    have h1 : G S d b 1 idc ψ - ψ = G S d b 1 (idc - 1) ψ := by rw [G_sub, G_one]
    rw [h1, ← G_smul]
    unfold G F logFun act
    congr 3
    funext l
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, idc]
    change (bigL d b : ℂ) * (((Real.log (1 + l) / bigL d b : ℝ) : ℂ) - 1) = _
    rw [Complex.ofReal_div, Complex.ofReal_sub]; field_simp
  rw [add_sub_assoc, smul_add, e0, e1, ← act_add]
  unfold opD funX funY act
  simp

/-- **The sum law from the first order of `D`.** -/
theorem sum_of_order {i : ℕ} (h : DOrder S d i) : SumLaw (levelSet S d i) := by
  obtain ⟨C, hC⟩ := h
  set T : ℝ := ∑ H ∈ sectors S, |tau d 0 H| with hT
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (bigM_tendsto d)
  intro ε hε
  filter_upwards [hC, hL.eventually_ge_atTop 1, ((tendsto_const_nhds (x := |C| + T)).div_atTop hL).eventually_le_const hε] with b h1 h2 h3 ψ hψ
  have hL0 : 0 < bigL d b := by linarith
  have hψ1 : ‖ψ‖ = 1 := by
    obtain ⟨_, _, h4⟩ := hψ
    exact h4.2.1
  have hst : IsState S d b i ψ := by
    obtain ⟨s, hs, h4⟩ := hψ
    rcases hs with rfl | hs
    · left; rwa [one_mul] at h4
    · right; rw [Set.mem_singleton_iff.1 hs] at h4; rwa [neg_one_mul] at h4
  have h5 := h1 ψ hst
  have h6 : C / √(bigL d b) ≤ |C| := by
    have : (1 : ℝ) ≤ √(bigL d b) := Real.one_le_sqrt.2 h2
    rw [div_le_iff₀ (by linarith)]
    nlinarith [le_abs_self C, abs_nonneg C]
  have h7 : ‖act (∑ H ∈ sectors S, (tau d 0 H : ℂ) • sector (spins S d b) H) ψ‖ ≤ T := by
    unfold act
    rw [map_sum, LinearMap.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun H _ => ?_)
    rw [act_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    have := norm_pairFun_le_const (a := spins S d b) (I := 0) (K := 4) (f := fun l => if 2 * l = (spins S d b) 4 + H then 1 else 0) (C := 1)
      (fun j => by split_ifs <;> simp) zero_le_one ψ
    rw [hψ1, one_mul] at this
    unfold sector; convert this
  have h8 : ‖act (opD (spins S d b) (bigL d b) 0) ψ‖ ≤ |C| + T := by
    have e : act (opD (spins S d b) (bigL d b) 0) ψ = act (opD (spins S d b) (bigL d b) 0 - ∑ H ∈ sectors S, (tau d 0 H : ℂ) • sector (spins S d b) H) ψ +
        act (∑ H ∈ sectors S, (tau d 0 H : ℂ) • sector (spins S d b) H) ψ := by unfold act; rw [act_sub, sub_add_cancel]
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (h5.trans h6) h7)
  rw [opD_eq b hL0.ne', norm_smul, Complex.norm_real, Real.norm_of_nonneg hL0.le] at h8
  refine le_trans ?_ h3
  rw [le_div_iff₀ hL0]; linarith

end ThreePairings.Wave
