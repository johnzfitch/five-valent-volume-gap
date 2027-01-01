/-
"Completeness of Separation" (`complete.tex`) with Proposition 2.2 of `phase.tex`: if both growing columns are null, then `K = O(e^(-Re w))` for `|Im w| ≤ π`.
-/
import PhaseRule.LinearTestInf
import PhaseRule.LinearTestTurn
import Separation.Copy
import Separation.Herm

namespace Separation.Inf

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm HalfStrip

variable {m n lam ρ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {B A : Fin 2 → ℂ}

theorem grows_sub {f g : ℂ → ℂ} {a c : ℂ} (hf : GrowsLike lam ρ f a) (hg : GrowsLike lam ρ g c) (r : ℂ) :
    GrowsLike lam ρ (fun w => 1 * f w + -r * g w) (1 * a + -r * c) := by
  unfold GrowsLike at *
  exact ((hf.const_mul 1).add (hg.const_mul (-r))).congr fun x => by ring

theorem upper_sub {f g : ℂ → ℂ} {a c : ℂ} (hf : UpperCoeff lam ρ f a) (hg : UpperCoeff lam ρ g c) (r : ℂ) :
    UpperCoeff lam ρ (fun w => 1 * f w + -r * g w) (1 * a + -r * c) := by
  unfold UpperCoeff at *
  exact ((hf.const_mul 1).add (hg.const_mul (-r))).congr fun x => by ring

/-- The abstract splitting: the coefficient `ℓ` is additive, and a solution without coefficient is a multiple of `U`. -/
theorem split {q : ℂ → ℂ} {L : (ℂ → ℂ) → ℂ → Prop} (hL : ∀ f g a c r, L f a → L g c → L (fun w => 1 * f w + -r * g w) (1 * a + -r * c)) {U : ℂ → ℂ}
    (hU : Sol Hp q U) (h0 : ∀ y, Sol Hp q y → L y 0 → ∃ x : ℂ, EqOn y (fun w => x * U w) Hp) (hF : ∀ a, Sol Hp q (F a)) (hW : wr (F 0) (F 1) 2 ≠ 0)
    (hb : ∀ a, L (F a) (B a)) : ∃ (i : Fin 2) (s : Fin 2 → ℂ), ∀ a, EqOn (F a) (fun w => s a * U w + B a * (B i)⁻¹ * F i w) Hp := by
  have h1 : (2 : ℂ) ∈ Hp := by simp [Hp]
  obtain ⟨i, hi⟩ : ∃ i, B i ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := h0 _ (hF 0) (hno 0 ▸ hb 0)
    obtain ⟨y, hy⟩ := h0 _ (hF 1) (hno 1 ▸ hb 1)
    refine hW ?_
    rw [wr_comb (a := x) (b := 0) (a' := y) (b' := 0) hU hU isOpen_Hp (fun w hw => by simpa using hx hw) (fun w hw => by simpa using hy hw) h1]
    ring
  have key : ∀ a, ∃ s : ℂ, EqOn (F a) (fun w => s * U w + B a * (B i)⁻¹ * F i w) Hp := fun a => by
    have h2 := hL _ _ _ _ (B a * (B i)⁻¹) (hb a) (hb i)
    rw [show 1 * B a + -(B a * (B i)⁻¹) * B i = 0 by field_simp; ring] at h2
    obtain ⟨s, hs⟩ := h0 _ ((hF a).comb (hF i) isOpen_Hp 1 (-(B a * (B i)⁻¹))) h2
    refine ⟨s, fun w hw => ?_⟩
    have := hs hw
    simp only at this ⊢
    linear_combination this
  choose s hs using key
  exact ⟨i, s, hs⟩

/-- A solution without a growing part on the line `t = π` is a multiple of the solution that decays there. -/
theorem prop_of_upper_zero (hρ : 0 < ρ) {V y : ℂ → ℂ} (hV : Sol Hp (fun w => coeff m n lam ρ w + E) V)
    (tV : Tail ρ (-1) {w | |(w + (Real.log ρ - Real.pi * I : ℂ)).im| ≤ Real.pi} V fun w => outFactor (-(lam / 2)) (w + (Real.log ρ - Real.pi * I : ℂ)))
    (hy : Sol Hp (fun w => coeff m n lam ρ w + E) y) (hg : UpperCoeff lam ρ y 0) : ∃ x : ℂ, EqOn y (fun w => x * V w) Hp := by
  have hpi := Real.pi_pos
  have elog : exp (Real.log ρ : ℂ) = ρ := by rw [← ofReal_exp, Real.exp_log hρ]
  have h1 : exp (Real.log ρ : ℂ) = ((1 : ℝ) : ℂ) * ρ := by rw [elog]; simp
  have h2 : exp (Real.log ρ - Real.pi * I : ℂ) = ((-1 : ℝ) : ℂ) * ρ := by rw [exp_sub, elog, exp_pi_mul_I]; push_cast; ring
  have h3 : (Real.log ρ : ℂ).re = Real.log ρ := ofReal_re _
  have h4 : (Real.log ρ - Real.pi * I : ℂ).re = Real.log ρ := by simp
  have hsh : ∀ w ∈ Hp, w + Real.pi * I ∈ Hp := fun w hw => by simpa [Hp] using hw
  have sh : ∀ {f : ℂ → ℂ}, Sol Hp (fun w => coeff m n lam ρ w + E) f → Sol Hp (fun w => coeff n m (-lam) ρ w + E) fun w => f (w + Real.pi * I) := fun h =>
    ((h.shift _).mono hsh).congr_coeff fun w _ => by rw [coeff_pi]
  obtain ⟨V', hV', tV'⟩ := exists_tail (m := n) (n := m) (lam := -lam) (E := E) (k := -(-lam / 2)) h4 h2 (by norm_num) (by ring)
  have tU : Tail ρ 1 {w | |w.im| ≤ Real.pi} (fun w => V (w + Real.pi * I)) fun w => outFactor (-lam / 2) (w + (Real.log ρ : ℂ)) := by
    obtain ⟨C, X, hC, h⟩ := tV
    refine ⟨C, X, hC, fun w hw hX => ?_⟩
    have e : w + Real.pi * I + (Real.log ρ - Real.pi * I : ℂ) = w + (Real.log ρ : ℂ) := by ring
    obtain ⟨a1, a2⟩ := h (w + Real.pi * I) (by rw [mem_ofPred_eq, e]; simpa using hw) (by simpa using hX)
    simp only [e] at a1 a2
    rw [show -lam / 2 = -(lam / 2) by ring]
    refine ⟨by simpa using a1, ?_⟩
    rw [deriv_comp_add_const]
    rw [exp_add, exp_pi_mul_I] at a2
    convert a2 using 2; push_cast; ring
  have hg' : GrowsLike (-lam) ρ (fun w => y (w + Real.pi * I)) 0 := by
    unfold GrowsLike UpperCoeff at *
    rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
    refine hg.congr fun x => ?_
    rw [norm_div, norm_div, norm_exp, norm_real, Real.norm_of_nonneg (by positivity)]
    congr 1
    have l1 : Real.log (ρ * Real.exp x / 4) = Real.log ρ + x - Real.log 4 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_mul hρ.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, l1, Real.log_div hρ.ne' (by norm_num)]
    congr 1
    have : (ρ * Real.exp x / 8 - (lam / 2 + 1) / 2 * (x + Real.pi * I + ((Real.log ρ - Real.log 4 : ℝ) : ℂ)) : ℂ) =
        ((ρ * Real.exp x / 8 - (lam / 2 + 1) / 2 * (x + (Real.log ρ - Real.log 4)) : ℝ) : ℂ) + ((-(lam / 2 + 1) / 2 * Real.pi : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, add_re, ofReal_re, re_ofReal_mul, I_re]; ring
  obtain ⟨x, hx⟩ := prop_of_grows_zero hρ h1 h2 h3 h4 (sh hV) hV' tU tV' (fun w hw => ⟨by rw [mem_ofPred_eq, hw, abs_zero]; exact hpi.le, by
    rw [mem_ofPred_eq]; simp [hw, abs_of_pos hpi]⟩) (sh hy) hg'
  refine ⟨x, fun w hw => ?_⟩
  have := hx (show w - Real.pi * I ∈ Hp by simpa [Hp] using hw)
  simpa using this

end Separation.Inf
