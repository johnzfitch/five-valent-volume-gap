/-
"Completeness of Separation" (`complete.tex`) with Proposition 2.2 of `phase.tex`: at a corner a null column of singular coefficients leaves `K = O(|w|^(1/2))`.
-/
import Separation.CornerCoeff
import Separation.Herm

namespace Separation.Corner

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm

variable {δ m : ℝ} {q Y h : ℂ → ℂ} {F : Fin 2 → ℂ → ℂ} {b : Fin 2 → ℂ}

theorem coeff_sub {f g : ℂ → ℂ} {a c : ℂ} (hf : SingularCoeff m (fun x => f x) a) (hg : SingularCoeff m (fun x => g x) c) (r : ℂ) :
    SingularCoeff m (fun x => 1 * f x + -r * g x) (1 * a + -r * c) := by
  unfold SingularCoeff at *
  exact ((hf.const_mul 1).add (hg.const_mul (-r))).congr fun x => by ring

/-- Both solutions in terms of the regular solution and of one of them with a singular part. -/
theorem split (hm0 : 0 ≤ m) (hq : DifferentiableOn ℂ q Om) (hY : IsReg m q Y h δ) (hF : ∀ a, Sol Om q (F a)) (hW : wr (F 0) (F 1) 1 ≠ 0)
    (hb : ∀ a, SingularCoeff m (fun x => F a x) (b a)) :
    ∃ (i : Fin 2) (s : Fin 2 → ℂ), b i ≠ 0 ∧ ∀ a, EqOn (F a) (fun w => s a * Y w + b a * (b i)⁻¹ * F i w) Om := by
  have h1 : (1 : ℂ) ∈ Om := Or.inl (by simp [Rp])
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨x, hx⟩ := prop_of_singular hm0 hq hY (hF 0) (by simpa [hno 0] using hb 0)
    obtain ⟨y, hy⟩ := prop_of_singular hm0 hq hY (hF 1) (by simpa [hno 1] using hb 1)
    refine hW ?_
    rw [wr_comb (a := x) (b := 0) (a' := y) (b' := 0) hY.sol hY.sol isOpen_Om (fun w hw => by simpa using hx hw) (fun w hw => by simpa using hy hw) h1]
    ring
  have key : ∀ a, ∃ s : ℂ, EqOn (F a) (fun w => s * Y w + b a * (b i)⁻¹ * F i w) Om := fun a => by
    have h2 := coeff_sub (hb a) (hb i) (b a * (b i)⁻¹)
    rw [show 1 * b a + -(b a * (b i)⁻¹) * b i = 0 by field_simp; ring] at h2
    obtain ⟨s, hs⟩ := prop_of_singular hm0 hq hY ((hF a).comb (hF i) isOpen_Om 1 (-(b a * (b i)⁻¹))) h2
    refine ⟨s, fun w hw => ?_⟩
    have := hs hw
    simp only at this ⊢
    linear_combination this
  choose s hs using key
  exact ⟨i, s, hi, hs⟩

/-- The bound for `K` at the corner. -/
theorem bound (hm0 : 0 ≤ m) (hq : DifferentiableOn ℂ q Om) (hY : IsReg m q Y h δ) (hF : ∀ a, Sol Om q (F a)) (hW : wr (F 0) (F 1) 1 ≠ 0)
    (hb : ∀ a, SingularCoeff m (fun x => F a x) (b a)) {C : Matrix (Fin 2) (Fin 2) ℂ} (h0 : bf C b b = 0) :
    ∃ D, 0 ≤ D ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ / 2 → ‖bf C (fun a => F a w) (fun a => F a w)‖ ≤ D * ‖w‖ ^ (1 / 2 : ℝ) := by
  obtain ⟨i, s, -, hs⟩ := split hm0 hq hY hF hW hb
  obtain ⟨D, hD, h1⟩ := null_one (bf_scale (b i)⁻¹ b h0) s
  obtain ⟨C₁, hC1, h2⟩ := hY.cross hm0 hY.sol
  obtain ⟨C₂, hC2, h3⟩ := hY.cross hm0 (hF i)
  refine ⟨D * (C₁ + C₂), by positivity, fun w b1 b2 b3 => ?_⟩
  have hw : w ∈ Om := half_mem b1 b2 (by linarith [hY.pos, hY.le])
  rw [show (fun a => F a w) = fun a => s a * Y w + b a * (b i)⁻¹ * F i w from funext fun a => hs a hw]
  refine (h1 _ _).trans ?_
  calc D * (‖Y w‖ * (‖Y w‖ + ‖F i w‖)) = D * (‖Y w‖ * ‖Y w‖ + ‖Y w‖ * ‖F i w‖) := by ring
    _ ≤ D * (C₁ * ‖w‖ ^ (1 / 2 : ℝ) + C₂ * ‖w‖ ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left (add_le_add (h2 w b1 b2 b3) (h3 w b1 b2 b3)) hD
    _ = _ := by ring

end Separation.Corner
