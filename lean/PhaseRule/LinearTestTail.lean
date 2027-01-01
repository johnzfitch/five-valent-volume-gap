/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Lemma 2.1: the decaying solutions `U` on `|Im w| ≤ π` and
`V` on `0 ≤ Im w ≤ 2π` for the coefficient of the strip, in the coordinate of the strip.
-/
import PhaseRule.LinearTestDom
import PhaseRule.Infinity

namespace PhaseRule.LinearTest

open Complex Filter Topology Set

/-- The half-plane `Re w > 1`. -/
def Hp : Set ℂ := {w | 1 < w.re}

theorem isOpen_Hp : IsOpen Hp := isOpen_lt continuous_const continuous_re
theorem convex_Hp : Convex ℝ Hp := convex_halfSpace_re_gt 1
theorem Hp_sub : Hp ⊆ Rp := fun w hw => show 0 < w.re from zero_lt_one.trans hw

/-- `U Φ = 1 + O(e^(-Re w))` and `U' Φ = -σ ρ e^w / 8 + O(1)` on the part of `S` with large `Re w`. -/
def Tail (ρ σ : ℝ) (S : Set ℂ) (U Φ : ℂ → ℂ) : Prop :=
  ∃ C X : ℝ, 0 ≤ C ∧ ∀ w ∈ S, X ≤ w.re → ‖U w * Φ w - 1‖ ≤ C * Real.exp (-w.re) ∧ ‖deriv U w * Φ w + σ * (ρ * exp w / 8)‖ ≤ C

variable {m n lam ρ : ℝ} {E : ℂ}

/-- The bounded part of the coefficient. -/
noncomputable def rst (m n lam ρ : ℝ) (E w : ℂ) : ℂ := coeff m n lam ρ w + E - ((ρ * exp w) ^ 2 / 64 + (lam / 2) * (ρ * exp w) / 8)

theorem sinh_le_norm_cosh (w : ℂ) : Real.sinh w.re ≤ ‖cosh w‖ := by
  have h1 := norm_sub_norm_le (exp w) (-exp (-w))
  rw [norm_neg, sub_neg_eq_add, norm_exp, norm_exp, neg_re] at h1
  rw [Complex.cosh, norm_div, Real.sinh_eq]
  simp only [RCLike.norm_ofNat]
  linarith

theorem rst_bound (m n lam ρ : ℝ) (E : ℂ) : ∃ M, ∀ w ∈ Hp, ‖rst m n lam ρ E w‖ ≤ M := by
  set d := Real.sinh 1 - 1 with hd
  have hd0 : 0 < d := sub_pos.2 (Real.self_lt_sinh_iff.2 one_pos)
  refine ⟨‖(lam * ρ / 16 : ℂ)‖ + ‖(ρ ^ 2 / 64 : ℂ)‖ * 3 + ‖(1 - 4 * m ^ 2 : ℂ)‖ / d + ‖(4 * n ^ 2 - 1 : ℂ)‖ / d + ‖E‖, fun w hw => ?_⟩
  have h1 : d ≤ ‖cosh w‖ - 1 := by
    have := (Real.sinh_le_sinh.2 (le_of_lt hw)).trans (sinh_le_norm_cosh w)
    rw [hd]; linarith
  have h2 : d ≤ ‖cosh w - 1‖ := h1.trans (by simpa using norm_sub_norm_le (cosh w) 1)
  have h3 : d ≤ ‖cosh w + 1‖ := h1.trans (by simpa using norm_sub_norm_le (cosh w) (-1))
  have h4 : ‖exp (-w)‖ ≤ 1 := by rw [norm_exp, neg_re]; exact Real.exp_le_one_iff.2 (by linarith [show 1 < w.re from hw])
  have e1 : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have e2 : rst m n lam ρ E w = lam * ρ / 16 * exp (-w) + ρ ^ 2 / 64 * (2 + exp (-w) ^ 2) - (1 - 4 * m ^ 2) / (cosh w - 1) / 8 -
      (4 * n ^ 2 - 1) / (cosh w + 1) / 8 + E := by
    unfold rst coeff
    generalize (1 - 4 * (m : ℂ) ^ 2) / (cosh w - 1) = A
    generalize (4 * (n : ℂ) ^ 2 - 1) / (cosh w + 1) = B
    rw [Complex.cosh]
    linear_combination (ρ : ℂ) ^ 2 / 32 * e1
  have b1 : ‖(1 - 4 * (m : ℂ) ^ 2) / (cosh w - 1) / 8‖ ≤ ‖(1 - 4 * m ^ 2 : ℂ)‖ / d := by
    rw [norm_div, norm_div]; simp only [RCLike.norm_ofNat]
    exact (div_le_self (by positivity) (by norm_num)).trans (div_le_div_of_nonneg_left (norm_nonneg _) hd0 h2)
  have b2 : ‖(4 * (n : ℂ) ^ 2 - 1) / (cosh w + 1) / 8‖ ≤ ‖(4 * n ^ 2 - 1 : ℂ)‖ / d := by
    rw [norm_div, norm_div]; simp only [RCLike.norm_ofNat]
    exact (div_le_self (by positivity) (by norm_num)).trans (div_le_div_of_nonneg_left (norm_nonneg _) hd0 h3)
  have b3 : ‖(2 + exp (-w) ^ 2 : ℂ)‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]; simp only [RCLike.norm_ofNat]
    nlinarith [norm_nonneg (exp (-w))]
  have b4 : ‖(lam * ρ / 16 : ℂ) * exp (-w)‖ ≤ ‖(lam * ρ / 16 : ℂ)‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) h4
  have b5 : ‖(ρ ^ 2 / 64 : ℂ) * (2 + exp (-w) ^ 2)‖ ≤ ‖(ρ ^ 2 / 64 : ℂ)‖ * 3 := by rw [norm_mul]; gcongr
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add b4 b5)) b1)) b2)) le_rfl)

theorem differentiableOn_rst : DifferentiableOn ℂ (rst m n lam ρ E) Hp :=
  ((differentiableOn_coeff (E := E)).mono (Hp_sub.trans Rp_sub)).sub (by fun_prop)

/-- A decaying solution in the coordinate of the strip: `s` is the shift by `log ρ` or `log ρ - πi`, and `ε = e^(s)/ρ` is its sign. -/
theorem exists_tail {k ε : ℝ} {s : ℂ} (hs : s.re = Real.log ρ) (he : exp s = ε * ρ) (hε : ε ^ 2 = 1) (hk : k * ε = lam / 2) :
    ∃ U, Sol Hp (fun w => coeff m n lam ρ w + E) U ∧ Tail ρ ε {w | |(w + s).im| ≤ Real.pi} U fun w => outFactor k (w + s) := by
  obtain ⟨M, hM⟩ := rst_bound m n lam ρ E
  have hsh : ∀ w : ℂ, 1 + Real.log ρ < w.re ↔ w - s ∈ Hp := fun w => by
    simp only [Hp, mem_ofPred_eq, sub_re, hs]; constructor <;> intro h <;> linarith
  have hq : IsRest (1 + Real.log ρ) M fun w => rst m n lam ρ E (w - s) := by
    refine ⟨fun w hw => ?_, fun w hw => hM _ ((hsh w).1 hw)⟩
    exact DifferentiableWithinAt.comp (t := Hp) w (differentiableOn_rst _ ((hsh w).1 hw)) (by fun_prop) fun z hz => (hsh z).1 hz
  obtain ⟨U, hU, -⟩ := recessive_exists k hq
  obtain ⟨C, X, hX, hb⟩ := recessive_bound k (1 + Real.log ρ) M
  have hb := hb _ U hq hU
  have hin : ∀ w ∈ Hp, 1 + Real.log ρ < (w + s).re := fun w hw => (hsh _).2 (by rwa [add_sub_cancel_right])
  have hex : ∀ w, exp (w + s) = ε * (ρ * exp w) := fun w => by rw [exp_add, he]; ring
  have hεC : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  have hkC : (k : ℂ) * ε = lam / 2 := by exact_mod_cast hk
  have hder : ∀ w, deriv (fun w => U (w + s)) w = deriv U (w + s) := fun w => deriv_comp_add_const ..
  refine ⟨fun w => U (w + s), ⟨fun w hw => ?_, fun w hw => ?_⟩, |C| * (1 + Real.exp (-Real.log ρ)), X - Real.log ρ, by positivity, fun w hw hwX => ?_⟩
  · exact DifferentiableWithinAt.comp (t := {w : ℂ | 1 + Real.log ρ < w.re}) w (hU.1 _ (hin w hw)) (by fun_prop) hin
  · rw [show deriv (fun w => U (w + s)) = fun w => deriv U (w + s) from funext hder, deriv_comp_add_const, hU.2.1 _ (hin w hw), hex]
    simp only [add_sub_cancel_right, rst]
    linear_combination ((ρ : ℂ) * exp w) ^ 2 / 64 * U (w + s) * hεC + (ρ : ℂ) * exp w / 8 * U (w + s) * hkC
  · have hre : (w + s).re = w.re + Real.log ρ := by rw [add_re, hs]
    obtain ⟨h1, h2⟩ := hb (w + s) (by rw [hre]; linarith) hw
    rw [hder]
    rw [hex] at h2
    rw [hre, neg_add, Real.exp_add] at h1
    have p1 := Real.exp_pos (-w.re)
    have p2 := Real.exp_pos (-Real.log ρ)
    constructor
    · refine h1.trans ?_
      calc C * (Real.exp (-w.re) * Real.exp (-Real.log ρ)) ≤ |C| * (Real.exp (-w.re) * (1 + Real.exp (-Real.log ρ))) :=
            mul_le_mul (le_abs_self C) (by gcongr; linarith) (by positivity) (abs_nonneg C)
        _ = _ := by ring
    · rw [mul_div_assoc] at h2
      exact h2.trans ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) (by linarith)))

/-- Tails are kept by the translation by `2πi`. -/
theorem Tail.shift {σ : ℝ} {S : Set ℂ} {U Φ : ℂ → ℂ} (h : Tail ρ σ S U Φ) :
    Tail ρ σ {w | w + 2 * Real.pi * I ∈ S} (fun w => U (w + 2 * Real.pi * I)) fun w => Φ (w + 2 * Real.pi * I) := by
  obtain ⟨C, X, hC, h1⟩ := h
  refine ⟨C, X, hC, fun w hw hX => ?_⟩
  have hre : (w + 2 * Real.pi * I).re = w.re := by simp
  have := h1 _ hw (by rwa [hre])
  rw [hre, exp_periodic] at this
  rwa [deriv_comp_add_const]

theorem Tail.mono {σ : ℝ} {S S' : Set ℂ} {U Φ : ℂ → ℂ} (h : Tail ρ σ S U Φ) (hs : S' ⊆ S) : Tail ρ σ S' U Φ := by
  obtain ⟨C, X, hC, h1⟩ := h
  exact ⟨C, X, hC, fun w hw hX => h1 w (hs hw) hX⟩

end PhaseRule.LinearTest
