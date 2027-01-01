/-
"Which Wave at Zero?" (`masses.tex`), Section 2, the right end for `y → -∞`: the argument of `PhaseRule.LinearTest` for the coefficient without the
bounded part, with a bound for the derivative along the strip.
-/
import PhaseRule.LinearTestInfK

namespace ZeroWaves.Tl

open Complex Filter Topology Set ComplexConjugate PhaseRule PhaseRule.LinearTest

/-- The coefficient. -/
noncomputable def cq (lam ρ : ℝ) (E w : ℂ) : ℂ := (ρ * exp w) ^ 2 / 64 + (lam / 2) * (ρ * exp w) / 8 + E

theorem cq_diff (lam ρ : ℝ) (E : ℂ) : Differentiable ℂ (cq lam ρ E) := by unfold cq; fun_prop
theorem cq_period {lam ρ : ℝ} {E : ℂ} (w : ℂ) : cq lam ρ E (w + 2 * Real.pi * I) = cq lam ρ E w := by unfold cq; rw [exp_periodic]

/-- Two solutions with multipliers. -/
structure Pr (lam ρ : ℝ) (E μ μ' : ℂ) (f g : ℂ → ℂ) : Prop where
  sf : Sol Hp (cq lam ρ E) f
  sg : Sol Hp (cq lam ρ E) g
  mf : ∀ w ∈ Hp, f (w + 2 * Real.pi * I) = μ * f w
  mg : ∀ w ∈ Hp, g (w + 2 * Real.pi * I) = μ' * g w
  wr : ∀ w ∈ Hp, wr f g w ≠ 0

variable {lam ρ : ℝ} {E μ μ' : ℂ} {f g : ℂ → ℂ}

theorem cross_der {a₁ a₂ b₁ b₂ : ℂ} (ha : (a₁ * conj a₂).im = 0) (hb : (b₁ * conj b₂).im = 0) (hD : a₁ * b₂ - a₂ * b₁ ≠ 0) :
    ∃ D, 0 ≤ D ∧ ∀ F G F' G' : ℂ, |(F' * conj G - F * conj G').re| ≤
      D * (‖a₁ * F' + a₂ * G'‖ * ‖b₁ * F + b₂ * G‖ + ‖a₁ * F + a₂ * G‖ * ‖b₁ * F' + b₂ * G'‖) := by
  have h1 : 0 < ‖a₁ * b₂ - a₂ * b₁‖ := norm_pos_iff.2 hD
  refine ⟨(‖a₁‖ * ‖b₂‖ + ‖a₂‖ * ‖b₁‖) / ‖a₁ * b₂ - a₂ * b₁‖ ^ 2, by positivity, fun F G F' G' => ?_⟩
  set Y := a₁ * F + a₂ * G with hY
  set Z := b₁ * F + b₂ * G with hZ
  set Y' := a₁ * F' + a₂ * G' with hY'
  set Z' := b₁ * F' + b₂ * G' with hZ'
  have eF : (a₁ * b₂ - a₂ * b₁) * F = b₂ * Y - a₂ * Z := by rw [hY, hZ]; ring
  have eG : (a₁ * b₂ - a₂ * b₁) * G = a₁ * Z - b₁ * Y := by rw [hY, hZ]; ring
  have eF' : (a₁ * b₂ - a₂ * b₁) * F' = b₂ * Y' - a₂ * Z' := by rw [hY', hZ']; ring
  have eG' : (a₁ * b₂ - a₂ * b₁) * G' = a₁ * Z' - b₁ * Y' := by rw [hY', hZ']; ring
  have e : ‖a₁ * b₂ - a₂ * b₁‖ ^ 2 * (F' * conj G - F * conj G').re =
      (b₂ * conj a₁ * (Y' * conj Z - Y * conj Z') + a₂ * conj b₁ * (Z' * conj Y - Z * conj Y')).re := by
    have e1 : ((‖a₁ * b₂ - a₂ * b₁‖ ^ 2 : ℝ) : ℂ) * (F' * conj G - F * conj G') =
        (b₂ * Y' - a₂ * Z') * conj (a₁ * Z - b₁ * Y) - (b₂ * Y - a₂ * Z) * conj (a₁ * Z' - b₁ * Y') := by
      rw [← eF, ← eG, ← eF', ← eG', map_mul, map_mul, ← normSq_eq_norm_sq, ← mul_conj]; ring
    rw [← re_ofReal_mul, e1]
    clear_value Y Z Y' Z'
    clear e1 eF eG eF' eG'
    simp only [mul_im, mul_re, add_re, sub_re, sub_im, conj_re, conj_im, map_mul, map_sub] at ha hb ⊢
    linear_combination (-(2 * (Z'.im * Z.re - Z'.re * Z.im))) * ha + (-(2 * (Y'.im * Y.re - Y'.re * Y.im))) * hb
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc |(F' * conj G - F * conj G').re| * ‖a₁ * b₂ - a₂ * b₁‖ ^ 2 = |‖a₁ * b₂ - a₂ * b₁‖ ^ 2 * (F' * conj G - F * conj G').re| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖a₁ * b₂ - a₂ * b₁‖ ^ 2), mul_comm]
    _ ≤ ‖b₂ * conj a₁ * (Y' * conj Z - Y * conj Z') + a₂ * conj b₁ * (Z' * conj Y - Z * conj Y')‖ := by rw [e]; exact abs_re_le_norm _
    _ ≤ ‖b₂‖ * ‖a₁‖ * (‖Y'‖ * ‖Z‖ + ‖Y‖ * ‖Z'‖) + ‖a₂‖ * ‖b₁‖ * (‖Z'‖ * ‖Y‖ + ‖Z‖ * ‖Y'‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      all_goals
        rw [norm_mul, norm_mul, norm_conj]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
        rw [norm_mul, norm_mul, norm_conj, norm_conj]
    _ = _ := by ring

/-- The products with one derivative are bounded. -/
theorem tail_der {σ τ : ℝ} {S S' : Set ℂ} {U V Φ Ψ : ℂ → ℂ} (hσ : |σ| = 1) (hτ : |τ| = 1) (hU : Tail ρ σ S U Φ) (hρ : 0 < ρ) (hV : Tail ρ τ S' V Ψ) (hD : Dual ρ Φ Ψ) :
    ∃ C X, 0 ≤ C ∧ ∀ w ∈ S ∩ S', X ≤ w.re → ‖deriv U w‖ * ‖V w‖ + ‖U w‖ * ‖deriv V w‖ ≤ C := by
  obtain ⟨C, X, hC, h1⟩ := hU
  obtain ⟨C', X', hC', h2⟩ := hV
  refine ⟨(4 / ρ * C + 1) * (1 + C') + (1 + C) * (4 / ρ * C' + 1), max 0 (max X X'), by positivity, fun w hw hX => ?_⟩
  have h0 : 0 ≤ w.re := (le_max_left _ _).trans hX
  have hX := (le_max_right _ _).trans hX
  obtain ⟨h3, h3'⟩ := h1 w hw.1 ((le_max_left _ _).trans hX)
  obtain ⟨h4, h4'⟩ := h2 w hw.2 ((le_max_right _ _).trans hX)
  have h5 : Real.exp (-w.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hx1 : 1 ≤ Real.exp w.re := Real.one_le_exp h0
  have b : ∀ {z : ℂ} {D : ℝ}, 0 ≤ D → ‖z - 1‖ ≤ D * Real.exp (-w.re) → ‖z‖ ≤ 1 + D := fun {z D} hD h => by
    have := norm_add_le (z - 1) 1
    rw [sub_add_cancel, norm_one] at this
    nlinarith
  have b' : ∀ {z : ℂ} {D s : ℝ}, 0 ≤ D → |s| = 1 → ‖z + s * (ρ * exp w / 8)‖ ≤ D → ‖z‖ ≤ (4 / ρ * D + 1) * (ρ * Real.exp w.re / 4) := fun {z D s} hD hs h => by
    have := norm_sub_le (z + s * (ρ * exp w / 8)) (s * (ρ * exp w / 8))
    rw [add_sub_cancel_right, norm_mul, norm_real, Real.norm_eq_abs, hs, one_mul, norm_div, norm_mul, norm_exp, norm_real, Real.norm_of_nonneg hρ.le,
      RCLike.norm_ofNat] at this
    have h9 : (4 / ρ * D + 1) * (ρ * Real.exp w.re / 4) = D * Real.exp w.re + ρ * Real.exp w.re / 4 := by field_simp
    rw [h9]
    nlinarith [mul_pos hρ (Real.exp_pos w.re), mul_le_mul_of_nonneg_left hx1 hD]
  have hq : 0 < ρ * Real.exp w.re / 4 := by positivity
  refine le_of_mul_le_mul_right ?_ hq
  calc (‖deriv U w‖ * ‖V w‖ + ‖U w‖ * ‖deriv V w‖) * (ρ * Real.exp w.re / 4) =
        ‖deriv U w * Φ w‖ * ‖V w * Ψ w‖ + ‖U w * Φ w‖ * ‖deriv V w * Ψ w‖ := by rw [← hD w]; simp only [norm_mul]; ring
    _ ≤ (4 / ρ * C + 1) * (ρ * Real.exp w.re / 4) * (1 + C') + (1 + C) * ((4 / ρ * C' + 1) * (ρ * Real.exp w.re / 4)) := by
      gcongr
      · exact b' hC hσ h3'
      · exact b hC' h4
      · exact b hC h3
      · exact b' hC' hτ h4'
    _ = _ := by ring

/-- A decaying solution in the coordinate of the strip: `s` is the shift by `log ρ` or `log ρ - πi`, and `ε = e^(s)/ρ` is its sign. -/
theorem exists_tail {k ε : ℝ} {s : ℂ} (hs : s.re = Real.log ρ) (he : exp s = ε * ρ) (hε : ε ^ 2 = 1) (hk : k * ε = lam / 2) :
    ∃ U, Sol Hp (cq lam ρ E) U ∧ Tail ρ ε {w | |(w + s).im| ≤ Real.pi} U fun w => outFactor k (w + s) := by
  have hsh : ∀ w : ℂ, 1 + Real.log ρ < w.re ↔ w - s ∈ Hp := fun w => by
    simp only [Hp, mem_ofPred_eq, sub_re, hs]; constructor <;> intro h <;> linarith
  have hq : IsRest (1 + Real.log ρ) ‖E‖ fun _ => E := ⟨differentiableOn_const _, fun w _ => le_rfl⟩
  obtain ⟨U, hU, -⟩ := recessive_exists k hq
  obtain ⟨C, X, hX, hb⟩ := recessive_bound k (1 + Real.log ρ) ‖E‖
  have hb := hb _ U hq hU
  have hin : ∀ w ∈ Hp, 1 + Real.log ρ < (w + s).re := fun w hw => (hsh _).2 (by rwa [add_sub_cancel_right])
  have hex : ∀ w, exp (w + s) = ε * (ρ * exp w) := fun w => by rw [exp_add, he]; ring
  have hεC : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  have hkC : (k : ℂ) * ε = lam / 2 := by exact_mod_cast hk
  have hder : ∀ w, deriv (fun w => U (w + s)) w = deriv U (w + s) := fun w => deriv_comp_add_const ..
  refine ⟨fun w => U (w + s), ⟨fun w hw => ?_, fun w hw => ?_⟩, |C| * (1 + Real.exp (-Real.log ρ)), X - Real.log ρ, by positivity, fun w hw hwX => ?_⟩
  · exact DifferentiableWithinAt.comp (t := {w : ℂ | 1 + Real.log ρ < w.re}) w (hU.1 _ (hin w hw)) (by fun_prop) hin
  · rw [show deriv (fun w => U (w + s)) = fun w => deriv U (w + s) from funext hder, deriv_comp_add_const, hU.2.1 _ (hin w hw), hex]
    simp only [cq]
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

end ZeroWaves.Tl
