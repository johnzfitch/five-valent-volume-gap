/-
For Theorem 3.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): a pair of solutions with the multipliers `μ, 1/μ` and the growing coefficient 1.
On both halves of a period it is a combination of a decaying and a growing solution, with constants that depend only on the multipliers and on `λ`.
-/
import HearingSpins.PeriodCorner

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest

/-- The factor of the decaying solution for the translation by `2πi`. -/
noncomputable def kap (lam : ℝ) : ℂ := exp (Real.pi * I * (lam / 2 + 1))
/-- The factor of the growing solution on the upper half of the period. -/
noncomputable def cUp (lam : ℝ) : ℂ := exp (-(Real.pi * I * (1 - lam / 2) / 2))
/-- The same on the lower half. -/
noncomputable def cLo (lam : ℝ) : ℂ := exp (Real.pi * I * (1 - lam / 2) / 2)

theorem norm_exp_pi (x : ℝ) : ‖exp (Real.pi * I * x)‖ = 1 := by
  rw [show (Real.pi * I * x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

theorem norm_cUp (lam : ℝ) : ‖cUp lam‖ = 1 := by
  rw [cUp, show (-(Real.pi * I * (1 - lam / 2) / 2) : ℂ) = Real.pi * I * ((-(1 - lam / 2) / 2 : ℝ) : ℂ) by push_cast; ring, norm_exp_pi]
theorem norm_cLo (lam : ℝ) : ‖cLo lam‖ = 1 := by
  rw [cLo, show (Real.pi * I * (1 - lam / 2) / 2 : ℂ) = Real.pi * I * (((1 - lam / 2) / 2 : ℝ) : ℂ) by push_cast; ring, norm_exp_pi]

/-- The constant of the decaying part. -/
noncomputable def dir (lam : ℝ) (μ : ℂ) : ℂ := μ * cLo lam - cUp lam

theorem dir_ne {lam : ℝ} {μ : ℂ} (h : ‖μ‖ ≠ 1) : dir lam μ ≠ 0 := fun h1 => h (by
  have h2 := congrArg norm (sub_eq_zero.1 h1)
  rwa [norm_mul, norm_cLo, norm_cUp, mul_one] at h2)

variable {m n lam ρ : ℝ} {E μ μ' : ℂ} {f g : ℂ → ℂ}

/-- The growing coefficient of a solution with a growing tail. -/
theorem grows_of_tail {S : Set ℂ} {V Φ : ℂ → ℂ} {c : ℂ} (hρ : 0 < ρ) (h : Tail ρ (-1) S V Φ) (hS : ∀ x : ℝ, (x : ℂ) ∈ S)
    (hΦ : ∀ x : ℝ, Φ x * ((Real.exp (ρ * Real.exp x / 8) * (ρ * Real.exp x / 4) ^ ((lam / 2 - 1) / 2) : ℝ) : ℂ) = c) :
    GrowsLike lam ρ (fun w => c * V w) 1 := by
  obtain ⟨C, X, hC, h1⟩ := h
  have h2 : Tendsto (fun x : ℝ => V x * Φ x) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun x => C * Real.exp (-x)) ?_ (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    filter_upwards [eventually_ge_atTop X] with x hx
    simpa using (h1 x (hS x) (by simpa using hx)).1
  refine h2.congr fun x => ?_
  have h3 := hΦ x
  have h4 : ((Real.exp (ρ * Real.exp x / 8) * (ρ * Real.exp x / 4) ^ ((lam / 2 - 1) / 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (by positivity)
  rw [eq_div_iff h4, mul_assoc, h3, mul_comm]

theorem growth_eq (hρ : 0 < ρ) (x : ℝ) : ((Real.exp (ρ * Real.exp x / 8) * (ρ * Real.exp x / 4) ^ ((lam / 2 - 1) / 2) : ℝ) : ℂ) =
    exp (ρ * exp x / 8 + (lam / 2 - 1) / 2 * (Real.log ρ + x - Real.log 4)) := by
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add, ofReal_exp, Real.log_div (by positivity) (by norm_num), Real.log_mul hρ.ne' (Real.exp_pos x).ne', Real.log_exp]
  congr 1; push_cast; ring

/-- The decaying and the growing solution. The last statement is the Stokes relation for the translation by `2πi`. -/
theorem inf_base (m n lam : ℝ) (E : ℂ) (hρ : 0 < ρ) :
    ∃ (U V : ℂ → ℂ) (y w₀ w₁ : ℂ), Tail ρ 1 {w | |w.im| ≤ Real.pi} U (fun w => outFactor (lam / 2) (w + (Real.log ρ : ℂ))) ∧
      Tail ρ (-1) {w | |w.im - Real.pi| ≤ Real.pi} V (fun w => outFactor (-(lam / 2)) (w + (Real.log ρ - Real.pi * I : ℂ))) ∧
      Sol Hp (fun w => coeff m n lam ρ w + E) U ∧ Sol Hp (fun w => coeff m n lam ρ w + E) V ∧ Sol Hp (fun w => coeff m n lam ρ w + E) (fun w => V (w + 2 * Real.pi * I)) ∧
      GrowsLike lam ρ (fun w => cUp lam * V w) 1 ∧ GrowsLike lam ρ (fun w => cLo lam * V (w + 2 * Real.pi * I)) 1 ∧
      (∀ y : ℂ → ℂ, Sol Hp (fun w => coeff m n lam ρ w + E) y → GrowsLike lam ρ y 0 → ∃ x : ℂ, EqOn y (fun w => x * U w) Hp) ∧
      w₁ ∈ Hp ∧ LinearTest.wr U V w₁ ≠ 0 ∧ w₀ ∈ Hp ∧ LinearTest.wr U (fun w => V (w + 2 * Real.pi * I)) w₀ ≠ 0 ∧
      EqOn (fun w => U (w + 2 * Real.pi * I)) (fun w => (kap lam)⁻¹ * U w + y * V (w + 2 * Real.pi * I)) Hp := by
  have hpi := Real.pi_pos
  have hsub := Hp_sub.trans Rp_sub
  have hq := (differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)).mono hsub
  have hcH := convex_Hp.isPreconnected
  have elog : exp (Real.log ρ : ℂ) = ρ := by rw [← ofReal_exp, Real.exp_log hρ]
  have h1 : exp (Real.log ρ : ℂ) = ((1 : ℝ) : ℂ) * ρ := by rw [elog]; simp
  have h2 : exp (Real.log ρ - Real.pi * I : ℂ) = ((-1 : ℝ) : ℂ) * ρ := by rw [exp_sub, elog, exp_pi_mul_I]; push_cast; ring
  have h3 : (Real.log ρ : ℂ).re = Real.log ρ := ofReal_re _
  have h4 : (Real.log ρ - Real.pi * I : ℂ).re = Real.log ρ := by simp
  obtain ⟨U, hU, tU⟩ := exists_tail (m := m) (n := n) (lam := lam) (E := E) (k := lam / 2) h3 h1 (by norm_num) (by ring)
  obtain ⟨V, hV, tV⟩ := exists_tail (m := m) (n := n) (lam := lam) (E := E) (k := -(lam / 2)) h4 h2 (by norm_num) (by ring)
  have iU : ∀ w : ℂ, (w + (Real.log ρ : ℂ)).im = w.im := fun w => by simp
  have iV : ∀ w : ℂ, (w + (Real.log ρ - Real.pi * I : ℂ)).im = w.im - Real.pi := fun w => by simp; ring
  have h2i : ∀ w : ℂ, (w + 2 * Real.pi * I).im = w.im + 2 * Real.pi := fun w => by simp
  have h2r : ∀ w ∈ Hp, w + 2 * Real.pi * I ∈ Hp := fun w hw => by simpa [Hp] using hw
  simp only [iU] at tU
  simp only [iV] at tV
  have hV' : Sol Hp (fun w => coeff m n lam ρ w + E) fun w => V (w + 2 * Real.pi * I) :=
    ((hV.shift _).mono h2r).congr_coeff fun w _ => by simp only [coeff_period]
  have hU' : Sol Hp (fun w => coeff m n lam ρ w + E) fun w => U (w + 2 * Real.pi * I) :=
    ((hU.shift _).mono h2r).congr_coeff fun w _ => by simp only [coeff_period]
  have tV' := tV.shift
  simp only [mem_ofPred_eq, h2i] at tV'
  have zeroR : ∀ w : ℂ, w.im = 0 → w ∈ {w : ℂ | |w.im| ≤ Real.pi} ∩ {w : ℂ | |w.im - Real.pi| ≤ Real.pi} := fun w hw =>
    ⟨by rw [mem_ofPred_eq, hw, abs_zero]; exact hpi.le, by rw [mem_ofPred_eq, hw, zero_sub, abs_neg, abs_of_pos hpi]⟩
  have zeroR' : ∀ w : ℂ, w.im = 0 → w ∈ {w : ℂ | |w.im| ≤ Real.pi} ∩ {w : ℂ | |w.im + 2 * Real.pi - Real.pi| ≤ Real.pi} := fun w hw =>
    ⟨by rw [mem_ofPred_eq, hw, abs_zero]; exact hpi.le, by rw [mem_ofPred_eq, hw, abs_of_pos (by linarith)]; linarith⟩
  -- growing coefficients
  have gV : GrowsLike lam ρ (fun w => cUp lam * V w) 1 := by
    refine grows_of_tail hρ tV (fun x => (zeroR x (ofReal_im x)).2) fun x => ?_
    rw [growth_eq hρ, outFactor, ← exp_add, cUp, exp_add (x : ℂ), h2]
    congr 1; push_cast; ring
  have gV' : GrowsLike lam ρ (fun w => cLo lam * V (w + 2 * Real.pi * I)) 1 := by
    refine grows_of_tail hρ tV' (fun x => (zeroR' x (ofReal_im x)).2) fun x => ?_
    rw [growth_eq hρ, outFactor, ← exp_add, cLo, exp_add (x + 2 * Real.pi * I : ℂ), h2, exp_periodic]
    congr 1; push_cast; ring
  have key : ∀ y : ℂ → ℂ, Sol Hp (fun w => coeff m n lam ρ w + E) y → GrowsLike lam ρ y 0 → ∃ x : ℂ, EqOn y (fun w => x * U w) Hp := fun y hy hy0 =>
    prop_of_grows_zero hρ h1 h2 h3 h4 hU hV tU tV zeroR hy hy0
  -- the decaying solution after the translation
  have hD' : Dual ρ (fun w => outFactor (lam / 2) (w + (Real.log ρ : ℂ)))
      fun w => outFactor (-(lam / 2)) (w + 2 * Real.pi * I + (Real.log ρ - Real.pi * I : ℂ)) := fun w => by
    rw [← dual_out (k := lam / 2) hρ h1 h2 h3 h4 w, norm_mul, norm_mul]
    simp only [norm_outFactor (-(lam / 2)) _ _ (-1) ρ h2]
    congr 3
    · rw [exp_periodic]
    · simp
  have h1Hp : (2 : ℂ) ∈ Hp := by simp [Hp]
  have hYc := hU'.comb hU isOpen_Hp (kap lam) (-1)
  have hwr : LinearTest.wr (fun w => kap lam * U (w + 2 * Real.pi * I) + -1 * U w) (fun w => V (w + 2 * Real.pi * I)) 2 = 0 := by
    refine wr_zero_of_small (S := {w : ℂ | w.im = -Real.pi}) hρ ?_ tV' hD' (t := -Real.pi)
      (fun w hw => ⟨hw, by rw [mem_ofPred_eq, hw, show -Real.pi + 2 * Real.pi - Real.pi = 0 by ring, abs_zero]; exact hpi.le⟩)
      (fun w hw => hYc.wr_const hV' isOpen_Hp hcH hw h1Hp)
    obtain ⟨C, X, hC, h5⟩ := tU
    refine ⟨C + C, max X 2, by positivity, fun w hw hX => ?_⟩
    have hX1 := (le_max_left _ _).trans hX
    have hX2 := (le_max_right _ _).trans hX
    have hwH : w ∈ Hp := show 1 < w.re by linarith
    have hre : (w + 2 * Real.pi * I).re = w.re := by simp
    obtain ⟨c1, c2⟩ := h5 w (by rw [mem_ofPred_eq, hw, abs_neg, abs_of_pos hpi]) hX1
    obtain ⟨c3, c4⟩ := h5 (w + 2 * Real.pi * I) (by rw [mem_ofPred_eq, h2i, hw, abs_of_pos (by linarith)]; linarith) (by rwa [hre])
    rw [exp_periodic] at c4
    rw [hre] at c3
    have hfac : outFactor (lam / 2) (w + 2 * Real.pi * I + (Real.log ρ : ℂ)) = kap lam * outFactor (lam / 2) (w + (Real.log ρ : ℂ)) := by
      unfold outFactor
      rw [show w + 2 * Real.pi * I + (Real.log ρ : ℂ) = w + (Real.log ρ : ℂ) + 2 * Real.pi * I by ring, exp_periodic, kap, ← exp_add]
      congr 1; push_cast; ring
    simp only [hfac] at c3 c4
    have hdY : deriv (fun w => kap lam * U (w + 2 * Real.pi * I) + -1 * U w) w = kap lam * deriv U (w + 2 * Real.pi * I) + -1 * deriv U w := by
      rw [hU'.deriv_comb hU isOpen_Hp _ _ hwH, deriv_comp_add_const]
    constructor
    · refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans ((add_le_add c3 c1).trans (le_of_eq (add_mul C C _).symm)))
      congr 1; ring
    · rw [hdY]
      refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add c4 c2))
      congr 1; ring
  obtain ⟨w₀, hw₀, hW⟩ := tU.wr_ne hρ tV' (t := 0) zeroR'
  obtain ⟨p, y, hpy⟩ := hU.exists_comb hV' hU' isOpen_Hp hcH hq hw₀ hW
  have hκ0 : kap lam ≠ 0 := exp_ne_zero _
  have hp : kap lam * p = 1 := by
    have h5 : EqOn (fun w => kap lam * U (w + 2 * Real.pi * I) + -1 * U w)
        (fun w => (kap lam * p - 1) * U w + kap lam * y * V (w + 2 * Real.pi * I)) Hp := fun w hw => by
      have h6 := hpy hw
      simp only at h6 ⊢
      rw [h6]; ring
    have h7 : EqOn (fun w => V (w + 2 * Real.pi * I)) (fun w => 0 * U w + 1 * V (w + 2 * Real.pi * I)) Hp := fun w _ => by simp only; ring
    have h8 := wr_comb hU hV' isOpen_Hp h5 h7 h1Hp
    rw [hwr, hU.wr_const hV' isOpen_Hp hcH h1Hp hw₀] at h8
    have h9 := (mul_eq_zero.1 h8.symm).resolve_right hW
    linear_combination h9
  have hpe : p = (kap lam)⁻¹ := eq_inv_of_mul_eq_one_right hp
  obtain ⟨w₁, hw₁, hW₁⟩ := tU.wr_ne hρ tV (t := 0) zeroR
  exact ⟨U, V, y, w₀, w₁, tU, tV, hU, hV, hV', gV, gV', key, hw₁, hW₁, hw₀, hW, hpe ▸ hpy⟩

/-- The two representations of a normalised pair. -/
theorem inf_data (hρ : 0 < ρ) (hμμ : μ * μ' = 1) (hμ1 : ‖μ‖ ≠ 1) (P : Pair m n lam ρ E μ μ' f g) (gf : GrowsLike lam ρ f 1) (gg : GrowsLike lam ρ g 1) :
    ∃ (U V : ℂ → ℂ) (z : ℂ), Tail ρ 1 {w | |w.im| ≤ Real.pi} U (fun w => outFactor (lam / 2) (w + (Real.log ρ : ℂ))) ∧
      Tail ρ (-1) {w | |w.im - Real.pi| ≤ Real.pi} V (fun w => outFactor (-(lam / 2)) (w + (Real.log ρ - Real.pi * I : ℂ))) ∧
      ∀ w ∈ Hp, (f w = z * dir lam μ * U w + cUp lam * V w ∧ g w = z * dir lam μ' * U w + cUp lam * V w) ∧
        f w = z * (dir lam μ * ((kap lam)⁻¹ * μ')) * U w + cLo lam * V (w + 2 * Real.pi * I) ∧
        g w = z * (dir lam μ' * ((kap lam)⁻¹ * μ)) * U w + cLo lam * V (w + 2 * Real.pi * I) := by
  have hsub := Hp_sub.trans Rp_sub
  have hf := P.sf.mono hsub
  have hg := P.sg.mono hsub
  have h2r : ∀ w ∈ Hp, w + 2 * Real.pi * I ∈ Hp := fun w hw => by simpa [Hp] using hw
  obtain ⟨U, V, y, w₀, -, tU, tV, hU, hV, hV', gV, gV', key, -, -, hw₀, hW, hpy⟩ := inf_base m n lam E hρ
  have dif : ∀ (y₁ y₂ : ℂ → ℂ) (a b : ℂ), GrowsLike lam ρ (fun w => a * y₁ w) 1 → GrowsLike lam ρ (fun w => b * y₂ w) 1 →
      GrowsLike lam ρ (fun w => a * y₁ w + -b * y₂ w) 0 := fun y₁ y₂ a b k1 k2 => by
    have := Tendsto.sub k1 k2
    rw [sub_self] at this
    exact this.congr fun r => by simp only; ring
  obtain ⟨α, hα⟩ := key _ (hf.comb hV isOpen_Hp 1 (-cUp lam)) (dif f V 1 _ (by simpa using gf) gV)
  obtain ⟨α', hα'⟩ := key _ (hg.comb hV isOpen_Hp 1 (-cUp lam)) (dif g V 1 _ (by simpa using gg) gV)
  obtain ⟨x, hx⟩ := key _ (hV'.comb hV isOpen_Hp (cLo lam) (-cUp lam)) (dif _ V _ _ gV' gV)
  -- the coefficients of one solution
  have one : ∀ (y₀ : ℂ → ℂ) (a ν : ℂ), (∀ w ∈ Rp, y₀ (w + 2 * Real.pi * I) = ν * y₀ w) → EqOn (fun w => 1 * y₀ w + -cUp lam * V w) (fun w => a * U w) Hp →
      a * y = dir lam ν ∧ a * (kap lam)⁻¹ = ν * (a - x) := fun y₀ a ν hν ha => by
    have hUp : ∀ w ∈ Hp, y₀ w = a * U w + cUp lam * V w := fun w hw => by have := ha hw; simp only at this; linear_combination this
    have hLo : ∀ w ∈ Hp, y₀ w = (a - x) * U w + cLo lam * V (w + 2 * Real.pi * I) := fun w hw => by
      have := hx hw; simp only at this; rw [hUp w hw]; linear_combination -this
    obtain ⟨k1, k2⟩ := comb_unique (a := a * (kap lam)⁻¹) (b := a * y + cUp lam) (a' := ν * (a - x)) (b' := ν * cLo lam) hU hV' isOpen_Hp hw₀ hW fun w hw => by
      have h5 := hUp _ (h2r w hw)
      have h6 := hpy hw
      simp only at h6 ⊢
      rw [hν w (Hp_sub hw), hLo w hw, h6] at h5
      linear_combination -h5
    exact ⟨by rw [dir]; linear_combination k2, k1⟩
  obtain ⟨a1, a2⟩ := one f α μ P.mf hα
  obtain ⟨a3, a4⟩ := one g α' μ' P.mg hα'
  have hy : y ≠ 0 := fun h => dir_ne (lam := lam) hμ1 (by rw [← a1, h, mul_zero])
  have b1 : α = y⁻¹ * dir lam μ := by rw [← a1]; field_simp
  have b2 : α' = y⁻¹ * dir lam μ' := by rw [← a3]; field_simp
  have b3 : α - x = y⁻¹ * (dir lam μ * ((kap lam)⁻¹ * μ')) := by
    linear_combination (-(α - x)) * hμμ - μ' * a2 + (kap lam)⁻¹ * μ' * b1
  have b4 : α' - x = y⁻¹ * (dir lam μ' * ((kap lam)⁻¹ * μ)) := by
    linear_combination (-(α' - x)) * hμμ - μ * a4 + (kap lam)⁻¹ * μ * b2
  refine ⟨U, V, y⁻¹, tU, tV, fun w hw => ?_⟩
  have c1 := hα hw
  have c2 := hα' hw
  have c3 := hx hw
  simp only at c1 c2 c3
  rw [← b1, ← b2, ← b3, ← b4]
  exact ⟨⟨by linear_combination c1, by linear_combination c2⟩, by linear_combination c1 - c3, by linear_combination c2 - c3⟩

end HearingSpins.Period
