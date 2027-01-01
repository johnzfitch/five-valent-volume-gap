/-
"Completeness of Separation" (`complete.tex`) with Proposition 2.2 of `phase.tex`: null growing columns on the lines `t = 0` and `t = π` give `K = O(e^(-Re w))` for
`|Im w| ≤ π`. The line `t = -π` follows by the translation.
-/
import Separation.InfBound

namespace Separation.Inf

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm HalfStrip

variable {m n lam ρ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {B A : Fin 2 → ℂ}

/-- The column of one solution in a basis is a multiple of a null column. -/
theorem null_of_split {q U V : ℂ → ℂ} (hU : Sol Hp q U) (hV : Sol Hp q V) {w₀ : ℂ} (h0 : w₀ ∈ Hp) (hW : wr U V w₀ ≠ 0) {P Q s β : Fin 2 → ℂ} {i : Fin 2}
    (h1 : ∀ a, EqOn (F a) (fun w => P a * U w + Q a * V w) Hp) (h2 : ∀ a, EqOn (F a) (fun w => s a * U w + β a * F i w) Hp) {C : Matrix (Fin 2) (Fin 2) ℂ}
    (hβ : bf C β β = 0) : bf C Q Q = 0 := by
  have : Q = fun a => β a * Q i := funext fun a => by
    refine (comb_unique (a := P a) (a' := s a + β a * P i) hU hV isOpen_Hp h0 hW fun w hw => ?_).2
    have a1 := h1 a hw
    have a2 := h2 a hw
    have a3 := h1 i hw
    simp only at a1 a2 a3 ⊢
    rw [← a1, a2, a3]; ring
  rw [this]
  exact bf_scale _ _ hβ

/-- **The bound at infinity.** -/
theorem at_infinity (hρ : 0 < ρ) (hF : ∀ a, Sol Hp (fun w => coeff m n lam ρ w + E) (F a)) (hW : wr (F 0) (F 1) 2 ≠ 0) {C M : Matrix (Fin 2) (Fin 2) ℂ} {ε : ℂ}
    (hε : ε ≠ 0) (hM : ∀ v, bf C (M.mulVec v) (M.mulVec v) = ε * bf C v v) (hT : ∀ w ∈ Hp, ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec (fun b => F b w) a)
    (gB : ∀ a, GrowsLike lam ρ (F a) (B a)) (nB : bf C B B = 0) (gA : ∀ a, UpperCoeff lam ρ (F a) (A a)) (nA : bf C A A = 0) :
    ∃ D X, 0 ≤ D ∧ ∀ w : ℂ, X ≤ w.re → |w.im| ≤ Real.pi → ‖bf C (fun a => F a w) (fun a => F a w)‖ ≤ D * Real.exp (-w.re) := by
  have hpi := Real.pi_pos
  have hq := (differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)).mono (Hp_sub.trans Rp_sub)
  have elog : exp (Real.log ρ : ℂ) = ρ := by rw [← ofReal_exp, Real.exp_log hρ]
  have h1 : exp (Real.log ρ : ℂ) = ((1 : ℝ) : ℂ) * ρ := by rw [elog]; simp
  have h2 : exp (Real.log ρ - Real.pi * I : ℂ) = ((-1 : ℝ) : ℂ) * ρ := by rw [exp_sub, elog, exp_pi_mul_I]; push_cast; ring
  have h3 : (Real.log ρ : ℂ).re = Real.log ρ := ofReal_re _
  have h4 : (Real.log ρ - Real.pi * I : ℂ).re = Real.log ρ := by simp
  obtain ⟨U, hU, tU⟩ := exists_tail (m := m) (n := n) (lam := lam) (E := E) (k := lam / 2) h3 h1 (by norm_num) (by ring)
  obtain ⟨V, hV, tV⟩ := exists_tail (m := m) (n := n) (lam := lam) (E := E) (k := -(lam / 2)) h4 h2 (by norm_num) (by ring)
  have hD := dual_out (k := lam / 2) hρ h1 h2 h3 h4
  have iU : ∀ w : ℂ, (w + (Real.log ρ : ℂ)).im = w.im := fun w => by simp
  have iV : ∀ w : ℂ, (w + (Real.log ρ - Real.pi * I : ℂ)).im = w.im - Real.pi := fun w => by simp; ring
  have h2i : ∀ w : ℂ, (w + 2 * Real.pi * I).im = w.im + 2 * Real.pi := fun w => by simp
  have h2r : ∀ w ∈ Hp, w + 2 * Real.pi * I ∈ Hp := fun w hw => by simpa [Hp] using hw
  have hV' : Sol Hp (fun w => coeff m n lam ρ w + E) fun w => V (w + 2 * Real.pi * I) :=
    ((hV.shift _).mono h2r).congr_coeff fun w _ => by simp only [coeff_period]
  have tV' := tV.shift
  have hD' : Dual ρ (fun w => outFactor (lam / 2) (w + (Real.log ρ : ℂ)))
      fun w => outFactor (-(lam / 2)) (w + 2 * Real.pi * I + (Real.log ρ - Real.pi * I : ℂ)) := fun w => by
    rw [← hD w, norm_mul, norm_mul]
    simp only [norm_outFactor (-(lam / 2)) _ _ (-1) ρ h2]
    congr 3
    · rw [exp_periodic]
    · simp
  have zero_im' : ∀ w : ℂ, w.im = 0 → w ∈ {w : ℂ | |(w + (Real.log ρ : ℂ)).im| ≤ Real.pi} ∩ {w : ℂ | |(w + (Real.log ρ - Real.pi * I : ℂ)).im| ≤ Real.pi} :=
    fun w hw => ⟨by rw [mem_ofPred_eq, iU, hw, abs_zero]; exact hpi.le, by rw [mem_ofPred_eq, iV, hw, zero_sub, abs_neg, abs_of_pos hpi]⟩
  obtain ⟨w₁, hw₁, W₁⟩ := tU.wr_ne hρ tV zero_im'
  obtain ⟨w₂, hw₂, W₂⟩ := tU.wr_ne hρ tV' (t := 0) fun w hw => ⟨by rw [mem_ofPred_eq, iU, hw, abs_zero]; exact hpi.le, by
    rw [mem_ofPred_eq, mem_ofPred_eq, iV, h2i, hw, abs_of_pos (by linarith)]; linarith⟩
  -- the two splittings
  obtain ⟨i, s, hs⟩ := split (L := GrowsLike lam ρ) (fun f g a c r h h' => grows_sub h h' r) hU
    (fun y hy hg => prop_of_grows_zero hρ h1 h2 h3 h4 hU hV tU tV zero_im' hy hg) hF hW gB
  obtain ⟨j, r, hr⟩ := split (L := UpperCoeff lam ρ) (fun f g a c r h h' => upper_sub h h' r) hV (fun y hy hg => prop_of_upper_zero hρ hV tV hy hg) hF hW gA
  have nβ := bf_scale (B i)⁻¹ B nB
  have nα := bf_scale (A j)⁻¹ A nA
  -- the coefficients in both bases
  choose P Q hPQ using fun a => hU.exists_comb hV (hF a) isOpen_Hp convex_Hp.isPreconnected hq hw₁ W₁
  choose P' Q' hPQ' using fun a => hU.exists_comb hV' (hF a) isOpen_Hp convex_Hp.isPreconnected hq hw₂ W₂
  have nQ := null_of_split hU hV hw₁ W₁ hPQ hs nβ
  have nQ' := null_of_split hU hV' hw₂ W₂ hPQ' hs nβ
  have W₁' : wr V U w₁ ≠ 0 := fun h => W₁ (by unfold wr at h ⊢; linear_combination -h)
  have nP := null_of_split hV hU hw₁ W₁' (P := Q) (Q := P) (fun a w hw => (hPQ a hw).trans (add_comm _ _)) hr nα
  -- the line `t = -π`
  have nP' : bf C P' P' = 0 := by
    have e : M.mulVec P' = fun a => A a * (A j)⁻¹ * M.mulVec P' j := funext fun a => by
      refine (comb_unique (a := M.mulVec P' a) (a' := A a * (A j)⁻¹ * M.mulVec P' j) (b := M.mulVec Q' a) (b' := r a + A a * (A j)⁻¹ * M.mulVec Q' j) hU hV' isOpen_Hp hw₂ W₂ fun w hw => ?_).1
      have a1 := hr a (h2r w hw)
      have a2 : ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec P' a * U w + M.mulVec Q' a * V (w + 2 * Real.pi * I) := fun a => by
        rw [hT w hw a, show (fun b => F b w) = fun b => P' b * U w + Q' b * V (w + 2 * Real.pi * I) from funext fun b => hPQ' b hw]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      simp only at a1 ⊢
      rw [← a2 a, a1, a2 j]; ring
    have h5 := bf_scale (M.mulVec P' j) _ nα
    rw [← e, hM] at h5
    exact (mul_eq_zero.1 h5).resolve_left hε
  obtain ⟨D₁, hD10, c1⟩ := null_two nP nQ
  obtain ⟨D₂, hD20, c2⟩ := null_two nP' nQ'
  obtain ⟨C₁, X₁, hC1, d1⟩ := tU.prod hρ tV hD
  obtain ⟨C₂, X₂, hC2, d2⟩ := tU.prod hρ tV' hD'
  refine ⟨D₁ * C₁ + D₂ * C₂, max 2 (max X₁ X₂), by positivity, fun w hX hw => ?_⟩
  have hX2 := (le_max_left _ _).trans hX
  have hX' := (le_max_right _ _).trans hX
  have hwH : w ∈ Hp := show 1 < w.re by linarith
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  have hexp := Real.exp_pos (-w.re)
  rcases le_total 0 w.im with hi | hi
  · rw [show (fun a => F a w) = fun a => P a * U w + Q a * V w from funext fun a => hPQ a hwH]
    refine (c1 _ _).trans ?_
    calc _ ≤ D₁ * (C₁ * Real.exp (-w.re)) := mul_le_mul_of_nonneg_left (d1 w ⟨by rwa [mem_ofPred_eq, iU], by
            rw [mem_ofPred_eq, iV]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩ ((le_max_left _ _).trans hX')) hD10
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hD20 hC2) hexp.le]
  · rw [show (fun a => F a w) = fun a => P' a * U w + Q' a * V (w + 2 * Real.pi * I) from funext fun a => hPQ' a hwH]
    refine (c2 _ _).trans ?_
    calc _ ≤ D₂ * (C₂ * Real.exp (-w.re)) := mul_le_mul_of_nonneg_left (d2 w ⟨by rwa [mem_ofPred_eq, iU], by
            rw [mem_ofPred_eq, mem_ofPred_eq, iV, h2i]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩ ((le_max_right _ _).trans hX')) hD20
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hD10 hC1) hexp.le]

end Separation.Inf
