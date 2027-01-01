/-
For Theorem 3.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the determinant of two normalised pairs at the parameters `ρ` and `ρ e^δ`, the
second one shifted by `δ`, has the mean zero over a period; and the exact formula for the quotient of the ratios at the two parameters.
-/
import HearingSpins.PeriodInf

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest

/-- A decaying solution at `ρ e^δ`, shifted by `δ`, is one for `ρ`. -/
theorem tail_slide {ρ δ σ k : ℝ} {S : Set ℝ} {U : ℂ → ℂ} {s : ℂ} (h : Tail (ρ * Real.exp δ) σ {w | w.im ∈ S} U fun w => outFactor k (w + (s + δ))) :
    Tail ρ σ {w | w.im ∈ S} (fun w => U (w - δ)) fun w => outFactor k (w + s) := by
  obtain ⟨C, X, hC, h1⟩ := h
  refine ⟨C * (1 + Real.exp δ), X + δ, by positivity, fun w hw hX => ?_⟩
  have h2 := h1 (w - δ) (by simpa using hw) (by simp; linarith)
  have e1 : w - δ + (s + δ) = w + s := by ring
  have e2 : (((ρ * Real.exp δ : ℝ) : ℂ) * exp (w - δ)) = ρ * exp w := by
    rw [exp_sub, ofReal_mul, ofReal_exp]; field_simp [exp_ne_zero]
  simp only [e1, e2] at h2
  have hp := Real.exp_pos δ
  constructor
  · refine h2.1.trans ?_
    rw [show (-(w - δ).re) = -w.re + δ by simp; ring, Real.exp_add]
    have := Real.exp_pos (-w.re)
    nlinarith [mul_nonneg hC this.le]
  · rw [show deriv (fun w => U (w - δ)) w = deriv U (w - δ) from by simpa [sub_eq_add_neg] using deriv_comp_add_const U (-(δ : ℂ)) w]
    exact h2.2.trans (by nlinarith)

/-- The determinant is small where both pairs are combinations of the same decaying and growing solutions with the same constants. -/
theorem det_small {ρ : ℝ} (hρ : 0 < ρ) {S S' : Set ℂ} {f g f₁ g₁ U U₁ V V₁ Φ Ψ : ℂ → ℂ} {z z₁ c d d' : ℂ} (hU : Tail ρ 1 S U Φ) (hU₁ : Tail ρ 1 S U₁ Φ)
    (hV : Tail ρ (-1) S' V Ψ) (hV₁ : Tail ρ (-1) S' V₁ Ψ) (hD : Dual ρ Φ Ψ) {T : Set ℂ} (h : ∀ w ∈ T, f w = z * d * U w + c * V w ∧ g w = z * d' * U w + c * V w)
    (h₁ : ∀ w ∈ T, f₁ w = z₁ * d * U₁ w + c * V₁ w ∧ g₁ w = z₁ * d' * U₁ w + c * V₁ w) :
    ∃ C X : ℝ, ∀ w ∈ T ∩ (S ∩ S'), X ≤ w.re → ‖f₁ w * g w - f w * g₁ w‖ ≤ C * Real.exp (-w.re) := by
  obtain ⟨C, X, hC, h2⟩ := hU₁.prod hρ hV hD
  obtain ⟨C', X', hC', h3⟩ := hU.prod hρ hV₁ hD
  refine ⟨‖c * (d - d')‖ * (‖z₁‖ * C + ‖z‖ * C'), max X X', fun w hw hX => ?_⟩
  obtain ⟨a1, a2⟩ := h w hw.1
  obtain ⟨a3, a4⟩ := h₁ w hw.1
  have h4 := h2 w hw.2 ((le_max_left _ _).trans hX)
  have h5 := h3 w hw.2 ((le_max_right _ _).trans hX)
  rw [a1, a2, a3, a4, show (z₁ * d * U₁ w + c * V₁ w) * (z * d' * U w + c * V w) - (z * d * U w + c * V w) * (z₁ * d' * U₁ w + c * V₁ w) =
    c * (d - d') * (z₁ * (U₁ w * V w) - z * (U w * V₁ w)) by ring, norm_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, add_mul, mul_assoc, mul_assoc]
  gcongr

/-- A periodic holomorphic function that tends to zero at infinity has a periodic primitive. -/
theorem period_zero_inf {D : ℂ → ℂ} {X₀ : ℝ} (hD : DifferentiableOn ℂ D {w | X₀ < w.re}) (hper : ∀ w : ℂ, X₀ < w.re → D (w + 2 * Real.pi * I) = D w)
    (hs : ∃ C X : ℝ, ∀ w : ℂ, X ≤ w.re → |w.im| ≤ Real.pi → ‖D w‖ ≤ C * Real.exp (-w.re)) :
    ∃ Φ : ℂ → ℂ, (∀ w : ℂ, X₀ < w.re → HasDerivAt Φ (D w) w) ∧ ∀ w : ℂ, X₀ < w.re → Φ (w + 2 * Real.pi * I) = Φ w := by
  have hpi := Real.pi_pos
  have ho : IsOpen {w : ℂ | X₀ < w.re} := isOpen_lt continuous_const continuous_re
  have hc : Convex ℝ {w : ℂ | X₀ < w.re} := convex_halfSpace_re_gt X₀
  obtain ⟨Φ, -, hΦ⟩ := PhaseRule.OdeAux.exists_primitive ho hc hD 0
  obtain ⟨C, X, hb⟩ := hs
  have hsh : ∀ w : ℂ, X₀ < w.re → X₀ < (w + 2 * Real.pi * I).re := fun w hw => by simpa using hw
  have hd : ∀ w ∈ {w : ℂ | X₀ < w.re}, HasDerivAt (fun w => Φ (w + 2 * Real.pi * I) - Φ w) 0 w := fun w hw => by
    have h1 := ((hΦ _ (hsh w hw)).comp_add_const w _).sub (hΦ w hw)
    rwa [hper w hw, sub_self] at h1
  have hconst : ∀ w w' : ℂ, X₀ < w.re → X₀ < w'.re → Φ (w + 2 * Real.pi * I) - Φ w = Φ (w' + 2 * Real.pi * I) - Φ w' := fun w w' hw hw' =>
    ho.is_const_of_deriv_eq_zero hc.isPreconnected (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hw hw'
  refine ⟨Φ, fun w hw => hΦ w hw, fun w hw => sub_eq_zero.1 ?_⟩
  have hlim : Tendsto (fun x : ℝ => C * Real.exp (-x) * (2 * Real.pi)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).mul_const (2 * Real.pi)
  refine tendsto_nhds_unique (tendsto_const_nhds (x := Φ (w + 2 * Real.pi * I) - Φ w) (f := (atTop : Filter ℝ))) (squeeze_zero_norm' ?_ hlim)
  filter_upwards [eventually_gt_atTop X₀, eventually_ge_atTop X] with x hx hxX
  set T : Set ℂ := {w | w.re = x} ∩ {w | |w.im| ≤ Real.pi} with hT
  have hTc : Convex ℝ T := by
    refine (convex_hyperplane (𝕜 := ℝ) (f := re) (IsLinearMap.mk add_re (fun c z => by simp)) x).inter ?_
    have : {w : ℂ | |w.im| ≤ Real.pi} = im ⁻¹' (Icc (-Real.pi) Real.pi) := by ext z; simp [abs_le]
    rw [this]
    exact (convex_Icc _ _).is_linear_preimage (IsLinearMap.mk add_im (fun c z => by simp))
  have h2 := hTc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Φ) (f' := D) (C := C * Real.exp (-x))
    (fun z hz => (hΦ z (by rw [mem_ofPred_eq, hz.1]; exact hx)).hasDerivWithinAt) (fun z hz => by
      have := hb z (by rw [hz.1]; exact hxX) hz.2
      rwa [hz.1] at this) (x := x - Real.pi * I) (y := x + Real.pi * I) ⟨by simp, by simp [abs_of_pos hpi]⟩ ⟨by simp, by simp [abs_of_pos hpi]⟩
  rw [show (x + Real.pi * I - (x - Real.pi * I) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * I by push_cast; ring, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_of_nonneg (by positivity), show (x + Real.pi * I : ℂ) = x - Real.pi * I + 2 * Real.pi * I by ring] at h2
  rwa [hconst w (x - Real.pi * I) hw (by simpa using hx)]

variable {m : ℕ} {n lam ρ δ : ℝ} {E E₁ μ μ' : ℂ} {f g f₁ g₁ : ℂ → ℂ}

/-- **Infinity**: the second pair is shifted by the change of the length. -/
theorem inf_mean (hρ : 0 < ρ) (hμμ : μ * μ' = 1) (hμ1 : ‖μ‖ ≠ 1) (P : Pair m n lam ρ E μ μ' f g) (gf : GrowsLike lam ρ f 1) (gg : GrowsLike lam ρ g 1)
    (P₁ : Pair m n lam (ρ * Real.exp δ) E₁ μ μ' f₁ g₁) (gf₁ : GrowsLike lam (ρ * Real.exp δ) f₁ 1) (gg₁ : GrowsLike lam (ρ * Real.exp δ) g₁ 1) :
    ∃ Φ : ℂ → ℂ, (∀ w : ℂ, 1 + |δ| < w.re → HasDerivAt Φ (f₁ (w - δ) * g w - f w * g₁ (w - δ)) w) ∧
      ∀ w : ℂ, 1 + |δ| < w.re → Φ (w + 2 * Real.pi * I) = Φ w := by
  have hρ₁ : 0 < ρ * Real.exp δ := by positivity
  have hpi := Real.pi_pos
  obtain ⟨U, V, z, tU, tV, h1⟩ := inf_data hρ hμμ hμ1 P gf gg
  obtain ⟨U₁, V₁, z₁, tU₁, tV₁, h2⟩ := inf_data hρ₁ hμμ hμ1 P₁ gf₁ gg₁
  have elog : ((Real.log (ρ * Real.exp δ) : ℝ) : ℂ) = Real.log ρ + δ := by rw [Real.log_mul hρ.ne' (Real.exp_pos δ).ne', Real.log_exp]; push_cast; rfl
  rw [elog] at tU₁ tV₁
  have tU₂ := tail_slide (S := {t | |t| ≤ Real.pi}) tU₁
  have tV₂ := tail_slide (S := {t | |t - Real.pi| ≤ Real.pi}) (s := Real.log ρ - Real.pi * I) (by
    simp only [show ∀ w : ℂ, w + (Real.log ρ + δ - Real.pi * I) = w + (Real.log ρ - Real.pi * I + δ) from fun w => by ring] at tV₁
    exact tV₁)
  have e1 : exp (Real.log ρ : ℂ) = ((1 : ℝ) : ℂ) * ρ := by rw [← ofReal_exp, Real.exp_log hρ]; simp
  have e2 : exp (Real.log ρ - Real.pi * I : ℂ) = ((-1 : ℝ) : ℂ) * ρ := by rw [exp_sub, e1, exp_pi_mul_I]; push_cast; ring
  have hD := dual_out (k := lam / 2) hρ e1 e2 (ofReal_re _) (by simp)
  have hD' : Dual ρ (fun w => outFactor (lam / 2) (w + (Real.log ρ : ℂ)))
      fun w => outFactor (-(lam / 2)) (w + 2 * Real.pi * I + (Real.log ρ - Real.pi * I : ℂ)) := fun w => by
    rw [← hD w, norm_mul, norm_mul]
    simp only [norm_outFactor (-(lam / 2)) _ _ (-1) ρ e2]
    congr 3
    · rw [exp_periodic]
    · simp
  push_cast at tU tV tU₂ tV₂ hD hD'
  have hT : ∀ w : ℂ, 1 + |δ| < w.re → w ∈ Hp ∧ w - δ ∈ Hp := fun w hw =>
    ⟨show 1 < w.re by linarith [abs_nonneg δ], show 1 < (w - δ).re by simp; linarith [le_abs_self δ]⟩
  have hdiff : ∀ {q y : ℂ → ℂ}, Sol Om q y → DifferentiableOn ℂ (fun w => y (w - δ)) {w | 1 + |δ| < w.re} := fun {q y} hy => by
    refine DifferentiableOn.comp (t := Om) hy.1 (by fun_prop) fun w hw => Rp_sub (Hp_sub (hT w hw).2)
  have hsub : {w : ℂ | 1 + |δ| < w.re} ⊆ Om := fun w hw => Rp_sub (Hp_sub (hT w hw).1)
  refine period_zero_inf (((hdiff P₁.sf).mul (P.sg.1.mono hsub)).sub ((P.sf.1.mono hsub).mul (hdiff P₁.sg))) (fun w hw => ?_) ?_
  · have a1 := P.mf w (Hp_sub (hT w hw).1)
    have a2 := P.mg w (Hp_sub (hT w hw).1)
    have a3 := P₁.mf _ (Hp_sub (hT w hw).2)
    have a4 := P₁.mg _ (Hp_sub (hT w hw).2)
    rw [show w + 2 * Real.pi * I - δ = w - δ + 2 * Real.pi * I by ring, a1, a2, a3, a4]
    linear_combination (f₁ (w - δ) * g w - f w * g₁ (w - δ)) * hμμ
  · obtain ⟨C, X, b1⟩ := det_small (T := {w | 1 + |δ| < w.re}) (g := g) (g₁ := fun w => g₁ (w - δ)) (f₁ := fun w => f₁ (w - δ)) hρ tU tU₂ tV tV₂ hD
      (fun w hw => (h1 w (hT w hw).1).1) fun w hw => (h2 _ (hT w hw).2).1
    obtain ⟨C', X', b2⟩ := det_small (T := {w | 1 + |δ| < w.re}) (g := g) (g₁ := fun w => g₁ (w - δ)) (f₁ := fun w => f₁ (w - δ)) hρ tU tU₂ tV.shift tV₂.shift hD'
      (fun w hw => (h1 w (hT w hw).1).2) fun w hw => by
        have := (h2 _ (hT w hw).2).2
        rwa [show w - δ + 2 * Real.pi * I = w + 2 * Real.pi * I - δ by ring] at this
    refine ⟨|C| + |C'|, max (2 + |δ|) (max X X'), fun w hw hi => ?_⟩
    have c1 : 1 + |δ| < w.re := by linarith [(le_max_left (2 + |δ|) (max X X')).trans hw]
    have c2 := (le_max_right (2 + |δ|) (max X X')).trans hw
    have hp := Real.exp_pos (-w.re)
    obtain ⟨i1, i2⟩ := abs_le.1 hi
    rcases le_total 0 w.im with h | h
    · refine (b1 w ⟨c1, hi, show |w.im - Real.pi| ≤ Real.pi from abs_le.2 ⟨by linarith, by linarith⟩⟩ ((le_max_left _ _).trans c2)).trans ?_
      nlinarith [le_abs_self C, abs_nonneg C', mul_nonneg (abs_nonneg C') hp.le, mul_nonneg (sub_nonneg.2 (le_abs_self C)) hp.le]
    · have him : (w + 2 * Real.pi * I).im = w.im + 2 * Real.pi := by simp
      refine (b2 w ⟨c1, hi, show |(w + 2 * Real.pi * I).im - Real.pi| ≤ Real.pi from by rw [him]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩ ((le_max_right _ _).trans c2)).trans ?_
      nlinarith [le_abs_self C', abs_nonneg C, mul_nonneg (abs_nonneg C) hp.le, mul_nonneg (sub_nonneg.2 (le_abs_self C')) hp.le]

/-- The integral over a period on the line `Re w = s`. -/
noncomputable def avg (D : ℂ → ℂ) (s : ℝ) : ℂ := ∫ t in (0 : ℝ)..2 * Real.pi, D (s + t * I)

/-- A periodic primitive gives the integral zero. -/
theorem avg_zero {D Φ : ℂ → ℂ} {X₀ s : ℝ} (hs : X₀ < s) (hD : ContinuousOn D {w | X₀ < w.re}) (h1 : ∀ w : ℂ, X₀ < w.re → HasDerivAt Φ (D w) w)
    (h2 : ∀ w : ℂ, X₀ < w.re → Φ (w + 2 * Real.pi * I) = Φ w) : avg D s = 0 := by
  have hre : ∀ t : ℝ, X₀ < ((s : ℂ) + t * I).re := fun t => by simpa using hs
  have h3 : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun t : ℝ => Φ (s + t * I)) (D (s + t * I) * I) t := fun t _ => by
    have h4 : HasDerivAt (fun t : ℝ => (s : ℂ) + t * I) I t := by
      simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (s : ℂ)
    exact (h1 _ (hre t)).comp t h4
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h3 (((hD.comp_continuous (by fun_prop) hre).mul continuous_const).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const] at h5
  have h6 := h2 s (by simpa using hs)
  have h7 : avg D s * I = 0 := by
    rw [avg, h5, sub_eq_zero]
    push_cast
    rw [h6]; simp
  exact (mul_eq_zero.1 h7).resolve_right I_ne_zero

theorem Pair.smul {ρ : ℝ} (P : Pair m n lam ρ E μ μ' f g) {a a' : ℂ} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    Pair m n lam ρ E μ μ' (fun w => a * f w) fun w => a' * g w := by
  have e1 := (P.sf.comb P.sf isOpen_Om a 0).congr isOpen_Om (g := fun w => a * f w) fun w _ => by simp only; ring
  have e2 := (P.sg.comb P.sg isOpen_Om a' 0).congr isOpen_Om (g := fun w => a' * g w) fun w _ => by simp only; ring
  refine ⟨e1, e2, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [P.mf w hw]; ring
  · rw [P.mg w hw]; ring
  · have h := P.wr w hw
    unfold LinearTest.wr at h ⊢
    rw [((P.sf.hasDerivAt isOpen_Om hw).const_mul a).deriv, ((P.sg.hasDerivAt isOpen_Om hw).const_mul a').deriv]
    rw [show a * f w * (a' * deriv g w) - a * deriv f w * (a' * g w) = a * a' * (f w * deriv g w - deriv f w * g w) by ring]
    exact mul_ne_zero (mul_ne_zero ha ha') h

theorem singular_unit {b : ℂ} (hb : b ≠ 0) (h : SingularAt m f b) : SingularAt m (fun w => b⁻¹ * f w) 1 := by
  have := Tendsto.const_mul b⁻¹ h
  rw [inv_mul_cancel₀ hb] at this
  exact this.congr fun _ => (mul_div_assoc _ _ _).symm

theorem grows_unit {ρ : ℝ} {b : ℂ} (hb : b ≠ 0) (h : GrowsLike lam ρ f b) : GrowsLike lam ρ (fun w => b⁻¹ * f w) 1 := by
  have := Tendsto.const_mul b⁻¹ h
  rw [inv_mul_cancel₀ hb] at this
  exact this.congr fun _ => (mul_div_assoc _ _ _).symm

/-- **The exact quotient of the ratios** at `ρ` and `ρ e^δ`, by four integrals over a period. -/
theorem ratio_formula (hρ : 0 < ρ) (hμμ : μ * μ' = 1) (hμ1 : ‖μ‖ ≠ 1) (P : Pair m n lam ρ E μ μ' f g) (P₁ : Pair m n lam (ρ * Real.exp δ) E₁ μ μ' f₁ g₁)
    {b b' b₁ b₁' B B' B₁ B₁' : ℂ} (hb : b ≠ 0) (hb' : b' ≠ 0) (hb₁ : b₁ ≠ 0) (hb₁' : b₁' ≠ 0) (hB : B ≠ 0) (hB' : B' ≠ 0) (hB₁ : B₁ ≠ 0) (hB₁' : B₁' ≠ 0)
    (sf : SingularAt m f b) (sg : SingularAt m g b') (sf₁ : SingularAt m f₁ b₁) (sg₁ : SingularAt m g₁ b₁') (gf : GrowsLike lam ρ f B) (gg : GrowsLike lam ρ g B')
    (gf₁ : GrowsLike lam (ρ * Real.exp δ) f₁ B₁) (gg₁ : GrowsLike lam (ρ * Real.exp δ) g₁ B₁') {s : ℝ} (hs : 1 + |δ| < s) :
    avg (fun w => f₁ w * g w) s * (b * b₁') = avg (fun w => f w * g₁ w) s * (b₁ * b') ∧
      avg (fun w => f₁ (w - δ) * g w) s * (B * B₁') = avg (fun w => f w * g₁ (w - δ)) s * (B₁ * B') := by
  have hs0 : 0 < s := by linarith [abs_nonneg δ]
  have hR : {w : ℂ | (0 : ℝ) < w.re} ⊆ Om := fun w hw => Rp_sub hw
  have hsub : {w : ℂ | 1 + |δ| < w.re} ⊆ Om := fun w hw => hR (show 0 < w.re by have : 1 + |δ| < w.re := hw; linarith [abs_nonneg δ])
  have hsl : ∀ {q y : ℂ → ℂ}, Sol Om q y → ContinuousOn (fun w => y (w - δ)) {w | 1 + |δ| < w.re} := fun {q y} hy =>
    ContinuousOn.comp (t := Om) hy.1.continuousOn (by fun_prop) fun w hw => hR (show 0 < (w - δ).re by
      have : 1 + |δ| < w.re := hw
      simp; linarith [le_abs_self δ])
  -- integrals along the line
  have hline : ∀ {A : Set ℂ} {u : ℂ → ℂ}, ContinuousOn u A → (∀ t : ℝ, (s + t * I : ℂ) ∈ A) → IntervalIntegrable (fun t : ℝ => u (s + t * I)) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun {A u} hu hA => (hu.comp_continuous (by fun_prop) hA).intervalIntegrable _ _
  have split : ∀ (u v : ℂ → ℂ) (a c : ℂ) (A : Set ℂ), ContinuousOn u A → ContinuousOn v A → (∀ t : ℝ, (s + t * I : ℂ) ∈ A) →
      avg (fun w => a * u w - c * v w) s = a * avg u s - c * avg v s := fun u v a c A hu hv hA => by
    rw [avg, avg, avg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_sub ((hline hu hA).const_mul a) ((hline hv hA).const_mul c)
  constructor
  · obtain ⟨Φ, h1, h2⟩ := corner_mean hμμ hμ1 (Pair.smul P (inv_ne_zero hb) (inv_ne_zero hb')) (singular_unit hb sf) (singular_unit hb' sg)
      (Pair.smul P₁ (inv_ne_zero hb₁) (inv_ne_zero hb₁')) (singular_unit hb₁ sf₁) (singular_unit hb₁' sg₁)
    have c1 : ContinuousOn (fun w => f₁ w * g w) {w : ℂ | (0 : ℝ) < w.re} := (P₁.sf.1.continuousOn.mul P.sg.1.continuousOn).mono hR
    have c2 : ContinuousOn (fun w => f w * g₁ w) {w : ℂ | (0 : ℝ) < w.re} := (P.sf.1.continuousOn.mul P₁.sg.1.continuousOn).mono hR
    have h3 := avg_zero (D := fun w => b₁⁻¹ * b'⁻¹ * (f₁ w * g w) - b⁻¹ * b₁'⁻¹ * (f w * g₁ w)) hs0 ((c1.const_mul _).sub (c2.const_mul _))
      (fun w hw => (h1 w hw).congr_deriv (by ring)) h2
    rw [split _ _ _ _ _ c1 c2 fun t => by simpa using hs0] at h3
    field_simp at h3
    linear_combination h3
  · obtain ⟨Φ, h1, h2⟩ := inf_mean hρ hμμ hμ1 (Pair.smul P (inv_ne_zero hB) (inv_ne_zero hB')) (grows_unit hB gf) (grows_unit hB' gg)
      (Pair.smul P₁ (inv_ne_zero hB₁) (inv_ne_zero hB₁')) (grows_unit hB₁ gf₁) (grows_unit hB₁' gg₁)
    have c1 : ContinuousOn (fun w => f₁ (w - δ) * g w) {w : ℂ | 1 + |δ| < w.re} := (hsl P₁.sf).mul (P.sg.1.continuousOn.mono hsub)
    have c2 : ContinuousOn (fun w => f w * g₁ (w - δ)) {w : ℂ | 1 + |δ| < w.re} := (P.sf.1.continuousOn.mono hsub).mul (hsl P₁.sg)
    have h3 := avg_zero (D := fun w => B₁⁻¹ * B'⁻¹ * (f₁ (w - δ) * g w) - B⁻¹ * B₁'⁻¹ * (f w * g₁ (w - δ))) hs ((c1.const_mul _).sub (c2.const_mul _))
      (fun w hw => (h1 w hw).congr_deriv (by ring)) h2
    rw [split _ _ _ _ _ c1 c2 fun t => by simpa using hs] at h3
    field_simp at h3
    linear_combination h3

end HearingSpins.Period
