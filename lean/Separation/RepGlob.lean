/-
The forward half of "Completeness of Separation", regularity: a real function `K` on the strip with `∂_w² K = (P / 8 + E) K` in the sense of distributions is `f* C f` with one
Hermitian matrix `C`.
-/
import Separation.RepLoc
import Separation.Indep

namespace Separation.Rep

open MeasureTheory Set Filter Topology Complex Separation.Cauchy Separation.Wirt PhaseRule PhaseRule.LinearTest ComplexConjugate Separation.Herm Separation.Ext HalfStrip Matrix

variable {m n lam ρ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ}

/-- The form at a point. -/
noncomputable def fm (C : Matrix (Fin 2) (Fin 2) ℂ) (F : Fin 2 → ℂ → ℂ) (w : ℂ) : ℂ := bf C (fun a => F a w) fun a => F a w

/-- A combination that vanishes on an open set is trivial. -/
theorem comb_zero (hF : Basis m n lam ρ E F) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ Om) {w₀ : ℂ} (h0 : w₀ ∈ U) {x y : ℂ} (h : ∀ w ∈ U, x * F 0 w + y * F 1 w = 0) :
    x = 0 ∧ y = 0 := by
  refine hF.indep (hs h0) (h w₀ h0) ?_
  have h1 := (((hF.sol 0).hasDerivAt isOpen_Om (hs h0)).const_mul x).add (((hF.sol 1).hasDerivAt isOpen_Om (hs h0)).const_mul y)
  refine h1.unique ((hasDerivAt_const w₀ (0 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [hU.mem_nhds h0] with w hw using h w hw

/-- Coefficients in a relation with the basis vanish. -/
theorem rel_zero (hF : Basis m n lam ρ E F) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ Om) {g : Fin 2 → ℂ → ℂ} (hg : ∀ a, DifferentiableOn ℂ (g a) U)
    (h : ∀ w ∈ U, ∑ a, conj (g a w) * F a w = 0) : ∀ w ∈ U, ∀ a, g a w = 0 := by
  intro w hw a
  have h1 := Indep.step (s := Finset.univ) hU (fun a _ => hg a) (fun a _ => ((hF.sol a).1.mono hs)) h w hw
  have h0 := h w hw
  simp only [Fin.sum_univ_two] at h0 h1
  obtain ⟨h2, h3⟩ := hF.indep (hs hw) h0 h1
  have h4 : ∀ z : ℂ, conj z = 0 → z = 0 := fun z hz => by simpa using hz
  fin_cases a
  · exact h4 _ h2
  · exact h4 _ h3

/-- The matrix of a form is unique. -/
theorem fm_zero (hF : Basis m n lam ρ E F) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ Om) {w₀ : ℂ} (h0 : w₀ ∈ U) {C : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ w ∈ U, fm C F w = 0) : C = 0 := by
  have h1 := rel_zero hF hU hs (g := fun a w => ∑ b, conj (C b a) * F b w)
    (fun a => DifferentiableOn.fun_sum fun b _ => ((hF.sol b).1.mono hs).const_mul _) fun w hw => by rw [← Indep.bf_sum]; exact h w hw
  ext b a
  have h2 := comb_zero hF hU hs h0 (x := conj (C 0 a)) (y := conj (C 1 a)) fun w hw => by simpa [Fin.sum_univ_two] using h1 w hw a
  have h4 : ∀ z : ℂ, conj z = 0 → z = 0 := fun z hz => by simpa using hz
  fin_cases b
  · exact h4 _ h2.1
  · exact h4 _ h2.2

lemma fm_sub (C C' : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : fm (C - C') F w = fm C F w - fm C' F w := by
  unfold fm; rw [bf_eq, bf_eq, bf_eq]; simp only [Matrix.sub_apply]; ring

lemma fm_conj (C : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : fm C.conjTranspose F w = conj (fm C F w) := by
  unfold fm; rw [bf_eq, bf_eq]; simp only [Matrix.conjTranspose_apply, map_add, map_mul, conj_conj, star_def]; ring

lemma fm_cont (hF : Basis m n lam ρ E F) (C : Matrix (Fin 2) (Fin 2) ℂ) : ContinuousOn (fm C F) Om := by
  have : ∀ a, ContinuousOn (F a) Om := fun a => (hF.sol a).1.continuousOn
  unfold fm; simp only [bf_eq]
  exact ((continuous_conj.comp_continuousOn (this 0)).mul ((continuousOn_const.mul (this 0)).add (continuousOn_const.mul (this 1)))).add
    ((continuous_conj.comp_continuousOn (this 1)).mul ((continuousOn_const.mul (this 0)).add (continuousOn_const.mul (this 1))))

/-- A form that is real on an open set has a Hermitian matrix. -/
theorem fm_herm (hF : Basis m n lam ρ E F) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ Om) {w₀ : ℂ} (h0 : w₀ ∈ U) {C : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ w ∈ U, (fm C F w).im = 0) : C.IsHermitian := by
  have h1 : C.conjTranspose - C = 0 := fm_zero hF hU hs h0 fun w hw => by
    rw [fm_sub, fm_conj, sub_eq_zero]; exact conj_eq_iff_im.2 (h w hw)
  exact sub_eq_zero.1 h1

/-- From the local form to a matrix. -/
theorem exists_fm (hF : Basis m n lam ρ E F) {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hc : Convex ℝ O) {p₀ : ℝ × ℝ} (h0 : p₀ ∈ O) {U : Set ℂ} (hU : U = {ζ : ℂ | (ζ.re, ζ.im) ∈ O}) (hs : U ⊆ Om)
    {K : ℝ × ℝ → ℝ} {g : Fin 2 → ℂ → ℂ} (hg : ∀ a, DifferentiableOn ℂ (g a) U)
    (hK : ∀ᵐ p, p ∈ O → (K p : ℂ) = ∑ a, F a (wc p) * conj (g a (wc p))) :
    ∃ C : Matrix (Fin 2) (Fin 2) ℂ, C.IsHermitian ∧ ∀ᵐ p, p ∈ O → (K p : ℂ) = fm C F (wc p) := by
  have hUo : IsOpen U := by rw [hU]; exact hO.preimage (by fun_prop : Continuous fun ζ : ℂ => (ζ.re, ζ.im))
  have hwc : ∀ ζ : ℂ, wc (ζ.re, ζ.im) = ζ := fun ζ => by unfold wc; exact re_add_im ζ
  have hwU : ∀ p ∈ O, wc p ∈ U := fun p hp => by rw [hU]; simpa [wc] using hp
  have hUc : IsPreconnected U := by
    have h1 := (hc.isPreconnected).image wc continuous_wc.continuousOn
    rwa [show wc '' O = U from Subset.antisymm (image_subset_iff.2 hwU) fun ζ hζ => ⟨(ζ.re, ζ.im), by rw [hU] at hζ; exact hζ, hwc ζ⟩] at h1
  -- the sum is real
  have hreal : ∀ w ∈ U, (∑ a, F a w * conj (g a w)).im = 0 := fun w hw => by
    have h1 : (fun p => (∑ a, F a (wc p) * conj (g a (wc p))).im) =ᵐ[volume.restrict O] fun _ => 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hO.measurableSet]
      filter_upwards [hK] with p hp hpO
      rw [← hp hpO, ofReal_im]
    have h2 := Measure.eqOn_open_of_ae_eq h1 hO (continuous_im.comp_continuousOn (continuousOn_finsetSum _ fun a _ =>
      ((hF.sol a).1.continuousOn.comp continuous_wc.continuousOn fun p hp => hs (hwU p hp)).mul
        (continuous_conj.comp_continuousOn ((hg a).continuousOn.comp continuous_wc.continuousOn hwU)))) continuousOn_const
    have h3 := h2 (show (w.re, w.im) ∈ O by rw [hU] at hw; exact hw)
    dsimp only at h3
    rwa [hwc] at h3
  -- the relation of holomorphic functions
  set q := fun w => coeff m n lam ρ w + E with hq
  let G : Fin 2 ⊕ Fin 2 → ℂ → ℂ := Sum.elim g fun a w => -F a w
  let Hh : Fin 2 ⊕ Fin 2 → ℂ → ℂ := Sum.elim F g
  have dG : ∀ i ∈ Finset.univ, DifferentiableOn ℂ (G i) U := fun i _ => by
    rcases i with a | a
    · exact hg a
    · exact ((hF.sol a).1.mono hs).neg
  have dH : ∀ i ∈ Finset.univ, DifferentiableOn ℂ (Hh i) U := fun i _ => by
    rcases i with a | a
    · exact (hF.sol a).1.mono hs
    · exact hg a
  have r0 : ∀ w ∈ U, ∑ i, conj (G i w) * Hh i w = 0 := fun w hw => by
    have h1 := conj_eq_iff_im.2 (hreal w hw)
    simp only [Fintype.sum_sum_type, G, Hh, Sum.elim_inl, Sum.elim_inr]
    rw [map_sum] at h1
    simp only [map_mul, conj_conj, Fin.sum_univ_two, map_neg] at h1 ⊢
    linear_combination -h1
  have r1 := Indep.step hUo dG dH r0
  have r2 := Indep.step hUo dG (fun i hi => (dH i hi).deriv hUo) r1
  have r3 : ∀ w ∈ U, ∑ a, conj ((fun a w => deriv (deriv (g a)) w - q w * g a w) a w) * F a w = 0 := fun w hw => by
    have h1 := r2 w hw
    have h2 := r0 w hw
    simp only [Fintype.sum_sum_type, G, Hh, Sum.elim_inl, Sum.elim_inr] at h1 h2
    have h3 : ∀ a, deriv (deriv (F a)) w = q w * F a w := fun a => (hF.sol a).2 w (hs hw)
    simp only [h3, Fin.sum_univ_two, map_neg] at h1 h2
    have h4 := congrArg conj (show conj (F 0 w) * (deriv (deriv (g 0)) w - q w * g 0 w) + conj (F 1 w) * (deriv (deriv (g 1)) w - q w * g 1 w) = 0 by
      linear_combination q w * h2 - h1)
    simp only [map_add, map_mul, conj_conj, map_zero] at h4
    simp only [Fin.sum_univ_two]
    linear_combination h4
  have r4 := rel_zero hF hUo hs (fun a => (((hg a).deriv hUo).deriv hUo).sub (((differentiableOn_coeff (E := E)).mono hs).mul (hg a))) r3
  obtain ⟨A, hA⟩ := hF.matrix hUo hUc hs (hwU p₀ h0) (y := g) fun a => ⟨hg a, fun w hw => sub_eq_zero.1 (r4 w hw a)⟩
  have hform : ∀ w ∈ U, ∑ a, F a w * conj (g a w) = fm A.conjTranspose F w := fun w hw => by
    unfold fm; rw [bf_eq]
    simp only [hA w hw, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_add, map_mul, star_def]
    ring
  refine ⟨A.conjTranspose, fm_herm hF hUo hs (hwU p₀ h0) fun w hw => by rw [← hform w hw]; exact hreal w hw, ?_⟩
  filter_upwards [hK] with p hp hpO
  rw [hp hpO, hform _ (hwU p hpO)]

end Separation.Rep
