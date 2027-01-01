/-
"Which Wave at Zero?" (`masses.tex`), Section 4: the derivative of the phase at zero energy is the deficit of display (7).
-/
import ZeroWaves.WaveDigamma
import ZeroWaves.WaveGood

namespace ZeroWaves.Deficit

open Complex Filter Topology ZeroWaves.Phase ZeroWaves.Dig
open scoped ComplexConjugate

/-- The logarithmic derivative of the coefficient `T` or `g`. -/
noncomputable def ld : End → ℂ → ℂ
  | .left m dn => fun z => -(Real.log 2 : ℂ) + digamma (1 + z) - (digamma ((1 + z + m + dn / 2) / 2) + digamma ((1 + z + m - dn / 2) / 2)) / 2
  | .right lam => fun z => (Real.log 2 : ℂ) + digamma (1 + z) - digamma ((1 + z + lam / 2) / 2) / 2

theorem gam {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z) (h : (f z).im ≠ 0) :
    HasDerivAt (fun z => Gamma (f z)) (Gamma (f z) * (digamma (f z) * f')) z ∧ Gamma (f z) ≠ 0 := by
  have h1 := PhaseRule.PhaseAux.ne_neg_of_im h
  exact ⟨((hasDeriv_Gamma h1).comp z hf).congr_deriv (by ring), Gamma_ne_zero h1⟩

theorem amp_ld (E : End) {f : ℂ → ℂ} {f' z : ℂ} (hf : HasDerivAt f f' z) (h : (f z).im ≠ 0) : HasDerivAt (fun z => E.amp (f z)) (E.amp (f z) * (ld E (f z) * f')) z := by
  have p : ∀ w : ℂ, HasDerivAt (fun z : ℂ => (2 : ℂ) ^ z) (2 ^ w * (Real.log 2 : ℂ)) w := fun w => by
    have := (((hasDerivAt_id w).const_mul (Real.log 2 : ℂ)).cexp)
    simp only [two_cpow]
    exact this.congr_deriv (by simp)
  have h1 := gam (f := fun z => 1 + f z) (hf.const_add 1) (by simpa using h)
  cases E with
  | left m dn =>
    have h2 := gam (f := fun z => (1 + f z + m + dn / 2) / 2) ((((hf.const_add 1).add_const (m : ℂ)).add_const ((dn : ℂ) / 2)).div_const 2) (by
      rw [show (1 + f z + m + dn / 2) / 2 = (f z + ((1 + m + dn / 2 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_im, add_im, ofReal_im]
      simpa using h)
    have h3 := gam (f := fun z => (1 + f z + m - dn / 2) / 2) ((((hf.const_add 1).add_const (m : ℂ)).sub_const ((dn : ℂ) / 2)).div_const 2) (by
      rw [show (1 + f z + m - dn / 2) / 2 = (f z + ((1 + m - dn / 2 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_im, add_im, ofReal_im]
      simpa using h)
    have h4 := ((((p (-f z)).comp z hf.neg).mul h1.1).div (h2.1.mul h3.1) (mul_ne_zero h2.2 h3.2))
    refine h4.congr_deriv ?_
    have n2 := h2.2
    have n3 := h3.2
    simp only [End.amp, ld, Function.comp_apply, Pi.mul_apply, Pi.neg_apply]
    field_simp
  | right lam =>
    have h2 := gam (f := fun z => (1 + f z + lam / 2) / 2) (((hf.const_add 1).add_const ((lam : ℂ) / 2)).div_const 2) (by
      rw [show (1 + f z + lam / 2) / 2 = (f z + ((1 + lam / 2 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_im, add_im, ofReal_im]
      simpa using h)
    refine ((((p (f z)).comp z hf).mul h1.1).div h2.1 h2.2).congr_deriv ?_
    have n2 := h2.2
    simp only [End.amp, ld, Function.comp_apply, Pi.mul_apply]
    field_simp

/-- The derivative of the phase at an energy that is not zero. -/
theorem phase_deriv {E : End} {R : ℕ} (hR : 0 < R) {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (h : ∀ σ : ℝ, σ ≠ 0 → exp (2 * θ σ * I) = E.phaseFactor R σ) {σ : ℝ} (hσ : σ ≠ 0) :
    R * deriv θ σ = (ld E (kap R σ)).re + (ld E (-kap R σ)).re := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have him := im_kap hR hσ
  have k1 : HasDerivAt (kap R) (1 / R * I) (σ : ℂ) := (((hasDerivAt_id (σ : ℂ)).div_const (R : ℂ)).mul_const I).const_add ((R : ℂ) / 2)
  have a1 := amp_ld E k1 him
  have a2 := amp_ld E k1.neg (f := fun ζ => -kap R ζ) (by simpa using him)
  have n0 := (amp_an E him).2
  have n1 := (amp_an E (z := -kap R σ) (by simpa using him)).2
  set A := (ld E (kap R σ) + ld E (-kap R σ)) * (1 / R * I) with hA
  have v1 : HasDerivAt (vq E R) (vq E R σ * A) (σ : ℂ) := by
    refine (a1.div a2 n1).congr_deriv ?_
    rw [vq, hA]; field_simp; ring
  have v2 : HasDerivAt (fun s : ℝ => vq E R s) (vq E R σ * A) σ := v1.comp_ofReal
  have v3 : HasDerivAt (fun s : ℝ => conj (vq E R s)) (conj (vq E R σ * A)) σ := v2.star
  have nv := (vq_an E hR hσ).2
  have nv' : conj (vq E R σ) ≠ 0 := (map_ne_zero _).2 nv
  have b1 := (v2.div v3 nv').neg
  have b2 : HasDerivAt (fun s : ℝ => exp (2 * θ s * I)) (exp (2 * θ σ * I) * (2 * (deriv θ σ : ℝ) * I)) σ :=
    (((hθ σ).hasDerivAt.ofReal_comp.const_mul (2 : ℂ)).mul_const I).cexp
  have b3 := b2.unique (b1.congr_of_eventuallyEq (by
    filter_upwards [isOpen_ne.mem_nhds hσ] with s hs
    rw [h s hs, phaseFactor_eq]; rfl))
  rw [h σ hσ, phaseFactor_eq, map_mul] at b3
  have b4 : (2 * (deriv θ σ : ℝ) * I : ℂ) = A - conj A := by
    have hq : vq E R σ / conj (vq E R σ) ≠ 0 := div_ne_zero nv nv'
    apply mul_left_cancel₀ (neg_ne_zero.2 hq)
    rw [b3]; field_simp
  have b5 := congrArg im b4
  rw [sub_im, conj_im] at b5
  have b6 : (2 * (deriv θ σ : ℝ) * I : ℂ).im = 2 * deriv θ σ := by
    rw [show (2 * (deriv θ σ : ℝ) * I : ℂ) = ((2 * deriv θ σ : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul, I_im, mul_one]
  have b7 : A.im = (1 / R : ℝ) * ((ld E (kap R σ)).re + (ld E (-kap R σ)).re) := by
    rw [hA, show (ld E (kap R σ) + ld E (-kap R σ)) * (1 / R * I) = ((1 / R : ℝ) : ℂ) * ((ld E (kap R σ) + ld E (-kap R σ)) * I) by push_cast; ring, im_ofReal_mul, mul_I_im, add_re]
  rw [b6, b7] at b5
  have hR2 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  field_simp at b5 ⊢
  linarith

theorem ld_lim (E : End) (x : ℝ) {c : ℝ} (hc : c ≠ 0) : Tendsto (fun s : ℝ => (ld E (x + (c * s : ℝ) * I)).re) (𝓝[≠] 0)
    (𝓝 (match E with
      | .left m dn => -Real.log 2 + psiFin (1 + x) - (psiFin ((1 + x + m + dn / 2) / 2) + psiFin ((1 + x + m - dn / 2) / 2)) / 2
      | .right lam => Real.log 2 + psiFin (1 + x) - psiFin ((1 + x + lam / 2) / 2) / 2)) := by
  have h1 := lim_re (1 + x) hc
  have hc2 : c / 2 ≠ 0 := div_ne_zero hc two_ne_zero
  cases E with
  | left m dn =>
    refine ((h1.const_add (-Real.log 2)).sub (((lim_re ((1 + x + m + dn / 2) / 2) hc2).add (lim_re ((1 + x + m - dn / 2) / 2) hc2)).div_const 2)).congr fun s => ?_
    have e1 : (1 : ℂ) + (x + (c * s : ℝ) * I) = ((1 + x : ℝ) : ℂ) + (c * s : ℝ) * I := by push_cast; ring
    have e2 : ((1 : ℂ) + (x + (c * s : ℝ) * I) + m + dn / 2) / 2 = (((1 + x + m + dn / 2) / 2 : ℝ) : ℂ) + (c / 2 * s : ℝ) * I := by push_cast; ring
    have e3 : ((1 : ℂ) + (x + (c * s : ℝ) * I) + m - dn / 2) / 2 = (((1 + x + m - dn / 2) / 2 : ℝ) : ℂ) + (c / 2 * s : ℝ) * I := by push_cast; ring
    simp only [ld]
    rw [e2, e3, e1, sub_re, add_re, neg_re, ofReal_re, show ∀ w : ℂ, (w / 2).re = w.re / 2 from fun w => by simp, add_re]
  | right lam =>
    refine ((h1.const_add (Real.log 2)).sub ((lim_re ((1 + x + lam / 2) / 2) hc2).div_const 2)).congr fun s => ?_
    have e1 : (1 : ℂ) + (x + (c * s : ℝ) * I) = ((1 + x : ℝ) : ℂ) + (c * s : ℝ) * I := by push_cast; ring
    have e2 : ((1 : ℂ) + (x + (c * s : ℝ) * I) + lam / 2) / 2 = (((1 + x + lam / 2) / 2 : ℝ) : ℂ) + (c / 2 * s : ℝ) * I := by push_cast; ring
    simp only [ld]
    rw [e2, e1, sub_re, add_re, ofReal_re, show ∀ w : ℂ, (w / 2).re = w.re / 2 from fun w => by simp]

/-- `G(r, d) = G(r, -d)`. -/
theorem meanPsi_neg {r d : ℝ} {n k : ℤ} (h1 : r + d = n) (h2 : r - d = k) : meanPsi r (-d) = meanPsi r d := by
  have e1 := psiFin_refl (x := (1 + r + d) / 2) (n := 1 + n) (by push_cast; linarith)
  have e2 := psiFin_refl (x := (1 - r + d) / 2) (n := 1 - k) (by push_cast; linarith)
  rw [show 1 - (1 + r + d) / 2 = (1 - r + -d) / 2 by ring] at e1
  rw [show 1 - (1 - r + d) / 2 = (1 + r + -d) / 2 by ring] at e2
  rw [meanPsi, meanPsi, e1, e2]; ring

theorem half_int {a b : ℤ} (h : Even a ↔ Even b) : ∃ n k : ℤ, ((a : ℝ) / 2 + b / 2 = n) ∧ (a : ℝ) / 2 - b / 2 = k := by
  obtain ⟨n, hn⟩ : Even (a + b) := Int.even_add.2 h
  obtain ⟨k, hk⟩ : Even (a - b) := Int.even_sub.2 h
  refine ⟨n, k, ?_, ?_⟩
  · have : ((a : ℝ) + b) = n + n := by exact_mod_cast hn
    linarith
  · have : ((a : ℝ) - b) = k + k := by exact_mod_cast hk
    linarith

/-- **The deficit** is `-2r θ'(0)`. -/
theorem deficit_eq {E : End} {R : ℕ} (hF : E.Freq R) {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) (hc : ContinuousAt (deriv θ) 0)
    (h : ∀ σ : ℝ, σ ≠ 0 → exp (2 * θ σ * I) = E.phaseFactor R σ) : E.deficit (R / 2) = -(R * deriv θ 0) := by
  have hR := hF.1
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hr : (0 : ℝ) < R / 2 := by positivity
  have l1 := ld_lim E (R / 2) (c := 1 / R) (by positivity)
  have l2 := ld_lim E (-(R / 2)) (c := -(1 / R)) (neg_ne_zero.2 (by positivity))
  have l3 : Tendsto (fun s => R * deriv θ s) (𝓝[≠] 0) (𝓝 (R * deriv θ 0)) := (hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul _
  have l4 := tendsto_nhds_unique (l3.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [phase_deriv hR hθ h hs, show kap R s = ((R / 2 : ℝ) : ℂ) + ((1 / R * s : ℝ) : ℂ) * I by rw [kap]; push_cast; ring,
      show -(((R / 2 : ℝ) : ℂ) + ((1 / R * s : ℝ) : ℂ) * I) = ((-(R / 2) : ℝ) : ℂ) + ((-(1 / R) * s : ℝ) : ℂ) * I by push_cast; ring])) (l1.add l2)
  have pr : psiFin (1 + -(R / 2 : ℝ)) = ConservedQuantity.psi (R / 2) := by
    rw [← sub_eq_add_neg, psiFin_refl (n := R) (by push_cast; ring), psiFin, ite_eq_right]
    rintro ⟨N, hN⟩; have := N.cast_nonneg (α := ℝ); linarith
  have pr1 : psiFin (1 + (R / 2 : ℝ)) = ConservedQuantity.psi (1 + R / 2) := by
    rw [psiFin, ite_eq_right]
    rintro ⟨N, hN⟩; have := N.cast_nonneg (α := ℝ); linarith
  cases E with
  | left m dn =>
    simp only [pr, pr1] at l4
    have hpar : Even ((R : ℕ) : ℤ) ↔ Even ((dn : ℤ) - 2 * m) := by
      have h1 : Even R ↔ Even dn := hF.2
      rw [Int.even_sub, Int.even_coe_nat, Int.even_coe_nat]; simp [h1]
    obtain ⟨n, k, a1, a2⟩ := half_int hpar
    push_cast at a1 a2
    have e := meanPsi_neg (r := R / 2) (d := dn / 2 - m) (n := n) (k := k) (by linarith) (by linarith)
    simp only [End.deficit]
    rw [← e, l4, meanPsi, meanPsi]
    ring_nf
  | right lam =>
    simp only [pr, pr1] at l4
    have hpar : Even ((R : ℕ) : ℤ) ↔ Even lam := by rw [Int.even_coe_nat]; exact hF.2
    obtain ⟨n, k, a1, a2⟩ := half_int hpar
    push_cast at a1 a2
    have e := meanPsi_neg (r := R / 2) (d := lam / 2) (n := n) (k := k) a1 a2
    have e' : meanPsi (R / 2) |(lam : ℝ) / 2| = meanPsi (R / 2) (lam / 2) := by
      rcases abs_choice ((lam : ℝ) / 2) with h | h <;> rw [h]; exact e
    simp only [End.deficit]
    rw [e', l4, meanPsi]
    ring_nf

end ZeroWaves.Deficit
