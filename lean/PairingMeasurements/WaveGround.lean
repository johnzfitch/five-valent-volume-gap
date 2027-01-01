/-
The exact identity `(Ψ_s(l) + Ψ_{σ-s}(k)) z(s) = τ(s) z(s)` for complex `s`: the plane waves.
-/
import PairingMeasurements.WaveDual

namespace PairingMeasurements.Wave

open Finset Radial SectorRow

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ}

lemma ne_neg {s : ℂ} (hs : 0 < s.re) (m : ℕ) : s ≠ -m := fun h => by
  rw [h] at hs
  simp only [Complex.neg_re, Complex.natCast_re] at hs
  linarith [m.cast_nonneg (α := ℝ)]

lemma sum_inv {x : ℂ} (hx : 0 < x.re) (m : ℕ) : ∑ j ∈ range m, 1 / (x + j) = Complex.digamma (x + m) - Complex.digamma x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Complex.digamma_apply_add_one (x + m) (ne_neg (by simp; positivity))
    rw [sum_range_succ, ih, Nat.cast_succ, ← add_assoc, h]; ring

/-- `Ψ_s(x) = ½ (ψ(x + 1 - s) + ψ(x + 1 + s))` for a complex `s`. -/
noncomputable def PsiC (s : ℂ) (x : ℝ) : ℂ := (Complex.digamma (x + 1 - s) + Complex.digamma (x + 1 + s)) / 2

/-- The energy. -/
noncomputable def tauC (D : Dat) (s : ℂ) : ℂ :=
  (Complex.digamma (D.al + 1 - s) + Complex.digamma (D.A + s) + Complex.digamma (s - D.be) + Complex.digamma (D.C + 1 - s)) / 2

lemma hasDerivAt_prod {S : Finset ℕ} {f : ℕ → ℂ → ℂ} {e : ℂ} {s : ℂ} (h : ∀ j ∈ S, HasDerivAt (f j) e s) (h0 : ∀ j ∈ S, f j s ≠ 0) :
    HasDerivAt (fun s => ∏ j ∈ S, f j s) ((∏ j ∈ S, f j s) * (e * ∑ j ∈ S, 1 / f j s)) s := by
  induction S using Finset.cons_induction with
  | empty => simpa using hasDerivAt_const s (1 : ℂ)
  | cons i S hi ih =>
    simp only [prod_cons, sum_cons]
    have h1 := (h i (mem_cons_self i S)).mul (ih (fun j hj => h j (mem_cons_of_mem hj)) fun j hj => h0 j (mem_cons_of_mem hj))
    refine h1.congr_deriv ?_
    have := h0 i (mem_cons_self i S)
    field_simp

/-- The logarithmic derivative of `z_i`. -/
lemma hasDerivAt_zc {i : ℕ} (hi : i < D.n) {s : ℂ} (h1 : s.re < D.al + 1) (h2 : -(D.al + 1) < s.re) :
    HasDerivAt (zc D i) (zc D i s * (Complex.digamma (D.al + 1 - s) + Complex.digamma (D.A + 1 + s) - 2 * PsiC s (D.ell i))) s := by
  have a1 : 0 < ((D.al : ℂ) + 1 - s).re := by simp; linarith
  have a2 : 0 < ((D.al : ℂ) + 1 + s).re := by simp; linarith
  have b1 : ∀ j : ℕ, (D.al : ℂ) + 1 + j - s ≠ 0 := fun j h => by
    have := ne_neg a1 j; apply this; linear_combination h
  have b2 : ∀ j : ℕ, (D.al : ℂ) + 1 + j + s ≠ 0 := fun j h => by
    have := ne_neg a2 j; apply this; linear_combination h
  have d1 := hasDerivAt_prod (S := range i) (f := fun (j : ℕ) (s : ℂ) => (D.al : ℂ) + 1 + j - s) (e := -1) (s := s) (fun j _ => (hasDerivAt_id s).const_sub _) fun j _ => b1 j
  have d2 := hasDerivAt_prod (S := Ico i D.n) (f := fun (j : ℕ) (s : ℂ) => (D.al : ℂ) + 1 + j + s) (e := 1) (s := s) (fun j _ => (hasDerivAt_id s).const_add _) fun j _ => b2 j
  refine (d1.mul d2).congr_deriv ?_
  have e1 : ∑ j ∈ range i, 1 / ((D.al : ℂ) + 1 + j - s) = Complex.digamma (D.ell i + 1 - s) - Complex.digamma (D.al + 1 - s) := by
    rw [show ((D.ell i : ℝ) : ℂ) + 1 - s = D.al + 1 - s + i by unfold Dat.ell; push_cast; ring, ← sum_inv a1]
    exact sum_congr rfl fun j _ => by congr 1; ring
  have e2 : ∑ j ∈ Ico i D.n, 1 / ((D.al : ℂ) + 1 + j + s) = Complex.digamma (D.A + 1 + s) - Complex.digamma (D.ell i + 1 + s) := by
    rw [sum_Ico_eq_sub _ hi.le]
    have g : ∀ m : ℕ, ∑ j ∈ range m, 1 / ((D.al : ℂ) + 1 + j + s) = Complex.digamma (D.al + 1 + s + m) - Complex.digamma (D.al + 1 + s) := fun m => by
      rw [← sum_inv a2]; exact sum_congr rfl fun j _ => by congr 1; ring
    rw [g, g, show ((D.A : ℝ) : ℂ) + 1 + s = D.al + 1 + s + D.n by unfold Dat.A; push_cast; ring,
      show ((D.ell i : ℝ) : ℂ) + 1 + s = D.al + 1 + s + i by unfold Dat.ell; push_cast; ring]; ring
  rw [e1, e2]
  unfold zc PsiC; ring

/-- The transform of `z(s)`. -/
noncomputable def Fc (D : Dat) (P : ℕ → ℕ → ℝ) (κ : ℕ) (s : ℂ) : ℂ := ∑ i ∈ range D.n, (om D P i κ : ℂ) * ((√(wgt D i) : ℂ) * zc D i s)

/-- **The plane waves**, in the second basis. -/
theorem ground_complex (h : Two D D' P P') {κ : ℕ} (hκ : κ < D.n) {s : ℂ} (h1 : s.re < D.al + 1) (h2 : D.be < s.re) :
    ∑ i ∈ range D.n, (om D P i κ : ℂ) * (PsiC s (D.ell i) * ((√(wgt D i) : ℂ) * zc D i s)) + PsiC (D.sig - s) (D.kay κ) * Fc D P κ s = tauC D s * Fc D P κ s := by
  obtain ⟨K, hK⟩ := transform_complex h
  have hK := hK κ hκ
  have hb := abs_le.1 D.hbe
  have hCA := D.hC
  have hn0 : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hκn : κ < D'.n := h.hn ▸ hκ
  have sA : 0 < ((D.A : ℂ) + s).re := by simp only [Complex.add_re, Complex.ofReal_re]; unfold Dat.A; linarith
  have sC : 0 < ((D.C : ℂ) + 1 - s).re := by simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]; linarith
  have nA : (D.A : ℂ) + s ≠ 0 := fun h => by rw [h] at sA; simp at sA
  have nC : (D.C : ℂ) + 1 - s ≠ 0 := fun h => by rw [h] at sC; simp at sC
  let G : ℂ := Complex.digamma (D.al + 1 - s) + Complex.digamma (D.A + 1 + s)
  let G' : ℂ := Complex.digamma (D'.al + 1 - (D.sig - s)) + Complex.digamma (D'.A + 1 + (D.sig - s)) - 2 * PsiC (D.sig - s) (D'.ell κ)
  have d1 : HasDerivAt (Fc D P κ) (∑ i ∈ range D.n, (om D P i κ : ℂ) * ((√(wgt D i) : ℂ) * (zc D i s * (G - 2 * PsiC s (D.ell i))))) s := by
    unfold Fc
    exact HasDerivAt.fun_sum fun i hi => ((hasDerivAt_zc (mem_range.1 hi) h1 (by linarith)).const_mul _).const_mul _
  have d2 : HasDerivAt (fun s => zc D' κ (D.sig - s)) (zc D' κ (D.sig - s) * G' * (0 - 1)) s := by
    have a := hasDerivAt_zc (D := D') hκn (s := D.sig - s) (by simp only [Complex.sub_re, Complex.ofReal_re]; rw [h.hal]; linarith)
      (by simp only [Complex.sub_re, Complex.ofReal_re]; rw [h.hal]; unfold Dat.sig Dat.A; linarith)
    exact a.comp s ((hasDerivAt_const s (D.sig : ℂ)).sub (hasDerivAt_id s))
  have d3 := d1.mul ((hasDerivAt_id s).const_sub ((D.C : ℂ) + 1))
  have d4 := (((hasDerivAt_id s).const_add (D.A : ℂ)).const_mul (K : ℂ)).mul (d2.const_mul (√(wgt D' κ) : ℂ))
  have e0 : (fun s => Fc D P κ s * ((D.C : ℂ) + 1 - s)) = fun s => (K : ℂ) * (D.A + s) * ((√(wgt D' κ) : ℂ) * zc D' κ (D.sig - s)) := funext hK
  have h3 := (d3.congr_of_eventuallyEq (f₁ := fun s => (K : ℂ) * (D.A + s) * ((√(wgt D' κ) : ℂ) * zc D' κ (D.sig - s))) (Filter.Eventually.of_forall fun s => (hK s).symm)).unique d4
  simp only [id] at h3
  have h4 : ∑ i ∈ range D.n, (om D P i κ : ℂ) * ((√(wgt D i) : ℂ) * (zc D i s * (G - 2 * PsiC s (D.ell i)))) =
      G * Fc D P κ s - 2 * ∑ i ∈ range D.n, (om D P i κ : ℂ) * (PsiC s (D.ell i) * ((√(wgt D i) : ℂ) * zc D i s)) := by
    unfold Fc
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [h4] at h3
  have hs := hK s
  change Fc D P κ s * _ = _ at hs
  set X := ∑ i ∈ range D.n, (om D P i κ : ℂ) * (PsiC s (D.ell i) * ((√(wgt D i) : ℂ) * zc D i s))
  have g1 : Complex.digamma (D.A + 1 + s) = Complex.digamma (D.A + s) + 1 / (D.A + s) := by
    rw [show (D.A : ℂ) + 1 + s = D.A + s + 1 by ring, Complex.digamma_apply_add_one _ (ne_neg sA), one_div]
  have g2 : Complex.digamma (D'.A + 1 + (D.sig - s)) = Complex.digamma (D.C + 1 - s) + 1 / (D.C + 1 - s) := by
    have : (D'.A : ℂ) + 1 + (D.sig - s) = D.C + 1 - s + 1 := by
      have : D'.A + D.sig = D.C + 1 := by unfold Dat.A; rw [h.hal, h.hn]; unfold Dat.sig Dat.A; ring
      have := congrArg (fun x : ℝ => (x : ℂ)) this
      push_cast at this; linear_combination this
    rw [this, Complex.digamma_apply_add_one _ (ne_neg sC), one_div]
  have g3 : (D'.al : ℂ) + 1 - (D.sig - s) = s - D.be := by rw [h.hal]; push_cast; ring
  simp only [G, G', g1, g2, g3, h.ell_eq] at h3
  have key : (X + PsiC (D.sig - s) (D.kay κ) * Fc D P κ s - tauC D s * Fc D P κ s) * (D.C + 1 - s) = 0 := by
    unfold tauC
    have c1 := mul_one_div_cancel nA
    have c2 := mul_one_div_cancel nC
    generalize 1 / ((D.A : ℂ) + s) = u at *
    generalize 1 / ((D.C : ℂ) + 1 - s) = v at *
    generalize PsiC (D.sig - s) (D.kay κ) = Y at *
    linear_combination -(1 / 2) * h3 + (-(1 / 2) * (Complex.digamma (s - D.be) + Complex.digamma (D.C + 1 - s) + v - 2 * Y) + 1 / 2 * u) * hs +
      (1 / 2 * ((√(wgt D' κ) : ℂ) * zc D' κ (D.sig - s)) * K) * c1 + (1 / 2 * Fc D P κ s) * c2
  have := (mul_eq_zero.1 key).resolve_right nC
  linear_combination this

end PairingMeasurements.Wave
