/-
The forward half of "Completeness of Separation", the free wall `t = π`: the translation by `2πi` changes the sign of the matrix.
-/
import Separation.FreeWall

namespace Separation.Free

open MeasureTheory Set Filter Topology HalfStrip Separation.Tst Separation.JointLim Separation.WeakEq Separation.Walls PhaseRule PhaseRule.LinearTest Separation.Rep Separation.Cauchy Separation.Ext Matrix ComplexConjugate Separation.Herm

variable {m n lam c σ δ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {x y : H} {a : ℝ → ℝ} {C : Matrix (Fin 2) (Fin 2) ℂ}

/-- An integral over the strip as a repeated integral. -/
lemma strip_iter {N B : ℝ × ℝ → ℝ} {f g : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Ioi 0) (hN : Continuous N) (hB : Continuous B) (hf : Continuous f) (hg : Continuous g)
    (zN : ∀ p, p.1 ∉ K → N p = 0) (zB : ∀ p, p.1 ∉ K → B p = 0) :
    ∫ p in strip, (N p * f p.2 + B p * g p.2) = ∫ t in Ioo 0 Real.pi, ((∫ s in K, N (s, t)) * f t + (∫ s in K, B (s, t)) * g t) := by
  have ct : Continuous fun p : ℝ × ℝ => N p * f p.2 + B p * g p.2 := (hN.mul (hf.comp continuous_snd)).add (hB.mul (hg.comp continuous_snd))
  have z : ∀ p : ℝ × ℝ, p.1 ∉ K → N p * f p.2 + B p * g p.2 = 0 := fun p hp => by rw [zN p hp, zB p hp]; ring
  have i : IntegrableOn (fun p : ℝ × ℝ => N p * f p.2 + B p * g p.2) strip := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ => N p * f p.2 + B p * g p.2) (K ×ˢ Icc 0 Real.pi) := ct.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
    refine (h1.of_forall_sdiff_eq_zero (t := strip) Tst.isOpen_strip.measurableSet fun p hp => z p fun h => hp.2 ⟨h, hp.1.2.1.le, hp.1.2.2.le⟩)
  unfold strip at i ⊢
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at i
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ i]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  have c1 : Continuous fun s => N (s, t) * f t := (hN.comp (continuous_id.prodMk continuous_const)).mul continuous_const
  have c2 : Continuous fun s => B (s, t) * g t := (hB.comp (continuous_id.prodMk continuous_const)).mul continuous_const
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hs fun s hs => z (s, t) hs.2, integral_add (c1.continuousOn.integrableOn_compact hK) (c2.continuousOn.integrableOn_compact hK),
    integral_mul_const, integral_mul_const]

/-- The even part is smooth on the line `t = π`. -/
lemma even_smooth (hF : Basis m n lam (c ^ 2) E F) (C : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : ContDiffOn ℝ 1 (fun s => even C F (s, t)) (Ioi 0) := by
  have h1 : ∀ (r : ℝ) (b : Fin 2), ContDiffOn ℝ 1 (fun s : ℝ => F b (wc (s, r))) (Ioi 0) := fun r b => by
    have e1 : ContDiffOn ℝ 1 (F b) Om := ((hF.sol b).1.contDiffOn isOpen_Om).restrict_scalars ℝ
    have e2 : ContDiff ℝ 1 fun s : ℝ => wc (s, r) := by
      have : ContDiff ℝ 1 fun s : ℝ => (s : ℂ) + r * Complex.I := Complex.ofRealCLM.contDiff.add contDiff_const
      exact this
    exact e1.comp e2.contDiffOn fun s hs => wc_half hs
  have h2 : ∀ r : ℝ, ContDiffOn ℝ 1 (fun s : ℝ => (fm C F (wc (s, r))).re) (Ioi 0) := fun r => by
    unfold fm; simp only [bf_eq]
    have cj : ∀ b, ContDiffOn ℝ 1 (fun s : ℝ => conj (F b (wc (s, r)))) (Ioi 0) := fun b => Complex.conjCLE.contDiff.comp_contDiffOn (h1 r b)
    exact Complex.reCLM.contDiff.comp_contDiffOn (((cj 0).mul ((contDiffOn_const.mul (h1 r 0)).add (contDiffOn_const.mul (h1 r 1)))).add
      ((cj 1).mul ((contDiffOn_const.mul (h1 r 0)).add (contDiffOn_const.mul (h1 r 1)))))
  exact ((h2 (-t)).add (h2 t)).div_const 2

/-- **The free wall**: the even part is constant. -/
theorem even_const (hσ : 0 < σ) (hF : Basis m n lam (c ^ 2) E F) (hx : ∀ᵐ p, p ∈ strip → x p = odd C F p) (hy : ∀ᵐ p, p ∈ strip → σ⁻¹ * y p = even C F p)
    (ha : ∀ p ∈ stripGraph m n lam c False, inner ℝ p.2 y = σ ^ 2 * inner ℝ p.1 x) : ∃ κ, ∀ s ∈ Ioi (0 : ℝ), even C F (s, Real.pi) = κ := by
  refine const_of_weak (even_smooth hF C _) fun a h1 h2 h3 => ?_
  obtain ⟨ce, co⟩ := ends_cont hF C
  have ts : tsupport (deriv a) ⊆ tsupport a := closure_minimal support_deriv_subset (isClosed_tsupport a)
  have cN : Continuous fun p : ℝ × ℝ => deriv a p.1 * (2 * even C F p) := cut_cont (h1.continuous_deriv (by simp)) (ts.trans h3) continuous_fst (continuousOn_const.mul ce)
  have cB : Continuous fun p : ℝ × ℝ => a p.1 * (vv m n lam c p * even C F p - σ * odd C F p) := cut_cont h1.continuous h3 continuous_fst ((vv_cont.mul ce).sub (continuousOn_const.mul co))
  have zN : ∀ p : ℝ × ℝ, p.1 ∉ tsupport a → deriv a p.1 * (2 * even C F p) = 0 := fun p hp => by rw [image_eq_zero_of_notMem_tsupport fun h => hp (ts h), zero_mul]
  have zB : ∀ p : ℝ × ℝ, p.1 ∉ tsupport a → a p.1 * (vv m n lam c p * even C F p - σ * odd C F p) = 0 := fun p hp => by rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
  have cs : Continuous fun q : ℝ × ℝ => (q.2, q.1) := continuous_swap
  have key := end_zero (h := fun t => ∫ s in tsupport a, deriv a s * (2 * even C F (s, t))) (k := fun t => ∫ s in tsupport a, a s * (vv m n lam c (s, t) * even C F (s, t) - σ * odd C F (s, t)))
    (continuous_parametric_integral_of_continuous (f := fun t s => deriv a s * (2 * even C F (s, t))) (cN.comp cs) h2.isCompact)
    (continuous_parametric_integral_of_continuous (f := fun t s => a s * (vv m n lam c (s, t) * even C F (s, t) - σ * odd C F (s, t))) (cB.comp cs) h2.isCompact) fun δ d1 d2 => by
      exact (strip_iter h2.isCompact h3 cN cB ((psi_smooth δ).continuous_deriv (by simp)) (psi_smooth δ).continuous zN zB).symm.trans (wall_rel hσ hx hy ha h1 h2 h3 d1 d2)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => zN (s, Real.pi) hs] at key
  have e : (fun s => deriv a s * (2 * even C F (s, Real.pi))) = fun s => 2 * (deriv a s * even C F (s, Real.pi)) := by funext s; ring
  rw [e, integral_const_mul] at key
  linarith

/-- The translation at the free wall. -/
theorem turn_free (hc : 0 < c) (hE0 : E.im ≠ 0) (hC : C.IsHermitian) (hσ : 0 < σ) (hF : Basis m n lam (c ^ 2) E F) (hx : ∀ᵐ p, p ∈ strip → x p = odd C F p) (hy : ∀ᵐ p, p ∈ strip → σ⁻¹ * y p = even C F p)
    (ha : ∀ p ∈ stripGraph m n lam c False, inner ℝ p.2 y = σ ^ 2 * inner ℝ p.1 x) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * Complex.I) = M.mulVec (fun b => F b w) a) : M.conjTranspose * C * M = (-1 : ℂ) • C := by
  obtain ⟨κ, hκ⟩ := even_const hσ hF hx hy ha
  refine TestLine.turn_of_high hF hc hE0 hM (κ := ((2 * κ : ℝ) : ℂ)) fun s hs => ?_
  have h := hκ s hs
  have e : wc (rf (s, Real.pi)) = s - Real.pi * Complex.I ∧ wc (s, Real.pi) = s + Real.pi * Complex.I := by simp [wc, rf, sub_eq_add_neg]
  unfold even at h
  rw [e.1, e.2] at h
  apply Complex.ext
  · rw [Complex.add_re, neg_one_mul, Complex.neg_re, Complex.ofReal_re]; linarith
  · rw [Complex.add_im, neg_one_mul, Complex.neg_im, Complex.ofReal_im, fm_im hC, fm_im hC]; ring

end Separation.Free
