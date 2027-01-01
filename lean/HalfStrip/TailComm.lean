/-
The operators `S`, `O`, `T` on cut-off pairs: the pair of `S (χ F)` and `O (χ (2 h + V F)) + (2 r / δ) T (χ' F)` is in the closed graph of the
test functions that vanish at both walls, for the parameters `m = n = 1/2`. This is checked for products and follows for all `h` by continuity;
the derivative `F_t` does not appear.
-/
import HalfStrip.TailDil
import HalfStrip.TailHat

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff

variable {lam c a δ : ℝ}

/-- The closed graph of the test functions that vanish at both walls and for `s ≤ a`. -/
noncomputable def farGraph (m n lam c a : ℝ) : Submodule ℝ (H × H) :=
  (Submodule.span ℝ (testGraph m n lam c (IsFar a))).topologicalClosure

theorem isClosed_farGraph {m n : ℝ} : IsClosed (farGraph m n lam c a : Set (H × H)) := Submodule.isClosed_topologicalClosure _

/-- The integral of a product against the kernel. -/
theorem ker_prod {Q : ℝ × ℝ → ℝ} (hQ : IsDisc Q) (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) (μ x : ℝ) {g G : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ y, 1 ≤ |y| → g y = 0) (hG : ∀ t ∈ Ioo 0 Real.pi, G t = x * (Real.sin t * g (Real.cos t))) (p : ℝ × ℝ) :
    ∫ t', ker (cosker Q) δ μ (p, t') * G t' ∂nu = x * ave Q δ g (μ * Real.cosh p.1) (Real.cos p.2) := by
  rw [← ker_eq_ave hQ h1 h2 μ hg hg0 p, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hG t ht]; ring

section Product

variable {f B fh Bh : ℝ → ℝ} (ha : 0 < a) (h1 : 0 < δ) (h2 : δ ≤ 1 / 4)
  (fh0 : ContDiff ℝ ∞ fh) (fh1 : ∀ s, 0 < s → fh (Real.cosh s) = f s) (fh2 : ∀ s, 0 < s → deriv f s = deriv fh (Real.cosh s) * Real.sinh s)
  (fh3 : ∀ x < Real.cosh a, fh x = 0 ∧ deriv fh x = 0)
  (Bh0 : ContDiff ℝ ∞ Bh) (Bh1 : ∀ t ∈ Ioo 0 Real.pi, Bh (Real.cos t) = B t)
  (Bh2 : ∀ t ∈ Ioo 0 Real.pi, deriv B t = -(deriv Bh (Real.cos t) * Real.sin t)) (Bh3 : ∀ y, 1 ≤ |y| → Bh y = 0 ∧ deriv Bh y = 0)

include ha h1 h2 fh1 fh3 Bh0 Bh1 Bh3 in
/-- `S` on a product. -/
theorem S_prod (p : ℝ × ℝ) : (dilSet a δ ×ˢ univ).indicator (fun p =>
      ∫ t', ker (cosker disc) δ (δ * c ^ 2 / 2) (p, t') * Real.sin t' * (f (dil δ p.1) * B t') ∂nu) p =
    fh ((1 - 2 * δ) * Real.cosh p.1) * ave disc δ Bh (δ * c ^ 2 / 2 * Real.cosh p.1) (Real.cos p.2) := by
  by_cases h : p.1 ∈ dilSet a δ
  · rw [indicator_of_mem (show p ∈ (dilSet a δ ×ˢ univ : Set (ℝ × ℝ)) from ⟨h, trivial⟩), ← cosh_dil h, fh1 _ (ha.trans_le (le_dil ha h))]
    simp_rw [mul_assoc (ker (cosker disc) δ (δ * c ^ 2 / 2) _)]
    exact ker_prod isDisc_disc h1 h2 _ _ Bh0.continuous (fun y hy => (Bh3 y hy).1) (fun t ht => by rw [Bh1 t ht]; ring) p
  · rw [indicator_of_notMem (fun h' : p ∈ (dilSet a δ ×ˢ univ : Set (ℝ × ℝ)) => h h'.1), (fh3 _ (not_le.1 h)).1, zero_mul]

include ha h1 h2 fh0 fh1 fh2 fh3 Bh0 Bh1 Bh2 Bh3 in
/-- `O` on the image of a product. -/
theorem O_prod (hf : Differentiable ℝ f) (hB : Differentiable ℝ B) (p : ℝ × ℝ) :
    (dilSet a δ ×ˢ univ).indicator (fun p => Real.sinh p.1 / Real.sinh (dil δ p.1) *
        ∫ t', ker (cosker disc) δ (δ * c ^ 2 / 2) (p, t') * Real.sin p.2 *
          stripL (1 / 2) (1 / 2) lam c (fun p => f p.1 * B p.2) (dil δ p.1, t') ∂nu) p =
    stripL (1 / 2) (1 / 2) lam c
        (fun p => fh ((1 - 2 * δ) * Real.cosh p.1) * ave disc δ Bh (δ * c ^ 2 / 2 * Real.cosh p.1) (Real.cos p.2)) p := by
  rw [stripL_ave fh0 Bh0 lam c h1 h2]
  by_cases h : p.1 ∈ dilSet a δ
  · have hσ := ha.trans_le (le_dil ha h)
    have hsσ : 0 < Real.sinh (dil δ p.1) := Real.sinh_pos_iff.2 hσ
    rw [indicator_of_mem (show p ∈ (dilSet a δ ×ˢ univ : Set (ℝ × ℝ)) from ⟨h, trivial⟩), ← cosh_dil h]
    have c1 := Bh0.continuous
    have c2 : Continuous (deriv Bh) := Bh0.continuous_deriv (by simp)
    simp_rw [mul_assoc (ker (cosker disc) δ (δ * c ^ 2 / 2) _)]
    rw [ker_prod isDisc_disc h1 h2 _ (Real.sin p.2 * Real.sinh (dil δ p.1) / 2)
      (g := fun y => -4 * deriv fh (Real.cosh (dil δ p.1)) * deriv Bh y +
        (lam * c ^ 2 + c ^ 4 * Real.cosh (dil δ p.1) * y) * fh (Real.cosh (dil δ p.1)) * Bh y) (by fun_prop)
      (fun y hy => by rw [(Bh3 y hy).1, (Bh3 y hy).2]; ring) (fun t ht => ?_) p]
    · have h3 : ∀ x : ℝ, Real.sinh p.1 / Real.sinh (dil δ p.1) * (Real.sin p.2 * Real.sinh (dil δ p.1) / 2 * x) =
          Real.sinh p.1 * Real.sin p.2 / 2 * x := fun x => by field_simp
      exact h3 _
    · rw [stripL_prod _ _ _ _ hf hB, potential_half]
      simp only
      rw [fh2 _ hσ, Bh2 t ht, fh1 _ hσ, Bh1 t ht]
      ring
  · rw [indicator_of_notMem (fun h' : p ∈ (dilSet a δ ×ˢ univ : Set (ℝ × ℝ)) => h h'.1), (fh3 _ (not_le.1 h)).1, (fh3 _ (not_le.1 h)).2]
    simp [ave]

include h1 h2 Bh0 Bh1 Bh2 Bh3 in
/-- `O` on a product with a derivative in `t`, in terms of `T`. -/
theorem OT_prod (e : ℝ → ℝ) (p : ℝ × ℝ) : (dilSet a δ ×ˢ univ).indicator (fun p => Real.sinh p.1 / Real.sinh (dil δ p.1) *
        ∫ t', ker (cosker disc) δ (δ * c ^ 2 / 2) (p, t') * Real.sin p.2 * (e (dil δ p.1) * deriv B t') ∂nu) p =
    (1 - 2 * δ) / δ * (dilSet a δ ×ˢ univ).indicator (fun p => Real.sinh p.1 / Real.sinh (dil δ p.1) * Real.sin p.2 *
        ∫ t', ker (cosker disc1) δ (δ * c ^ 2 / 2) (p, t') * Real.sin t' * (e (dil δ p.1) * B t') ∂nu) p := by
  have hr : 0 < 1 - 2 * δ := by linarith
  by_cases h : p ∈ (dilSet a δ ×ˢ univ : Set (ℝ × ℝ))
  · rw [indicator_of_mem h, indicator_of_mem h]
    have c2 : Continuous (deriv Bh) := Bh0.continuous_deriv (by simp)
    simp_rw [mul_assoc (ker (cosker disc) δ (δ * c ^ 2 / 2) _), mul_assoc (ker (cosker disc1) δ (δ * c ^ 2 / 2) _)]
    rw [ker_prod isDisc_disc h1 h2 _ (-(Real.sin p.2 * e (dil δ p.1))) c2 (fun y hy => (Bh3 y hy).2)
        (fun t ht => by rw [Bh2 t ht]; ring) p,
      ker_prod isDisc_disc1 h1 h2 _ (e (dil δ p.1)) Bh0.continuous (fun y hy => (Bh3 y hy).1) (fun t ht => by rw [Bh1 t ht]; ring) p]
    have h3 := parts_z Bh0 δ (Real.cos p.2) (f := fun q => Real.cos (δ * c ^ 2 / 2 * Real.cosh p.1 * q)) (by fun_prop)
    change δ / (1 - 2 * δ) * ave disc δ (deriv Bh) _ _ = -ave disc1 δ Bh _ _ at h3
    have h4 : ave disc δ (deriv Bh) (δ * c ^ 2 / 2 * Real.cosh p.1) (Real.cos p.2) =
        -((1 - 2 * δ) / δ * ave disc1 δ Bh (δ * c ^ 2 / 2 * Real.cosh p.1) (Real.cos p.2)) := by
      have h5 : ∀ x : ℝ, x = (1 - 2 * δ) / δ * (δ / (1 - 2 * δ) * x) := fun x => by
        rw [← mul_assoc, div_mul_div_cancel₀ h1.ne', div_self hr.ne', one_mul]
      rw [← mul_neg, ← h3]; exact h5 _
    rw [h4]; ring
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

end Product

/-- The smoothed cut-off pair is in the closed graph. -/
theorem comm_mem {S : ℝ} (ha : 0 < a) (haS : a ≤ S) (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h3 : ∀ s, S ≤ s → χ s = 0) {S₀ O T A₁ A₂ A₃ A₄ : H →L[ℝ] H}
    (hA : ∀ u : H, (A₁ u =ᵐ[mu] fun p => χ p.1 * dprim u p) ∧
      (A₂ u =ᵐ[mu] fun p => χ p.1 * (2 * u p + if a ≤ p.1 then potential (1 / 2) (1 / 2) lam c p * dprim u p else 0)) ∧
      (A₃ u =ᵐ[mu] fun p => deriv χ p.1 * dprim u p) ∧ (A₄ u =ᵐ[mu] fun p => deriv χ p.1 * ∫ x in Ioc 0 p.1, u (x, p.2)))
    (hO : ∀ (u : H) (f : ℝ × ℝ → ℝ), u =ᵐ[mu] f →
      (S₀ u =ᵐ[mu] fun p => (dilSet a δ ×ˢ univ).indicator (fun p =>
        ∫ t', ker (cosker disc) δ (δ * c ^ 2 / 2) (p, t') * Real.sin t' * f (dil δ p.1, t') ∂nu) p) ∧
      (O u =ᵐ[mu] fun p => (dilSet a δ ×ˢ univ).indicator (fun p => Real.sinh p.1 / Real.sinh (dil δ p.1) *
        ∫ t', ker (cosker disc) δ (δ * c ^ 2 / 2) (p, t') * Real.sin p.2 * f (dil δ p.1, t') ∂nu) p) ∧
      (T u =ᵐ[mu] fun p => (dilSet a δ ×ˢ univ).indicator (fun p => Real.sinh p.1 / Real.sinh (dil δ p.1) * Real.sin p.2 *
        ∫ t', ker (cosker disc1) δ (δ * c ^ 2 / 2) (p, t') * Real.sin t' * f (dil δ p.1, t') ∂nu) p))
    {h : H} (h5 : ∀ᵐ p ∂mu, p.1 ∉ Ioo a S → h p = 0) (h6 : ∀ s ∈ Icc 0 S, dprim h (s, Real.pi) = 0) :
    (S₀ (A₁ h), O (A₂ h) + (2 * ((1 - 2 * δ) / δ)) • T (A₃ h)) ∈ farGraph (1 / 2) (1 / 2) lam c a := by
  let A : H →L[ℝ] H × H := (S₀.comp A₁).prod (O.comp A₂ + (2 * ((1 - 2 * δ) / δ)) • T.comp A₃)
  change h ∈ (farGraph (1 / 2) (1 / 2) lam c a).comap (A : H →ₗ[ℝ] H × H)
  refine dense_closed ha.le haS (closed := True) (isClosed_farGraph.preimage A.continuous) (fun α β hα hβ hc w hw => ?_) h5 fun _ => h6
  have hB : IsBump (Ioo 0 Real.pi) (prim β) := prim_bump hβ (hc trivial)
  have hf : ContDiff ℝ ∞ fun s => χ s * prim α s := hχ.mul (contDiff_prim hα.1)
  obtain ⟨fh, fh0, fh1, fh2, fh3⟩ := exists_hat ha hf fun s hs => by rw [prim_zero_left ha.le hα hs, mul_zero]
  obtain ⟨Bh, Bh0, Bh1, Bh2, Bh3⟩ := exists_hat_cos hB
  obtain ⟨p1, p2⟩ := prod_prims hw
  have fhS : ∀ x, Real.cosh S ≤ x → fh x = 0 := fun x hx => by
    have hx1 := (Real.one_le_cosh S).trans hx
    have hS0 : 0 < S := ha.trans_le haS
    have h7 : S ≤ Real.arcosh x := by
      rw [← Real.arcosh_cosh hS0.le]
      exact (Real.arcosh_le_arcosh (Real.cosh_pos S) (by linarith)).2 hx
    rw [← Real.cosh_arcosh hx1, fh1 _ (hS0.trans_le h7), h3 _ h7, zero_mul]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, isFar_ave ha h1 h2 (δ * c ^ 2 / 2) fh0 Bh0
    (fun x hx => (fh3 x hx).1) fhS fun y hy => (Bh3 y hy).1, ?_, ?_⟩)
  · change S₀ (A₁ w) =ᵐ[mu] _
    have e1 : A₁ w =ᵐ[mu] fun p => (χ p.1 * prim α p.1) * prim β p.2 := by
      filter_upwards [(hA w).1, p1] with p e1 e2
      rw [e1, e2]; ring
    exact (hO _ _ e1).1.trans (.of_forall fun p => S_prod ha h1 h2 fh1 fh3 Bh0 Bh1 Bh3 p)
  · change (O (A₂ w) + (2 * ((1 - 2 * δ) / δ)) • T (A₃ w) : H) =ᵐ[mu] _
    have e1 : (A₂ w + (2 : ℝ) • A₄ w : H) =ᵐ[mu] stripL (1 / 2) (1 / 2) lam c fun p => (χ p.1 * prim α p.1) * prim β p.2 := by
      filter_upwards [(hA w).2.1, (hA w).2.2.2, Lp.coeFn_add (A₂ w) ((2 : ℝ) • A₄ w), Lp.coeFn_smul (2 : ℝ) (A₄ w),
        cut_prod (m := 1 / 2) (n := 1 / 2) (lam := lam) (c := c) ha hχ hα hβ hw] with p e1 e2 e3 e4 e5
      rw [e3, Pi.add_apply, e4, Pi.smul_apply, e1, e2, smul_eq_mul, e5]
    have e2 : A₄ w =ᵐ[mu] fun p => (fun s => deriv χ s * prim α s) p.1 * deriv (prim β) p.2 := by
      filter_upwards [(hA w).2.2.2, p2] with p e1 e2
      rw [e1, e2, deriv_prim hβ.1.continuous]; ring
    have e3 : A₃ w =ᵐ[mu] fun p => (fun s => deriv χ s * prim α s) p.1 * prim β p.2 := by
      filter_upwards [(hA w).2.2.1, p1] with p e1 e2
      rw [e1, e2]; ring
    have e4 : O (A₄ w) =ᵐ[mu] ((1 - 2 * δ) / δ) • T (A₃ w) := by
      filter_upwards [(hO _ _ e2).2.1, (hO _ _ e3).2.2] with p e4 e5
      rw [e4, Pi.smul_apply, e5, smul_eq_mul]
      exact OT_prod h1 h2 Bh0 Bh1 Bh2 Bh3 (fun s => deriv χ s * prim α s) p
    have e5 : O (A₄ w) = ((1 - 2 * δ) / δ) • T (A₃ w) := Lp.ext (e4.trans (Lp.coeFn_smul _ _).symm)
    have e6 : O (A₂ w) + (2 * ((1 - 2 * δ) / δ)) • T (A₃ w) = O (A₂ w + (2 : ℝ) • A₄ w) := by
      rw [map_add, map_smul, e5, smul_smul]
    rw [e6]
    refine (hO _ _ e1).2.1.trans (.of_forall fun p => ?_)
    exact O_prod (f := fun s => χ s * prim α s) ha h1 h2 fh0 fh1 fh2 fh3 Bh0 Bh1 Bh2 Bh3 (hf.differentiable (by simp)) (hB.1.differentiable (by simp)) p

end HalfStrip.Tail
