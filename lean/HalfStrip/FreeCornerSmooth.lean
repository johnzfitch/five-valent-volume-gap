/-
Smooth solutions of the model equation at the free corner: for data `(a² + (π - b)²)^h φ(a) ψ(b)`, with `φ`, `ψ` smooth and zero near `0`, the
solution is smooth on the whole plane (`patterns.tex`, Lemma 4.1, "smooth data"). The solution is a finite sum of rational functions of
`(s, t)` times products of primitives. The second part expresses a smooth function with zero traces by its mixed derivative.
-/
import HalfStrip.FreeCornerFubini
import HalfStrip.LocalSlice

namespace HalfStrip.FreeCorner

open MeasureTheory Set Filter Topology HalfStrip.Corner
open scoped ContDiff

theorem contDiff_prim {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ x ≤ δ, φ x = 0) :
    ContDiff ℝ ∞ fun s => ∫ x in Ioc 0 s, φ x := by
  have e : (fun s => ∫ x in Ioc 0 s, φ x) = fun s => ∫ x in (0 : ℝ)..s, φ x := by
    funext s
    rcases le_or_gt 0 s with hs | hs
    · rw [intervalIntegral.integral_of_le hs]
    · rw [Ioc_eq_empty_of_le hs.le, setIntegral_empty]
      refine ((intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ?_).trans (by simp)).symm
      exact h0 x (hx.2.trans (by rw [max_eq_left hs.le]; exact hδ.le))
  rw [e]
  have hd : deriv (fun s => ∫ x in (0 : ℝ)..s, φ x) = φ := funext fun x => hφ.continuous.deriv_integral _ 0 x
  refine contDiff_infty_iff_deriv.2 ⟨fun x => ?_, by rw [hd]; exact hφ⟩
  exact (hφ.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt

/-- The kernels that send all products `φ(a) ψ(b)` of smooth functions that vanish near `0` to smooth functions. -/
def SmoothKer (δ : ℝ) (k : ℝ × ℝ → ℝ × ℝ → ℝ) : Prop := (∀ p, Continuous (k p)) ∧ ∀ φ ψ : ℝ → ℝ, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ ψ →
  (∀ x ≤ δ, φ x = 0) → (∀ x ≤ δ, ψ x = 0) → ContDiff ℝ ∞ fun p : ℝ × ℝ => ∫ q in box p.1 p.2, k p q * (φ q.1 * ψ q.2)

theorem integrableOn_box {f : ℝ × ℝ → ℝ} (hf : Continuous f) (s t : ℝ) : IntegrableOn f (box s t) :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem smoothKer_one {δ : ℝ} (hδ : 0 < δ) : SmoothKer δ fun _ _ => 1 := by
  refine ⟨fun _ => continuous_const, fun φ ψ hφ hψ h1 h2 => ?_⟩
  have e : (fun p : ℝ × ℝ => ∫ q in box p.1 p.2, 1 * (φ q.1 * ψ q.2)) = fun p => (∫ x in Ioc 0 p.1, φ x) * ∫ x in Ioc 0 p.2, ψ x := by
    funext p
    simp only [one_mul]
    rw [restrict_box_eq, integral_prod_mul φ ψ]
  rw [e]
  exact ((contDiff_prim hφ hδ h1).comp contDiff_fst).mul ((contDiff_prim hψ hδ h2).comp contDiff_snd)

theorem SmoothKer.mul {δ : ℝ} {k : ℝ × ℝ → ℝ × ℝ → ℝ} (hk : SmoothKer δ k) {a b : ℝ × ℝ → ℝ} {α β α' β' : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (hα' : ContDiff ℝ ∞ α') (hβ' : ContDiff ℝ ∞ β') :
    SmoothKer δ fun p q => (a p * (α q.1 * β q.2) + b p * (α' q.1 * β' q.2)) * k p q := by
  obtain ⟨h1, h2⟩ := hk
  have hp : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → Continuous fun q : ℝ × ℝ => f q.1 * g q.2 := fun hf hg =>
    (hf.continuous.comp continuous_fst).mul (hg.continuous.comp continuous_snd)
  refine ⟨fun p => (((hp hα hβ).const_mul _).add ((hp hα' hβ').const_mul _)).mul (h1 p), fun φ ψ hφ hψ h3 h4 => ?_⟩
  have e : (fun p : ℝ × ℝ => ∫ q in box p.1 p.2, (a p * (α q.1 * β q.2) + b p * (α' q.1 * β' q.2)) * k p q * (φ q.1 * ψ q.2)) = fun p =>
      a p * (∫ q in box p.1 p.2, k p q * ((α q.1 * φ q.1) * (β q.2 * ψ q.2))) +
        b p * ∫ q in box p.1 p.2, k p q * ((α' q.1 * φ q.1) * (β' q.2 * ψ q.2)) := by
    funext p
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
    · exact integral_congr_ae (.of_forall fun q => by simp only; ring)
    · exact (integrableOn_box ((h1 p).mul (hp (hα.mul hφ) (hβ.mul hψ))) _ _).const_mul _
    · exact (integrableOn_box ((h1 p).mul (hp (hα'.mul hφ) (hβ'.mul hψ))) _ _).const_mul _
  rw [e]
  exact (ha.mul (h2 _ _ (hα.mul hφ) (hβ.mul hψ) (fun x hx => by rw [h3 x hx, mul_zero]) fun x hx => by rw [h4 x hx, mul_zero])).add
    (hb.mul (h2 _ _ (hα'.mul hφ) (hβ'.mul hψ) (fun x hx => by rw [h3 x hx, mul_zero]) fun x hx => by rw [h4 x hx, mul_zero]))

theorem SmoothKer.pow_mul {δ : ℝ} {k f : ℝ × ℝ → ℝ × ℝ → ℝ} (hk : SmoothKer δ k)
    (hf : ∀ k, SmoothKer δ k → SmoothKer δ fun p q => f p q * k p q) (n : ℕ) : SmoothKer δ fun p q => f p q ^ n * k p q := by
  induction n with
  | zero => simpa using hk
  | succ n ih =>
    have := hf _ ih
    simp only [← mul_assoc, ← pow_succ'] at this
    exact this

/-- The numerators in the expansion of the Riemann function. -/
theorem smoothKer_num {δ : ℝ} (hδ : 0 < δ) (k j : ℕ) : SmoothKer δ fun p q =>
    (p.1 ^ 2 - q.1 ^ 2) ^ k * (((Real.pi - q.2) ^ 2 - (Real.pi - p.2) ^ 2) ^ k * ((q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ j * 1)) := by
  have c1 : ContDiff ℝ ∞ fun _ : ℝ => (1 : ℝ) := contDiff_const
  have c2 : ContDiff ℝ ∞ fun x : ℝ => x ^ 2 := contDiff_id.pow 2
  have c3 : ContDiff ℝ ∞ fun x : ℝ => (Real.pi - x) ^ 2 := (contDiff_const.sub contDiff_id).pow 2
  have d1 : ∀ r : ℝ, ContDiff ℝ ∞ fun _ : ℝ × ℝ => r := fun r => contDiff_const
  refine ((smoothKer_one hδ).pow_mul (fun k hk => ?_) j |>.pow_mul (fun k hk => ?_) _).pow_mul (fun k hk => ?_) _
  · have := hk.mul (d1 1) (d1 1) c2 c1 c1 c3
    simpa only [one_mul, mul_one] using this
  · have := hk.mul (d1 1) (b := fun p => -(Real.pi - p.2) ^ 2) (c3.comp contDiff_snd).neg c1 c3 c1 c1
    simpa only [one_mul, mul_one, ← sub_eq_add_neg] using this
  · have := hk.mul (a := fun p => p.1 ^ 2) (c2.comp contDiff_fst) (d1 (-1)) c1 c1 c2 c1
    simpa only [one_mul, mul_one, neg_one_mul, ← sub_eq_add_neg] using this

theorem rop_zero_fst (h : ℕ) {δ : ℝ} {φ : ℝ → ℝ} {g : ℝ × ℝ → ℝ} (h0 : ∀ x ≤ δ, φ x = 0) {p : ℝ × ℝ} (hp : p.1 ≤ δ) :
    rop h (fun q => g q * φ q.1) p = 0 := by
  rw [rop, setIntegral_congr_fun (g := fun _ => 0) (measurableSet_box _ _) fun q hq => by simp only [h0 q.1 (hq.1.2.trans hp), mul_zero]]
  simp

/-- The solution for the data `(a² + (π - b)²)^h φ(a) ψ(b)` is smooth on the plane. -/
theorem contDiff_rop (h : ℕ) {δ : ℝ} (hδ : 0 < δ) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (h1 : ∀ x ≤ δ, φ x = 0)
    (h2 : ∀ x ≤ δ, ψ x = 0) : ContDiff ℝ ∞ (rop h fun q => (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ h * ψ q.2 * φ q.1) := by
  set J : ℕ → ℝ × ℝ → ℝ := fun k p => ∫ q in box p.1 p.2, (p.1 ^ 2 - q.1 ^ 2) ^ k * (((Real.pi - q.2) ^ 2 - (Real.pi - p.2) ^ 2) ^ k *
    ((q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ (h - k) * 1)) * (φ q.1 * ψ q.2) with hJ
  have hJs : ∀ k, ContDiff ℝ ∞ (J k) := fun k => (smoothKer_num hδ k (h - k)).2 φ ψ hφ hψ h1 h2
  have e : (rop h fun q => (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ h * ψ q.2 * φ q.1) = fun p =>
      ∑ k ∈ Finset.range (h + 1), qc h k * ((p.1 ^ 2 + (Real.pi - p.2) ^ 2) ^ k)⁻¹ * J k p := by
    funext p
    simp only [hJ, ← integral_const_mul]
    refine Eq.trans ?_ (integral_finsetSum _ fun k _ => (integrableOn_box (((smoothKer_num hδ k (h - k)).1 p).mul
      ((hφ.continuous.comp continuous_fst).mul (hψ.continuous.comp continuous_snd))) p.1 p.2).const_mul
        (qc h k * ((p.1 ^ 2 + (Real.pi - p.2) ^ 2) ^ k)⁻¹))
    refine setIntegral_congr_fun (measurableSet_box _ _) fun q hq => ?_
    have hx : 0 < q.1 := hq.1.1
    simp only
    have hρ : q.1 ^ 2 + (Real.pi - q.2) ^ 2 ≠ 0 := by positivity
    rw [ker, qp, Polynomial.eval_finsetSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkh : k ≤ h := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have e1 : (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ h = (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ k * (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ (h - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkh]
    rw [Polynomial.eval_monomial, zz, div_pow, mul_pow, mul_pow, e1, div_eq_mul_inv, mul_inv]
    have e2 : ((q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ k)⁻¹ * (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ k = 1 := inv_mul_cancel₀ (pow_ne_zero _ hρ)
    linear_combination qc h k * (p.1 ^ 2 - q.1 ^ 2) ^ k * ((Real.pi - q.2) ^ 2 - (Real.pi - p.2) ^ 2) ^ k * ((p.1 ^ 2 + (Real.pi - p.2) ^ 2) ^ k)⁻¹ *
      (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ (h - k) * ψ q.2 * φ q.1 * e2
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge p.1 δ with hp | hp
  · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with x hx
    exact rop_zero_fst h h1 (le_of_lt hx)
  · rw [e]
    have hx : 0 < p.1 := hδ.trans_le hp
    refine ContDiffAt.sum fun k _ => (contDiffAt_const.mul (ContDiffAt.inv ?_ (by positivity))).mul (hJs k).contDiffAt
    exact (((contDiff_fst.pow 2).add ((contDiff_const.sub contDiff_snd).pow 2)).pow k).contDiffAt

section Mixed

variable {F : ℝ × ℝ → ℝ}

/-- The derivative in `t`. -/
noncomputable def dt (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t => F (p.1, t)) p.2

/-- The mixed derivative. -/
noncomputable def dst (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun s => dt F (s, p.2)) p.1

theorem hasDerivAt_dt (hF : ContDiff ℝ ∞ F) (s t : ℝ) : HasDerivAt (fun t => F (s, t)) (dt F (s, t)) t :=
  ((hF.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (s, t))).differentiable (by simp) t).hasDerivAt

theorem contDiff_dt (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (dt F) := by
  have e : dt F = fun p => fderiv ℝ F p (0, 1) := by
    funext p
    have h1 : HasDerivAt (fun t : ℝ => (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (((hF.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.2 h1).deriv
  rw [e]
  exact (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasDerivAt_dst (hF : ContDiff ℝ ∞ F) (s t : ℝ) : HasDerivAt (fun s => dt F (s, t)) (dst F (s, t)) s :=
  (((contDiff_dt hF).comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun s : ℝ => (s, t))).differentiable (by simp) s).hasDerivAt

theorem continuous_dst (hF : ContDiff ℝ ∞ F) : Continuous (dst F) := by
  have hG := contDiff_dt hF
  have e : dst F = fun p => fderiv ℝ (dt F) p (1, 0) := by
    funext p
    have h1 : HasDerivAt (fun s : ℝ => (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    exact (((hG.differentiable (by simp) p).hasFDerivAt).comp_hasDerivAt p.1 h1).deriv
  rw [e]
  exact ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

theorem sprim_dst (hF : ContDiff ℝ ∞ F) (h0 : ∀ t, F (0, t) = 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : sprim (dst F) p = dt F p := by
  have h1 : dt F (0, p.2) = 0 := by simp only [dt, h0, deriv_const]
  have hc : Continuous fun s => dst F (s, p.2) := (continuous_dst hF).comp (by fun_prop)
  rw [sprim, ← intervalIntegral.integral_of_le hp, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_dst hF s p.2)
    (hc.intervalIntegrable _ _), h1, sub_zero]

theorem dprim_dst (hF : ContDiff ℝ ∞ F) (h0 : ∀ t, F (0, t) = 0) (h0' : ∀ s, F (s, 0) = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dprim (dst F) (s, t) = F (s, t) := by
  have hi := integrableOn_box (continuous_dst hF) s t
  rw [IntegrableOn, restrict_box_eq] at hi
  have hc : Continuous fun t => dt F (s, t) := (contDiff_dt hF).continuous.comp (by fun_prop)
  rw [dprim, restrict_box_eq, integral_prod_symm _ hi]
  have e : ∀ y, ∫ x in Ioc 0 s, dst F (x, y) = dt F (s, y) := fun y => sprim_dst hF h0 (p := (s, y)) hs
  simp_rw [e]
  rw [← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_dt hF s t) (hc.intervalIntegrable _ _), h0', sub_zero]

end Mixed

end HalfStrip.FreeCorner
