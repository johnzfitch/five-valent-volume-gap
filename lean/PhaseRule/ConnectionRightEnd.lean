/-
Tools for `connection`: the growing coefficient at infinity exists and depends on the data and on the equation with a Lipschitz bound. The
coordinate is `w' = w - L`, in which the equation has the limit `f'' = (v² / 4 + k v / 2 + E) f`, `v = e^{w'} / 4`.
-/
import PhaseRule.ConnectionOde
import PhaseRule.ConnectionEnd

namespace PhaseRule.Connection

open Filter Topology Set

/-- `y₁ = e^(-φ)` with `φ = v / 2 + (k + 1) / 2 log v` is the decaying model solution. -/
noncomputable def ph (k t : ℝ) : ℝ := Real.exp t / 8 + (k + 1) / 2 * (t - Real.log 4)

theorem hasDerivAt_ph (k t : ℝ) : HasDerivAt (ph k) (Real.exp t / 8 + (k + 1) / 2) t := by
  have := ((Real.hasDerivAt_exp t).div_const 8).fun_add (((hasDerivAt_id t).sub_const (Real.log 4)).const_mul ((k + 1) / 2))
  show HasDerivAt (fun t => Real.exp t / 8 + (k + 1) / 2 * (t - Real.log 4)) _ t
  simpa using this

/-- `f / y₁`. -/
noncomputable def fR (k : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ := f t * (Real.exp (ph k t) : ℝ)

/-- `y₁ f' - y₁' f`. -/
noncomputable def bR (k : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℂ := (Real.exp (-ph k t) : ℝ) * (deriv f t + (Real.exp t / 8 + (k + 1) / 2 : ℝ) * f t)

theorem real_mem {t : ℝ} (ht : 0 < t) : (t : ℂ) ∈ RH := by
  show 0 < (t : ℂ).re
  rwa [Complex.ofReal_re]

/-- The coefficient without the model part. -/
noncomputable def restR (k : ℝ) (q : ℂ → ℂ) (t : ℝ) : ℂ := q t - (Real.exp t ^ 2 / 64 + k * Real.exp t / 8 + (k + 1) ^ 2 / 4 : ℝ)

/-- The equation as a system. -/
theorem right_sys (k : ℝ) {q h f : ℂ → ℂ} (hf : FSol q h f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fR k f) (((Real.exp (2 * ph k t) : ℝ) : ℂ) * bR k f t) t ∧
      HasDerivAt (bR k f) (((Real.exp (-(2 * ph k t)) : ℝ) : ℂ) * (restR k q t * fR k f t + h t * (Real.exp (ph k t) : ℝ))) t := by
  have h1 := (hd1 hf.1 (real_mem ht)).comp_ofReal
  have h2 := (hd2 hf.1 (real_mem ht)).comp_ofReal
  rw [hf.2 _ (real_mem ht)] at h2
  have hP := (hasDerivAt_ph k t).exp.ofReal_comp
  have hN := (hasDerivAt_ph k t).neg.exp.ofReal_comp
  have hE := (((Real.hasDerivAt_exp t).div_const 8).add_const ((k + 1) / 2)).ofReal_comp
  have h3 := h1.mul hP
  have h4 := hN.mul (h2.add (hE.mul h1))
  have hp : ((Real.exp (ph k t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have e1 : Real.exp (2 * ph k t) = Real.exp (ph k t) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  constructor
  · refine h3.congr_deriv ?_
    simp only [bR, e1, Real.exp_neg]
    push_cast
    field_simp
  · refine h4.congr_deriv ?_
    simp only [fR, restR, e1, Real.exp_neg, Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
    push_cast
    push_cast at hp
    field_simp
    ring

/-- The exponent of the quotient of the growing and the decaying model solutions, `v + k log v`. -/
noncomputable def ps (k t : ℝ) : ℝ := Real.exp t / 4 + k * (t - Real.log 4)

theorem hasDerivAt_ps (k t : ℝ) : HasDerivAt (ps k) (Real.exp t / 4 + k) t := by
  have := ((Real.hasDerivAt_exp t).div_const 4).fun_add (((hasDerivAt_id t).sub_const (Real.log 4)).const_mul k)
  show HasDerivAt (fun t => Real.exp t / 4 + k * (t - Real.log 4)) _ t
  simpa using this

theorem two_ph (k t : ℝ) : 2 * ph k t = ps k t + (t - Real.log 4) := by unfold ph ps; ring

theorem tendsto_ps (k : ℝ) : Tendsto (ps k) atTop atTop := by
  have h1 := (((Real.tendsto_exp_div_pow_atTop 1).atTop_div_const (show (0 : ℝ) < 4 by norm_num)).atTop_add (tendsto_const_nhds (x := k)))
  have h2 := (tendsto_id.atTop_mul_atTop₀ h1).atTop_add (tendsto_const_nhds (x := -(k * Real.log 4)))
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [id, ps, pow_one]
  field_simp
  ring

/-- The weights at infinity. -/
theorem right_endSys (k : ℝ) {a : ℝ} (ha : ∀ t, a ≤ t → 0 ≤ ps k t ∧ 0 ≤ Real.exp t / 8 + k) :
    EndSys (fun t => Real.exp (2 * ph k t)) (fun t => Real.exp (-(2 * ph k t))) (fun t => 2 * Real.exp (ps k t))
      (fun t => 2 * (Real.exp (ps k t) * (Real.exp t / 4 + k))) 8 a where
  α_nonneg _ _ := (Real.exp_pos _).le
  β_nonneg _ _ := (Real.exp_pos _).le
  hasDeriv t _ := ((hasDerivAt_ps k t).exp).const_mul 2
  le_deriv t ht := by
    rw [two_ph, Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num)]
    have := Real.exp_pos (ps k t)
    nlinarith [(ha t ht).2]
  one_le t ht := by linarith [Real.one_le_exp (ha t ht).1]
  decay t _ := by
    rw [two_ph, neg_add, Real.exp_add, neg_sub, Real.exp_sub, Real.exp_log (by norm_num), Real.exp_neg, Real.exp_neg]
    have := Real.exp_pos (ps k t)
    have := Real.exp_pos t
    refine le_of_eq ?_
    field_simp
    norm_num

theorem right_growing (lam : ℝ) {q h f : ℂ → ℂ} (hf : FSol q h f) {l : ℂ} (hl : Tendsto (bR (lam / 2) f) atTop (𝓝 l)) : GrowsLike lam 1 f l := by
  set k := lam / 2 with hk
  have hpos : ∀ᶠ t in atTop, 1 ≤ Real.exp t / 4 + k :=
    ((Real.tendsto_exp_atTop.atTop_div_const (show (0 : ℝ) < 4 by norm_num)).atTop_add tendsto_const_nhds).eventually_ge_atTop 1
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hpos.and (eventually_gt_atTop 0))
  have hc : Tendsto (fun t : ℝ => (((Real.exp t / 4) / (Real.exp t / 4 + k) : ℝ) : ℂ) * bR k f t) atTop (𝓝 l) := by
    have h1 : Tendsto (fun t : ℝ => (Real.exp t / 4) / (Real.exp t / 4 + k)) atTop (𝓝 1) := by
      have h2 : Tendsto (fun t : ℝ => 1 - k / (Real.exp t / 4 + k)) atTop (𝓝 (1 - 0)) :=
        (Tendsto.div_atTop tendsto_const_nhds
          ((Real.tendsto_exp_atTop.atTop_div_const (show (0 : ℝ) < 4 by norm_num)).atTop_add tendsto_const_nhds)).const_sub 1
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hpos] with t ht
      have h3 : Real.exp t / 4 + k ≠ 0 := by linarith
      rw [eq_div_iff h3, sub_mul, div_mul_cancel₀ _ h3]
      ring
    have h3 := ((Complex.continuous_ofReal.tendsto 1).comp h1).mul hl
    simpa using h3
  have key := lhopital (F := fR k f) (G := fun t => Real.exp (ps k t)) (G' := fun t => Real.exp (ps k t) * (Real.exp t / 4 + k)) (a := a)
    (fun t ht => by
      refine (right_sys k hf (ha t ht).2).1.congr_deriv ?_
      rw [two_ph, Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num)]
      have h1 : ((Real.exp t / 4 + k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [(ha t ht).1] : Real.exp t / 4 + k ≠ 0)
      rw [Complex.ofReal_div (Real.exp t / 4), Complex.ofReal_mul (Real.exp (ps k t)), Complex.ofReal_mul (Real.exp (ps k t))]
      rw [mul_assoc, mul_assoc, ← mul_assoc ((Real.exp t / 4 + k : ℝ) : ℂ), mul_div_cancel₀ _ h1])
    (fun t _ => (hasDerivAt_ps k t).exp) (fun t ht => mul_nonneg (Real.exp_pos _).le (by linarith [(ha t ht).1]))
    (Real.tendsto_exp_atTop.comp (tendsto_ps k)) hc
  refine key.congr fun t => ?_
  have e1 : Real.exp (1 * Real.exp t / 8) * (1 * Real.exp t / 4) ^ ((k - 1) / 2) * Real.exp (ph k t) = Real.exp (ps k t) := by
    rw [Real.rpow_def_of_pos (by positivity), one_mul, Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp, ← Real.exp_add, ← Real.exp_add]
    congr 1; unfold ph ps; ring
  have h2 : ((Real.exp (ph k t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  rw [← hk, ← e1, fR, Complex.ofReal_mul, mul_div_mul_right _ _ h2]

theorem right_dat (k : ℝ) (f : ℂ → ℂ) (a : ℝ) :
    ‖fR k f a‖ + ‖bR k f a‖ ≤ (Real.exp (ph k a) + Real.exp (-ph k a) * (1 + |Real.exp a / 8 + (k + 1) / 2|)) * dat f a := by
  have h1 := norm_le_dat f a
  have h2 := norm_deriv_le_dat f a
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [fR, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_comm]; gcongr
  · rw [bR, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, add_mul, one_mul]
    gcongr
    refine (norm_add_le _ _).trans (add_le_add h2 ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr

theorem bR_sub (k : ℝ) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (hg : DifferentiableOn ℂ g RH) {t : ℝ} (ht : 0 < t) :
    bR k (fun w => f w - g w) t = bR k f t - bR k g t := by
  rw [bR, deriv_sub' hf hg (real_mem ht)]; unfold bR; ring

/-- `q` differs from the model by at most `M` for `x ≥ 1`. -/
def RightRest (k M : ℝ) (q : ℂ → ℂ) : Prop := ∀ x : ℝ, 1 ≤ x → ‖q x - ((Real.exp x ^ 2 / 64 + k * Real.exp x / 8 : ℝ) : ℂ)‖ ≤ M

/-- **Stability of the growing coefficient.** -/
theorem right_stable (lam : ℝ) {M : ℝ} (hM : 0 ≤ M) : ∃ x₁ C : ℝ, 1 ≤ x₁ ∧ 0 ≤ C ∧ ∀ (q q' f g : ℂ → ℂ) (δ : ℝ), 0 ≤ δ → RightRest (lam / 2) M q →
    RightRest (lam / 2) M q' → (∀ x : ℝ, 1 ≤ x → ‖q x - q' x‖ ≤ δ) → Sol q f → Sol q' g → ∃ β β₀ : ℂ, GrowsLike lam 1 f β ∧ GrowsLike lam 1 g β₀ ∧
      ‖β - β₀‖ ≤ C * (dat (fun w => f w - g w) x₁ + δ * dat g x₁) := by
  set k := lam / 2 with hk
  set M' := M + (k + 1) ^ 2 / 4 with hM'
  have hM'0 : 0 ≤ M' := by positivity
  have hev : ∀ᶠ t in atTop, (0 ≤ ps k t ∧ 0 ≤ Real.exp t / 8 + k) ∧ 1 ≤ t ∧ 16 * (1 + M') ≤ Real.exp t := by
    refine (((tendsto_ps k).eventually_ge_atTop 0).and ?_).and ((eventually_ge_atTop 1).and (Real.tendsto_exp_atTop.eventually_ge_atTop _))
    exact ((Real.tendsto_exp_atTop.atTop_div_const (show (0 : ℝ) < 8 by norm_num)).atTop_add tendsto_const_nhds).eventually_ge_atTop 0
  obtain ⟨a, ha⟩ := eventually_atTop.1 hev
  have ha1 : 1 ≤ a := (ha a le_rfl).2.1
  have hea := (ha a le_rfl).2.2
  have hE := Real.exp_pos a
  have h1 : 8 * Real.exp (-a) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hE]; linarith
  have h2 : M' * (8 * Real.exp (-a)) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ hE]; linarith
  set K := Real.exp (ph k a) + Real.exp (-ph k a) * (1 + |Real.exp a / 8 + (k + 1) / 2|) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨a, 3 * K, ha1, by positivity, fun q q' f g δ hδ hq hq' hd hf hg => ?_⟩
  have hR : ∀ {q}, RightRest k M q → ∀ t, a ≤ t → ‖restR k q t‖ ≤ M' := by
    intro q hq t ht
    have h3 : restR k q t = (q t - ((Real.exp t ^ 2 / 64 + k * Real.exp t / 8 : ℝ) : ℂ)) - (((k + 1) ^ 2 / 4 : ℝ) : ℂ) := by
      unfold restR; push_cast; ring
    rw [h3]
    refine (norm_sub_le _ _).trans (add_le_add (hq t (ha1.trans ht)) ?_)
    rw [Complex.norm_of_nonneg (by positivity)]
  have hp : ∀ t, a ≤ t → 0 < t := fun t ht => by linarith
  have hs := right_endSys k (a := a) fun t ht => (ha t ht).1
  obtain ⟨-, l, hl, -⟩ := end_bound hs hM'0 le_rfl (by norm_num) (fun t ht => (right_sys k hf.fsol (hp t ht)).1)
    (fun t ht => (right_sys k hf.fsol (hp t ht)).2) (hR hq) (fun t _ => by simp) h1 h2
  obtain ⟨hgb, l₀, hl₀, -⟩ := end_bound hs hM'0 le_rfl (by norm_num) (fun t ht => (right_sys k hg.fsol (hp t ht)).1)
    (fun t ht => (right_sys k hg.fsol (hp t ht)).2) (hR hq') (fun t _ => by simp) h1 h2
  set Ng := ‖fR k g a‖ + ‖bR k g a‖
  obtain ⟨-, l', hl', hb⟩ := end_bound hs hM'0 (h := δ * (3 * Ng + 0)) (by positivity) (by norm_num)
    (fun t ht => (right_sys k (FSol.sub hf hg) (hp t ht)).1) (fun t ht => (right_sys k (FSol.sub hf hg) (hp t ht)).2) (hR hq) (fun t ht => by
      rw [mul_assoc, norm_mul, mul_assoc]
      exact mul_le_mul (hd _ (ha1.trans ht)) (hgb t ht).2 (norm_nonneg _) hδ) h1 h2
  have he : l' = l - l₀ := tendsto_nhds_unique hl' ((hl.sub hl₀).congr' (by
    filter_upwards [eventually_gt_atTop 0] with t ht using (bR_sub k hf.1 hg.1 ht).symm))
  refine ⟨_, _, right_growing lam hf.fsol hl, right_growing lam hg.fsol hl₀, ?_⟩
  rw [← he]
  have h3 := right_dat k (fun w => f w - g w) a
  have h4 := right_dat k g a
  rw [← hK] at h3 h4
  have h5 : δ * Ng ≤ δ * (K * dat g a) := by gcongr
  have h6 : 0 ≤ K * dat (fun w => f w - g w) a := mul_nonneg hK0 (dat_nonneg _ _)
  nlinarith

end PhaseRule.Connection
