/-
Tools for `connection`: the singular coefficient at the corner `w = 0` exists and depends on the data and on the equation with a Lipschitz bound.
-/
import PhaseRule.ConnectionOde
import PhaseRule.ConnectionEnd

namespace PhaseRule.Connection

open Filter Topology Set

/-- `f / y₁` at `x = e^(-t)`, `y₁ = x^(1/2+m)`. -/
noncomputable def fL (m : ℕ) (f : ℂ → ℂ) (t : ℝ) : ℂ := f (Real.exp (-t) : ℝ) * (Real.exp ((1 / 2 + m) * t) : ℝ)

/-- `y₁' f - y₁ f'` at `x = e^(-t)`. -/
noncomputable def bL (m : ℕ) (f : ℂ → ℂ) (t : ℝ) : ℂ :=
  ((1 / 2 + m) * Real.exp ((1 / 2 - m) * t) : ℝ) * f (Real.exp (-t) : ℝ) - (Real.exp (-((1 / 2 + m) * t)) : ℝ) * deriv f (Real.exp (-t) : ℝ)

theorem exp_mem (t : ℝ) : ((Real.exp (-t) : ℝ) : ℂ) ∈ RH := by
  show 0 < (((Real.exp (-t) : ℝ) : ℂ)).re
  rw [Complex.ofReal_re]; exact Real.exp_pos _

theorem hasDerivAt_expR (a t : ℝ) : HasDerivAt (fun t : ℝ => ((Real.exp (a * t) : ℝ) : ℂ)) ((a * Real.exp (a * t) : ℝ) : ℂ) t := by
  have : HasDerivAt (fun t => Real.exp (a * t)) (a * Real.exp (a * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp
  exact this.ofReal_comp

theorem comp_expneg {g : ℂ → ℂ} {g' : ℂ} {t : ℝ} (h : HasDerivAt g g' (Real.exp (-t) : ℝ)) :
    HasDerivAt (fun t : ℝ => g (Real.exp (-t) : ℝ)) (-(Real.exp (-t) : ℝ) * g') t := by
  have h1 : HasDerivAt (fun t : ℝ => ((Real.exp (-t) : ℝ) : ℂ)) (-(Real.exp (-t) : ℝ)) t := by
    have := hasDerivAt_expR (-1) t
    simpa using this
  exact h.scomp t h1

/-- The equation as a system. -/
theorem left_sys (m : ℕ) {q h f : ℂ → ℂ} (hf : FSol q h f) (t : ℝ) :
    HasDerivAt (fL m f) (((Real.exp (2 * m * t) : ℝ) : ℂ) * bL m f t) t ∧
      HasDerivAt (bL m f) (((Real.exp (-((2 * m + 2) * t)) : ℝ) : ℂ) * ((q (Real.exp (-t) : ℝ) - ((m : ℝ) ^ 2 - 1 / 4 : ℝ) * (Real.exp (2 * t) : ℝ)) * fL m f t +
        h (Real.exp (-t) : ℝ) * (Real.exp ((1 / 2 + m) * t) : ℝ))) t := by
  have h1 := comp_expneg (hd1 hf.1 (exp_mem t))
  have h2 := comp_expneg (hd2 hf.1 (exp_mem t))
  rw [hf.2 _ (exp_mem t)] at h2
  set X : ℂ := ((Real.exp (-t) : ℝ) : ℂ) with hX
  set s : ℝ := Real.exp (t / 2) with hs
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  set P : ℝ := Real.exp (m * t) with hP
  have hP0 : (P : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have e0 : Real.exp (-t) = (s ^ 2)⁻¹ := by rw [Real.exp_neg, hs, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have e1 : Real.exp ((1 / 2 + m) * t) = s * P := by rw [hs, hP, ← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((1 / 2 - m) * t) = s * P⁻¹ := by rw [hs, hP, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-((1 / 2 + m) * t)) = (s * P)⁻¹ := by rw [← e1, Real.exp_neg]
  have e4 : Real.exp (2 * m * t) = P ^ 2 := by rw [hP, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e5 : Real.exp (-((2 * m + 2) * t)) = (P ^ 2 * s ^ 4)⁻¹ := by
    rw [Real.exp_neg, hP, hs, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; push_cast; ring
  have e6 : Real.exp (2 * t) = s ^ 4 := by rw [hs, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have eX : X = ((s : ℂ) ^ 2)⁻¹ := by rw [hX, e0]; push_cast; rfl
  constructor
  · have h3 := h1.mul (hasDerivAt_expR (1 / 2 + m) t)
    refine h3.congr_deriv ?_
    simp only [bL, e1, e2, e3, e4]
    rw [← hX]
    generalize f X = A
    generalize deriv f X = B
    rw [eX]
    push_cast
    field_simp
    ring
  · have h3 := ((hasDerivAt_expR (1 / 2 - m) t).const_mul ((1 / 2 + m : ℝ) : ℂ)).mul h1
    have h4 := (hasDerivAt_expR (-(1 / 2 + m)) t).mul h2
    have h5 := h3.sub h4
    have e3' : Real.exp (-(1 / 2 + (m : ℝ)) * t) = (s * P)⁻¹ := by rw [← e3]; congr 1; ring
    refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    · simp only [fL, e1, e2, e3', e5, e6]
      rw [← hX]
      generalize f X = A
      generalize deriv f X = B
      generalize q X = Q
      generalize h X = J
      rw [eX]
      push_cast
      field_simp
      ring
    · simp only [bL, Pi.sub_apply, Pi.mul_apply]
      push_cast
      rw [show -(1 / 2 + (m : ℂ)) * u = -((1 / 2 + m) * u) by ring]

/-- The weights at the corner. -/
theorem left_endSys (m : ℕ) {a : ℝ} (ha : 0 ≤ a) : EndSys (fun t => Real.exp (2 * m * t)) (fun t => Real.exp (-((2 * m + 2) * t)))
    (fun t => 2 * Real.exp ((2 * m + 1) * t)) (fun t => 2 * ((2 * m + 1) * Real.exp ((2 * m + 1) * t))) 2 a where
  α_nonneg _ _ := (Real.exp_pos _).le
  β_nonneg _ _ := (Real.exp_pos _).le
  hasDeriv t _ := by
    simpa [mul_comm] using (((hasDerivAt_id t).const_mul (2 * (m : ℝ) + 1)).exp).const_mul 2
  le_deriv t ht := by
    have h1 : Real.exp (2 * m * t) ≤ Real.exp ((2 * m + 1) * t) := Real.exp_le_exp.2 (by nlinarith [ha.trans ht])
    have h2 := Real.exp_pos ((2 * m + 1) * t)
    have h3 : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith [mul_nonneg h3 h2.le]
  one_le t ht := by
    have : 1 ≤ Real.exp ((2 * m + 1) * t) := Real.one_le_exp (mul_nonneg (by positivity) (ha.trans ht))
    linarith
  decay t _ := by
    rw [mul_left_comm, ← Real.exp_add]
    exact (congrArg (2 * Real.exp ·) (by ring)).le

/-- The quotient of the second model solution by the first. -/
theorem left_model (m : ℕ) (f : ℂ → ℂ) {x : ℝ} (hx : 0 < x) :
    f x / (((if m = 0 then -Real.log x else 1) * x ^ (1 / 2 - (m : ℝ)) : ℝ) : ℂ) =
      fL m f (-Real.log x) / ((if m = 0 then -Real.log x else Real.exp (2 * m * -Real.log x) : ℝ) : ℂ) := by
  unfold fL
  rw [neg_neg, Real.exp_log hx, Real.rpow_def_of_pos hx]
  have e1 : Real.exp (Real.log x * (1 / 2 - m)) * Real.exp ((1 / 2 + m) * -Real.log x) = Real.exp (2 * m * -Real.log x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : ((Real.exp (Real.log x * (1 / 2 - m)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have h2 : ((Real.exp ((1 / 2 + m) * -Real.log x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  split_ifs with hm
  · subst hm
    have e2 : Real.exp (Real.log x * (1 / 2 - (0 : ℕ))) * Real.exp ((1 / 2 + (0 : ℕ)) * -Real.log x) = 1 := by rw [e1]; simp
    have e3 : ((Real.exp (Real.log x * (1 / 2 - (0 : ℕ))) : ℝ) : ℂ) * (Real.exp ((1 / 2 + (0 : ℕ)) * -Real.log x) : ℝ) = 1 := by exact_mod_cast e2
    rw [Complex.ofReal_mul, mul_comm ((-Real.log x : ℝ) : ℂ), ← div_div, eq_div_of_mul_eq h1 (show f x * (Real.exp ((1 / 2 + (0 : ℕ)) * -Real.log x) : ℝ) *
      (Real.exp (Real.log x * (1 / 2 - (0 : ℕ))) : ℝ) = f x by rw [mul_assoc, mul_comm ((Real.exp ((1 / 2 + (0 : ℕ)) * -Real.log x) : ℝ) : ℂ), e3, mul_one])]
  · rw [one_mul, ← e1, Complex.ofReal_mul, mul_div_mul_right _ _ h2]

/-- The quotient of the singular coefficient and the Wronskian with the first model solution. -/
noncomputable def kapL (m : ℕ) : ℂ := if m = 0 then 1 else 1 / (2 * (m : ℂ))

/-- The singular coefficient is the limit of the Wronskian with the model solution. -/
theorem left_singular (m : ℕ) {q h f : ℂ → ℂ} (hf : FSol q h f) {l : ℂ} (hl : Tendsto (bL m f) atTop (𝓝 l)) :
    SingularAt m f (kapL m * l) := by
  have key : Tendsto (fun t => fL m f t / ((if m = 0 then t else Real.exp (2 * m * t) : ℝ) : ℂ)) atTop
      (𝓝 (kapL m * l)) := by
    unfold kapL
    split_ifs with hm
    · subst hm
      refine lhopital (a := 0) (G' := fun _ => 1) (fun t _ => ?_) (fun t _ => hasDerivAt_id t) (by simp) tendsto_id (c := bL 0 f) (by simpa using hl)
      simpa using (left_sys 0 hf t).1
    · have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      refine lhopital (a := 0) (G' := fun t => 2 * m * Real.exp (2 * m * t)) (c := fun t => 1 / (2 * m) * bL m f t) (fun t _ => ?_) (fun t _ => ?_)
        (fun t _ => by positivity) ?_ (hl.const_mul _)
      · refine (left_sys m hf t).1.congr_deriv ?_
        push_cast; field_simp
      · simpa [mul_comm] using ((hasDerivAt_id t).const_mul (2 * (m : ℝ))).exp
      · exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  have h1 : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] 0) atTop := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine (key.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (left_model m f hx).symm

theorem norm_kapL_le (m : ℕ) : ‖kapL m‖ ≤ 1 := by
  unfold kapL
  split_ifs with hm
  · simp
  · have h1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
    rw [show (1 : ℂ) / (2 * (m : ℂ)) = ((1 / (2 * m) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg (by positivity),
      div_le_one (by positivity)]
    linarith

/-- The data of the system are bounded by the data of the solution. -/
theorem left_dat (m : ℕ) (f : ℂ → ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ‖fL m f a‖ + ‖bL m f a‖ ≤ (3 + m) * Real.exp ((1 / 2 + m) * a) * dat f (Real.exp (-a) : ℝ) := by
  set D := dat f (Real.exp (-a) : ℝ) with hD
  have h1 := norm_le_dat f (Real.exp (-a) : ℝ)
  have h2 := norm_deriv_le_dat f (Real.exp (-a) : ℝ)
  rw [← hD] at h1 h2
  have hD0 : 0 ≤ D := dat_nonneg _ _
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hE := Real.exp_pos ((1 / 2 + m) * a)
  have e1 : Real.exp ((1 / 2 - m) * a) ≤ Real.exp ((1 / 2 + m) * a) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hm ha])
  have e2 : Real.exp (-((1 / 2 + m) * a)) ≤ Real.exp ((1 / 2 + m) * a) := Real.exp_le_exp.2 (by nlinarith [mul_nonneg hm ha])
  have b1 : ‖fL m f a‖ ≤ Real.exp ((1 / 2 + m) * a) * D := by
    rw [fL, norm_mul, Complex.norm_of_nonneg hE.le, mul_comm]; gcongr
  have b2 : ‖bL m f a‖ ≤ (1 / 2 + m) * Real.exp ((1 / 2 + m) * a) * D + Real.exp ((1 / 2 + m) * a) * D := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_of_nonneg (by positivity)]; gcongr
    · rw [norm_mul, Complex.norm_of_nonneg (by positivity)]; gcongr
  nlinarith [mul_nonneg hE.le hD0]

theorem bL_sub (m : ℕ) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (hg : DifferentiableOn ℂ g RH) (t : ℝ) :
    bL m (fun w => f w - g w) t = bL m f t - bL m g t := by
  rw [bL, deriv_sub' hf hg (exp_mem t)]; unfold bL; ring

/-- `q` differs from the model by at most `M` on `(0, 1]`. -/
def LeftRest (m : ℕ) (M : ℝ) (q : ℂ → ℂ) : Prop := ∀ x : ℝ, 0 < x → x ≤ 1 → ‖q x - ((((m : ℝ) ^ 2 - 1 / 4) / x ^ 2 : ℝ) : ℂ)‖ ≤ M

/-- **Stability of the singular coefficient.** -/
theorem left_stable (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : ∃ x₁ C : ℝ, 0 < x₁ ∧ x₁ ≤ 1 ∧ 0 ≤ C ∧ ∀ (q q' f g : ℂ → ℂ) (δ : ℝ), 0 ≤ δ → LeftRest m M q →
    LeftRest m M q' → (∀ x : ℝ, 0 < x → x ≤ 1 → ‖q x - q' x‖ ≤ δ) → Sol q f → Sol q' g → ∃ β β₀ : ℂ, SingularAt m f β ∧ SingularAt m g β₀ ∧
      ‖β - β₀‖ ≤ C * (dat (fun w => f w - g w) x₁ + δ * dat g x₁) := by
  set a := Real.log (4 * (1 + M)) with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  have hea : Real.exp (-a) = 1 / (4 * (1 + M)) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
  have h1 : 2 * Real.exp (-a) ≤ 1 / 2 := by
    rw [hea, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have h2 : M * (2 * Real.exp (-a)) ≤ 1 / 2 := by
    rw [hea, mul_one_div, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  set K := (3 + m) * Real.exp ((1 / 2 + m) * a) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Real.exp (-a), 3 * K, Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith), by positivity, fun q q' f g δ hδ hq hq' hd hf hg => ?_⟩
  have hx : ∀ t, a ≤ t → 0 < Real.exp (-t) ∧ Real.exp (-t) ≤ 1 := fun t ht => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
  have hR : ∀ {q}, LeftRest m M q → ∀ t, a ≤ t → ‖q (Real.exp (-t) : ℝ) - ((m : ℝ) ^ 2 - 1 / 4 : ℝ) * (Real.exp (2 * t) : ℝ)‖ ≤ M := by
    intro q hq t ht
    have := hq _ (hx t ht).1 (hx t ht).2
    have e : ((m : ℝ) ^ 2 - 1 / 4) / Real.exp (-t) ^ 2 = ((m : ℝ) ^ 2 - 1 / 4) * Real.exp (2 * t) := by
      rw [← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]; congr 2; push_cast; ring
    rwa [e, Complex.ofReal_mul] at this
  have hs := left_endSys m ha0
  obtain ⟨-, l, hl, -⟩ := end_bound hs hM le_rfl (by norm_num) (fun t _ => (left_sys m hf.fsol t).1) (fun t _ => (left_sys m hf.fsol t).2) (hR hq)
    (fun t _ => by simp) h1 h2
  obtain ⟨hgb, l₀, hl₀, -⟩ := end_bound hs hM le_rfl (by norm_num) (fun t _ => (left_sys m hg.fsol t).1) (fun t _ => (left_sys m hg.fsol t).2) (hR hq')
    (fun t _ => by simp) h1 h2
  set Ng := ‖fL m g a‖ + ‖bL m g a‖
  obtain ⟨-, l', hl', hb⟩ := end_bound hs hM (h := δ * (3 * Ng + 0)) (by positivity) (by norm_num) (fun t _ => (left_sys m (FSol.sub hf hg) t).1)
    (fun t _ => (left_sys m (FSol.sub hf hg) t).2) (hR hq) (fun t ht => by
      rw [mul_assoc, norm_mul, mul_assoc]
      exact mul_le_mul (hd _ (hx t ht).1 (hx t ht).2) (hgb t ht).2 (norm_nonneg _) hδ) h1 h2
  have he : l' = l - l₀ := tendsto_nhds_unique hl' ((hl.sub hl₀).congr fun t => (bL_sub m hf.1 hg.1 t).symm)
  refine ⟨_, _, left_singular m hf.fsol hl, left_singular m hg.fsol hl₀, ?_⟩
  rw [← mul_sub, ← he, norm_mul]
  have h3 := left_dat m (fun w => f w - g w) ha0
  have h4 := left_dat m g ha0
  rw [← hK] at h3 h4
  have h5 : δ * Ng ≤ δ * (K * dat g (Real.exp (-a) : ℝ)) := by gcongr
  have h6 : 0 ≤ K * dat (fun w => f w - g w) (Real.exp (-a) : ℝ) := mul_nonneg hK0 (dat_nonneg _ _)
  calc ‖kapL m‖ * ‖l'‖ ≤ 1 * ‖l'‖ := by gcongr; exact norm_kapL_le m
    _ ≤ _ := by rw [one_mul]; nlinarith

end PhaseRule.Connection
