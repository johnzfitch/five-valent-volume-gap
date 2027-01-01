/-
"The Three Pairings on One State" (`pairings.tex`), the last corollary: from the cuts of the exponent of the pair 23 to all ordered products between two eigenvectors
(`off_word`).
-/
import ThreePairings.WaveLaw

namespace ThreePairings.Wave

open Matrix VolumeGap ConservedQuantity Set Filter Topology MeasureTheory ThreePairings.Word

variable {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ} {V : (b : ℕ) → Set (Sp (spins S d b))}

/-- The limit functional `g ↦ χ ∫₀¹ g(t) cos (θ t) dt`. -/
noncomputable def lf (χ θ : ℝ) (g : ℝ → ℂ) : ℂ := χ * ∫ t in (0 : ℝ)..1, g t * (Real.cos (θ * t) : ℂ)

lemma cos_int {g : ℝ → ℂ} (θ : ℝ) (hg : IntervalIntegrable g volume 0 1) : IntervalIntegrable (fun t => g t * (Real.cos (θ * t) : ℂ)) volume 0 1 :=
  hg.mul_continuousOn (Continuous.continuousOn (by fun_prop))

lemma lf_add (χ θ : ℝ) {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) : lf χ θ (f + g) = lf χ θ f + lf χ θ g := by
  unfold lf
  rw [← mul_add, ← intervalIntegral.integral_add (cos_int θ hf) (cos_int θ hg)]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => by simp only [Pi.add_apply]; ring

lemma lf_smul (χ θ : ℝ) (c : ℂ) (f : ℝ → ℂ) : lf χ θ (c • f) = c * lf χ θ f := by
  unfold lf
  have e : ∫ t in (0 : ℝ)..1, (c • f) t * (Real.cos (θ * t) : ℂ) = c * ∫ t in (0 : ℝ)..1, f t * (Real.cos (θ * t) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [e]; ring

lemma lf_norm {χ : ℝ} (hχ : |χ| ≤ 1) (θ : ℝ) {g : ℝ → ℂ} (hg : IntervalIntegrable g volume 0 1) : ‖lf χ θ g‖ ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ := by
  unfold lf
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖∫ t in (0 : ℝ)..1, g t * (Real.cos (θ * t) : ℂ)‖ ≤ ∫ t in (0 : ℝ)..1, ‖g t‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (intervalIntegral.integral_mono_on zero_le_one (cos_int θ hg).norm hg.norm fun t _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
  calc _ ≤ 1 * _ := mul_le_mul hχ h1 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- The integral up to a cut. -/
lemma integral_cut {k : ℝ → ℂ} (hk : Continuous k) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : ∫ t in (0 : ℝ)..1, le c t * k t = ∫ t in (0 : ℝ)..c, k t := by
  have h0 : ∀ u v : ℝ, IntervalIntegrable (fun t => le c t * k t) volume u v := fun u v => by
    refine IntervalIntegrable.mul_continuousOn ?_ hk.continuousOn
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (M := 1) (by simp) (le_meas c).aestronglyMeasurable (Eventually.of_forall fun t => norm_le_le c t)
  rw [← intervalIntegral.integral_add_adjacent_intervals (h0 0 c) (h0 c 1)]
  have h1 : ∫ t in (0 : ℝ)..c, le c t * k t = ∫ t in (0 : ℝ)..c, k t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hc.1] at ht
    simp only [le_of_le ht.2, one_mul]
  have h2 : ∫ t in c..1, le c t * k t = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) (Eventually.of_forall fun t ht => ?_)]
    · simp
    · rw [uIoc_of_le hc.2] at ht
      rw [Word.le_of_lt ht.1, zero_mul]
  rw [h1, h2, add_zero]

/-- **The scalar products of two states for all functions of the exponent**, from the cuts. -/
theorem off_good (h : UniformOn S d V) {Φ Ψ : (b : ℕ) → Sp (spins S d b)} (hΦ : ∀ᶠ b in atTop, ‖Φ b‖ = 1) (hΨ : ∀ᶠ b in atTop, Ψ b ∈ V b) {χ θ : ℝ} (hχ : |χ| ≤ 1)
    (hc : ∀ c ∈ Ico (0 : ℝ) 1, Tendsto (fun b => inner ℂ (Φ b) (G S d b 0 (le c) (Ψ b))) atTop (𝓝 (lf χ θ (le c)))) {g : ℝ → ℂ} (hg : Good V g) :
    Tendsto (fun b => inner ℂ (Φ b) (G S d b 0 g (Ψ b))) atTop (𝓝 (lf χ θ g)) := by
  -- a general approximation
  have approx : ∀ g : ℝ → ℂ, IntervalIntegrable g volume 0 1 → (∀ ε > 0, ∃ σ : ℝ → ℂ, IntervalIntegrable σ volume 0 1 ∧
      Tendsto (fun b => inner ℂ (Φ b) (G S d b 0 σ (Ψ b))) atTop (𝓝 (lf χ θ σ)) ∧ (∀ᶠ b in atTop, ∀ ψ ∈ V b, ‖G S d b 0 (g - σ) ψ‖ ≤ ε) ∧ ∫ t in (0 : ℝ)..1, ‖g t - σ t‖ ≤ ε) →
        Tendsto (fun b => inner ℂ (Φ b) (G S d b 0 g (Ψ b))) atTop (𝓝 (lf χ θ g)) := fun g hg1 hg2 => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨σ, s0, s1, s2, s3⟩ := hg2 (ε / 4) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 s1 (ε / 4) (by positivity), s2, hΦ, hΨ] with b h1 h2 h3 h4
    rw [dist_eq_norm] at h1 ⊢
    have e1 : G S d b 0 g (Ψ b) = G S d b 0 (g - σ) (Ψ b) + G S d b 0 σ (Ψ b) := by rw [← G_add, sub_add_cancel]
    have e2 : lf χ θ g = lf χ θ (g - σ) + lf χ θ σ := by
      have := lf_add χ θ (f := g - σ) (g := σ) (hg1.sub s0) s0
      rw [← this, sub_add_cancel]
    have h5 : ‖inner ℂ (Φ b) (G S d b 0 (g - σ) (Ψ b))‖ ≤ ε / 4 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [h3, one_mul]; exact h2 _ h4
    have h6 : ‖lf χ θ (g - σ)‖ ≤ ε / 4 := (lf_norm hχ θ (hg1.sub s0)).trans s3
    rw [e1, e2, inner_add_right, add_sub_add_comm]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    have := norm_sub_le (inner ℂ (Φ b) (G S d b 0 (g - σ) (Ψ b))) (lf χ θ (g - σ))
    linarith
  have zero : ∀ b : ℕ, ∀ v, G S d b 0 0 v = 0 := fun b v => by
    have := G_smul (S := S) (d := d) b 0 0 0 v
    rwa [zero_smul, zero_smul] at this
  -- all cuts
  have cuts : ∀ c, Tendsto (fun b => inner ℂ (Φ b) (G S d b 0 (le c) (Ψ b))) atTop (𝓝 (lf χ θ (le c))) := fun c => by
    rcases lt_or_ge c 0 with h0 | h0
    · refine approx _ (step_integrable (le_mem c)) fun ε hε => ⟨0, step_integrable Step.zero_mem, ?_, ?_, ?_⟩
      · simp only [zero, inner_zero_right]
        have : lf χ θ 0 = 0 := by unfold lf; simp
        rw [this]; exact tendsto_const_nhds
      · filter_upwards [fine_ev S d] with b hb ψ _
        rw [sub_zero, hb.zero (k := 0) (f := le c) (fun t ht => Word.le_of_lt (h0.trans_le ht.1)), norm_zero]; exact hε.le
      · have : ∫ t in (0 : ℝ)..1, ‖le c t - (0 : ℝ → ℂ) t‖ = ∫ t in (0 : ℝ)..1, (0 : ℝ) := intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le zero_le_one] at ht
          simp only [Word.le_of_lt (h0.trans_le ht.1)]; simp
        rw [this]; simpa using hε.le
    rcases lt_or_ge c 1 with h1 | h1
    · exact hc c ⟨h0, h1⟩
    refine approx _ (step_integrable (le_mem c)) fun ε hε => ?_
    set η := min ε 1 with hη
    have hη0 : 0 < η := lt_min hε one_pos
    have hη1 : η ≤ 1 := min_le_right _ _
    set c' := 1 - η ^ 2 / 2 with hc'
    have hη2 : η ^ 2 ≤ η := by nlinarith
    have c1 : c' ∈ Ico (0 : ℝ) 1 := ⟨by rw [hc']; linarith, by rw [hc']; nlinarith [pow_pos hη0 2]⟩
    refine ⟨le c', step_integrable (le_mem c'), hc c' c1, ?_, ?_⟩
    · filter_upwards [fine_ev S d, mass h (k := 0) (by simp) c' (ε := η ^ 2 / 2) (by positivity), mass h (k := 0) (by simp) c (ε := η ^ 2 / 2) (by positivity)] with b hb h2 h2' ψ hψ
      refine le_of_sq_le_sq ?_ hε.le
      rw [G_sq_sub b 0 (by linarith [c1.2])]
      have h3 := (abs_le.1 (h2 ψ hψ)).1
      have h4 : ‖G S d b 0 (le c) ψ‖ ≤ 1 * ‖ψ‖ := hb.le_const zero_le_one (fun t _ => norm_le_le _ _) ψ
      rw [(h.inv b ψ hψ).2, mul_one] at h4
      have h5 := pow_le_one₀ (n := 2) (norm_nonneg _) h4
      have h6 : clip c' = c' := by unfold clip; rw [min_eq_left c1.2.le, max_eq_right c1.1]
      rw [h6] at h3
      have h7 : η ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hη0.le (min_le_left _ _) 2
      linarith
    · have e1 : ∫ t in (0 : ℝ)..1, ‖le c t - le c' t‖ = ∫ t in (0 : ℝ)..1, (1 - (le c' t).re) := intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        rw [le_of_le (ht.2.trans h1)]
        rcases le_or_gt t c' with h2 | h2
        · rw [le_of_le h2]; simp
        · rw [Word.le_of_lt h2]; simp
      have i1 := step_integrable (le_mem c')
      have e2 : ∫ t in (0 : ℝ)..1, (le c' t).re = c' := by
        have := intervalIntegral.integral_ofReal (μ := volume) (a := 0) (b := 1) (f := fun t => (le c' t).re)
        have e3 : ∫ t in (0 : ℝ)..1, ((le c' t).re : ℂ) = ∫ t in (0 : ℝ)..1, le c' t := intervalIntegral.integral_congr fun t _ => by
          rcases le_or_gt t c' with h2 | h2
          · rw [le_of_le h2]; simp
          · rw [Word.le_of_lt h2]; simp
        have h6 : clip c' = c' := by unfold clip; rw [min_eq_left c1.2.le, max_eq_right c1.1]
        have e4 := (this.symm.trans e3).trans (integral_le c')
        rw [h6] at e4
        exact_mod_cast e4
      have i2 : IntervalIntegrable (fun t => (le c' t).re) volume 0 1 := ⟨i1.1.re, i1.2.re⟩
      rw [e1, intervalIntegral.integral_sub intervalIntegrable_const i2, e2]
      have := min_le_left ε 1
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      rw [hc']; nlinarith
  refine approx g hg.integrable fun ε hε => ?_
  obtain ⟨σ, hσ, h1, h2⟩ := hg.app ε hε
  refine ⟨σ, step_integrable hσ, ?_, h1, h2⟩
  clear h1 h2
  induction hσ using Submodule.span_induction with
  | mem x hx => obtain ⟨c, rfl⟩ := hx; exact cuts c
  | zero =>
    simp only [zero, inner_zero_right]
    have : lf χ θ 0 = 0 := by unfold lf; simp
    rw [this]; exact tendsto_const_nhds
  | add x y hx' hy' hx hy =>
    rw [lf_add χ θ (step_integrable hx') (step_integrable hy')]
    exact (hx.add hy).congr fun b => by rw [G_add, inner_add_right]
  | smul c x _ hx =>
    rw [lf_smul]
    exact (hx.const_mul c).congr fun b => by rw [G_smul, inner_smul_right]

/-- The limit of two records as a functional. -/
noncomputable def lr (m dn : ℕ) (lam : ℤ) (r r' : ℕ × ℕ) (k k' : ℕ) : (ℝ → ℂ) → ℂ :=
  lf (if r.1 = r'.1 then 1 else 0) (Real.pi * ((-1) ^ k * gg m dn lam r - (-1) ^ k' * gg m dn lam r'))

lemma lr_le (r r' : ℕ × ℕ) (k k' : ℕ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : lr m dn lam r r' k k' (le c) = lim m dn lam r r' k k' c := by
  unfold lr lf lim
  rw [integral_cut (by fun_prop) hc, intervalIntegral.integral_ofReal]
  split_ifs <;> simp

/-- **All ordered products between two of the eigenvectors.** -/
theorem off_word (h : ∀ i, UniformOn S d (levelSet S d i)) {Ψ : ℕ → ℕ → (b : ℕ) → Sp (spins S d b)}
    (h1 : ∀ i k, ∀ᶠ b in atTop, IsUnitEigen (spins S d b) ((-1) ^ k * q S d b i) (Ψ i k b))
    (h2 : ∀ i i' k k' r r', IsRecordOf S d m dn lam i r → IsRecordOf S d m dn lam i' r' → ∀ c ∈ Set.Ico (0 : ℝ) 1,
      Tendsto (fun b => inner ℂ (Ψ i k b) (G S d b 0 (le c) (Ψ i' k' b))) atTop (𝓝 (lim m dn lam r r' k k' c : ℂ)))
    (i i' k k' : ℕ) {r r' : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) (hr' : IsRecordOf S d m dn lam i' r') {w : List (Fin 6 × (ℝ → ℂ))} (hw : Allowed w) :
    Tendsto (fun b => inner ℂ (Ψ i k b) (toEuclideanLin (word (spins S d b) (bigM d b) w) (Ψ i' k' b))) atTop (𝓝 (lr m dn lam r r' k k' (wordLaw w))) := by
  have mem : ∀ᶠ b in atTop, Ψ i' k' b ∈ levelSet S d i' b := (h1 i' k').mono fun b hb => by
    refine ⟨(-1) ^ k', ?_, hb⟩
    rcases neg_one_pow_eq_or ℝ k' with h3 | h3 <;> rw [h3] <;> simp
  have hΦ : ∀ᶠ b in atTop, ‖Ψ i k b‖ = 1 := (h1 i k).mono fun b hb => hb.2.1
  have hf := factor_word (h i') (base_all (h i')) hw
  have k1 := off_good (h i') hΦ mem (χ := if r.1 = r'.1 then 1 else 0) (θ := Real.pi * ((-1) ^ k * gg m dn lam r - (-1) ^ k' * gg m dn lam r'))
    (by split_ifs <;> simp) (fun c hc => by
      have := h2 i i' k k' r r' hr hr' c hc
      rwa [← lr_le r r' k k' ⟨hc.1, hc.2.le⟩] at this) hf.good
  have k2 : Tendsto (fun b => inner ℂ (Ψ i k b) (toEuclideanLin (word (spins S d b) (bigM d b) w - lawOp (spins S d b) (bigM d b) w) (Ψ i' k' b))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [of_uniform (h i') hw hε, mem, hΦ] with b h3 h4 h5
    rw [dist_zero_right]
    refine lt_of_le_of_lt (norm_inner_le_norm _ _) ?_
    rw [h5, one_mul]; exact (h3 _ h4).1
  have k3 := k2.add k1
  rw [zero_add] at k3
  refine k3.congr fun b => ?_
  have e3 : toEuclideanLin (lawOp (spins S d b) (bigM d b) w) (Ψ i' k' b) = G S d b 0 (wordLaw w) (Ψ i' k' b) := rfl
  rw [act_sub, e3, inner_sub_right, sub_add_cancel]

end ThreePairings.Wave
