/-
"The Three Pairings on One State": step functions, and the class `Good` of the functions of `X₂₃` that step functions approximate on the
states in question. It contains the continuous functions and the indicators of intervals, and it is closed under products.
-/
import ThreePairings.WordFrame

namespace ThreePairings.Word

open Matrix VolumeGap ConservedQuantity Set Filter Topology MeasureTheory

variable {S : ℕ} {d : Fin 4 → ℕ} {V : (b : ℕ) → Set (Sp (spins S d b))}

/-- The finite linear combinations of the indicators of half lines. -/
noncomputable def Step : Submodule ℂ (ℝ → ℂ) := Submodule.span ℂ (range le)

lemma le_mem (c : ℝ) : le c ∈ Step := Submodule.subset_span ⟨c, rfl⟩

lemma le_meas (c : ℝ) : Measurable (le c) := measurable_one.indicator measurableSet_Iic

lemma step_bdd {σ : ℝ → ℂ} (h : σ ∈ Step) : Measurable σ ∧ ∃ C ≥ 0, ∀ t, ‖σ t‖ ≤ C := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨c, rfl⟩ := hx; exact ⟨le_meas c, 1, zero_le_one, norm_le_le c⟩
  | zero => exact ⟨measurable_zero, 0, le_rfl, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m1, C, hC, h1⟩ := hx
    obtain ⟨m2, C', hC', h2⟩ := hy
    exact ⟨m1.add m2, C + C', by positivity, fun t => (norm_add_le _ _).trans (add_le_add (h1 t) (h2 t))⟩
  | smul c x _ hx =>
    obtain ⟨m1, C, hC, h1⟩ := hx
    exact ⟨m1.const_smul c, ‖c‖ * C, by positivity, fun t => by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (h1 t) (norm_nonneg _)⟩

lemma step_mul_le {σ : ℝ → ℂ} (h : σ ∈ Step) (c : ℝ) : (fun t => σ t * le c t) ∈ Step := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨c', rfl⟩ := hx; rw [le_mul]; exact le_mem _
  | zero => convert Step.zero_mem using 1; funext t; simp
  | add x y _ _ hx hy => convert Step.add_mem hx hy using 1; funext t; simp [add_mul]
  | smul c' x _ hx => convert Step.smul_mem c' hx using 1; funext t; simp [mul_assoc]

lemma step_mul {σ τ : ℝ → ℂ} (h : σ ∈ Step) (h' : τ ∈ Step) : (fun t => σ t * τ t) ∈ Step := by
  induction h' using Submodule.span_induction with
  | mem x hx => obtain ⟨c', rfl⟩ := hx; exact step_mul_le h c'
  | zero => convert Step.zero_mem using 1; funext t; simp
  | add x y _ _ hx hy => convert Step.add_mem hx hy using 1; funext t; simp [mul_add]
  | smul c' x _ hx => convert Step.smul_mem c' hx using 1; funext t; simp [mul_left_comm]

/-- Continuous functions are uniform limits of step functions on `[-1, 3]`. -/
theorem step_approx {f : ℝ → ℂ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) : ∃ σ ∈ Step, ∀ t ∈ Icc (-1 : ℝ) 3, ‖f t - σ t‖ ≤ ε := by
  have h1 := (isCompact_Icc (a := (-1 : ℝ)) (b := 4)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 ε hε
  set r := min (δ / 2) 1 with hr
  have hr0 : 0 < r := lt_min (by positivity) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr2 : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have key : ∀ n : ℕ, -1 + n * r ≤ 4 → ∃ σ ∈ Step, (∀ t ∈ Icc (-1 : ℝ) (-1 + n * r), ‖f t - σ t‖ ≤ ε) ∧ ∀ t > -1 + n * r, σ t = 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨f (-1) • le (-1), Step.smul_mem _ (le_mem _), fun t ht => ?_, fun t ht => ?_⟩
      · have : t = -1 := le_antisymm (by simpa using ht.2) ht.1
        rw [Pi.smul_apply, this, le_of_le le_rfl]; simpa using hε.le
      · rw [Pi.smul_apply, le_of_lt (by simpa using ht), smul_zero]
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      obtain ⟨σ, hσ, h3, h4⟩ := ih (by nlinarith)
      refine ⟨σ + f (-1 + (n + 1) * r) • (le (-1 + (n + 1) * r) - le (-1 + n * r)),
        Step.add_mem hσ (Step.smul_mem _ (Step.sub_mem (le_mem _) (le_mem _))), fun t ht => ?_, fun t ht => ?_⟩
      · rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, le_of_le ht.2]
        rcases le_or_gt t (-1 + n * r) with h5 | h5
        · rw [le_of_le h5, sub_self, smul_zero, add_zero]; exact h3 t ⟨ht.1, h5⟩
        · rw [le_of_lt h5, h4 t h5, sub_zero, smul_eq_mul, mul_one, zero_add, ← dist_eq_norm]
          have h6 : (0 : ℝ) ≤ n * r := by positivity
          refine (h2 t ⟨ht.1, ht.2.trans hn⟩ _ ⟨by nlinarith, hn⟩ ?_).le
          rw [Real.dist_eq, abs_lt]
          constructor <;> nlinarith [ht.2]
      · rw [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, h4 t (by nlinarith), le_of_lt ht, le_of_lt (by nlinarith)]; simp
  have h3 : (4 : ℝ) / r ≤ ⌈4 / r⌉₊ := Nat.le_ceil _
  have h4 : (⌈4 / r⌉₊ : ℝ) < 4 / r + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ hr0] at h3
  have h5 : (⌈4 / r⌉₊ : ℝ) * r < 4 + r := by
    have := mul_lt_mul_of_pos_right h4 hr0
    rwa [add_mul, div_mul_cancel₀ _ hr0.ne', one_mul] at this
  obtain ⟨σ, hσ, h6, -⟩ := key ⌈4 / r⌉₊ (by linarith)
  exact ⟨σ, hσ, fun t ht => h6 t ⟨ht.1, by linarith [ht.2]⟩⟩

/-- A lower set is a half line up to its end point. -/
lemma lower_eq {A : Set ℝ} (hA : IsLowerSet A) : ∃ c, ∀ t ∈ Icc (-1 : ℝ) 3, t ≠ c → A.indicator (1 : ℝ → ℂ) t = le c t := by
  by_cases h0 : (A ∩ Icc (-1) 3).Nonempty
  · have hb : BddAbove (A ∩ Icc (-1) 3) := ⟨3, fun x hx => hx.2.2⟩
    refine ⟨sSup (A ∩ Icc (-1) 3), fun t ht hne => ?_⟩
    rcases lt_or_gt_of_ne hne with h1 | h1
    · obtain ⟨u, hu, h2⟩ := exists_lt_of_lt_csSup h0 h1
      rw [le_of_le h1.le, indicator_of_mem (hA h2.le hu.1)]; rfl
    · rw [le_of_lt h1, indicator_of_notMem]
      exact fun h2 => absurd (le_csSup hb ⟨h2, ht⟩) (not_le.2 h1)
  · refine ⟨-1, fun t ht hne => ?_⟩
    rw [le_of_lt (lt_of_le_of_ne ht.1 hne.symm), indicator_of_notMem]
    exact fun h2 => h0 ⟨t, h2, ht⟩

/-- An interval is a difference of lower sets. -/
lemma ordConnected_eq {A : Set ℝ} (hA : A.OrdConnected) : ∃ B C : Set ℝ, IsLowerSet B ∧ IsLowerSet C ∧
    A.indicator (1 : ℝ → ℂ) = B.indicator 1 - C.indicator 1 := by
  refine ⟨lowerClosure A, (lowerClosure A : Set ℝ) \ A, (lowerClosure A).lower, ?_, ?_⟩
  · rintro x y hyx ⟨hx, hx'⟩
    refine ⟨(lowerClosure A).lower hyx hx, fun hy => hx' ?_⟩
    obtain ⟨z, hz, hxz⟩ := hx
    exact hA.out hy hz ⟨hyx, hxz⟩
  · funext t
    rw [Pi.sub_apply]
    by_cases h : t ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (subset_lowerClosure h), indicator_of_notMem fun h' => h'.2 h, sub_zero]
    · rw [indicator_of_notMem h]
      by_cases h' : t ∈ (lowerClosure A : Set ℝ)
      · rw [indicator_of_mem h', indicator_of_mem (show t ∈ (lowerClosure A : Set ℝ) \ A from ⟨h', h⟩), sub_self]
      · rw [indicator_of_notMem h', indicator_of_notMem fun h'' => h' h''.1, sub_self]

/-- Step functions approximate `g` on the states and in mean on `[0, 1]`. -/
structure Good (V : (b : ℕ) → Set (Sp (spins S d b))) (g : ℝ → ℂ) : Prop where
  bdd : ∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) 2, ‖g t‖ ≤ C
  meas : Measurable g
  app : ∀ ε > 0, ∃ σ ∈ Step, (∀ᶠ b in atTop, ∀ ψ ∈ V b, ‖G S d b 0 (g - σ) ψ‖ ≤ ε) ∧ ∫ t in (0 : ℝ)..1, ‖g t - σ t‖ ≤ ε

/-- Bounded measurable functions are integrable. -/
lemma integrable_of {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ} (hC : ∀ t ∈ Icc (0 : ℝ) 2, ‖g t‖ ≤ C) : IntervalIntegrable g volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := C) (by simp) hg.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hC t ⟨ht.1, ht.2.trans one_le_two⟩

lemma Good.integrable {g : ℝ → ℂ} (h : Good V g) : IntervalIntegrable g volume 0 1 := by
  obtain ⟨C, -, hC⟩ := h.bdd
  exact integrable_of h.meas hC

lemma step_integrable {σ : ℝ → ℂ} (h : σ ∈ Step) : IntervalIntegrable σ volume 0 1 := by
  obtain ⟨m, C, -, hC⟩ := step_bdd h
  exact integrable_of m fun t _ => hC t

lemma good_step {σ : ℝ → ℂ} (h : σ ∈ Step) : Good V σ := by
  obtain ⟨m, C, h0, hC⟩ := step_bdd h
  refine ⟨⟨C, h0, fun t _ => hC t⟩, m, fun ε hε => ⟨σ, h, Eventually.of_forall fun b ψ _ => ?_, ?_⟩⟩
  · rw [sub_self]
    have := G_smul (S := S) (d := d) b 0 0 0 ψ
    rw [zero_smul, zero_smul] at this
    rw [this, norm_zero]; exact hε.le
  · simpa using hε.le

lemma integral_norm_le {f g k : ℝ → ℂ} {ε C : ℝ} (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1)
    (hk : IntervalIntegrable k volume 0 1) (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ ‖g t‖ + C * ‖k t‖ + ε) :
    ∫ t in (0 : ℝ)..1, ‖f t‖ ≤ (∫ t in (0 : ℝ)..1, ‖g t‖) + C * (∫ t in (0 : ℝ)..1, ‖k t‖) + ε := by
  have h1 := intervalIntegral.integral_mono_on zero_le_one hf.norm ((hg.norm.add (hk.norm.const_mul C)).add (intervalIntegrable_const (c := ε))) h
  refine h1.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add (hg.norm.add (hk.norm.const_mul C)) intervalIntegrable_const,
    intervalIntegral.integral_add hg.norm (hk.norm.const_mul C), intervalIntegral.integral_const_mul]
  simp

/-- The class is closed under uniform limits on `[0, 2]`. -/
lemma Good.limit {g : ℝ → ℂ} (hm : Measurable g) (h : ∀ ε > 0, ∃ g', Good V g' ∧ ∀ t ∈ Icc (0 : ℝ) 2, ‖g t - g' t‖ ≤ ε)
    (hV : ∀ b, ∀ ψ ∈ V b, ‖ψ‖ = 1) : Good V g := by
  have hb : ∃ C ≥ 0, ∀ t ∈ Icc (0 : ℝ) 2, ‖g t‖ ≤ C := by
    obtain ⟨g', h1, h2⟩ := h 1 one_pos
    obtain ⟨C, h0, hC⟩ := h1.bdd
    exact ⟨C + 1, by positivity, fun t ht => by
      have := norm_add_le (g' t) (g t - g' t)
      rw [add_sub_cancel] at this
      linarith [hC t ht, h2 t ht]⟩
  refine ⟨hb, hm, fun ε hε => ?_⟩
  obtain ⟨g', h1, h2⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨σ, hσ, h3, h4⟩ := h1.app (ε / 2) (half_pos hε)
  refine ⟨σ, hσ, ?_, ?_⟩
  · filter_upwards [h3, fine_ev S d] with b h5 h6 ψ hψ
    have h7 : ‖G S d b 0 (g - g') ψ‖ ≤ ε / 2 * ‖ψ‖ := h6.le_const (half_pos hε).le h2 ψ
    rw [hV b ψ hψ, mul_one] at h7
    have h8 : G S d b 0 (g - σ) ψ = G S d b 0 (g - g') ψ + G S d b 0 (g' - σ) ψ := by rw [← G_add, sub_add_sub_cancel]
    rw [h8]
    exact (norm_add_le _ _).trans (by linarith [h5 ψ hψ])
  · obtain ⟨C, -, hC⟩ := hb
    have h5 := integral_norm_le (f := fun t => g t - σ t) (g := fun t => g' t - σ t) (k := 0) (C := 0) (ε := ε / 2)
      ((integrable_of hm hC).sub (step_integrable hσ)) (h1.integrable.sub (step_integrable hσ)) (step_integrable Step.zero_mem) (fun t ht => by
        have h6 := h2 t ⟨ht.1, ht.2.trans one_le_two⟩
        have h7 := norm_add_le (g t - g' t) (g' t - σ t)
        rw [sub_add_sub_cancel] at h7
        linarith)
    linarith

lemma Good.add {g g' : ℝ → ℂ} (h : Good V g) (h' : Good V g') : Good V fun t => g t + g' t := by
  obtain ⟨C, hC0, hC⟩ := h.bdd
  obtain ⟨C', hC0', hC'⟩ := h'.bdd
  refine ⟨⟨C + C', by positivity, fun t ht => (norm_add_le _ _).trans (add_le_add (hC t ht) (hC' t ht))⟩, h.meas.add h'.meas, fun ε hε => ?_⟩
  obtain ⟨σ, hσ, h1, h2⟩ := h.app (ε / 2) (half_pos hε)
  obtain ⟨σ', hσ', h3, h4⟩ := h'.app (ε / 2) (half_pos hε)
  refine ⟨σ + σ', Step.add_mem hσ hσ', ?_, ?_⟩
  · filter_upwards [h1, h3] with b h5 h6 ψ hψ
    have e : (fun t => g t + g' t) - (σ + σ') = (g - σ) + (g' - σ') := by funext t; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [e, G_add]
    exact (norm_add_le _ _).trans (by linarith [h5 ψ hψ, h6 ψ hψ])
  · have h5 := integral_norm_le (f := fun t => g t + g' t - (σ + σ') t) (g := fun t => g t - σ t) (k := fun t => g' t - σ' t) (C := 1) (ε := 0)
      ((h.integrable.add h'.integrable).sub (step_integrable (Step.add_mem hσ hσ'))) (h.integrable.sub (step_integrable hσ))
      (h'.integrable.sub (step_integrable hσ')) (fun t _ => by
        rw [Pi.add_apply, add_sub_add_comm, one_mul, add_zero]; exact norm_add_le _ _)
    linarith

lemma Good.mul {g g' : ℝ → ℂ} (h : Good V g) (h' : Good V g') : Good V fun t => g t * g' t := by
  obtain ⟨C, hC0, hC⟩ := h.bdd
  obtain ⟨C', hC0', hC'⟩ := h'.bdd
  refine ⟨⟨C * C', by positivity, fun t ht => ?_⟩, h.meas.mul h'.meas, fun ε hε => ?_⟩
  · rw [norm_mul]; exact mul_le_mul (hC t ht) (hC' t ht) (norm_nonneg _) hC0
  obtain ⟨σ', hσ', h1, h2⟩ := h'.app (ε / 2 / (C + 1)) (by positivity)
  obtain ⟨-, D, hD0, hD⟩ := step_bdd hσ'
  obtain ⟨σ, hσ, h3, h4⟩ := h.app (ε / 2 / (D + 1)) (by positivity)
  have e1 : C * (ε / 2 / (C + 1)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have e2 : D * (ε / 2 / (D + 1)) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hs : (fun t => g t * g' t) - (fun t => σ t * σ' t) = (fun t => g t * (g' - σ') t) + fun t => σ' t * (g - σ) t := by
    funext t; simp only [Pi.sub_apply, Pi.add_apply]; ring
  refine ⟨_, step_mul hσ hσ', ?_, ?_⟩
  · filter_upwards [h1, h3, fine_ev S d] with b h5 h6 h7 ψ hψ
    rw [hs, G_add, ← G_mul, ← G_mul]
    refine (norm_add_le _ _).trans ?_
    have h8 := h7.le_const (k := 0) hC0 hC (G S d b 0 (g' - σ') ψ)
    have h9 := h7.le_const (k := 0) hD0 (fun t _ => hD t) (G S d b 0 (g - σ) ψ)
    have := mul_le_mul_of_nonneg_left (h5 ψ hψ) hC0
    have := mul_le_mul_of_nonneg_left (h6 ψ hψ) hD0
    linarith
  · have i1 : IntervalIntegrable (fun t => g' t - σ' t) volume 0 1 := h'.integrable.sub (step_integrable hσ')
    have i2 : IntervalIntegrable (fun t => g t - σ t) volume 0 1 := h.integrable.sub (step_integrable hσ)
    have i3 : IntervalIntegrable (fun t => (C : ℂ) * (g' t - σ' t)) volume 0 1 := i1.const_mul _
    have h5 := integral_norm_le (f := fun t => g t * g' t - σ t * σ' t) (g := fun t => (C : ℂ) * (g' t - σ' t)) (k := fun t => g t - σ t) (C := D) (ε := 0)
      ((integrable_of (h.meas.mul h'.meas) (C := C * C') fun t ht => by
        rw [Pi.mul_apply, norm_mul]; exact mul_le_mul (hC t ht) (hC' t ht) (norm_nonneg _) hC0).sub (step_integrable (step_mul hσ hσ'))) i3 i2 (fun t ht => by
          have h6 := congrFun hs t
          simp only [Pi.sub_apply, Pi.add_apply] at h6
          rw [h6, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
          · exact mul_le_mul_of_nonneg_right (hC t ⟨ht.1, ht.2.trans one_le_two⟩) (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_right (hD t) (norm_nonneg _))
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0, intervalIntegral.integral_const_mul] at h5
    have := mul_le_mul_of_nonneg_left h2 hC0
    have := mul_le_mul_of_nonneg_left h4 hD0
    linarith

lemma Good.smul {g : ℝ → ℂ} (h : Good V g) (c : ℂ) : Good V fun t => c * g t := by
  have h1 : Good V fun _ => c := by
    obtain ⟨C, hC⟩ : ∃ C, ‖c‖ ≤ C := ⟨_, le_rfl⟩
    refine ⟨⟨‖c‖, norm_nonneg _, fun _ _ => le_rfl⟩, measurable_const, fun ε hε => ⟨c • le 2, Step.smul_mem _ (le_mem _), ?_, ?_⟩⟩
    · filter_upwards [fine_ev S d] with b hb ψ _
      have h2 := hb.le_const (k := 0) (f := (fun _ => c) - c • le 2) le_rfl (fun t ht => by
        rw [Pi.sub_apply, Pi.smul_apply, le_of_le ht.2]; simp) ψ
      linarith
    · rw [intervalIntegral.integral_congr (g := fun _ => 0)]
      · simpa using hε.le
      · intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        dsimp only
        rw [Pi.smul_apply, le_of_le (ht.2.trans one_le_two)]; simp
  exact h1.mul h

lemma Good.sub {g g' : ℝ → ℂ} (h : Good V g) (h' : Good V g') : Good V fun t => g t - g' t := by
  have := h.add (h'.smul (-1))
  simpa only [neg_one_mul, ← sub_eq_add_neg] using this

end ThreePairings.Word
