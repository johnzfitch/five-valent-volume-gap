/-
"Which Wave at Zero?" (`masses.tex`), Section 3: the boundary terms at two energies, divided by the difference of the energies, extend to equal energies.
-/
import ZeroWaves.WaveFun

namespace ZeroWaves.Band

open MeasureTheory Set Filter Topology

/-- A family of functions with a derivative in the energy, uniformly on `A`. -/
structure Bd (S : ℝ) (A : Set (ℝ × ℝ)) (Φ Φ' : ℝ → ℝ × ℝ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  meas : ∀ σ, AEStronglyMeasurable (Φ σ) (volume.restrict A)
  bd : ∀ p ∈ A, ∀ σ ∈ Icc (-S) S, |Φ σ p| ≤ C ∧ |Φ' σ p| ≤ C
  slope : ∀ p ∈ A, ∀ s ∈ Icc (-S) S, ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S, |Φ σ p - Φ τ p - (σ - τ) * Φ' s p| ≤ C * (|σ - s| + |τ - s|) * |σ - τ|

variable {S : ℝ} {A : Set (ℝ × ℝ)} {Φ Φ' Ψ Ψ' : ℝ → ℝ × ℝ → ℝ} {C D : ℝ}

theorem Bd.mono (h : Bd S A Φ Φ' C) (hD : C ≤ D) : Bd S A Φ Φ' D :=
  ⟨h.nonneg.trans hD, h.meas, fun p hp σ hσ => ⟨(h.bd p hp σ hσ).1.trans hD, (h.bd p hp σ hσ).2.trans hD⟩, fun p hp s hs σ hσ τ hτ =>
    (h.slope p hp s hs σ hσ τ hτ).trans (by gcongr)⟩

theorem Bd.lip (h : Bd S A Φ Φ' C) {p : ℝ × ℝ} (hp : p ∈ A) {σ τ : ℝ} (hσ : σ ∈ Icc (-S) S) (hτ : τ ∈ Icc (-S) S) : |Φ σ p - Φ τ p| ≤ C * (1 + 2 * S) * |σ - τ| := by
  have h1 := h.slope p hp σ hσ σ hσ τ hτ
  have h2 := (h.bd p hp σ hσ).2
  rw [sub_self, abs_zero, zero_add] at h1
  have h3 : |τ - σ| ≤ 2 * S := abs_le.2 ⟨by linarith [hσ.2, hτ.1], by linarith [hσ.1, hτ.2]⟩
  have h4 : |Φ σ p - Φ τ p| ≤ |Φ σ p - Φ τ p - (σ - τ) * Φ' σ p| + |(σ - τ) * Φ' σ p| := by
    have := abs_add_le (Φ σ p - Φ τ p - (σ - τ) * Φ' σ p) ((σ - τ) * Φ' σ p)
    rwa [sub_add_cancel] at this
  rw [abs_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (σ - τ))
  have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 h.nonneg) (abs_nonneg (σ - τ))
  linarith

/-- The derivative is measurable. -/
theorem Bd.meas' (h : Bd S A Φ Φ' C) (hA : MeasurableSet A) (hS : 0 < S) {s : ℝ} (hs : s ∈ Icc (-S) S) : AEStronglyMeasurable (Φ' s) (volume.restrict A) := by
  obtain ⟨c, hc, hcs⟩ : ∃ c ∈ Icc (-S) S, c ≠ s := by
    by_cases h1 : s = S
    · exact ⟨-S, ⟨le_rfl, by linarith⟩, by rw [h1]; linarith⟩
    · exact ⟨S, ⟨by linarith, le_rfl⟩, Ne.symm h1⟩
  let u : ℕ → ℝ := fun n => s + 1 / ((n : ℝ) + 1) * (c - s)
  have hu : ∀ n, u n ∈ Icc (-S) S := fun n => (convex_Icc (-S) S).add_smul_sub_mem hs hc (t := 1 / ((n : ℝ) + 1)) ⟨by positivity, by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hne : ∀ n, 0 < |u n - s| := fun n => abs_pos.2 (by
    simp only [u, add_sub_cancel_left]
    exact mul_ne_zero (by positivity) (sub_ne_zero.2 hcs))
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n p => (u n - s)⁻¹ * (Φ (u n) p - Φ s p)) (fun n => ((h.meas _).sub (h.meas _)).const_mul _) ?_
  refine (ae_restrict_iff' hA).2 (Eventually.of_forall fun p hp => ?_)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun n : ℕ => C * |c - s| * (1 / ((n : ℝ) + 1))) (fun n => ?_) (by simpa using hz.const_mul (C * |c - s|))
  have h1 := h.slope p hp s hs _ (hu n) s hs
  rw [sub_self, abs_zero, add_zero] at h1
  have h2 : u n - s ≠ 0 := abs_pos.1 (hne n)
  rw [Real.dist_eq, show (u n - s)⁻¹ * (Φ (u n) p - Φ s p) - Φ' s p = (u n - s)⁻¹ * (Φ (u n) p - Φ s p - (u n - s) * Φ' s p) by field_simp, abs_mul, abs_inv,
    inv_mul_le_iff₀ (hne n)]
  refine h1.trans (le_of_eq ?_)
  have h3 : |u n - s| = 1 / ((n : ℝ) + 1) * |c - s| := by
    simp only [u, add_sub_cancel_left]; rw [abs_mul, abs_of_pos (by positivity)]
  rw [h3]; ring

/-- The pointwise estimate. -/
theorem Bd.cross (hΦ : Bd S A Φ Φ' C) (hΨ : Bd S A Ψ Ψ' C) {p : ℝ × ℝ} (hp : p ∈ A) {s σ τ : ℝ} (hs : s ∈ Icc (-S) S) (hσ : σ ∈ Icc (-S) S) (hτ : τ ∈ Icc (-S) S) :
    |Φ σ p * Ψ τ p - Φ τ p * Ψ σ p - (σ - τ) * (Φ' s p * Ψ s p - Φ s p * Ψ' s p)| ≤ C ^ 2 * (4 + 4 * S) * (|σ - s| + |τ - s|) * |σ - τ| := by
  have hS : 0 ≤ S := by linarith [hs.1, hs.2]
  have hC := hΦ.nonneg
  have a1 := hΦ.slope p hp s hs σ hσ τ hτ
  have a2 := hΨ.slope p hp s hs σ hσ τ hτ
  have b1 := (hΨ.bd p hp τ hτ).1
  have b2 := (hΦ.bd p hp τ hτ).1
  have b3 := (hΦ.bd p hp s hs).2
  have b4 := (hΨ.bd p hp s hs).2
  have c1 := hΨ.lip hp hτ hs
  have c2 := hΦ.lip hp hτ hs
  have e : Φ σ p * Ψ τ p - Φ τ p * Ψ σ p - (σ - τ) * (Φ' s p * Ψ s p - Φ s p * Ψ' s p) =
      (Φ σ p - Φ τ p - (σ - τ) * Φ' s p) * Ψ τ p + (σ - τ) * Φ' s p * (Ψ τ p - Ψ s p) -
        ((Ψ σ p - Ψ τ p - (σ - τ) * Ψ' s p) * Φ τ p + (σ - τ) * Ψ' s p * (Φ τ p - Φ s p)) := by ring
  have m : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have d : ∀ {x : ℝ}, |x| ≤ C → |(σ - τ) * x| ≤ |σ - τ| * C := fun h => m le_rfl h
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (m a1 b1) (m (d b3) c1))) ((abs_add_le _ _).trans (add_le_add (m a2 b2) (m (d b4) c2)))).trans ?_)
  have k1 : 0 ≤ C ^ 2 * |σ - s| * |σ - τ| := by positivity
  have k2 : 0 ≤ C ^ 2 * |τ - s| * |σ - τ| := by positivity
  nlinarith [mul_nonneg hS k1, mul_nonneg hS k2]

variable {w : ℝ × ℝ → ℝ} {W : ℝ}

theorem Bd.integrable (hΦ : Bd S A Φ Φ' C) (hΨ : Bd S A Ψ Ψ' C) (hA : MeasurableSet A) (hf : volume A ≠ ⊤) (hw : AEStronglyMeasurable w (volume.restrict A))
    (hW : ∀ p ∈ A, |w p| ≤ W) {σ τ : ℝ} (hσ : σ ∈ Icc (-S) S) (hτ : τ ∈ Icc (-S) S) : IntegrableOn (fun p => w p * (Φ σ p * Ψ τ p)) A := by
  have : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
  refine Integrable.of_bound (hw.mul ((hΦ.meas σ).mul (hΨ.meas τ))) (W * (C * C)) ((ae_restrict_iff' hA).2 (Eventually.of_forall fun p hp => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul (hW p hp) (mul_le_mul (hΦ.bd p hp σ hσ).1 (hΨ.bd p hp τ hτ).1 (abs_nonneg _) hΦ.nonneg) (by positivity) ((abs_nonneg _).trans (hW p hp))

/-- **The boundary terms near equal energies.** -/
theorem Bd.quot (hΦ : Bd S A Φ Φ' C) (hΨ : Bd S A Ψ Ψ' C) (hA : MeasurableSet A) (hf : volume A ≠ ⊤) (hS : 0 < S) (hw : AEStronglyMeasurable w (volume.restrict A))
    (hW : ∀ p ∈ A, |w p| ≤ W) (hW0 : 0 ≤ W) : ∀ s ∈ Icc (-S) S, ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S, σ ≠ τ →
    |(∫ p in A, w p * (Φ σ p * Ψ τ p - Φ τ p * Ψ σ p)) / (σ - τ) - ∫ p in A, w p * (Φ' s p * Ψ s p - Φ s p * Ψ' s p)| ≤
      W * (C ^ 2 * (4 + 4 * S)) * volume.real A * (|σ - s| + |τ - s|) := by
  intro s hs σ hσ τ hτ hne
  have hne' : σ - τ ≠ 0 := sub_ne_zero.2 hne
  have hpos : 0 < |σ - τ| := abs_pos.2 hne'
  have : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
  have hC := hΦ.nonneg
  have i1 : IntegrableOn (fun p => w p * (Φ σ p * Ψ τ p - Φ τ p * Ψ σ p)) A := by
    refine ((hΦ.integrable hΨ hA hf hw hW hσ hτ).sub (hΦ.integrable hΨ hA hf hw hW hτ hσ)).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply]; ring
  have i2 : IntegrableOn (fun p => w p * (Φ' s p * Ψ s p - Φ s p * Ψ' s p)) A := by
    refine Integrable.of_bound (hw.mul (((hΦ.meas' hA hS hs).mul (hΨ.meas s)).sub ((hΦ.meas s).mul (hΨ.meas' hA hS hs)))) (W * (C * C + C * C))
      ((ae_restrict_iff' hA).2 (Eventually.of_forall fun p hp => ?_))
    rw [Real.norm_eq_abs, abs_mul]
    obtain ⟨b1, b2⟩ := hΦ.bd p hp s hs
    obtain ⟨b3, b4⟩ := hΨ.bd p hp s hs
    refine mul_le_mul (hW p hp) ((abs_sub _ _).trans ?_) (abs_nonneg _) hW0
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul b2 b3 (abs_nonneg _) hC) (mul_le_mul b1 b4 (abs_nonneg _) hC)
  rw [← integral_div, ← integral_sub (i1.div_const _) i2]
  have key : ∀ p ∈ A, ‖w p * (Φ σ p * Ψ τ p - Φ τ p * Ψ σ p) / (σ - τ) - w p * (Φ' s p * Ψ s p - Φ s p * Ψ' s p)‖ ≤ W * (C ^ 2 * (4 + 4 * S) * (|σ - s| + |τ - s|)) := fun p hp => by
    rw [Real.norm_eq_abs, show w p * (Φ σ p * Ψ τ p - Φ τ p * Ψ σ p) / (σ - τ) - w p * (Φ' s p * Ψ s p - Φ s p * Ψ' s p) =
      w p * ((Φ σ p * Ψ τ p - Φ τ p * Ψ σ p - (σ - τ) * (Φ' s p * Ψ s p - Φ s p * Ψ' s p)) / (σ - τ)) by field_simp, abs_mul, abs_div]
    refine mul_le_mul (hW p hp) ?_ (by positivity) hW0
    rw [div_le_iff₀ hpos]
    exact hΦ.cross hΨ hp hs hσ hτ
  have h9 := norm_setIntegral_le_of_norm_le_const hf.lt_top key
  rw [Real.norm_eq_abs] at h9
  exact h9.trans (le_of_eq (by ring))

/-- The estimate for one function of the energy. -/
theorem slope_of_second {h : ℝ → ℝ} {S C : ℝ} (hh : ∀ σ, ContDiffAt ℝ 2 h σ) (h2 : ∀ σ ∈ Icc (-S) S, |iteratedDeriv 2 h σ| ≤ C) {s σ τ : ℝ}
    (hs : s ∈ Icc (-S) S) (hσ : σ ∈ Icc (-S) S) (hτ : τ ∈ Icc (-S) S) : |h σ - h τ - (σ - τ) * deriv h s| ≤ C * (|σ - s| + |τ - s|) * |σ - τ| := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h2 s hs)
  have hcd : ContDiff ℝ 2 h := contDiff_iff_contDiffAt.2 hh
  have d1 : ∀ x, HasDerivAt h (deriv h x) x := fun x => (hcd.differentiable (by norm_num) x).hasDerivAt
  have d2 : ∀ x, HasDerivAt (deriv h) (iteratedDeriv 2 h x) x := fun x => by
    have h1 : ContDiff ℝ 1 (deriv h) := ((contDiff_succ_iff_deriv (n := 1)).1 hcd).2.2
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (h1.differentiable (by norm_num) x).hasDerivAt
  have l1 : ∀ x ∈ Icc (-S) S, |deriv h x - deriv h s| ≤ C * |x - s| := fun x hx =>
    (convex_Icc (-S) S).norm_image_sub_le_of_norm_hasDerivWithin_le (f := deriv h) (fun y _ => (d2 y).hasDerivWithinAt) h2 hs hx
  have hsub : uIcc τ σ ⊆ Icc (-S) S := uIcc_subset_Icc hτ hσ
  have key := (convex_uIcc τ σ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => h x - x * deriv h s) (f' := fun x => deriv h x - 1 * deriv h s)
    (C := C * (|σ - s| + |τ - s|)) (fun x _ => ((d1 x).sub ((hasDerivAt_id x).mul_const _)).hasDerivWithinAt) (fun x hx => by
      rw [one_mul]
      refine (l1 x (hsub hx)).trans (mul_le_mul_of_nonneg_left ?_ hC)
      have h3 : x - s ∈ uIcc (τ - s) (σ - s) := by
        rcases mem_uIcc.1 hx with ⟨h4, h5⟩ | ⟨h4, h5⟩
        · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      rcases mem_uIcc.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
      · refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [neg_abs_le (σ - s), neg_abs_le (τ - s), le_abs_self (σ - s), le_abs_self (τ - s), abs_nonneg (σ - s), abs_nonneg (τ - s)])
    left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  rwa [show h σ - h τ - (σ - τ) * deriv h s = h σ - σ * deriv h s - (h τ - τ * deriv h s) by ring]

end ZeroWaves.Band
