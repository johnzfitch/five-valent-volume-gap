/-
"The Other Conserved Quantity" (`conserved.tex`), Theorems 1.3 and 1.4: the sum of `N⁻¹ F(log (N / R))` over the rows `N` in steps of one is the integral of `F`,
up to `O(1 / R)` (`riemann`).
-/
import ConservedQuantity.MiddlePacket

namespace ConservedQuantity.Middle

open Set MeasureTheory intervalIntegral

variable {F F' : ℝ → ℂ} {B R : ℝ}

/-- `t⁻¹ F(log t - log R)`. -/
noncomputable def ker (F : ℝ → ℂ) (R t : ℝ) : ℂ := ((t⁻¹ : ℝ) : ℂ) * F (Real.log t - Real.log R)

theorem ker_deriv (hF : ∀ x, HasDerivAt F (F' x) x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (ker F R) (((t⁻¹ ^ 2 : ℝ) : ℂ) * (F' (Real.log t - Real.log R) - F (Real.log t - Real.log R))) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) ((-(t ^ 2)⁻¹ : ℝ) : ℂ) t := (hasDerivAt_inv ht.ne').ofReal_comp
  have h2 : HasDerivAt (fun t => F (Real.log t - Real.log R)) ((t⁻¹ : ℝ) • F' (Real.log t - Real.log R)) t :=
    (hF _).scomp t ((Real.hasDerivAt_log ht.ne').sub_const _)
  refine (h1.mul h2).congr_deriv ?_
  rw [Complex.real_smul]; push_cast; ring

theorem ker_lip (hF : ∀ x, HasDerivAt F (F' x) x) (b0 : ∀ x, ‖F x‖ ≤ B) (b1 : ∀ x, ‖F' x‖ ≤ B) (hR : 0 < R) {c t : ℝ} (hc : R / 2 ≤ c) (ht : t ∈ Icc c (c + 1)) :
    ‖ker F R t - ker F R c‖ ≤ 8 * B / R ^ 2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (b0 0)
  have h := (convex_Icc c (c + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := ker F R) (C := 8 * B / R ^ 2)
    (fun s hs => (ker_deriv (R := R) hF (by linarith [hs.1] : 0 < s)).hasDerivWithinAt) (fun s hs => by
      have hs0 : R / 2 ≤ s := hc.trans hs.1
      have hs1 : 0 < s := by linarith
      have e1 : s⁻¹ ≤ 2 / R := by rw [inv_le_comm₀ hs1 (by positivity), inv_div]; exact hs0
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc _ ≤ (2 / R) ^ 2 * (B + B) := by gcongr; exact (norm_sub_le _ _).trans (add_le_add (b1 _) (b0 _))
        _ = _ := by ring) (left_mem_Icc.2 (by linarith)) ht
  refine h.trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]

theorem ker_integral (hF : ∀ x, HasDerivAt F (F' x) x) (hs : ∀ x, x ∉ Icc (0 : ℝ) 1 → F x = 0) (hR : 0 < R) {a b : ℝ} (ha : 0 < a) (haR : a ≤ R) (hb : 3 * R ≤ b) :
    ∫ t in a..b, ker F R t = ∫ x in (0 : ℝ)..1, F x := by
  have hc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hi : ∀ x y : ℝ, IntervalIntegrable F volume x y := fun x y => hc.intervalIntegrable x y
  have hab : a ≤ b := by linarith
  have h := integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f := fun t => ∫ x in (0 : ℝ)..(Real.log t - Real.log R), F x) (f' := ker F R) (fun t ht => by
      rw [uIcc_of_le hab] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      refine ((integral_hasDerivAt_right (hi _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).scomp t ((Real.hasDerivAt_log ht0.ne').sub_const _)).congr_deriv ?_
      rw [Complex.real_smul]; rfl) (by
      refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [uIcc_of_le hab] at ht
      exact (ker_deriv (R := R) hF (by linarith [ht.1] : 0 < t)).continuousAt.continuousWithinAt)
  rw [h]
  have l1 : Real.log a - Real.log R ≤ 0 := by linarith [Real.log_le_log ha haR]
  have l2 : 1 ≤ Real.log b - Real.log R := by
    rw [← Real.log_div (by linarith) hR.ne', Real.le_log_iff_exp_le (by apply div_pos <;> linarith), le_div_iff₀ hR]
    nlinarith [Real.exp_one_lt_d9]
  have z1 : ∫ x in (0 : ℝ)..(Real.log a - Real.log R), F x = 0 := by
    rw [integral_symm, intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · have : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [this] with x hx hx'
      rw [uIoc_of_le l1] at hx'
      exact hs x fun h => hx (le_antisymm hx'.2 h.1)
  have z2 : ∫ x in (1 : ℝ)..(Real.log b - Real.log R), F x = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · refine Filter.Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le l2] at hx
      exact hs x fun h => absurd h.2 (not_le.2 hx.1)
  rw [z1, sub_zero, ← integral_add_adjacent_intervals (hi 0 1) (hi 1 _), z2, add_zero]

/-- **The sum over the rows.** -/
theorem riemann (hF : ∀ x, HasDerivAt F (F' x) x) (b0 : ∀ x, ‖F x‖ ≤ B) (b1 : ∀ x, ‖F' x‖ ≤ B) (hs : ∀ x, x ∉ Icc (0 : ℝ) 1 → F x = 0) (hR : 2 ≤ R) {a : ℝ}
    (ha : R - 1 ≤ a) (haR : a ≤ R) {n : ℕ} (hn : 2 * R + 1 ≤ n) (hn' : (n : ℝ) ≤ 2 * R + 2) :
    ‖∑ j ∈ Finset.range n, ker F R (a + j) - ∫ x in (0 : ℝ)..1, F x‖ ≤ 24 * B / R := by
  have hR0 : 0 < R := by linarith
  have ha0 : 0 < a := by linarith
  have hB : 0 ≤ B := (norm_nonneg _).trans (b0 0)
  have hci : ∀ x y : ℝ, 0 < x → x ≤ y → IntervalIntegrable (ker F R) volume x y := fun x y hx hxy => by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le hxy] at ht
    exact (ker_deriv (R := R) hF (by linarith [ht.1] : 0 < t)).continuousAt.continuousWithinAt
  have hj : ∀ j : ℕ, 0 < a + j := fun j => by positivity
  have e1 : ∫ t in a..(a + n), ker F R t = ∑ j ∈ Finset.range n, ∫ t in (a + j)..(a + (j + 1 : ℕ)), ker F R t := by
    rw [sum_integral_adjacent_intervals (a := fun j : ℕ => a + j) (fun k _ => hci _ _ (hj k) (by push_cast; linarith))]; simp
  rw [← ker_integral hF hs hR0 ha0 haR (by linarith : 3 * R ≤ a + n), e1, ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_card_nsmul _ _ (8 * B / R ^ 2) ?_ |> fun h => (norm_sum_le _ _).trans h).trans ?_
  · intro j _
    have e2 : ker F R (a + j) - ∫ t in (a + j)..(a + (j + 1 : ℕ)), ker F R t = -∫ t in (a + j)..(a + (j + 1 : ℕ)), (ker F R t - ker F R (a + j)) := by
      rw [integral_sub (hci _ _ (hj j) (by push_cast; linarith)) intervalIntegrable_const, intervalIntegral.integral_const]; push_cast; simp
    have hle : a + (j : ℝ) ≤ a + ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [e2, norm_neg]
    refine (norm_integral_le_of_norm_le_const (C := 8 * B / R ^ 2) fun t ht => ?_).trans (le_of_eq ?_)
    · rw [uIoc_of_le hle] at ht
      exact ker_lip hF b0 b1 hR0 (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
                                     linarith) ⟨ht.1.le, by have := ht.2; push_cast at this; linarith⟩
    · push_cast; rw [show a + ((j : ℝ) + 1) - (a + j) = 1 by ring]; simp
  · rw [Finset.card_range, nsmul_eq_mul]
    calc (n : ℝ) * (8 * B / R ^ 2) ≤ (3 * R) * (8 * B / R ^ 2) := by gcongr; linarith
      _ = _ := by field_simp; ring

end ConservedQuantity.Middle
