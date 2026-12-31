/-
"The Sharp Slope on Every Fixed-Difference Ray", the last sentences of Proposition 8.1 (lines 1049 to
1054) and of Theorem 9.1 (lines 1252 to 1255), as limits. The definitions are in `TailMaxDefs`.
-/
import SharpSlope.TailMaxDefs

namespace SharpSlope

open Finset VolumeGap ThreeSpin Filter Topology

/-! ### The bounds with bounded error -/

/-- Every admissible `(a, r)`: the transfer costs at most `(m²/4) log b + K`, `K` depending on `m` only. -/
theorem transfer_le_uniform {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, ∀ b a r : ℕ, Admissible b a r →
    shellCost m r (transfer b m a r m) ≤ (m : ℝ) ^ 2 / 4 * Real.log b + K := by
  obtain ⟨K, _, h⟩ := transfer_cost_log hm
  refine ⟨K, fun b a r ⟨_, hab, hpar, hr⟩ => ?_⟩
  have h1 := (abs_le.1 (h a b r (by omega) hr)).2
  obtain ⟨l0, -, l2⟩ := lam_bounds (m := m) (by omega : a + 2 ≤ b) hr hm
  have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have h2 := Real.log_le_log (by positivity) l2
  rw [one_div, Real.log_inv, Real.log_pow] at h2
  rw [one_div, Real.log_inv] at h1
  push_cast at h2
  have h3 : 0 ≤ (m : ℝ) ^ 2 / 4 := by positivity
  nlinarith

/-- Fixed `B - A` and `r = A + O(1)`: every representation costs at least `(m²/4) log b - K`. -/
theorem cost_ge_ray {m e K₀ : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) : ∃ (B₀ : ℕ) (K : ℝ), 1 ≤ B₀ ∧ ∀ a r : ℕ,
    B₀ ≤ a → r ≤ a → |2 * (r : ℤ) - a| ≤ K₀ → ∀ x, Represents (a + 2 * e) m a r x →
      (m : ℝ) ^ 2 / 4 * Real.log (a + 2 * e : ℕ) - K ≤ shellCost m r x := by
  obtain ⟨B₀, R, hB, _, h⟩ := necessary_log (K₀ := K₀) hm he
  refine ⟨B₀, R + (m : ℝ) ^ 2 / 4 * Real.log (1 + 2 * e), hB, fun a r ha hr hK x hx => ?_⟩
  have h1 := h a r ha hr hK (by omega) x hx
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have h2 : Real.log (a + 2 * e : ℕ) ≤ Real.log a + Real.log (1 + 2 * e) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (m : ℝ) ^ 2 / 4)
  linarith

/-! ### The asymptotics of the scale -/

/-- The fraction of the cost `(m²/4) log b + K` over the predicted one. -/
noncomputable def scale (m : ℕ) (K : ℝ) (b : ℕ) : ℝ :=
  ((b : ℝ) + 1) * ((m : ℝ) ^ 2 / 4 * Real.log b + K) / allowance b m / predicted b m

theorem scale_eq {m : ℕ} (hm : 1 ≤ m) (K : ℝ) {b : ℕ} (hb : 3 ≤ b) : scale m K b =
    (1 + 1 / (b : ℝ)) * (1 + (m + 1) / (b : ℝ)) ^ (-((5 : ℝ) / 4)) *
      (1 + (Real.log 2 + 4 * K / m ^ 2) * (Real.log ((b : ℝ) / 2))⁻¹) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hl : 0 < Real.log ((b : ℝ) / 2) := Real.log_pos (by linarith)
  have e1 : Real.log b = Real.log ((b : ℝ) / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) two_ne_zero]; congr 1; ring
  have e2 : allowance b m = (m : ℝ) ^ ((5 : ℝ) / 4) * ((b : ℝ) ^ ((5 : ℝ) / 4) *
      (1 + (m + 1) / (b : ℝ)) ^ ((5 : ℝ) / 4)) * (m : ℝ) ^ ((1 : ℝ) / 2) := by
    unfold allowance
    rw [Real.mul_rpow hm'.le (by positivity), ← Real.mul_rpow hb0.le (by positivity), Real.sqrt_eq_rpow]
    congr 4; field_simp; ring
  have e3 : (m : ℝ) ^ ((5 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 2) * (m : ℝ) ^ ((1 : ℝ) / 4) = m ^ 2 := by
    rw [← Real.rpow_add hm', ← Real.rpow_add hm', ← Real.rpow_natCast]; norm_num
  have e4 : (b : ℝ) ^ ((5 : ℝ) / 4) = b * (b : ℝ) ^ ((1 : ℝ) / 4) := by
    nth_rw 2 [← Real.rpow_one (b : ℝ)]
    rw [← Real.rpow_add hb0]; norm_num
  have hq : 0 < (1 + (m + 1) / (b : ℝ)) ^ ((5 : ℝ) / 4) := by positivity
  unfold scale predicted
  rw [e2, e1, e4, Real.rpow_neg (by positivity)]
  set u := (m : ℝ) ^ ((5 : ℝ) / 4)
  set v := (m : ℝ) ^ ((1 : ℝ) / 2)
  set w := (m : ℝ) ^ ((1 : ℝ) / 4)
  set t := (b : ℝ) ^ ((1 : ℝ) / 4)
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hw : 0 < w := by positivity
  have ht : 0 < t := by positivity
  set q := (1 + (m + 1) / (b : ℝ)) ^ ((5 : ℝ) / 4)
  set l := Real.log ((b : ℝ) / 2)
  have : ((b : ℝ) + 1) * ((m : ℝ) ^ 2 / 4 * (l + Real.log 2) + K) / (u * (b * t * q) * v) /
      (w * l / (4 * t)) = ((b : ℝ) + 1) * (m ^ 2 * (l + Real.log 2) + 4 * K) /
        (u * v * w * b * q * l) := by
    field_simp
  rw [this, e3]
  field_simp
  ring

theorem scale_tendsto {m : ℕ} (hm : 1 ≤ m) (K : ℝ) : Tendsto (scale m K) atTop (𝓝 1) := by
  have hb : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun b : ℕ => 1 + 1 / (b : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (hb.const_div_atTop 1)
  have h2 : Tendsto (fun b : ℕ => (1 + ((m : ℝ) + 1) / (b : ℝ)) ^ (-((5 : ℝ) / 4))) atTop
      (𝓝 ((1 + 0) ^ (-((5 : ℝ) / 4)))) :=
    (tendsto_const_nhds.add (hb.const_div_atTop _)).rpow_const (Or.inl (by norm_num))
  have h3 : Tendsto (fun b : ℕ => 1 + (Real.log 2 + 4 * K / (m : ℝ) ^ 2) *
      (Real.log ((b : ℝ) / 2))⁻¹) atTop (𝓝 (1 + (Real.log 2 + 4 * K / (m : ℝ) ^ 2) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp (hb.atTop_div_const two_pos))))
  have h := (h1.mul h2).mul h3
  simp only [add_zero, Real.one_rpow, mul_one, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with b hb
  exact (scale_eq hm K hb).symm

theorem predicted_pos {b m : ℕ} (hm : 1 ≤ m) (hb : 3 ≤ b) : 0 < predicted b m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  have hl : 0 < Real.log ((b : ℝ) / 2) := Real.log_pos (by linarith)
  unfold predicted; positivity

theorem ratio_le_scale {b m r : ℕ} (hm : 1 ≤ m) (hb : 3 ≤ b) {K : ℝ} {x : ℕ → ℝ}
    (h : shellCost m r x ≤ (m : ℝ) ^ 2 / 4 * Real.log b + K) :
    fraction b m r x / predicted b m ≤ scale m K b := by
  have h1 := predicted_pos hm hb
  have h2 := allowance_pos (b := b) hm
  unfold fraction scale; gcongr

theorem scale_le_ratio {b m r : ℕ} (hm : 1 ≤ m) (hb : 3 ≤ b) {K : ℝ} {x : ℕ → ℝ}
    (h : (m : ℝ) ^ 2 / 4 * Real.log b - K ≤ shellCost m r x) :
    scale m (-K) b ≤ fraction b m r x / predicted b m := by
  have h1 := predicted_pos hm hb
  have h2 := allowance_pos (b := b) hm
  rw [sub_eq_add_neg] at h
  unfold fraction scale; gcongr

/-! ### The statements -/

/-- **Proposition 8.1**, uniform upper half: at every `(A, r)` the fraction used by the transfer is at
most `(1 + ε)` times `m^{1/4} log B / (4 (2B)^{1/4})`, for `B ≥ B₀(m, ε)`. -/
theorem transfer_fraction_le {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) : ∃ B₀ : ℕ, ∀ b a r : ℕ,
    B₀ ≤ b → Admissible b a r → fraction b m r (transfer b m a r m) ≤ (1 + ε) * predicted b m := by
  obtain ⟨K, h⟩ := transfer_le_uniform hm
  obtain ⟨B₀, hB⟩ := eventually_atTop.1 ((scale_tendsto hm K).eventually_le_const
    (by linarith : (1 : ℝ) < 1 + ε))
  refine ⟨B₀, fun b a r hb had => ?_⟩
  have hb3 : 3 ≤ b := by obtain ⟨h1, h2, h3, _⟩ := had; omega
  rw [← div_le_iff₀ (predicted_pos hm hb3)]
  exact (ratio_le_scale hm hb3 (h b a r had)).trans (hB b hb)

/-- **Theorem 9.1**, lower half at fixed `B - A` and `r = A + O(1)`: every representation uses at least
`(1 - ε)` times the predicted fraction. -/
theorem fraction_ge {m e K₀ : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) {ε : ℝ} (hε : 0 < ε) : ∃ B₀ : ℕ, ∀ a r : ℕ,
    B₀ ≤ a → r ≤ a → |2 * (r : ℤ) - a| ≤ K₀ → ∀ x, Represents (a + 2 * e) m a r x →
      (1 - ε) * predicted (a + 2 * e) m ≤ fraction (a + 2 * e) m r x := by
  obtain ⟨B₁, K, hB₁, h⟩ := cost_ge_ray (K₀ := K₀) hm he
  obtain ⟨B₂, hB⟩ := eventually_atTop.1 ((scale_tendsto hm (-K)).eventually_const_le
    (by linarith : 1 - ε < (1 : ℝ)))
  refine ⟨B₁ + B₂, fun a r ha hr hK x hx => ?_⟩
  have hb3 : 3 ≤ a + 2 * e := by omega
  rw [← le_div_iff₀ (predicted_pos hm hb3)]
  exact (hB _ (by omega)).trans (scale_le_ratio hm hb3 (h a r (by omega) hr hK x hx))

/-- **Proposition 8.1.** For fixed `B - A = e` and `r = A + O(1)` (`|2r - 2A| ≤ K₀`) the fraction of the
allowance used by the transfer is asymptotic to `m^{1/4} log B / (4 (2B)^{1/4})`. -/
theorem transfer_fraction_asymp {m e K₀ : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ a r : ℕ, B₀ ≤ a → r ≤ a → |2 * (r : ℤ) - a| ≤ K₀ →
      |fraction (a + 2 * e) m r (transfer (a + 2 * e) m a r m) / predicted (a + 2 * e) m - 1| ≤ ε := by
  obtain ⟨B₁, h1⟩ := transfer_fraction_le hm hε
  obtain ⟨B₂, h2⟩ := fraction_ge (K₀ := K₀) hm he hε
  refine ⟨B₁ + B₂ + 1, fun a r ha hr hK => ?_⟩
  have hp := predicted_pos hm (by omega : 3 ≤ a + 2 * e)
  have u := h1 (a + 2 * e) a r (by omega) ⟨by omega, by omega, by omega, hr⟩
  have l := h2 a r (by omega) hr hK _ (transfer_represents (by omega) (by omega) hm hr)
  rw [← div_le_iff₀ hp] at u
  rw [← le_div_iff₀ hp] at l
  rw [abs_le]; constructor <;> linarith

/-- **Theorem 9.1.** The same for the minimum over the representations. -/
theorem minFraction_asymp {m e K₀ : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ a r : ℕ, B₀ ≤ a → r ≤ a → |2 * (r : ℤ) - a| ≤ K₀ →
      |minFraction (a + 2 * e) m a r / predicted (a + 2 * e) m - 1| ≤ ε := by
  obtain ⟨B₁, h1⟩ := transfer_fraction_le hm hε
  obtain ⟨B₂, h2⟩ := fraction_ge (K₀ := K₀) hm he hε
  refine ⟨B₁ + B₂ + 1, fun a r ha hr hK => ?_⟩
  have hp := predicted_pos hm (by omega : 3 ≤ a + 2 * e)
  have had : Admissible (a + 2 * e) a r := ⟨by omega, by omega, by omega, hr⟩
  have hl := minFraction_isLeast hm had
  have u := (hl.2 ⟨_, transfer_represents (by omega) (by omega) hm hr, rfl⟩).trans
    (h1 (a + 2 * e) a r (by omega) had)
  obtain ⟨x, hx, hx'⟩ := hl.1
  have l := h2 a r (by omega) hr hK x hx
  rw [← hx', ← le_div_iff₀ hp] at l
  rw [← div_le_iff₀ hp] at u
  rw [abs_le]; constructor <;> linarith

/-- The two maxima lie between the bounds of `transfer_fraction_le` and `fraction_ge`. -/
theorem max_bounds {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) : ∃ B₀ : ℕ, ∀ b, B₀ ≤ b →
    (1 - ε) * predicted b m ≤ maxMin b m ∧ maxMin b m ≤ maxTransfer b m ∧
      maxTransfer b m ≤ (1 + ε) * predicted b m := by
  obtain ⟨B₁, h1⟩ := transfer_fraction_le hm hε
  obtain ⟨B₂, h2⟩ := fraction_ge (e := 1) (K₀ := 1) hm le_rfl hε
  refine ⟨B₁ + B₂ + 3, fun b hb => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨a, rfl⟩ : ∃ a, b = a + 2 * 1 := ⟨b - 2, by omega⟩
    have had : Admissible (a + 2 * 1) a (a / 2) := ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨x, hx, hx'⟩ := (minFraction_isLeast hm had).1
    refine le_trans ?_ ((maxMin_isGreatest (by omega) m).2 ⟨a, a / 2, had, rfl⟩)
    rw [hx']
    exact h2 a (a / 2) (by omega) (by omega) (abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩) x hx
  · obtain ⟨a, r, had, e⟩ := (maxMin_isGreatest (by omega : 3 ≤ b) m).1
    rw [e]
    exact ((minFraction_isLeast hm had).2
      ⟨_, transfer_represents had.2.1 had.2.2.1 hm had.2.2.2, rfl⟩).trans
      ((maxTransfer_isGreatest (by omega) m).2 ⟨a, r, had, rfl⟩)
  · obtain ⟨a, r, had, e⟩ := (maxTransfer_isGreatest (by omega : 3 ≤ b) m).1
    rw [e]
    exact h1 b a r (by omega) had

theorem tendsto_of_bounds {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℝ} (h : ∀ ε : ℝ, 0 < ε → ∃ B₀ : ℕ, ∀ b, B₀ ≤ b →
    (1 - ε) * predicted b m ≤ f b ∧ f b ≤ (1 + ε) * predicted b m) :
    Tendsto (fun b => f b / predicted b m) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B₀, hB⟩ := h (ε / 2) (by linarith)
  refine ⟨B₀ + 3, fun b hb => ?_⟩
  obtain ⟨l, u⟩ := hB b (by omega)
  have hp := predicted_pos hm (by omega : 3 ≤ b)
  rw [← le_div_iff₀ hp] at l
  rw [← div_le_iff₀ hp] at u
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Proposition 8.1**, last sentence: for fixed `m`, as `B → ∞`, the maximum over `A, r` of the fraction
used by the transfer is asymptotic to `m^{1/4} log B / (4 (2B)^{1/4})`. -/
theorem maxTransfer_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun b => maxTransfer b m / predicted b m) atTop (𝓝 1) :=
  tendsto_of_bounds hm fun _ hε => (max_bounds hm hε).imp fun _ h b hb =>
    ⟨(h b hb).1.trans (h b hb).2.1, (h b hb).2.2⟩

/-- **Theorem 9.1**, last sentence: for fixed `m`, as `B → ∞`, the maximum over `A, r` of the minimum
fraction over all representations is asymptotic to `m^{1/4} log B / (4 (2B)^{1/4})`. -/
theorem maxMin_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun b => maxMin b m / predicted b m) atTop (𝓝 1) :=
  tendsto_of_bounds hm fun _ hε => (max_bounds hm hε).imp fun _ h b hb =>
    ⟨(h b hb).1, (h b hb).2.1.trans (h b hb).2.2⟩

end SharpSlope
