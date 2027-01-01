/-
The right end, part 17: the functions `Ψ_ν(y) = ∫ T(ν, 0, k)(u, v, x - y) φ(s)`, `Ψ_ν' = Ψ_{ν+1}`, bounded uniformly in `ν`; if `Ψ_ν` vanishes on an interval `(0, η)`, it
vanishes on `(0, ∞)`.
-/
import PrescribedMean.RightMode

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {σ : ℝ} {k : ℕ} {φ : ℝ → ℝ} {Y : ℝ}

/-- The kernel. -/
noncomputable def KK (σ : ℝ) (k : ℕ) (ν : ℤ) (p : ℝ × ℝ) (y : ℝ) : ℝ := TT σ ν 0 k (uu p.1) (-Real.cos p.2) (xx p.1 - y)

theorem continuous_KK (ν : ℤ) : Continuous fun q : (ℝ × ℝ) × ℝ => KK σ k ν q.1 q.2 := by
  have h1 := continuous_uu; have h2 := continuous_xx
  exact (continuous_TT k ν 0).comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × ℝ => (uu p.1.1, -Real.cos p.1.2, xx p.1.1 - p.2))

theorem KK_deriv (ν : ℤ) (p : ℝ × ℝ) (y : ℝ) : HasDerivAt (KK σ k ν p) (KK σ k (ν + 1) p y) y :=
  ((TT_xi (σ := σ) k ν 0 (uu p.1) (-Real.cos p.2) (xx p.1 - y)).comp y ((hasDerivAt_id y).const_sub _)).congr_deriv (by rw [KK]; ring)

theorem KK_bound (hσ : |σ| = 1) {B : ℝ} (hB : 0 ≤ B) : ∃ E, 0 ≤ E ∧ ∀ (ν : ℤ) (p : ℝ × ℝ) (y : ℝ), 1 + (MM k : ℤ) ≤ ν → |y| ≤ B → |KK σ k ν p y| ≤ E * (xx p.1)⁻¹ := by
  obtain ⟨D, hD, hb⟩ := TT_bound (σ := σ) hσ (k + 1) k hB
  refine ⟨D * 2 ^ k * (1 + B) ^ (k + 1), by positivity, fun ν p y hν hy => ?_⟩
  have hx := xx_pos p.1
  have hu := uu_pos p.1
  have hux := uu_le p.1
  set x := xx p.1
  set u := uu p.1
  have hy' := abs_le.1 hy
  refine (hb ν u _ (x - y) (by simp only [MM] at hν; push_cast at hν ⊢; linarith) hu.le (abs_cos_neg_le _) (by linarith)).trans ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx]
  have c1 : 1 + x ≤ (1 + B) * (1 + |x - y|) := by nlinarith [le_abs_self (x - y), abs_nonneg (x - y)]
  calc D * (1 + u) ^ k * x ≤ D * (2 * (1 + x)) ^ k * (1 + x) := by gcongr <;> linarith
    _ = D * 2 ^ k * (1 + x) ^ (k + 1) := by rw [mul_pow]; ring
    _ ≤ D * 2 ^ k * ((1 + B) * (1 + |x - y|)) ^ (k + 1) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The majorant. -/
noncomputable def mj (φ : ℝ → ℝ) (Y : ℝ) (p : ℝ × ℝ) : ℝ := (Iic Y).indicator (fun s => (xx s)⁻¹) p.1 * |φ p.1|

theorem integrable_mj (hφ : MemLp φ 2 volume) (Y : ℝ) : Integrable (mj φ Y) μc := (memLp_fst (memLp_major Y)).integrable_mul (memLp_fst hφ).norm

theorem mj_nonneg (p : ℝ × ℝ) : 0 ≤ mj φ Y p := mul_nonneg (indicator_nonneg (fun s _ => (inv_pos.2 (xx_pos s)).le) _) (abs_nonneg _)

theorem KK_mj (hφ0 : ∀ s, Y < s → φ s = 0) {E : ℝ} {ν : ℤ} {p : ℝ × ℝ} {y : ℝ} (h : |KK σ k ν p y| ≤ E * (xx p.1)⁻¹) : ‖KK σ k ν p y * φ p.1‖ ≤ E * mj φ Y p := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mj]
  by_cases hs : p.1 ≤ Y
  · rw [indicator_of_mem (show p.1 ∈ Iic Y from hs), ← mul_assoc]; gcongr
  · rw [hφ0 _ (not_le.1 hs)]; simp

/-- `Ψ_ν`. -/
noncomputable def Psi (σ : ℝ) (k : ℕ) (φ : ℝ → ℝ) (ν : ℤ) (y : ℝ) : ℝ := ∫ p, KK σ k ν p y * φ p.1 ∂μc

theorem aesm_KK (hφ : MemLp φ 2 volume) (ν : ℤ) (y : ℝ) : AEStronglyMeasurable (fun p => KK σ k ν p y * φ p.1) μc :=
  ((continuous_KK ν).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p, y))).aestronglyMeasurable.mul (memLp_fst hφ).aestronglyMeasurable

theorem integrable_KK (hσ : |σ| = 1) (hφ : MemLp φ 2 volume) (hφ0 : ∀ s, Y < s → φ s = 0) {ν : ℤ} (hν : 1 + (MM k : ℤ) ≤ ν) (y : ℝ) : Integrable (fun p => KK σ k ν p y * φ p.1) μc := by
  obtain ⟨E, hE, h⟩ := KK_bound (k := k) hσ (abs_nonneg y)
  exact ((integrable_mj hφ Y).const_mul E).mono' (aesm_KK hφ ν y) (Eventually.of_forall fun p => KK_mj hφ0 (h ν p y hν le_rfl))

theorem Psi_deriv (hσ : |σ| = 1) (hφ : MemLp φ 2 volume) (hφ0 : ∀ s, Y < s → φ s = 0) {ν : ℤ} (hν : 1 + (MM k : ℤ) ≤ ν) (y : ℝ) :
    HasDerivAt (Psi σ k φ ν) (Psi σ k φ (ν + 1) y) y := by
  obtain ⟨E, hE, h⟩ := KK_bound (k := k) hσ (show 0 ≤ |y| + 1 by positivity)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun y p => KK σ k ν p y * φ p.1) (F' := fun y p => KK σ k (ν + 1) p y * φ p.1) (bound := fun p => E * mj φ Y p) (Metric.ball_mem_nhds y one_pos) (Eventually.of_forall fun y => aesm_KK hφ ν y)
    (integrable_KK hσ hφ hφ0 hν y) (aesm_KK hφ (ν + 1) y) (Eventually.of_forall fun p z hz => KK_mj hφ0 (h (ν + 1) p z (by linarith) ?_)) ((integrable_mj hφ Y).const_mul E)
    (Eventually.of_forall fun p z _ => (KK_deriv ν p z).mul_const _)).2
  have h1 := abs_sub_abs_le_abs_sub z y
  have h2 : |z - y| < 1 := by simpa [Real.dist_eq] using hz
  linarith

theorem Psi_bound (hσ : |σ| = 1) (hφ : MemLp φ 2 volume) (hφ0 : ∀ s, Y < s → φ s = 0) (B : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (ν : ℤ) (y : ℝ), 1 + (MM k : ℤ) ≤ ν → |y| ≤ B → |Psi σ k φ ν y| ≤ C := by
  by_cases hB : 0 ≤ B
  · obtain ⟨E, hE, h⟩ := KK_bound (k := k) hσ hB
    exact ⟨E * ∫ p, mj φ Y p ∂μc, mul_nonneg hE (integral_nonneg mj_nonneg), fun ν y hν hy => (norm_integral_le_of_norm_le ((integrable_mj hφ Y).const_mul E)
      (Eventually.of_forall fun p => KK_mj hφ0 (h ν p y hν hy))).trans_eq (integral_const_mul _ _)⟩
  · exact ⟨0, le_rfl, fun ν y _ hy => absurd ((abs_nonneg y).trans hy) hB⟩

/-- Unique continuation for a sequence of functions with `D_n' = D_{n+1}` and one bound for all. -/
theorem unique_cont {D : ℕ → ℝ → ℝ} (hd : ∀ n y, HasDerivAt (D n) (D (n + 1) y) y) {a b C : ℝ} (hb : ∀ n, ∀ y ∈ Icc a b, |D n y| ≤ C) (h0 : ∀ n, D n a = 0) :
    ∀ y ∈ Icc a b, D 0 y = 0 := by
  have key : ∀ m n, ∀ y ∈ Icc a b, |D n y| ≤ C * ((y - a) ^ m / m.factorial) := by
    intro m
    induction m with
    | zero => intro n y hy; simpa using hb n y hy
    | succ m ih =>
      intro n y hy
      have hc : Continuous (D (n + 1)) := continuous_iff_continuousAt.2 fun y => (hd (n + 1) y).continuousAt
      have e : D n y = ∫ z in a..y, D (n + 1) z := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd n z) (hc.intervalIntegrable _ _), h0, sub_zero]
      rw [e]
      have hc2 : Continuous fun z : ℝ => C * ((z - a) ^ m / m.factorial) := by fun_prop
      refine (intervalIntegral.abs_integral_le_integral_abs hy.1).trans ((intervalIntegral.integral_mono_on hy.1 (hc.abs.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)
        fun z hz => ih (n + 1) z ⟨hz.1, hz.2.trans hy.2⟩).trans (le_of_eq ?_))
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun z => z ^ m), integral_pow, Nat.factorial_succ]
      push_cast
      have h3 : (m.factorial : ℝ) ≠ 0 := by positivity
      have h4 : (m : ℝ) + 1 ≠ 0 := by positivity
      simp only [sub_self]
      field_simp; simp
  intro y hy
  have ht : Tendsto (fun m : ℕ => C * ((y - a) ^ m / m.factorial)) atTop (𝓝 (C * 0)) := (FloorSemiring.tendsto_pow_div_factorial_atTop _).const_mul C
  rw [mul_zero] at ht
  exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun m => key m 0 y hy)) (abs_nonneg _))

/-- If `Ψ` vanishes on `(0, η)`, it vanishes on `(0, ∞)`. -/
theorem Psi_zero (hσ : |σ| = 1) (hφ : MemLp φ 2 volume) (hφ0 : ∀ s, Y < s → φ s = 0) {η : ℝ} (hη : 0 < η) (h : ∀ y ∈ Ioo 0 η, Psi σ k φ (1 + (MM k : ℤ)) y = 0) :
    ∀ y, 0 < y → Psi σ k φ (1 + (MM k : ℤ)) y = 0 := by
  let D : ℕ → ℝ → ℝ := fun n => Psi σ k φ (1 + (MM k : ℤ) + n)
  have hd : ∀ n y, HasDerivAt (D n) (D (n + 1) y) y := fun n y => by
    have := Psi_deriv (k := k) hσ hφ hφ0 (show 1 + (MM k : ℤ) ≤ 1 + (MM k : ℤ) + n by linarith) y
    simp only [D]; push_cast; rwa [← add_assoc]
  have hz : ∀ n, ∀ y ∈ Ioo 0 η, D n y = 0 := fun n => by
    induction n with
    | zero => intro y hy; simpa [D] using h y hy
    | succ n ih =>
      intro y hy
      refine (hd n y).unique ((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using ih z hz
  intro y hy
  by_cases hy2 : y < η
  · exact h y ⟨hy, hy2⟩
  · obtain ⟨C, -, hC⟩ := Psi_bound (k := k) hσ hφ hφ0 y
    have := unique_cont hd (a := η / 2) (b := y) (C := C) (fun n z hz => hC _ z (by linarith) (by rw [abs_of_nonneg (by linarith [hz.1])]; exact hz.2)) (fun n => hz n _ ⟨by linarith, by linarith⟩)
      y ⟨by linarith [not_lt.1 hy2], le_rfl⟩
    simpa [D] using this

/-- Fubini. -/
theorem Psi_fubini (hσ : |σ| = 1) (hφ : MemLp φ 2 volume) (hφ0 : ∀ s, Y < s → φ s = 0) {γ : ℝ → ℝ} (hγ : Continuous γ) {b : ℝ} (hb : 0 ≤ b) {ν : ℤ} (hν : 1 + (MM k : ℤ) ≤ ν) :
    Integrable (fun p => (∫ y in (0 : ℝ)..b, KK σ k ν p y * γ y) * φ p.1) μc ∧
    ∫ p, (∫ y in (0 : ℝ)..b, KK σ k ν p y * γ y) * φ p.1 ∂μc = ∫ y in (0 : ℝ)..b, γ y * Psi σ k φ ν y := by
  obtain ⟨E, hE, h⟩ := KK_bound (k := k) hσ hb
  have hγi : Integrable γ (volume.restrict (Ioc 0 b)) := (hγ.integrableOn_Icc (a := 0) (b := b)).mono_set Ioc_subset_Icc_self
  have hi : Integrable (fun q : (ℝ × ℝ) × ℝ => KK σ k ν q.1 q.2 * γ q.2 * φ q.1.1) (μc.prod (volume.restrict (Ioc 0 b))) := by
    have hm : Integrable (fun q : (ℝ × ℝ) × ℝ => E * mj φ Y q.1 * ‖γ q.2‖) (μc.prod (volume.restrict (Ioc 0 b))) := ((integrable_mj hφ Y).const_mul E).mul_prod hγi.norm
    refine hm.mono' ?_ ?_
    · exact ((continuous_KK ν).mul (hγ.comp continuous_snd)).aestronglyMeasurable.mul (memLp_fst hφ).aestronglyMeasurable.comp_fst
    · have : ∀ᵐ q ∂(μc.prod (volume.restrict (Ioc 0 b))), q.2 ∈ Ioc 0 b := by
        have h1 : ∀ᵐ y ∂volume.restrict (Ioc 0 b), y ∈ Ioc 0 b := ae_restrict_mem measurableSet_Ioc
        exact Measure.quasiMeasurePreserving_snd.ae h1
      filter_upwards [this] with q hq
      calc _ = ‖KK σ k ν q.1 q.2 * φ q.1.1‖ * ‖γ q.2‖ := by rw [norm_mul, norm_mul, norm_mul]; ring
        _ ≤ _ := by gcongr; exact KK_mj hφ0 (h ν q.1 q.2 hν (by rw [abs_of_pos hq.1]; exact hq.2))
  have e1 : ∀ p : ℝ × ℝ, ∫ y in Ioc 0 b, KK σ k ν p y * γ y * φ p.1 = (∫ y in (0 : ℝ)..b, KK σ k ν p y * γ y) * φ p.1 := fun p => by
    rw [intervalIntegral.integral_of_le hb, integral_mul_const]
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall e1), ?_⟩
  simp only [← e1]
  rw [integral_integral_swap hi, intervalIntegral.integral_of_le hb]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Psi]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)

end PrescribedMean.Right
