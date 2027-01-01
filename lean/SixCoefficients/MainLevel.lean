/-
For the main theorems of "Six Coefficients of One Level" (`waves/six.tex`): a function close to the approximate level of one record has the expansion
of the phase, and the expansion determines its coefficients.
-/
import SixCoefficients.Corrections
import SixCoefficients.Expansion
import PhaseRule.RuleMain

namespace SixCoefficients.MainLevel

open HalfStrip FreeEnd PhaseRule PhaseRule.Rule Set Filter Topology Asymptotics

/-- Uniqueness of the coefficients along any function that tends to zero from the right. -/
theorem coeffs_zero_along {ι : Type*} {l : Filter ι} [l.NeBot] {u : ι → ℝ} (hu : Tendsto u l (𝓝[>] 0)) {N : ℕ} {a : ℕ → ℝ}
    (h : (fun x => ∑ j ∈ Finset.range N, a j * u x ^ (2 * j)) =O[l] fun x => u x ^ (2 * N)) : ∀ j < N, a j = 0 := by
  have hu0 : Tendsto u l (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  have hup : ∀ᶠ x in l, 0 < u x := hu.eventually self_mem_nhdsWithin
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have h1 : (fun x => ∑ i ∈ Finset.range N, a i * u x ^ (2 * i)) = fun x => u x ^ (2 * j) *
        ∑ i ∈ Finset.range (N - j), a (j + i) * u x ^ (2 * i) := by
      ext y
      rw [← Finset.sum_range_add_sum_Ico _ hj.le, Finset.sum_eq_zero (fun i hi => by
        rw [ih i (Finset.mem_range.1 hi) ((Finset.mem_range.1 hi).trans hj), zero_mul]), zero_add, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1] at h
    have h2 : Tendsto (fun x => ∑ i ∈ Finset.range (N - j), a (j + i) * u x ^ (2 * i)) l (𝓝 (a j)) := by
      have h3 : Continuous fun y : ℝ => ∑ i ∈ Finset.range (N - j), a (j + i) * y ^ (2 * i) := by fun_prop
      refine ((h3.tendsto 0).comp hu0).trans_eq ?_
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) (fun i _ hi => by rw [zero_pow (by omega), mul_zero])]
      simp
    have h5 : (fun x => ∑ i ∈ Finset.range (N - j), a (j + i) * u x ^ (2 * i)) =O[l] fun x => u x ^ (2 * (N - j)) := by
      have h6 := (isBigO_refl (fun x => (u x ^ (2 * j))⁻¹) l).mul h
      refine (h6.congr' ?_ ?_) <;> filter_upwards [hup] with y hy
      · rw [inv_mul_cancel_left₀ (pow_ne_zero _ (ne_of_gt hy))]
      · rw [show 2 * N = 2 * j + 2 * (N - j) by omega, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ (ne_of_gt hy))]
    have h7 : Tendsto (fun x => u x ^ (2 * (N - j))) l (𝓝 0) := by
      have h8 := hu0.pow (2 * (N - j))
      rwa [zero_pow (by omega)] at h8
    exact tendsto_nhds_unique h2 (h5.trans_tendsto h7)

variable {m dn : ℕ} {lam : ℤ}

/-- `s` is exponentially close to the approximate level of the record `q`. -/
def Close (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) (s : ℝ → ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ), |s c - approx m dn lam (len c) q| ≤ C * len c ^ N * Real.exp (-len c)

variable {q : ℕ × ℕ} {s : ℝ → ℝ}

/-- The leading term. -/
theorem Close.tendsto (hs : Close m dn lam q s) : Tendsto (fun c => len c * s c) (𝓝[>] 0) (𝓝 (beta m dn lam q)) := by
  obtain ⟨N, C, h⟩ := hs
  have h1 := (tendsto_approx (m := m) (dn := dn) (lam := lam) q).comp len_atTop
  have h2 : Tendsto (fun c => C * (len c ^ (N + 1) * Real.exp (-len c))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1)).comp len_atTop).const_mul C
  have h3 : Tendsto (fun c => len c * s c - len c * approx m dn lam (len c) q) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [h, len_atTop.eventually_gt_atTop 0] with c h4 h5
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg h5.le, Real.norm_eq_abs]
    calc _ ≤ len c * (C * len c ^ N * Real.exp (-len c)) := by gcongr
      _ = _ := by ring
  simpa using h3.add h1

theorem Close.zero (hq : IsRecord dn q) (hs : Close m dn lam q s) : Tendsto s (𝓝[>] 0) (𝓝[>] 0) := by
  have hb := beta_pos (m := m) (lam := lam) hq
  have h1 := hs.tendsto
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h2 := h1.mul (tendsto_inv_atTop_zero.comp len_atTop)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [len_atTop.eventually_gt_atTop 0] with c hc
    simp only [Function.comp]
    field_simp
  · filter_upwards [h1.eventually_const_lt hb, len_atTop.eventually_gt_atTop 0] with c h2 h3
    exact pos_of_mul_pos_right h2 h3.le

/-- `1 / L` is bounded by a multiple of `s`. -/
theorem Close.inv_len (hq : IsRecord dn q) (hs : Close m dn lam q s) : (fun c => (len c)⁻¹) =O[𝓝[>] 0] s := by
  have hb := beta_pos (m := m) (lam := lam) hq
  refine IsBigO.of_bound (2 / beta m dn lam q) ?_
  filter_upwards [hs.tendsto.eventually_const_lt (half_lt_self hb), len_atTop.eventually_gt_atTop 0, (hs.zero hq).eventually self_mem_nhdsWithin] with c h1 h2 h3
  have h3 : 0 < s c := h3
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h3.le, inv_eq_one_div, div_le_iff₀ h2]
  have h4 : 2 / beta m dn lam q * s c * len c = 2 / beta m dn lam q * (len c * s c) := by ring
  rw [h4]
  calc (1 : ℝ) = 2 / beta m dn lam q * (beta m dn lam q / 2) := by field_simp
    _ ≤ _ := by gcongr

/-- `s` is bounded by a multiple of `1 / L`. -/
theorem Close.le_inv_len (hs : Close m dn lam q s) : s =O[𝓝[>] 0] fun c => (len c)⁻¹ := by
  have h1 : (fun c => len c * s c) =O[𝓝[>] 0] fun _ => (1 : ℝ) := hs.tendsto.isBigO_one ℝ
  refine ((isBigO_refl (fun c => (len c)⁻¹) (𝓝[>] 0)).mul h1).congr' ?_ (Eventually.of_forall fun c => mul_one _)
  filter_upwards [len_atTop.eventually_gt_atTop 0] with c hc
  rw [inv_mul_cancel_left₀ hc.ne']

/-- Exponentially small terms are smaller than each power of `s`. -/
theorem Close.exp_small (hq : IsRecord dn q) (hs : Close m dn lam q s) (N n : ℕ) :
    (fun c => len c ^ N * Real.exp (-len c)) =O[𝓝[>] 0] fun c => s c ^ n := by
  refine IsBigO.trans ?_ ((hs.inv_len hq).pow n)
  have h1 : (fun c => len c ^ (N + n) * Real.exp (-len c)) =O[𝓝[>] 0] fun _ => (1 : ℝ) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + n)).comp len_atTop).isBigO_one ℝ
  refine ((isBigO_refl (fun c => (len c)⁻¹ ^ n) (𝓝[>] 0)).mul h1).congr' ?_ (Eventually.of_forall fun c => mul_one _)
  filter_upwards [len_atTop.eventually_gt_atTop 0] with c hc
  rw [pow_add, inv_pow]
  field_simp

/-- The equation of the phase holds for `s` up to exponentially small terms. -/
theorem Close.equation (hq : IsRecord dn q) (hs : Close m dn lam q s) (n : ℕ) :
    (fun c => len c * s c + germ m dn lam q.1 (s c) - beta m dn lam q) =O[𝓝[>] 0] fun c => s c ^ n := by
  have h0 := hs
  obtain ⟨N, C, h⟩ := hs
  obtain ⟨K, U, hU, hK⟩ := ((germ_analytic (m := m) (dn := dn) (lam := lam) q.1).contDiffAt (n := 1)).exists_lipschitzOnWith
  have hz : Tendsto (fun c => approx m dn lam (len c) q) (𝓝[>] 0) (𝓝 0) := by
    have h1 := ((tendsto_approx (m := m) (dn := dn) (lam := lam) q).comp len_atTop).mul (tendsto_inv_atTop_zero.comp len_atTop)
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [len_atTop.eventually_gt_atTop 0] with c hc
    simp only [Function.comp]
    field_simp
  refine IsBigO.trans (IsBigO.of_bound (|C| * (1 + K)) ?_) (h0.exp_small hq (N + 1) n)
  filter_upwards [h, len_atTop.eventually (approx_germ (m := m) (lam := lam) hq), len_atTop.eventually_ge_atTop 1, hz.eventually hU,
    ((h0.zero hq).mono_right nhdsWithin_le_nhds).eventually hU] with c h1 h2 h3 h4 h5
  have h6 := hK.dist_le_mul _ h5 _ h4
  rw [Real.dist_eq, Real.dist_eq] at h6
  set y := approx m dn lam (len c) q
  set T := len c ^ N * Real.exp (-len c) with hT
  have hT0 : 0 ≤ T := by positivity
  have h7 : |s c - y| ≤ |C| * T := h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self C) hT0)
  have h8 : 0 ≤ (K : ℝ) := K.2
  rw [← h2, show len c * s c + germ m dn lam q.1 (s c) - (len c * y + germ m dn lam q.1 y) = len c * (s c - y) + (germ m dn lam q.1 (s c) - germ m dn lam q.1 y) by ring,
    Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), pow_succ]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by linarith : 0 < len c)]
  calc _ ≤ len c * (|C| * T) + K * (|C| * T) := by gcongr; exact h6.trans (by gcongr)
    _ ≤ len c * (|C| * T) + K * (len c * (|C| * T)) := by
        have : |C| * T ≤ len c * (|C| * T) := le_mul_of_one_le_left (by positivity) h3
        gcongr
    _ = _ := by rw [hT]; ring

/-- The expansion of the effective length in the level. -/
theorem Close.expansion (hpar : (lam - dn) % 2 = 0) (hq : IsRecord dn q) (hs : Close m dn lam q s) (N : ℕ) :
    (fun c => beta m dn lam q / s c - len c - ∑ h ∈ Finset.range N, coeffD m dn lam q.1 h * s c ^ (2 * h)) =O[𝓝[>] 0] fun c => s c ^ (2 * N) := by
  have h1 := (phase_expansion (m := m) (lam := lam) hpar hq.1 hq.2 N).comp_tendsto (hs.zero hq)
  have h2 := (isBigO_refl (fun c => (s c)⁻¹) (𝓝[>] 0)).mul (hs.equation hq (2 * N + 1))
  have hp : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < s c := (hs.zero hq).eventually self_mem_nhdsWithin
  have h3 : (fun c => (s c)⁻¹ * (len c * s c + germ m dn lam q.1 (s c) - beta m dn lam q)) =O[𝓝[>] 0] fun c => s c ^ (2 * N) := by
    refine h2.congr' EventuallyEq.rfl ?_
    filter_upwards [hp] with c hc
    rw [pow_succ]
    field_simp
  refine (h1.sub h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [hp] with c hc
  simp only [Function.comp, germ]
  field_simp
  ring

/-- The coefficients of an expansion along `s` are those of the phase. -/
theorem Close.coeffs (hpar : (lam - dn) % 2 = 0) (hq : IsRecord dn q) (hs : Close m dn lam q s) {a : ℝ} {d : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (h : (fun c => a / s c - len c - ∑ h ∈ Finset.range N, d h * s c ^ (2 * h)) =O[𝓝[>] 0] fun c => s c ^ (2 * N)) :
    a = beta m dn lam q ∧ ∀ j < N, d j = coeffD m dn lam q.1 j := by
  have hp : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < s c := (hs.zero hq).eventually self_mem_nhdsWithin
  have hs0 := (hs.zero hq).mono_right nhdsWithin_le_nhds
  have hab : a = beta m dn lam q := by
    have h1 : Tendsto (fun c => s c * (a / s c - len c - ∑ h ∈ Finset.range N, d h * s c ^ (2 * h))) (𝓝[>] 0) (𝓝 (0 * 0)) := by
      refine hs0.mul (h.trans_tendsto ?_)
      simpa [hN.ne'] using hs0.pow (2 * N)
    have h2 : Tendsto (fun c => s c * ∑ h ∈ Finset.range N, d h * s c ^ (2 * h)) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Continuous fun y : ℝ => y * ∑ h ∈ Finset.range N, d h * y ^ (2 * h) := by fun_prop
      exact ((h3.tendsto 0).comp hs0).trans_eq (by simp)
    have h4 := (h1.add h2).add hs.tendsto
    rw [zero_mul, zero_add, zero_add] at h4
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h4
    filter_upwards [hp] with c hc
    field_simp
    ring
  refine ⟨hab, fun j hj => ?_⟩
  subst hab
  refine sub_eq_zero.1 (coeffs_zero_along (N := N) (a := fun j => d j - coeffD m dn lam q.1 j) (hs.zero hq) ?_ j hj)
  refine ((hs.expansion hpar hq N).sub h).congr_left fun c => ?_
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

end SixCoefficients.MainLevel
