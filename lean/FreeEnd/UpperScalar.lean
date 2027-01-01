/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4, the upper bound: the scalar modes `cos πkx`, `sin πkx` on `(0, 1)`,
their orthogonality, and the amplitude on the half-line, which is constant outside the long rectangle.
-/
import FreeEnd.Count
import HalfStrip.TrialsSlab

namespace FreeEnd.Upper

open MeasureTheory Set

/-! ### The modes -/

open Classical in
/-- The scalar mode: `cos πkx` if the left end is free, else `sin πkx`. -/
noncomputable def md (l : Prop) (k x : ℝ) : ℝ := if l then Real.cos (Real.pi * k * x) else Real.sin (Real.pi * k * x)

open Classical in
/-- Its derivative. -/
noncomputable def md' (l : Prop) (k x : ℝ) : ℝ :=
  if l then -(Real.pi * k * Real.sin (Real.pi * k * x)) else Real.pi * k * Real.cos (Real.pi * k * x)

theorem hasDerivAt_md (l : Prop) (k x : ℝ) : HasDerivAt (md l k) (md' l k x) x := by
  have h : HasDerivAt (fun x => Real.pi * k * x) (Real.pi * k * 1) x := (hasDerivAt_id x).const_mul _
  unfold md md'
  split_ifs
  · convert h.cos using 1; ring
  · convert h.sin using 1; ring

theorem continuous_md (l : Prop) (k : ℝ) : Continuous (md l k) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_md l k x).continuousAt

theorem continuous_md' (l : Prop) (k : ℝ) : Continuous (md' l k) := by
  unfold md'; split_ifs <;> fun_prop

theorem abs_md_le (l : Prop) (k x : ℝ) : |md l k x| ≤ 1 := by
  unfold md; split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

open Classical in
theorem md_zero (l : Prop) (k : ℝ) : md l k 0 = if l then 1 else 0 := by
  unfold md; split_ifs <;> simp

/-! ### Integrals over the unit interval -/

theorem integral_cos_pi (N : ℤ) : ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * N * x) = if N = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · have hk : Real.pi * (N : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.2 h)
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hk, integral_cos, mul_one, mul_comm Real.pi, Real.sin_int_mul_pi]
    simp

theorem integral_cc {k k' : ℝ} {n N : ℤ} (hn : k - k' = n) (hN : k + k' = N) :
    ∫ x in (0 : ℝ)..1, Real.cos (Real.pi * k * x) * Real.cos (Real.pi * k' * x) = ((if n = 0 then 1 else 0) + if N = 0 then 1 else 0) / 2 := by
  have e : ∀ x, Real.cos (Real.pi * k * x) * Real.cos (Real.pi * k' * x) = 1 / 2 * Real.cos (Real.pi * n * x) + 1 / 2 * Real.cos (Real.pi * N * x) := fun x => by
    rw [← hn, ← hN, show Real.pi * (k - k') * x = Real.pi * k * x - Real.pi * k' * x by ring,
      show Real.pi * (k + k') * x = Real.pi * k * x + Real.pi * k' * x by ring, Real.cos_sub, Real.cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_pi, integral_cos_pi]
  ring

theorem integral_ss {k k' : ℝ} {n N : ℤ} (hn : k - k' = n) (hN : k + k' = N) :
    ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * k * x) * Real.sin (Real.pi * k' * x) = ((if n = 0 then 1 else 0) - if N = 0 then 1 else 0) / 2 := by
  have e : ∀ x, Real.sin (Real.pi * k * x) * Real.sin (Real.pi * k' * x) = 1 / 2 * Real.cos (Real.pi * n * x) - 1 / 2 * Real.cos (Real.pi * N * x) := fun x => by
    rw [← hn, ← hN, show Real.pi * (k - k') * x = Real.pi * k * x - Real.pi * k' * x by ring,
      show Real.pi * (k + k') * x = Real.pi * k * x + Real.pi * k' * x by ring, Real.cos_sub, Real.cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_cos_pi, integral_cos_pi]
  ring

theorem md'_mul (l : Prop) (k k' x : ℝ) : md' l k x * md' l k' x = Real.pi ^ 2 * (k * k') * (md (¬l) k x * md (¬l) k' x) := by
  unfold md md'
  by_cases h : l <;> simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;> ring

theorem orth_md (l : Prop) {k k' : ℝ} (h0 : 0 ≤ k) (h0' : 0 ≤ k') (hne : k ≠ k') {n N : ℤ} (hn : k - k' = n) (hN : k + k' = N) :
    ∫ x in (0 : ℝ)..1, md l k x * md l k' x = 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hne (by simpa [sub_eq_zero] using hn)
  have hN0 : N ≠ 0 := by rintro rfl; simp only [Int.cast_zero] at hN; exact hne (by linarith)
  unfold md
  by_cases h : l
  · simp only [h, ite_true]; rw [integral_cc hn hN]; simp [hn0, hN0]
  · simp only [h, ite_false]; rw [integral_ss hn hN]; simp [hn0, hN0]

theorem orth_md' (l : Prop) {k k' : ℝ} (h0 : 0 ≤ k) (h0' : 0 ≤ k') (hne : k ≠ k') {n N : ℤ} (hn : k - k' = n) (hN : k + k' = N) :
    ∫ x in (0 : ℝ)..1, md' l k x * md' l k' x = 0 := by
  simp only [md'_mul]
  rw [intervalIntegral.integral_const_mul, orth_md _ h0 h0' hne hn hN, mul_zero]

theorem norm_md {l : Prop} {k : ℝ} (hl : ¬l → k ≠ 0) {N : ℤ} (hN : k + k = N) : 1 / 2 ≤ ∫ x in (0 : ℝ)..1, md l k x * md l k x := by
  unfold md
  by_cases h : l
  · simp only [h, ite_true]; rw [integral_cc (n := 0) (by simp) hN]; split_ifs <;> simp_all; norm_num
  · have hN0 : N ≠ 0 := by rintro rfl; simp only [Int.cast_zero] at hN; exact hl h (by linarith)
    simp only [h, ite_false]; rw [integral_ss (n := 0) (by simp) hN]; simp [hN0]

theorem norm_md' {l : Prop} {k : ℝ} {N : ℤ} (hN : k + k = N) :
    ∫ x in (0 : ℝ)..1, md' l k x * md' l k x ≤ (Real.pi * k) ^ 2 * ∫ x in (0 : ℝ)..1, md l k x * md l k x := by
  simp only [md'_mul]
  rw [intervalIntegral.integral_const_mul, show Real.pi ^ 2 * (k * k) = (Real.pi * k) ^ 2 by ring]
  rcases eq_or_ne k 0 with h0 | h0
  · simp [h0]
  have hN0 : N ≠ 0 := by rintro rfl; simp only [Int.cast_zero] at hN; exact h0 (by linarith)
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (sq_nonneg _)
  unfold md
  by_cases h : l <;> simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false] <;>
    rw [integral_cc (n := 0) (by simp) hN, integral_ss (n := 0) (by simp) hN] <;> simp [hN0]

/-! ### Integrals over the angle -/

theorem orth_sin {R R' : ℕ} (h0 : 0 < R) (h : R % 2 = R' % 2) :
    ∫ t in (0 : ℝ)..Real.pi, Real.sin (R / 2 * t) * Real.sin (R' / 2 * t) = if R = R' then Real.pi / 2 else 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (R : ℤ) - R' = 2 * n := ⟨((R : ℤ) - R') / 2, by omega⟩
  obtain ⟨N, hN⟩ : ∃ n : ℤ, (R : ℤ) + R' = 2 * n := ⟨((R : ℤ) + R') / 2, by omega⟩
  have hn' : (R : ℝ) / 2 - R' / 2 = n := by have : (R : ℝ) - R' = 2 * n := by exact_mod_cast hn
                                            linarith
  have hN' : (R : ℝ) / 2 + R' / 2 = N := by have : (R : ℝ) + R' = 2 * N := by exact_mod_cast hN
                                            linarith
  have e : ∀ t : ℝ, Real.sin (R / 2 * t) * Real.sin (R' / 2 * t) = 1 / 2 * Real.cos (n * t) - 1 / 2 * Real.cos (N * t) := fun t => by
    rw [← hn', ← hN', sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, HalfStrip.Trial.integral_cos_int, HalfStrip.Trial.integral_cos_int,
    ite_eq_right (by omega : ¬N = 0)]
  by_cases hR : R = R'
  · rw [ite_eq_left (by omega), ite_eq_left hR]; ring
  · rw [ite_eq_right (by omega), ite_eq_right hR]; ring

theorem orth_cos {R R' : ℕ} (h0 : 0 < R) (h : R % 2 = R' % 2) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos (R / 2 * t) * Real.cos (R' / 2 * t) = if R = R' then Real.pi / 2 else 0 := by
  obtain ⟨N, hN⟩ : ∃ n : ℤ, (R : ℤ) + R' = 2 * n := ⟨((R : ℤ) + R') / 2, by omega⟩
  have hN' : (R : ℝ) / 2 + R' / 2 = N := by have : (R : ℝ) + R' = 2 * N := by exact_mod_cast hN
                                            linarith
  have e : ∀ t : ℝ, Real.cos (R / 2 * t) * Real.cos (R' / 2 * t) = Real.sin (R / 2 * t) * Real.sin (R' / 2 * t) + Real.cos (N * t) := fun t => by
    rw [← hN', add_mul, Real.cos_add]; ring
  simp only [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    orth_sin h0 h, HalfStrip.Trial.integral_cos_int, ite_eq_right (by omega : ¬N = 0), add_zero]

/-! ### The amplitude on the half-line -/

/-- The mode on `[b, T]`, constant outside. -/
noncomputable def amp (l : Prop) (k b T s : ℝ) : ℝ := md l k ((max b (min s T) - b) / (T - b))

/-- The derivative of the amplitude. -/
noncomputable def amp' (l : Prop) (k b T s : ℝ) : ℝ := (Ioc b T).indicator (fun s => md' l k ((s - b) / (T - b)) / (T - b)) s

variable {l : Prop} {k b T : ℝ}

theorem continuous_amp : Continuous (amp l k b T) :=
  (continuous_md l k).comp (((continuous_const.max (continuous_id.min continuous_const)).sub continuous_const).div_const _)

theorem amp_left (hbT : b ≤ T) {s : ℝ} (hs : s ≤ b) : amp l k b T s = md l k 0 := by
  unfold amp; rw [min_eq_left (hs.trans hbT), max_eq_left hs, sub_self, zero_div]

theorem amp_right (hbT : b < T) {s : ℝ} (hs : T ≤ s) : amp l k b T s = md l k 1 := by
  unfold amp; rw [min_eq_right hs, max_eq_right hbT.le, div_self (sub_pos.2 hbT).ne']

theorem amp_mid {s : ℝ} (h1 : b ≤ s) (h2 : s ≤ T) : amp l k b T s = md l k ((s - b) / (T - b)) := by
  unfold amp; rw [min_eq_left h2, max_eq_right h1]

theorem amp_integral (hb : 0 ≤ b) (s : ℝ) :
    IntegrableOn (amp' l k b T) (Ioc 0 s) ∧ amp l k b T s = md l k 0 + ∫ x in Ioc 0 s, amp' l k b T x := by
  have hc : Continuous fun s => md' l k ((s - b) / (T - b)) / (T - b) := ((continuous_md' l k).comp (by fun_prop)).div_const _
  have hd : ∀ x, HasDerivAt (fun s => md l k ((s - b) / (T - b))) (md' l k ((x - b) / (T - b)) / (T - b)) x := fun x => by
    have h := (hasDerivAt_md l k ((x - b) / (T - b))).comp x (((hasDerivAt_id x).sub_const b).div_const (T - b))
    rw [mul_one_div] at h
    exact h
  have hset : Ioc 0 s ∩ Ioc b T = Ioc b (max b (min s T)) := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, le_max_iff, le_min_iff]
    constructor
    · rintro ⟨⟨-, h2⟩, h3, h4⟩; exact ⟨h3, .inr ⟨h2, h4⟩⟩
    · rintro ⟨h3, h | ⟨h2, h4⟩⟩
      · exact absurd h3 (not_lt.2 h)
      · exact ⟨⟨hb.trans_lt h3, h2⟩, h3, h4⟩
  constructor
  · refine IntegrableOn.indicator ?_ measurableSet_Ioc
    exact (hc.intervalIntegrable 0 s).1
  · unfold amp'
    rw [setIntegral_indicator measurableSet_Ioc, hset, ← intervalIntegral.integral_of_le (le_max_left _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _), sub_self, zero_div]
    unfold amp; ring

end FreeEnd.Upper
