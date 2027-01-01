/-
"Two Reflections at Fixed Common Spin", the high end: functions of `p` and `t` that are `O(exp (-w t))` with `n` derivatives in `t`, uniformly in `0 < p ≤ 1`
(`CAP.md`, Section 4).
-/
import TwoReflections.RightOde

namespace TwoReflections.Right.Ode

open Complex Set Filter Topology

/-- `f p t = O(exp (-w t))` for `t ≥ 1`, uniformly in `p`, together with `n` derivatives. -/
def Cl (w : ℝ) : ℕ → (ℝ → ℝ → ℂ) → Prop
  | 0, f => ∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖f p t‖ ≤ K * Real.exp (-(w * t))
  | n + 1, f => (∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖f p t‖ ≤ K * Real.exp (-(w * t))) ∧
      ∃ f', (∀ p ∈ Ioc (0 : ℝ) 1, ∀ t > 0, HasDerivAt (f p) (f' p t) t) ∧ Cl w n f'

variable {w v : ℝ} {n : ℕ} {f g : ℝ → ℝ → ℂ}

theorem Cl.bound (h : Cl w n f) : ∃ K, 0 ≤ K ∧ ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖f p t‖ ≤ K * Real.exp (-(w * t)) := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖f p t‖ ≤ K * Real.exp (-(w * t)) := by
    cases n with
    | zero => exact h
    | succ n => exact h.1
  exact ⟨|K|, abs_nonneg _, fun p hp t ht => (hK p hp t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)⟩

theorem Cl.pred : ∀ {n : ℕ} {f : ℝ → ℝ → ℂ}, Cl w (n + 1) f → Cl w n f
  | 0, _, h => h.1
  | _ + 1, _, ⟨h1, f', h2, h3⟩ => ⟨h1, f', h2, h3.pred⟩

theorem Cl.add : ∀ {n : ℕ} {f g : ℝ → ℝ → ℂ}, Cl w n f → Cl w n g → Cl w n fun p t => f p t + g p t := by
  have b : ∀ {f g : ℝ → ℝ → ℂ} {m : ℕ}, Cl w m f → Cl w m g → ∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖f p t + g p t‖ ≤ K * Real.exp (-(w * t)) := fun hf hg => by
    obtain ⟨K, -, h⟩ := hf.bound
    obtain ⟨L, -, h'⟩ := hg.bound
    exact ⟨K + L, fun p hp t ht => (norm_add_le _ _).trans ((add_le_add (h p hp t ht) (h' p hp t ht)).trans_eq (by ring))⟩
  intro n
  induction n with
  | zero => exact fun hf hg => b hf hg
  | succ n ih =>
    intro f g hf hg
    refine ⟨b hf hg, ?_⟩
    obtain ⟨-, f', h1, h2⟩ := hf
    obtain ⟨-, g', h3, h4⟩ := hg
    exact ⟨fun p t => f' p t + g' p t, fun p hp t ht => (h1 p hp t ht).fun_add (h3 p hp t ht), ih h2 h4⟩

theorem Cl.mul : ∀ {n : ℕ} {f g : ℝ → ℝ → ℂ}, Cl w n f → Cl v n g → Cl (w + v) n fun p t => f p t * g p t := by
  have b : ∀ {f g : ℝ → ℝ → ℂ} {m : ℕ}, Cl w m f → Cl v m g → ∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖f p t * g p t‖ ≤ K * Real.exp (-((w + v) * t)) := fun hf hg => by
    obtain ⟨K, hK, h⟩ := hf.bound
    obtain ⟨L, -, h'⟩ := hg.bound
    refine ⟨K * L, fun p hp t ht => ?_⟩
    rw [norm_mul]
    refine (mul_le_mul (h p hp t ht) (h' p hp t ht) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [show -((w + v) * t) = -(w * t) + -(v * t) by ring, Real.exp_add]; ring
  intro n
  induction n with
  | zero => exact fun hf hg => b hf hg
  | succ n ih =>
    intro f g hf hg
    refine ⟨b hf hg, ?_⟩
    have hf0 := hf.pred
    have hg0 := hg.pred
    obtain ⟨-, f', h1, h2⟩ := hf
    obtain ⟨-, g', h3, h4⟩ := hg
    exact ⟨fun p t => f' p t * g p t + f p t * g' p t, fun p hp t ht => (h1 p hp t ht).fun_mul (h3 p hp t ht), (ih h2 hg0).add (ih hf0 h4)⟩

theorem Cl.weak (hv : v ≤ w) : ∀ {n : ℕ} {f : ℝ → ℝ → ℂ}, Cl w n f → Cl v n f := by
  have b : ∀ {f : ℝ → ℝ → ℂ} {m : ℕ}, Cl w m f → ∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖f p t‖ ≤ K * Real.exp (-(v * t)) := fun hf => by
    obtain ⟨K, hK, h⟩ := hf.bound
    refine ⟨K, fun p hp t ht => (h p hp t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)⟩
    have := mul_le_mul_of_nonneg_right hv (show 0 ≤ t by linarith)
    linarith
  intro n
  induction n with
  | zero => exact fun hf => b hf
  | succ n ih =>
    intro f hf
    refine ⟨b hf, ?_⟩
    obtain ⟨-, f', h1, h2⟩ := hf
    exact ⟨f', h1, ih h2⟩

/-- A bounded number that depends on `p` only. -/
theorem cl_const {c : ℝ → ℂ} {K : ℝ} (hc : ∀ p ∈ Ioc (0 : ℝ) 1, ‖c p‖ ≤ K) : ∀ n, Cl 0 n fun p _ => c p := by
  intro n
  induction n generalizing c K with
  | zero => exact ⟨K, fun p hp t _ => by simpa using hc p hp⟩
  | succ n ih => exact ⟨⟨K, fun p hp t _ => by simpa using hc p hp⟩, fun _ _ => 0, fun p _ t _ => hasDerivAt_const t (c p), ih (c := fun _ => 0) (K := 0) (by simp)⟩

theorem cl_num (c : ℂ) (n : ℕ) : Cl 0 n fun _ _ => c := cl_const (c := fun _ => c) (fun _ _ => le_rfl) n

theorem cl_zero (w : ℝ) (n : ℕ) : Cl w n fun _ _ => 0 := by
  induction n with
  | zero => exact ⟨0, fun p _ t _ => by simp⟩
  | succ n ih => exact ⟨⟨0, fun p _ t _ => by simp⟩, fun _ _ => 0, fun p _ t _ => hasDerivAt_const t 0, ih⟩

theorem Cl.const_mul {c : ℝ → ℂ} {K : ℝ} (hc : ∀ p ∈ Ioc (0 : ℝ) 1, ‖c p‖ ≤ K) (h : Cl w n f) : Cl w n fun p t => c p * f p t := by
  have := (cl_const hc n).mul h; rwa [zero_add] at this

theorem Cl.num_mul (c : ℂ) (h : Cl w n f) : Cl w n fun p t => c * f p t := h.const_mul (c := fun _ => c) (fun _ _ => le_rfl)

theorem Cl.neg (h : Cl w n f) : Cl w n fun p t => -f p t := by simpa using h.num_mul (-1)
theorem Cl.sub (h : Cl w n f) (h' : Cl w n g) : Cl w n fun p t => f p t - g p t := by simpa only [sub_eq_add_neg] using h.add h'.neg

/-- The derivative of a function with `n + 1` derivatives. -/
theorem Cl.der {f' : ℝ → ℝ → ℂ} (h : Cl w (n + 1) f) (hd : ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t > 0, HasDerivAt (f p) (f' p t) t) : Cl w n f' := by
  have e : ∀ (n : ℕ) (g g' : ℝ → ℝ → ℂ), (∀ p ∈ Ioc (0 : ℝ) 1, ∀ t > 0, g p t = g' p t) → Cl w n g → Cl w n g' := fun n => by
    have b : ∀ (m : ℕ) (g g' : ℝ → ℝ → ℂ), (∀ p ∈ Ioc (0 : ℝ) 1, ∀ t > 0, g p t = g' p t) → Cl w m g → ∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖g' p t‖ ≤ K * Real.exp (-(w * t)) :=
      fun m g g' h hg => by
        obtain ⟨K, -, hK⟩ := hg.bound
        exact ⟨K, fun p hp t ht => by rw [← h p hp t (by linarith)]; exact hK p hp t ht⟩
    cases n with
    | zero => exact fun g g' h hg => b 0 g g' h hg
    | succ n =>
      intro g g' h hg
      refine ⟨b _ g g' h hg, ?_⟩
      obtain ⟨-, f', h1, h2⟩ := hg
      refine ⟨f', fun p hp t ht => (h1 p hp t ht).congr_of_eventuallyEq ?_, h2⟩
      filter_upwards [Ioi_mem_nhds ht] with s hs using (h p hp s hs).symm
  obtain ⟨-, f'', h1, h2⟩ := h
  exact e n f'' f' (fun p hp t ht => (h1 p hp t ht).unique (hd p hp t ht)) h2

theorem Cl.congr {f g : ℝ → ℝ → ℂ} (h : Cl w n f) (e : ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t > 0, f p t = g p t) : Cl w n g := by
  have b : ∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖g p t‖ ≤ K * Real.exp (-(w * t)) := by
    obtain ⟨K, -, hK⟩ := h.bound
    exact ⟨K, fun p hp t ht => by rw [← e p hp t (by linarith)]; exact hK p hp t ht⟩
  cases n with
  | zero => exact b
  | succ n =>
    obtain ⟨-, f', h1, h2⟩ := h
    refine ⟨b, f', fun p hp t ht => (h1 p hp t ht).congr_of_eventuallyEq ?_, h2⟩
    filter_upwards [Ioi_mem_nhds ht] with s hs using (e p hp s hs).symm

/-- The two waves. -/
theorem cl_wave (e : ℝ) (he : |e| ≤ 1) (n : ℕ) : Cl 0 n fun p t => cexp (e * (I * p * t)) := by
  have nr : ∀ p t : ℝ, ‖cexp (e * (I * p * t))‖ = 1 := fun p t => by
    rw [show (e * (I * p * t) : ℂ) = ((e * (p * t) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  induction n with
  | zero => exact ⟨1, fun p _ t _ => by rw [nr]; simp⟩
  | succ n ih =>
    refine ⟨⟨1, fun p _ t _ => by rw [nr]; simp⟩, fun p t => (e * (I * p)) * cexp (e * (I * p * t)), fun p _ t _ => ?_, ih.const_mul (c := fun p => e * (I * p)) (K := 1) fun p hp => ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ => (e * (I * p * t) : ℂ)) (e * (I * p)) t := by simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (I * p : ℂ)).const_mul (e : ℂ)
      exact h1.cexp.congr_deriv (mul_comm _ _)
    · rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp.1]
      exact (mul_le_mul he hp.2 hp.1.le zero_le_one).trans_eq (one_mul 1)

theorem hasDerivAt_tanh' {t : ℝ} (ht : 0 < t) : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t ∧ HasDerivAt (fun t => (Real.tanh t)⁻¹) (1 - (Real.tanh t)⁻¹ ^ 2) t ∧
    HasDerivAt (fun t => (Real.sinh t)⁻¹) (-(Real.tanh t)⁻¹ * (Real.sinh t)⁻¹) t := by
  have hs := Real.sinh_pos_iff.2 ht
  have hc := Real.cosh_pos t
  have h2 := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) hc.ne'
  rw [show (fun y => Real.sinh y / Real.cosh y) = Real.tanh from funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm] at h2
  have h0 : Real.tanh t ≠ 0 := by rw [Real.tanh_eq_sinh_div_cosh]; positivity
  have h3 : HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
    refine h2.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  refine ⟨h3, (h3.fun_inv h0).congr_deriv (by field_simp; ring), ((Real.hasDerivAt_sinh t).fun_inv hs.ne').congr_deriv ?_⟩
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp

theorem exp_half {t : ℝ} (ht : 1 ≤ t) : Real.exp (-t) ≤ Real.exp (-(1 / 2 * t)) := Real.exp_le_exp.2 (by linarith)

/-- `tanh t - 1`, `coth t - 1` and `1 / sinh t`. -/
theorem cl_hyp (n : ℕ) : Cl (1 / 2) n (fun _ t => (Real.tanh t : ℂ) - 1) ∧ Cl (1 / 2) n (fun _ t => ((Real.tanh t)⁻¹ : ℝ) - (1 : ℂ)) ∧
    Cl (1 / 2) n (fun _ t => ((Real.sinh t)⁻¹ : ℝ)) := by
  have b1 : ∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖(Real.tanh t : ℂ) - 1‖ ≤ K * Real.exp (-(1 / 2 * t)) := ⟨1, fun p _ t ht => by
    rw [one_mul, show (Real.tanh t : ℂ) - 1 = ((Real.tanh t - 1 : ℝ) : ℂ) by push_cast; ring, norm_real]; exact (tanh_est ht).2.1.trans (exp_half ht)⟩
  have b2 : ∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖((Real.tanh t)⁻¹ : ℝ) - (1 : ℂ)‖ ≤ K * Real.exp (-(1 / 2 * t)) := ⟨1, fun p _ t ht => by
    rw [one_mul, show ((Real.tanh t)⁻¹ : ℝ) - (1 : ℂ) = (((Real.tanh t)⁻¹ - 1 : ℝ) : ℂ) by push_cast; ring, norm_real]; exact (tanh_est ht).2.2.1.trans (exp_half ht)⟩
  have b3 : ∃ K, ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖(((Real.sinh t)⁻¹ : ℝ) : ℂ)‖ ≤ K * Real.exp (-(1 / 2 * t)) := ⟨4, fun p _ t ht => by
    have := tanh_est ht
    rw [norm_real, Real.norm_of_nonneg this.2.2.2.1.le]; have := exp_half ht; linarith [this, (tanh_est ht).2.2.2.2]⟩
  induction n with
  | zero => exact ⟨b1, b2, b3⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    have wk : ∀ {f : ℝ → ℝ → ℂ}, Cl (1 / 2) n f → Cl 0 n f := fun h => h.weak (by norm_num)
    refine ⟨⟨b1, _, fun p _ t ht => (hasDerivAt_tanh' ht).1.ofReal_comp.sub_const 1, ?_⟩, ⟨b2, _, fun p _ t ht => (hasDerivAt_tanh' ht).2.1.ofReal_comp.sub_const 1, ?_⟩,
      ⟨b3, _, fun p _ t ht => (hasDerivAt_tanh' ht).2.2.ofReal_comp, ?_⟩⟩
    · have := i1.mul ((wk i1).add (cl_num 2 n)); rw [add_zero] at this
      exact this.neg.congr fun p _ t _ => by push_cast; ring
    · have := i2.mul ((wk i2).add (cl_num 2 n)); rw [add_zero] at this
      exact this.neg.congr fun p _ t _ => by push_cast; ring
    · have := i3.mul ((wk i2).add (cl_num 1 n)); rw [add_zero] at this
      exact this.neg.congr fun p _ t _ => by push_cast; ring

end TwoReflections.Right.Ode
