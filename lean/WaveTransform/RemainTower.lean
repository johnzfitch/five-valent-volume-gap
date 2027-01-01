/-
Theorem 8.1, right end, part 1: the solutions `P l g = (-σu/2)^l g(x) - ∫_0^x T(1, 0, l)(u, v, x - y) g(y) dy` for all `l` at once. `∂_v P l g = P (l+1) g + (σu/2) P l g`, and
`P (l+1) g + (σu/2) P l g = (v P l (pr g) + l P (l-1) (pr g)) / 4`. Hence the primitives of `g` are bounded by the functions `P l g` with large `l`, uniformly as `u → 0`.
-/
import WaveTransform.RemainEnd
import PrescribedMean.RightInterior

namespace WaveTransform.RTow

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right

noncomputable def P (σ : ℝ) (l : ℕ) (g : ℝ → ℝ) (u x v : ℝ) : ℝ := (-σ * u / 2) ^ l * g x - ∫ y in (0 : ℝ)..x, TT σ 1 0 l u v (x - y) * g y

noncomputable def Q (σ : ℝ) (l : ℕ) (g : ℝ → ℝ) (u x v : ℝ) : ℝ := P σ (l + 1) g u x v + σ * u / 2 * P σ l g u x v

variable {σ : ℝ} {g : ℝ → ℝ}

theorem ker (σ : ℝ) (ν : ℤ) (j l : ℕ) (u v x : ℝ) : Continuous fun y => TT σ ν j l u v (x - y) := (continuous_TT l ν j).comp (by fun_prop : Continuous fun y : ℝ => (u, v, x - y))

theorem ii (hg : Continuous g) (ν : ℤ) (j l : ℕ) (u v x : ℝ) : IntervalIntegrable (fun y => TT σ ν j l u v (x - y) * g y) volume 0 x := ((ker σ ν j l u v x).mul hg).intervalIntegrable _ _

/-- The derivative in `v`. -/
theorem P_v (hg : Continuous g) (l : ℕ) (u x v : ℝ) : HasDerivAt (P σ l g u x) (Q σ l g u x v) v := by
  have h1 := leib (K := fun v y => TT σ 1 0 l u v (x - y) * g y) (K' := fun v y => (TT σ 1 0 (l + 1) u v (x - y) + σ * (u / 2) * TT σ 1 0 l u v (x - y)) * g y)
    (((continuous_TT l 1 0).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (u, p.1, x - p.2))).mul (hg.comp continuous_snd))
    ((((continuous_TT (l + 1) 1 0).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (u, p.1, x - p.2))).add (((continuous_TT l 1 0).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (u, p.1, x - p.2))).const_mul (σ * (u / 2)))).mul (hg.comp continuous_snd))
    (fun s y => (TT_v l 1 0 u s (x - y)).mul_const (g y)) (hasDerivAt_const v x) 0
  refine (h1.const_sub ((-σ * u / 2) ^ l * g x)).congr_deriv ?_
  have e : ∫ y in (0 : ℝ)..x, (TT σ 1 0 (l + 1) u v (x - y) + σ * (u / 2) * TT σ 1 0 l u v (x - y)) * g y =
      (∫ y in (0 : ℝ)..x, TT σ 1 0 (l + 1) u v (x - y) * g y) + σ * (u / 2) * ∫ y in (0 : ℝ)..x, TT σ 1 0 l u v (x - y) * g y := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (ii hg _ _ _ _ _ _) ((ii hg _ _ _ _ _ _).const_mul _)]
    exact intervalIntegral.integral_congr fun y _ => by ring
  rw [e, Q, P, P, pow_succ]; ring

/-- `Q` with the kernel `T(0, 1, l)`. -/
theorem Q_eq (hg : Continuous g) (l : ℕ) (u x v : ℝ) : Q σ l g u x v = 1 / 4 * ∫ y in (0 : ℝ)..x, TT σ 0 1 l u v (x - y) * g y := by
  have e : ∫ y in (0 : ℝ)..x, TT σ 1 0 (l + 1) u v (x - y) * g y = -(1 / 4) * (∫ y in (0 : ℝ)..x, TT σ 0 1 l u v (x - y) * g y) + -(σ * (u / 2)) * ∫ y in (0 : ℝ)..x, TT σ 1 0 l u v (x - y) * g y := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((ii hg _ _ _ _ _ _).const_mul _) ((ii hg _ _ _ _ _ _).const_mul _)]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [TT_succ, sub_self, zero_add, Nat.cast_zero, zero_mul, zero_sub]; ring
  rw [Q, P, P, e, pow_succ]; ring

theorem P_pr (hg : Continuous g) (l : ℕ) (u x v : ℝ) : P σ l (pr 0 g) u x v = ∫ y in (0 : ℝ)..x, TT σ 0 0 l u v (x - y) * g y := by
  have h1 : ∀ y, HasDerivAt (fun y => TT σ 0 0 l u v (x - y)) (TT σ 1 0 l u v (x - y)) y := fun y => by
    have := (TT_xi (σ := σ) l 0 0 u v (x - y)).comp y ((hasDerivAt_id y).const_sub x)
    exact this.congr_deriv (by simp)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y _ => h1 y) (fun y _ => pr_deriv (e := 0) hg y) ((ker σ 1 0 l u v x).intervalIntegrable _ _) (hg.intervalIntegrable _ _), sub_self, TT_diag, P]
  have : pr 0 g 0 = 0 := by simp [pr]
  rw [this, mul_zero, sub_zero]

/-- The relation between `g` and its primitive. -/
theorem rel (hg : Continuous g) (l : ℕ) (u x v : ℝ) : Q σ l g u x v = 1 / 4 * (v * P σ l (pr 0 g) u x v + l * P σ (l - 1) (pr 0 g) u x v) := by
  rw [Q_eq hg, P_pr hg, P_pr hg, ← intervalIntegral.integral_const_mul v, ← intervalIntegral.integral_const_mul (l : ℝ), ← intervalIntegral.integral_add ((ii hg _ _ _ _ _ _).const_mul _) ((ii hg _ _ _ _ _ _).const_mul _)]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [TT_mul (σ := σ) l 0 0]; ring

theorem P_cont (hg : Continuous g) (l : ℕ) (u x : ℝ) : Continuous (P σ l g u x) := continuous_iff_continuousAt.2 fun v => (P_v hg l u x v).continuousAt

theorem Q_cont (hg : Continuous g) (l : ℕ) (u x : ℝ) : Continuous (Q σ l g u x) := (P_cont hg _ u x).add ((P_cont hg _ u x).const_mul _)

/-- The Hardy step. -/
theorem hardy (hσ : |σ| = 1) (hg : Continuous g) (l : ℕ) {u x S : ℝ} (hu : 0 ≤ u) (h : ∀ w, |w| ≤ 1 → |P σ (l + 2) g u x w| ≤ S ∧ |P σ (l + 1) g u x w| ≤ S) :
    ∀ v, |v| ≤ 1 → |P σ l (pr 0 g) u x v| ≤ 4 * (1 + u) * Real.exp u * S := by
  have hS : 0 ≤ S := (abs_nonneg _).trans (h 0 (by simp)).1
  set β := σ * u / 2 with hβ
  have hb : |β| = u / 2 := by rw [hβ, abs_div, abs_mul, hσ, one_mul, abs_of_nonneg hu, abs_two]
  set B := Q σ (l + 1) g u x
  have hB : ∀ w, |w| ≤ 1 → |B w| ≤ (1 + u) * S := fun w hw => by
    obtain ⟨h1, h2⟩ := h w hw
    calc |B w| ≤ |P σ (l + 2) g u x w| + |β| * |P σ (l + 1) g u x w| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ S + u / 2 * S := by rw [hb]; gcongr
      _ ≤ _ := by nlinarith
  have hr : ∀ w, B w = 1 / 4 * (w * P σ (l + 1) (pr 0 g) u x w + (l + 1 : ℝ) * P σ l (pr 0 g) u x w) := fun w => by
    have := rel (σ := σ) hg (l + 1) u x w; rw [Nat.add_sub_cancel] at this; push_cast at this; exact this
  have hp := continuous_pr (e := 0) hg
  let f : ℝ → ℝ := fun v => v ^ (l + 1) * Real.exp (-(β * v)) * P σ l (pr 0 g) u x v
  have hf : ∀ v, HasDerivAt f (4 * v ^ l * Real.exp (-(β * v)) * B v) v := fun v => by
    have h1 := ((hasDerivAt_pow (l + 1) v).mul (((hasDerivAt_id v).const_mul β).neg.exp)).mul (P_v (σ := σ) hp l u x v)
    refine h1.congr_deriv ?_
    rw [hr v, Q, Nat.add_sub_cancel, pow_succ]; push_cast; simp only [id, Pi.mul_apply, Pi.neg_apply]; ring
  intro v hv
  have e1 : ∀ w, |w| ≤ 1 → Real.exp (-(β * w)) ≤ Real.exp (u / 2) := fun w hw => Real.exp_le_exp.2 (by
    have : |β * w| ≤ u / 2 := by rw [abs_mul, hb]; exact mul_le_of_le_one_right (by positivity) hw
    linarith [neg_abs_le (β * w)])
  by_cases hv0 : v = 0
  · have h1 := hr v
    have h2 := hB v hv
    rw [hv0] at h1 h2 ⊢
    have h3 : P σ l (pr 0 g) u x 0 = 4 * B 0 / (l + 1) := by field_simp; linarith
    rw [h3, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l + 1), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    refine (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])).trans ?_
    have := Real.one_le_exp hu
    calc 4 * |B 0| ≤ 4 * ((1 + u) * S) := by gcongr
      _ ≤ 4 * ((1 + u) * S) * Real.exp u := le_mul_of_one_le_right (by positivity) this
      _ = _ := by ring
  · have hc : Continuous fun v => 4 * v ^ l * Real.exp (-(β * v)) * B v := by have := Q_cont (σ := σ) hg (l + 1) u x; fun_prop
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hf y) (hc.intervalIntegrable 0 v)
    have f0 : f 0 = 0 := by simp [f]
    rw [f0, sub_zero] at h1
    have h2 : |f v| ≤ 4 * |v| ^ l * Real.exp (u / 2) * ((1 + u) * S) * |v| := by
      rw [← h1, ← Real.norm_eq_abs]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := v) (f := fun v => 4 * v ^ l * Real.exp (-(β * v)) * B v) (C := 4 * |v| ^ l * Real.exp (u / 2) * ((1 + u) * S)) fun w hw => by
        have hw1 : |w| ≤ |v| := by have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hw); simpa using this
        have hw2 := hw1.trans hv
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), Real.abs_exp]
        have := e1 w hw2; have := hB w hw2
        gcongr
      rwa [sub_zero] at this
    have hv1 : 0 < |v| := abs_pos.2 hv0
    have h3 : |P σ l (pr 0 g) u x v| = |f v| / (|v| ^ (l + 1) * Real.exp (-(β * v))) := by
      rw [eq_div_iff (by positivity)]; simp only [f]; rw [abs_mul, abs_mul, abs_pow, Real.abs_exp]; ring
    have h4 : Real.exp (-(u / 2)) ≤ Real.exp (-(β * v)) := Real.exp_le_exp.2 (by
      have : |β * v| ≤ u / 2 := by rw [abs_mul, hb]; exact mul_le_of_le_one_right (by positivity) hv
      linarith [le_abs_self (β * v)])
    rw [h3, div_le_iff₀ (by positivity)]
    refine h2.trans ?_
    calc _ = 4 * (1 + u) * Real.exp u * S * (|v| ^ (l + 1) * Real.exp (-(u / 2))) := by
          rw [show Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) by rw [← Real.exp_add]; congr 1; ring, Real.exp_neg, pow_succ]; field_simp
      _ ≤ _ := by gcongr

theorem hardyM (hσ : |σ| = 1) (M : ℕ) : ∀ (l : ℕ) {g : ℝ → ℝ}, Continuous g → ∀ {u x S : ℝ}, 0 ≤ u → (∀ i, l + M ≤ i → i ≤ l + 2 * M → ∀ w, |w| ≤ 1 → |P σ i g u x w| ≤ S) →
    ∀ v, |v| ≤ 1 → |P σ l ((pr 0)^[M] g) u x v| ≤ (4 * (1 + u) * Real.exp u) ^ M * S := by
  induction M with
  | zero => intro l g _ u x S _ h v hv; simpa using h l le_rfl le_rfl v hv
  | succ M ih =>
    intro l g hg u x S hu h v hv
    rw [Function.iterate_succ_apply', pow_succ']
    refine (hardy hσ (continuous_prM hg M) l hu (S := (4 * (1 + u) * Real.exp u) ^ M * S) (fun w hw => ⟨?_, ?_⟩) v hv).trans (le_of_eq (by ring))
    · exact ih (l + 2) hg hu (fun i h1 h2 => h i (by omega) (by omega)) w hw
    · exact ih (l + 1) hg hu (fun i h1 h2 => h i (by omega) (by omega)) w hw

/-- One level down, for `u` away from zero. -/
theorem down (hσ : |σ| = 1) {b : ℝ} (hb : 0 < b) (l : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (i : ℕ) {g : ℝ → ℝ}, Continuous g → ∀ {u x v S : ℝ}, b ≤ u → |v| ≤ 1 → 0 ≤ S →
    (∀ l' i', l' + i' = l + i + 1 → |P σ l' ((pr 0)^[i'] g) u x v| ≤ S) → |P σ l ((pr 0)^[i] g) u x v| ≤ C * S := by
  induction l with
  | zero =>
    refine ⟨2 / b * 2, by positivity, fun i g hg u x v S hu hv hS h => ?_⟩
    have hr := rel (σ := σ) (continuous_prM (e := 0) hg i) 0 u x v
    rw [← Function.iterate_succ_apply' (pr 0), Q] at hr
    have h1 := h 1 i (by omega); have h2 := h 0 (i + 1) (by omega)
    have hb' : |σ * u / 2 * P σ 0 ((pr 0)^[i] g) u x v| = u / 2 * |P σ 0 ((pr 0)^[i] g) u x v| := by rw [abs_mul, abs_div, abs_mul, hσ, one_mul, abs_of_nonneg (hb.le.trans hu), abs_two]
    have h3 : |σ * u / 2 * P σ 0 ((pr 0)^[i] g) u x v| ≤ 2 * S := by
      rw [show σ * u / 2 * P σ 0 ((pr 0)^[i] g) u x v = 1 / 4 * (v * P σ 0 ((pr 0)^[i + 1] g) u x v) - P σ 1 ((pr 0)^[i] g) u x v by push_cast at hr; linarith]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have : |v| * |P σ 0 ((pr 0)^[i + 1] g) u x v| ≤ 1 * S := mul_le_mul hv h2 (abs_nonneg _) zero_le_one
      linarith
    rw [hb'] at h3
    rw [show 2 / b * 2 * S = 2 * S * 2 / b by ring, le_div_iff₀ hb]
    have := mul_le_mul_of_nonneg_right hu (abs_nonneg (P σ 0 ((pr 0)^[i] g) u x v)); linarith
  | succ l ih =>
    obtain ⟨C, hC, hc⟩ := ih
    refine ⟨2 / b * (2 + (l + 1) * C), by positivity, fun i g hg u x v S hu hv hS h => ?_⟩
    have hr := rel (σ := σ) (continuous_prM (e := 0) hg i) (l + 1) u x v
    rw [← Function.iterate_succ_apply' (pr 0), Q, Nat.add_sub_cancel] at hr
    have h1 := h (l + 2) i (by omega); have h2 := h (l + 1) (i + 1) (by omega)
    have h4 := hc (i + 1) hg hu hv hS fun l' i' hl => h l' i' (by omega)
    have hb' : |σ * u / 2 * P σ (l + 1) ((pr 0)^[i] g) u x v| = u / 2 * |P σ (l + 1) ((pr 0)^[i] g) u x v| := by rw [abs_mul, abs_div, abs_mul, hσ, one_mul, abs_of_nonneg (hb.le.trans hu), abs_two]
    have h3 : |σ * u / 2 * P σ (l + 1) ((pr 0)^[i] g) u x v| ≤ (2 + (l + 1) * C) * S := by
      rw [show σ * u / 2 * P σ (l + 1) ((pr 0)^[i] g) u x v = 1 / 4 * (v * P σ (l + 1) ((pr 0)^[i + 1] g) u x v) + 1 / 4 * ((l + 1) * P σ l ((pr 0)^[i + 1] g) u x v) - P σ (l + 2) ((pr 0)^[i] g) u x v by
        push_cast at hr; linarith]
      refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1)]
      have h5 : |v| * |P σ (l + 1) ((pr 0)^[i + 1] g) u x v| ≤ 1 * S := mul_le_mul hv h2 (abs_nonneg _) zero_le_one
      have h6 : ((l : ℝ) + 1) * |P σ l ((pr 0)^[i + 1] g) u x v| ≤ (l + 1) * (C * S) := by gcongr
      have h7 : 0 ≤ ((l : ℝ) + 1) * (C * S) := by positivity
      linarith
    rw [hb'] at h3
    rw [show 2 / b * (2 + (l + 1) * C) * S = (2 + (l + 1) * C) * S * 2 / b by ring, le_div_iff₀ hb]
    have := mul_le_mul_of_nonneg_right hu (abs_nonneg (P σ (l + 1) ((pr 0)^[i] g) u x v)); linarith

theorem P_zero_one (σ : ℝ) (g : ℝ → ℝ) (u x : ℝ) : P σ 0 g u x 1 = g x := by
  have : ∀ ξ, sS 1 0 ξ = 0 := fun ξ => by have := sS_nat 1 0 ξ; norm_num at this; exact this
  simp [P, TT_zero, this]

/-- The primitive of order `M`, uniformly in `u ≤ b`. -/
theorem prim_bd (hσ : |σ| = 1) (M : ℕ) (b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {g : ℝ → ℝ}, Continuous g → ∀ {u x S : ℝ}, 0 ≤ u → u ≤ b → (∀ i, M ≤ i → i ≤ 2 * M → ∀ w, |w| ≤ 1 → |P σ i g u x w| ≤ S) →
    |(pr 0)^[M] g x| ≤ C * S := by
  refine ⟨(4 * (1 + |b|) * Real.exp |b|) ^ M, by positivity, fun {g} hg {u x S} hu hb h => ?_⟩
  have hS : 0 ≤ S := (abs_nonneg _).trans (h M le_rfl (by omega) 0 (by simp))
  have := hardyM hσ M 0 hg hu (fun i h1 h2 => h i (by omega) (by omega)) 1 (by simp)
  rw [P_zero_one] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ hS)
  have h2 : u ≤ |b| := hb.trans (le_abs_self b)
  gcongr

/-- All primitives of order at most `M`, for `b₀ ≤ u ≤ b`. -/
theorem prim_all (hσ : |σ| = 1) (M : ℕ) {b₀ : ℝ} (hb₀ : 0 < b₀) (b : ℝ) : ∃ C, 0 ≤ C ∧ ∀ {g : ℝ → ℝ}, Continuous g → ∀ {u x S : ℝ}, b₀ ≤ u → u ≤ b → (∀ i, M ≤ i → i ≤ 2 * M → ∀ w, |w| ≤ 1 → |P σ i g u x w| ≤ S) →
    ∀ i ≤ M, |(pr 0)^[i] g x| ≤ C * S := by
  suffices H : ∀ n, ∃ C, 0 ≤ C ∧ ∀ {g : ℝ → ℝ}, Continuous g → ∀ {u x S : ℝ}, b₀ ≤ u → u ≤ b → (∀ i, M ≤ i → i ≤ 2 * M → ∀ w, |w| ≤ 1 → |P σ i g u x w| ≤ S) →
      ∀ l i, l + i + n = M → |P σ l ((pr 0)^[i] g) u x 1| ≤ C * S by
    choose C hC hc using H
    refine ⟨∑ n ∈ Finset.range (M + 1), C n, Finset.sum_nonneg fun n _ => hC n, fun {g} hg {u x S} h0 hu h i hi => ?_⟩
    have hS : 0 ≤ S := (abs_nonneg _).trans (h M le_rfl (by omega) 0 (by simp))
    have := hc (M - i) hg h0 hu h 0 i (by omega)
    rw [P_zero_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun n _ => hC n) (Finset.mem_range.2 (by omega))) hS)
  intro n
  induction n with
  | zero =>
    refine ⟨(1 + 4 * (1 + |b|) * Real.exp |b|) ^ M, by positivity, fun {g} hg {u x S} h0 hu h l i hl => ?_⟩
    have hS : 0 ≤ S := (abs_nonneg _).trans (h M le_rfl (by omega) 0 (by simp))
    refine (hardyM hσ i l hg (hb₀.le.trans h0) (fun j h1 h2 => h j (by omega) (by omega)) 1 (by simp)).trans (mul_le_mul_of_nonneg_right ?_ hS)
    have h2 : u ≤ |b| := hu.trans (le_abs_self b)
    have hu0 : 0 ≤ u := hb₀.le.trans h0
    calc (4 * (1 + u) * Real.exp u) ^ i ≤ (1 + 4 * (1 + |b|) * Real.exp |b|) ^ i := by
          gcongr
          calc 4 * (1 + u) * Real.exp u ≤ 4 * (1 + |b|) * Real.exp |b| := by gcongr
            _ ≤ _ := by linarith
      _ ≤ _ := pow_le_pow_right₀ (by have : 0 ≤ 4 * (1 + |b|) * Real.exp |b| := by positivity
                                     linarith) (by omega)
  | succ n ih =>
    obtain ⟨C, hC, hc⟩ := ih
    choose D hD hd using fun l => down hσ hb₀ l
    refine ⟨(∑ l ∈ Finset.range (M + 1), D l) * C, mul_nonneg (Finset.sum_nonneg fun n _ => hD n) hC, fun {g} hg {u x S} h0 hu h l i hl => ?_⟩
    have hS : 0 ≤ S := (abs_nonneg _).trans (h M le_rfl (by omega) 0 (by simp))
    refine (hd l i hg h0 (by simp) (mul_nonneg hC hS) fun l' i' hl' => hc hg h0 hu h l' i' (by omega)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun n _ => hD n) (Finset.mem_range.2 (by omega))) hC) hS

end WaveTransform.RTow
