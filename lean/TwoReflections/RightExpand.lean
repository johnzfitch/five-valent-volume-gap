/-
"Two Reflections at Fixed Common Spin", the high end, `J = r`: the waves of a solution of the two first-order equations, uniformly in `p`, and the solution without waves
(`CAP.md`, Section 3).
-/
import TwoReflections.RightOde

namespace TwoReflections.Right.Ode

open Complex Set Filter Topology

/-- A function with an exponentially small derivative has a limit, with a rate. -/
theorem limit_of_small {f f' : ℝ → ℂ} {K : ℝ} (hd : ∀ t ≥ 1, HasDerivAt f (f' t) t) (hK : ∀ t ≥ 1, ‖f' t‖ ≤ K * Real.exp (-t)) :
    ∃ L, ∀ t ≥ 1, ‖f t - L‖ ≤ K * Real.exp (-t) := by
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 1 le_rfl)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have h1 : ∀ s ≥ 1, ∀ t ≥ s, ‖f t - f s‖ ≤ K * (Real.exp (-s) - Real.exp (-t)) := fun s hs t ht => by
    have hB : ∀ x, HasDerivAt (fun x => K * (Real.exp (-s) - Real.exp (-x))) (K * Real.exp (-x)) x := fun x => by
      simpa using ((hasDerivAt_neg x).exp.const_sub (Real.exp (-s))).const_mul K
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := s) (b := t) (f := fun x => f x - f s) (f' := f') (B' := fun x => K * Real.exp (-x)) ?_ ?_ ?_ hB ?_
      (right_mem_Icc.2 ht)
    · exact fun x hx => ((hd x (hs.trans hx.1)).continuousAt.sub continuousAt_const).continuousWithinAt
    · exact fun x hx => ((hd x (hs.trans hx.1)).sub_const _).hasDerivWithinAt
    · simp
    · exact fun x hx => hK x (hs.trans hx.1)
  have hlim : Tendsto (fun t : ℝ => K * Real.exp (-t)) atTop (𝓝 0) := by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K
  have hc : CauchySeq f := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    refine (h1 N hN.2 n hn).trans_lt (lt_of_le_of_lt ?_ hN.1)
    have := mul_nonneg hK0 (Real.exp_pos (-n)).le
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, fun t ht => ?_⟩
  rw [norm_sub_rev]
  refine le_of_tendsto ((hL.sub_const (f t)).norm) ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  refine (h1 t ht u hu).trans ?_
  have := mul_nonneg hK0 (Real.exp_pos (-u)).le
  linarith

theorem norm_expI (x : ℝ) : ‖cexp (I * x)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I x

variable {S : ℕ} {k p : ℝ} {m m' : ℕ → ℝ → ℂ}

/-- The function without the exponential of its rate. -/
theorem twist {f : ℝ → ℂ} {f' c : ℂ} {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun t : ℝ => cexp (-c * t) * f t) (cexp (-c * t) * (f' - c * f t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -c * (t : ℂ)) (-c) t := by simpa using (hasDerivAt_id t).ofReal_comp.const_mul (-c)
  refine (h1.cexp.mul h).congr_deriv ?_
  ring

noncomputable def kk (S : ℕ) (k : ℝ) : ℝ := (S + 1) * Real.exp ((S + 1) * cc S k)

theorem kk_pos (S : ℕ) (k : ℝ) : 0 < kk S k := by unfold kk; positivity

/-- **The waves**, uniformly in `p`. -/
theorem BaseSol.expand (h : BaseSol S k p m m') (hS : 1 ≤ S) {B : ℝ} (hB : ∀ j ≤ S, ‖m j 1‖ ≤ B) :
    ∃ α β : ℂ, (∀ t ≥ 1, ‖m 0 t - α * cexp (-(I * p * t))‖ ≤ cc S k * kk S k * B * Real.exp (-t)) ∧
      (∀ t ≥ 1, ‖m S t - β * cexp (I * p * t)‖ ≤ cc S k * kk S k * B * Real.exp (-t)) ∧
      ∀ j, 0 < j → j < S → ∀ t ≥ 1, ‖m j t‖ ≤ (2 * cc S k + 2) * kk S k * B * Real.exp (-(t / 2)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hb : ∀ t ≥ 1, ∀ j ≤ S, ‖m j t‖ ≤ kk S k * B := fun t ht j hj => h.bounded hS hB ht hj
  have hr : ∀ t ≥ 1, ∀ j ≤ S, ‖m' j t - Ode.lam S p j * m j t‖ ≤ cc S k * kk S k * B * Real.exp (-t) := fun t ht j hj => by
    refine (h.res hS ht (hb t ht) hj).trans_eq ?_; ring
  have wave : ∀ j ≤ S, ∀ q : ℝ, Ode.lam S p j = I * q → ∃ L : ℂ, ∀ t ≥ 1, ‖m j t - L * cexp (I * q * t)‖ ≤ cc S k * kk S k * B * Real.exp (-t) := fun j hj q hq => by
    have en : ∀ t : ℝ, ‖cexp (-(I * q) * t)‖ = 1 := fun t => by
      rw [show -(I * q) * t = I * ((-(q * t) : ℝ) : ℂ) by push_cast; ring]; exact norm_expI _
    obtain ⟨L, hL⟩ := limit_of_small (f := fun t => cexp (-(I * q) * t) * m j t) (K := cc S k * kk S k * B)
      (fun t ht => twist (c := I * q) (h.der j hj t (by linarith))) fun t ht => by
        rw [norm_mul, en, one_mul, ← hq]; exact hr t ht j hj
    refine ⟨L, fun t ht => ?_⟩
    have e1 : m j t - L * cexp (I * q * t) = cexp (I * q * t) * (cexp (-(I * q) * t) * m j t - L) := by
      have : cexp (I * q * t) * cexp (-(I * q) * t) = 1 := by rw [← exp_add]; ring_nf; simp
      linear_combination (-m j t) * this
    have e2 : ‖cexp (I * q * t)‖ = 1 := by rw [show I * q * t = I * ((q * t : ℝ) : ℂ) by push_cast; ring]; exact norm_expI _
    rw [e1, norm_mul, e2, one_mul]; exact hL t ht
  obtain ⟨α, hα⟩ := wave 0 (Nat.zero_le _) (-p) (by simp [Ode.lam])
  obtain ⟨β, hβ⟩ := wave S le_rfl p (by simp [Ode.lam, show S ≠ 0 by omega])
  refine ⟨α, β, fun t ht => ?_, hβ, fun j h0 hj t ht => ?_⟩
  · have := hα t ht
    rwa [show I * ((-p : ℝ) : ℂ) * t = -(I * p * t) by push_cast; ring] at this
  · set n := S - j with hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hlam : Ode.lam S p j = I * p - n := by simp [Ode.lam, h0.ne', hn]
    have en : ∀ t : ℝ, ‖cexp (-(I * p - n) * t)‖ = Real.exp (n * t) := fun t => by
      rw [norm_exp]; congr 1; simp
    set A := cc S k * kk S k * B with hA
    have hA0 : 0 ≤ A := by have := cc_pos S k; have := kk_pos S k; positivity
    have hBd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 * A * Real.exp ((n - 1 / 2) * x) + kk S k * B * Real.exp n)
        (2 * A * (Real.exp ((n - 1 / 2) * x) * (n - 1 / 2))) x := fun x => by
      simpa using ((((hasDerivAt_id x).const_mul ((n : ℝ) - 1 / 2)).exp).const_mul (2 * A)).add_const (kk S k * B * Real.exp n)
    have key : ‖cexp (-(I * p - n) * t) * m j t‖ ≤ 2 * A * Real.exp ((n - 1 / 2) * t) + kk S k * B * Real.exp n := by
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 1) (b := t) (f := fun t : ℝ => cexp (-(I * p - n) * t) * m j t)
        (f' := fun t : ℝ => cexp (-(I * p - n) * t) * (m' j t - (I * p - n) * m j t)) (fun x hx => ?_) (fun x hx => ?_) ?_ hBd (fun x hx => ?_) (right_mem_Icc.2 ht)
      · exact (twist (h.der j hj.le x (by linarith [hx.1]))).continuousAt.continuousWithinAt
      · exact (twist (h.der j hj.le x (by linarith [hx.1]))).hasDerivWithinAt
      · have := hb 1 le_rfl j hj.le
        have e := en 1
        rw [mul_one] at e
        rw [norm_mul, e]
        have h5 : 0 ≤ 2 * A * Real.exp ((n - 1 / 2) * 1) := by positivity
        nlinarith [Real.exp_pos (n : ℝ)]
      · rw [norm_mul, en]
        have h5 := hr x hx.1 j hj.le
        rw [hlam] at h5
        have h6 : Real.exp (n * x) * Real.exp (-x) ≤ Real.exp ((n - 1 / 2) * x) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith [hx.1])
        have h7 := Real.exp_pos ((n - 1 / 2) * x)
        calc _ ≤ Real.exp (n * x) * (A * Real.exp (-x)) := mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
          _ = A * (Real.exp (n * x) * Real.exp (-x)) := by ring
          _ ≤ A * Real.exp ((n - 1 / 2) * x) := mul_le_mul_of_nonneg_left h6 hA0
          _ ≤ _ := by
            have : 0 ≤ A * Real.exp ((n - 1 / 2) * x) * (n - 1) := mul_nonneg (by positivity) (by linarith)
            linarith
    rw [norm_mul, en] at key
    have e1 : Real.exp (-(n * t)) * Real.exp (n * t) = 1 := by rw [← Real.exp_add]; simp
    have e2 : Real.exp (-(n * t)) * Real.exp ((n - 1 / 2) * t) = Real.exp (-(t / 2)) := by rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (-(n * t)) * Real.exp n ≤ 2 * Real.exp (-(t / 2)) := by
      have h8 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have := Real.exp_one_lt_d9
        have h9 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc _ = Real.exp (-(n * t) + n) := by rw [Real.exp_add]
        _ ≤ Real.exp (1 / 2 + -(t / 2)) := Real.exp_le_exp.2 (by nlinarith)
        _ = Real.exp (1 / 2) * Real.exp (-(t / 2)) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
    have hkB : 0 ≤ kk S k * B := mul_nonneg (kk_pos S k).le hB0
    calc ‖m j t‖ = Real.exp (-(n * t)) * (Real.exp (n * t) * ‖m j t‖) := by rw [← mul_assoc, e1, one_mul]
      _ ≤ Real.exp (-(n * t)) * (2 * A * Real.exp ((n - 1 / 2) * t) + kk S k * B * Real.exp n) := mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
      _ = 2 * A * (Real.exp (-(n * t)) * Real.exp ((n - 1 / 2) * t)) + kk S k * B * (Real.exp (-(n * t)) * Real.exp n) := by ring
      _ ≤ 2 * A * Real.exp (-(t / 2)) + kk S k * B * (2 * Real.exp (-(t / 2))) := by
        rw [e2]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e3 hkB)
      _ = _ := by rw [hA]; ring

end TwoReflections.Right.Ode
