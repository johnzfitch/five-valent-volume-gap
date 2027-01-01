/-
Tools for `connection`: the number `E = ζ² / 4` for which the propagator over a period has the trace `2 cos πκ`, by a contraction.
-/
import PhaseRule.ConnectionTrace
import PhaseRule.ConnectionSmall

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- `κ = r + ip`. -/
noncomputable def kp (r p : ℝ) : ℂ := (r : ℂ) + p * I

theorem kp_im (r p : ℝ) : (kp r p).im = p := by simp [kp]

theorem norm_kp_le (r p : ℝ) : ‖kp r p‖ ≤ |r| + |p| := by
  refine (norm_add_le _ _).trans ?_
  simp

theorem root (m n lam : ℝ) {s : ℝ} (hs : 0 < s) (hT : ∀ z : ℂ, z.im ≠ 0 → TR m n lam hs 0 (z ^ 2 / 4) = mu z + mu (-z)) (r : ℝ) {x₀ x₁ : ℝ} (hx : 0 < x₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ d : ℝ → ℂ, ContinuousOn d (Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c)) ∧
      ∀ p ∈ Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c), ‖d p‖ ≤ C * (c ^ 2 * FreeEnd.len c ^ 1) ∧
        TR m n lam hs (c ^ 2) ((kp r p + d p) ^ 2 / 4) = mu (kp r p) + mu (-kp r p) := by
  have hπ := Real.pi_gt_three
  set Z := |r| + |x₁| + 1 with hZ
  have hZ0 : 1 ≤ Z := by linarith [abs_nonneg r, abs_nonneg x₁]
  obtain ⟨C, hC, hb⟩ := TR_bounds m n lam (Z ^ 2) hs
  set C₁ := 2 * C / x₀ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set Q := 2 * Real.pi ^ 2 * Real.exp (Real.pi * Z)
  have hQ : 0 ≤ Q := by positivity
  refine ⟨C₁, hC₁0, ?_⟩
  filter_upwards [small 2 (Q * C₁) (show 0 < x₀ / 4 by positivity), small 1 (C * Z) (show 0 < x₀ / 4 by positivity), small 2 C₁ (show 0 < x₀ / 2 by positivity),
    small 1 C₁ one_pos, tendsto_len.eventually_ge_atTop 1, small 0 1 one_pos] with c h1 h2 h3 h4 hL hc
  set L := FreeEnd.len c
  have hL0 : 0 < L := by linarith
  set ρ := c ^ 2
  have hρ0 : 0 ≤ ρ := sq_nonneg c
  have hρ1 : ρ ≤ 1 := by simpa using hc
  set R := C₁ * (ρ * L ^ 1) with hR
  have hR0 : 0 ≤ R := by positivity
  set J := Icc (x₀ / L) (x₁ / L)
  have hp0 : ∀ p ∈ J, 0 < p := fun p hp => lt_of_lt_of_le (by positivity) hp.1
  have hκ : ∀ p ∈ J, ‖kp r p‖ + R ≤ Z := fun p hp => by
    have h5 : |p| ≤ |x₁| := by
      rw [abs_of_pos (hp0 p hp)]
      have h6 : 0 < x₁ / L := lt_of_lt_of_le (hp0 p hp) hp.2
      have h7 : 0 < x₁ := by have := mul_pos h6 hL0; rwa [div_mul_cancel₀ _ hL0.ne'] at this
      exact (hp.2.trans (div_le_self h7.le hL)).trans (le_abs_self _)
    linarith [norm_kp_le r p]
  have him : ∀ p ∈ J, ∀ a : ℂ, ‖a‖ ≤ R → 0 < (kp r p + a).im := fun p hp a ha => by
    have h5 : R * L ≤ x₀ / 2 := by rw [hR]; linarith [show C₁ * (ρ * L ^ 1) * L = C₁ * (ρ * L ^ 2) by ring]
    have h6 : R ≤ x₀ / L / 2 := by rw [div_div, mul_comm L, ← div_div, le_div_iff₀ hL0]; exact h5
    have h7 : 0 < x₀ / L := by positivity
    have h8 := (abs_le.1 (abs_im_le_norm a)).1
    rw [add_im, kp_im]
    linarith [hp.1]
  have hΛ : ∀ p ∈ J, ∀ a : ℂ, ‖a‖ ≤ R → ‖(kp r p + a) ^ 2 / 4‖ ≤ Z ^ 2 := fun p hp a ha => by
    have h5 : ‖kp r p + a‖ ≤ Z := (norm_add_le _ _).trans (by linarith [hκ p hp])
    rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by simp]
    have : ‖kp r p + a‖ ^ 2 ≤ Z ^ 2 := by gcongr
    nlinarith [sq_nonneg Z]
  set σ : ℝ → ℂ := fun p => Real.pi * I * (mu (kp r p) - mu (-kp r p)) with hσ
  have hσ1 : ∀ p ∈ J, x₀ / L ≤ ‖σ p‖ := fun p hp => by
    have h5 := mu_sep (z := kp r p) (by rw [kp_im]; exact hp0 p hp)
    rw [kp_im] at h5
    rw [hσ]
    simp only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    have h6 := hp0 p hp
    calc x₀ / L ≤ p := hp.1
      _ ≤ 1 * (2 * Real.pi * p) := by nlinarith
      _ ≤ Real.pi * ‖mu (kp r p) - mu (-kp r p)‖ := by gcongr; linarith
  have hσ0 : ∀ p ∈ J, σ p ≠ 0 := fun p hp h => by
    have := hσ1 p hp
    rw [h, norm_zero] at this
    linarith [show 0 < x₀ / L by positivity]
  set T : ℝ → ℂ → ℂ := fun p a => a - (TR m n lam hs ρ ((kp r p + a) ^ 2 / 4) - (mu (kp r p) + mu (-kp r p))) / σ p with hTdef
  have hball : ∀ a : ℂ, a ∈ Metric.closedBall (0 : ℂ) R ↔ ‖a‖ ≤ R := fun a => mem_closedBall_zero_iff
  have hlip : ∀ p ∈ J, ∀ a b : ℂ, ‖a‖ ≤ R → ‖b‖ ≤ R → ‖T p a - T p b‖ ≤ 1 / 2 * ‖a - b‖ := by
    intro p hp a b ha hb'
    obtain ⟨-, -, k3⟩ := hb ρ _ _ hρ0 hρ1 (hΛ p hp a ha) (hΛ p hp b hb')
    have k1 := mu_quad hR0 (hκ p hp) ha hb'
    rw [hT _ (him p hp a ha).ne', hT _ (him p hp b hb').ne'] at k3
    have k4 : ‖(kp r p + a) ^ 2 / 4 - (kp r p + b) ^ 2 / 4‖ ≤ Z * ‖a - b‖ := by
      rw [show (kp r p + a) ^ 2 / 4 - (kp r p + b) ^ 2 / 4 = ((kp r p + a) + (kp r p + b)) / 4 * (a - b) by ring, norm_mul, norm_div, show ‖(4 : ℂ)‖ = 4 by simp]
      have h5 : ‖kp r p + a‖ ≤ Z := (norm_add_le _ _).trans (by linarith [hκ p hp])
      have h6 : ‖kp r p + b‖ ≤ Z := (norm_add_le _ _).trans (by linarith [hκ p hp])
      gcongr
      have := norm_add_le (kp r p + a) (kp r p + b)
      linarith
    have e : T p a - T p b = -((mu (kp r p + a) + mu (-(kp r p + a)) - σ p * a) - (mu (kp r p + b) + mu (-(kp r p + b)) - σ p * b) +
        (TR m n lam hs ρ ((kp r p + a) ^ 2 / 4) - TR m n lam hs ρ ((kp r p + b) ^ 2 / 4) -
          (mu (kp r p + a) + mu (-(kp r p + a)) - (mu (kp r p + b) + mu (-(kp r p + b)))))) / σ p := by
      have := hσ0 p hp
      simp only [hTdef]
      field_simp
      ring
    rw [e, norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.2 (hσ0 p hp))]
    refine (norm_add_le _ _).trans ((add_le_add k1 k3).trans ?_)
    have h5 : Q * R + C * Z * ρ ≤ 1 / 2 * (x₀ / L) := by
      rw [mul_div_assoc', le_div_iff₀ hL0, hR]
      have e1 : (Q * (C₁ * (ρ * L ^ 1)) + C * Z * ρ) * L = Q * C₁ * (ρ * L ^ 2) + C * Z * (ρ * L ^ 1) := by ring
      rw [e1]; linarith
    calc Q * R * ‖a - b‖ + C * (ρ * ‖(kp r p + a) ^ 2 / 4 - (kp r p + b) ^ 2 / 4‖) ≤ Q * R * ‖a - b‖ + C * (ρ * (Z * ‖a - b‖)) := by gcongr
      _ = (Q * R + C * Z * ρ) * ‖a - b‖ := by ring
      _ ≤ 1 / 2 * (x₀ / L) * ‖a - b‖ := by gcongr
      _ ≤ 1 / 2 * ‖σ p‖ * ‖a - b‖ := by gcongr; exact hσ1 p hp
      _ = _ := by ring
  have hzero : ∀ p ∈ J, ‖T p 0‖ ≤ R / 2 := fun p hp => by
    have h0 : ‖(0 : ℂ)‖ ≤ R := by simpa using hR0
    obtain ⟨k1, -, -⟩ := hb ρ _ _ hρ0 hρ1 (hΛ p hp 0 h0) (hΛ p hp 0 h0)
    rw [hT _ (him p hp 0 h0).ne'] at k1
    simp only [hTdef]
    rw [zero_sub, norm_neg, norm_div, div_le_iff₀ (norm_pos_iff.2 (hσ0 p hp))]
    rw [add_zero] at k1 ⊢
    refine k1.trans ?_
    calc C * ρ = R / 2 * (x₀ / L) := by rw [hR, hC₁]; field_simp
      _ ≤ _ := by gcongr; exact hσ1 p hp
  have hmaps : ∀ p ∈ J, MapsTo (T p) (Metric.closedBall 0 R) (Metric.closedBall 0 R) := fun p hp a ha => by
    rw [hball] at ha ⊢
    have k1 := hlip p hp a 0 ha (by simpa using hR0)
    rw [sub_zero] at k1
    have k2 := norm_add_le (T p a - T p 0) (T p 0)
    rw [sub_add_cancel] at k2
    linarith [hzero p hp]
  have hex : ∀ p, ∃ a : ℂ, p ∈ J → ‖a‖ ≤ R ∧ T p a = a := by
    intro p
    by_cases hp : p ∈ J
    · have hK : ContractingWith (1 / 2) ((hmaps p hp).restrict (T p) _ _) := by
        refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
        have := hlip p hp a b ((hball _).1 a.2) ((hball _).1 b.2)
        rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        simpa using this
      obtain ⟨a, ha, hfix, -⟩ := ContractingWith.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) (hmaps p hp) hK
        (x := 0) (by rw [hball]; simpa using hR0) (edist_ne_top _ _)
      exact ⟨a, fun _ => ⟨(hball a).1 ha, hfix⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose d hd using hex
  refine ⟨d, ?_, fun p hp => ⟨(hd p hp).1, ?_⟩⟩
  · intro p₀ hp₀
    have hd0 := (hd p₀ hp₀).1
    have hcκ : Continuous (kp r) := by unfold kp; fun_prop
    have hcmu : Continuous mu := by unfold mu; fun_prop
    have hTR : ContinuousWithinAt (fun p => TR m n lam hs ρ ((kp r p + d p₀) ^ 2 / 4)) J p₀ := by
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      have h5 : Tendsto (fun p => C * ‖(kp r p + d p₀) ^ 2 / 4 - (kp r p₀ + d p₀) ^ 2 / 4‖) (𝓝[J] p₀) (𝓝 0) := by
        have : Continuous fun p => C * ‖(kp r p + d p₀) ^ 2 / 4 - (kp r p₀ + d p₀) ^ 2 / 4‖ := by fun_prop
        have h6 := (this.tendsto p₀).mono_left (nhdsWithin_le_nhds (s := J))
        simpa using h6
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h5
      filter_upwards [self_mem_nhdsWithin] with p hp
      exact (hb ρ _ _ hρ0 hρ1 (hΛ p hp _ hd0) (hΛ p₀ hp₀ _ hd0)).2.1
    have hTc : ContinuousWithinAt (fun p => T p (d p₀)) J p₀ := by
      have h6 : ContinuousWithinAt (fun p => mu (kp r p) + mu (-kp r p)) J p₀ := by fun_prop
      have h7 : ContinuousWithinAt σ J p₀ := by simp only [hσ]; fun_prop
      exact continuousWithinAt_const.sub ((hTR.sub h6).div h7 (hσ0 p₀ hp₀))
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at hTc ⊢
    have h8 := hTc.const_mul 2
    rw [mul_zero] at h8
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h8
    filter_upwards [self_mem_nhdsWithin] with p hp
    have k1 := hlip p hp (d p) (d p₀) (hd p hp).1 hd0
    have k2 := norm_add_le (T p (d p) - T p (d p₀)) (T p (d p₀) - T p₀ (d p₀))
    rw [sub_add_sub_cancel, (hd p hp).2] at k2
    rw [(hd p hp).2] at k1
    rw [(hd p₀ hp₀).2] at k2 ⊢
    linarith
  · have h5 := (hd p hp).2
    simp only [hTdef] at h5
    rw [sub_eq_self, div_eq_zero_iff, or_iff_left (hσ0 p hp), sub_eq_zero] at h5
    exact h5

end PhaseRule.Connection
