/-
Tools for `connection`: on each side the quotient (coefficient) / (mean) differs from the unperturbed one by a relative error `O(c² L^N)`.
-/
import PhaseRule.ConnectionCont
import PhaseRule.ConnectionRoot

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- A property for small `p > 0` holds on the whole interval `[x₀ / L, x₁ / L]` for small `c`. -/
theorem forall_interval {P : ℝ → Prop} (h : ∀ᶠ p in 𝓝[>] (0 : ℝ), P p) {x₀ : ℝ} (x₁ : ℝ) (hx : 0 < x₀) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p ∈ Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c), P p := by
  obtain ⟨u, hu, hs⟩ := exists_c₀ h
  filter_upwards [tendsto_len.eventually_ge_atTop 1, tendsto_len.eventually_gt_atTop (|x₁| / u)] with c h1 h2 p hp
  have hL : 0 < FreeEnd.len c := by linarith
  refine hs p ⟨lt_of_lt_of_le (by positivity) hp.1, hp.2.trans_lt ?_⟩
  rw [div_lt_iff₀ hL]
  rw [div_lt_iff₀ hu] at h2
  linarith [le_abs_self x₁]

theorem small' (N : ℕ) (K : ℝ) : ∀ᶠ c in 𝓝[>] (0 : ℝ), K * (c ^ 2 * FreeEnd.len c ^ N) ≤ 1 := small N K one_pos

theorem side_close {q : ℝ → ℂ → ℂ → ℂ} {Coef : (ℂ → ℂ) → ℂ → Prop} {Z Λ s C : ℝ} (hS : SideBound q Coef Z Λ s C) (hC : 0 ≤ C)
    (hun : ∀ f β β', Coef f β → Coef f β' → β = β') (r : ℝ) {x₀ x₁ : ℝ} (hx : 0 < x₀) (hZ : |r| + |x₁| + 1 ≤ Z) (hΛ : Z ^ 2 ≤ Λ) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {F₀ : ℝ → ℂ → ℂ} {b₀ : ℝ → ℂ} {D : ℝ} {N : ℕ} (hD : 0 ≤ D)
    (hmod : ∀ᶠ p in 𝓝[>] (0 : ℝ), Sol (q 0 (kp r p ^ 2 / 4)) (F₀ p) ∧ HasMultiplier (mu (σ * kp r p)) (F₀ p) ∧ mean (σ * kp r p) (F₀ p) s = 1 ∧
      Coef (F₀ p) (b₀ p) ∧ b₀ p ≠ 0 ∧ dat (F₀ p) s ≤ D * p⁻¹ ^ N ∧ ‖(b₀ p)⁻¹‖ ≤ D * p⁻¹ ^ N) :
    ∃ (K : ℝ) (N' : ℕ), 0 ≤ K ∧ ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p ∈ Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c), ∀ (d β : ℂ) (f g : ℂ → ℂ),
      ‖d‖ ≤ C₁ * (c ^ 2 * FreeEnd.len c ^ 1) → Sol (q (c ^ 2) ((kp r p + d) ^ 2 / 4)) f → Sol (q (c ^ 2) ((kp r p + d) ^ 2 / 4)) g →
      HasMultiplier (mu (σ * kp r p)) f → HasMultiplier (mu (-(σ * kp r p))) g → (f s, deriv f s) ≠ 0 → (g s, deriv g s) ≠ 0 → Coef f β →
      mean (σ * kp r p) f s ≠ 0 ∧ ‖β / mean (σ * kp r p) f s / b₀ p - 1‖ ≤ K * (c ^ 2 * FreeEnd.len c ^ N') := by
  have hZ0 : 1 ≤ Z := by linarith [abs_nonneg r, abs_nonneg x₁]
  set D' := D * x₀⁻¹ ^ N with hD'
  have hD'0 : 0 ≤ D' := by positivity
  -- the error is at most `K₁ c² L^(N+2)`
  set K₁ := C * ((1 + Z * C₁) * D' * x₀⁻¹) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨2 * K₁ * (D' + 1), (N + 2) + N, by positivity, ?_⟩
  filter_upwards [forall_interval hmod x₁ hx, small' 1 C₁, small' (N + 2) (2 * K₁), tendsto_len.eventually_ge_atTop 1, small 0 1 one_pos] with c hm h1 h2 hL hc
  intro p hp d β f g hd hf hg hμ hν hf0 hg0 hβ
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hm p hp
  set L := FreeEnd.len c
  have hL0 : 0 < L := by linarith
  set ρ := c ^ 2
  have hρ0 : 0 ≤ ρ := sq_nonneg c
  have hρ1 : ρ ≤ 1 := by simpa using hc
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp.1
  have hpi : p⁻¹ ≤ x₀⁻¹ * L := by
    rw [show x₀⁻¹ * L = (x₀ / L)⁻¹ by rw [inv_div, div_eq_mul_inv, mul_comm]]
    exact inv_anti₀ (by positivity) hp.1
  have hpN : D * p⁻¹ ^ N ≤ D' * L ^ N := by
    rw [hD', mul_assoc, ← mul_pow]; gcongr
  have hσn : ‖σ‖ = 1 := by rcases hσ with h | h <;> simp [h]
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
  have hx1 : |p| ≤ |x₁| := by
    rw [abs_of_pos hp0]
    have h6 : 0 < x₁ / L := lt_of_lt_of_le hp0 hp.2
    have h7 : 0 < x₁ := by have := mul_pos h6 hL0; rwa [div_mul_cancel₀ _ hL0.ne'] at this
    exact (hp.2.trans (div_le_self h7.le hL)).trans (le_abs_self _)
  have hκ : ‖kp r p‖ + 1 ≤ Z := by linarith [norm_kp_le r p]
  have hz : ‖σ * kp r p‖ ≤ Z := by rw [norm_mul, hσn, one_mul]; linarith
  have hd1 : ‖d‖ ≤ 1 := hd.trans h1
  have hE : ∀ a : ℂ, ‖a‖ ≤ 1 → ‖(kp r p + a) ^ 2 / 4‖ ≤ Λ := fun a ha => by
    have h5 : ‖kp r p + a‖ ≤ Z := (norm_add_le _ _).trans (by linarith)
    rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by simp]
    have : ‖kp r p + a‖ ^ 2 ≤ Z ^ 2 := by gcongr
    nlinarith [sq_nonneg Z]
  have hE0 : ‖kp r p ^ 2 / 4‖ ≤ Λ := by simpa using hE 0 (by simp)
  have him : (σ * kp r p).im ≠ 0 := by rcases hσ with h | h <;> simp [h, kp_im, hp0.ne']
  have hsep : p ≤ ‖mu (σ * kp r p) - mu (-(σ * kp r p))‖ := by
    have h5 := mu_sep (z := kp r p) (by rw [kp_im]; exact hp0)
    rw [kp_im] at h5
    have h6 : p ≤ ‖mu (kp r p) - mu (-kp r p)‖ := by nlinarith [Real.pi_gt_three]
    rcases hσ with h | h
    · rwa [h, one_mul]
    · rwa [h, neg_one_mul, neg_neg, norm_sub_rev]
  obtain ⟨a, b, b', k1, k2, k3, k4⟩ := hS ρ 0 ((kp r p + d) ^ 2 / 4) (kp r p ^ 2 / 4) (σ * kp r p) (σ * kp r p) f g (F₀ p) hρ0 hρ1 le_rfl zero_le_one (hE d hd1) hE0 hz hz
    hf hg m1 hμ hν m2 (mu_ne him) hf0 hg0
  rw [hun _ _ _ k1 hβ, hun _ _ _ k2 m4] at k3
  rw [m3] at k4
  have herr : C * err ρ 0 ((kp r p + d) ^ 2 / 4) (kp r p ^ 2 / 4) (σ * kp r p) (σ * kp r p) (F₀ p) s ≤ K₁ * (ρ * L ^ (N + 2)) := by
    have e1 : ‖(kp r p + d) ^ 2 / 4 - kp r p ^ 2 / 4‖ ≤ Z * C₁ * (ρ * L) := by
      rw [show (kp r p + d) ^ 2 / 4 - kp r p ^ 2 / 4 = (kp r p + (kp r p + d)) / 4 * d by ring, norm_mul, norm_div, show ‖(4 : ℂ)‖ = 4 by simp, mul_assoc]
      rw [pow_one] at hd
      have h5 : ‖kp r p + d‖ ≤ Z := (norm_add_le _ _).trans (by linarith)
      gcongr
      have := norm_add_le (kp r p) (kp r p + d)
      linarith
    have e2 : ρ ≤ ρ * L := le_mul_of_one_le_right hρ0 hL
    have hA := dat_nonneg (F₀ p) s
    unfold err
    rw [sub_self, norm_zero, add_zero, sub_zero, abs_of_nonneg hρ0, hK₁, mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC
    calc _ ≤ ((1 + Z * C₁) * (ρ * L)) * (D' * L ^ N) / p := by
          gcongr
          · linarith
          · exact m6.trans hpN
      _ = ((1 + Z * C₁) * (ρ * L)) * (D' * L ^ N) * p⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ ((1 + Z * C₁) * (ρ * L)) * (D' * L ^ N) * (x₀⁻¹ * L) := by gcongr
      _ = _ := by ring
  obtain ⟨n1, n2⟩ := quot_close (k3.trans herr) (k4.trans herr) m5 (m7.trans hpN) (by linarith)
  refine ⟨n1, n2.trans ?_⟩
  have h7 : 1 ≤ L ^ N := one_le_pow₀ hL
  have h8 : D' * L ^ N + 1 ≤ (D' + 1) * L ^ N := by rw [add_mul, one_mul]; linarith
  calc 2 * (K₁ * (ρ * L ^ (N + 2)) * (D' * L ^ N + 1)) ≤ 2 * (K₁ * (ρ * L ^ (N + 2)) * ((D' + 1) * L ^ N)) := by gcongr
    _ = _ := by rw [pow_add L (N + 2) N]; ring

end PhaseRule.Connection
