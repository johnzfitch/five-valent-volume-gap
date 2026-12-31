/-
Theorem 9.1 with bounded errors: every representation costs at least `(m²/4) log a - O(1)`.
-/
import SharpSlope.TailWindow
import SharpSlope.TailCost

namespace SharpSlope

open Finset ThreeSpin

/-! ### Sums -/

theorem inv_sqrt_step {x : ℝ} (hx : 1 ≤ x) :
    1 / ((x + 1) * √(x + 1)) ≤ 2 / √x - 2 / √(x + 1) := by
  have h0 : 0 < √x := Real.sqrt_pos.2 (by linarith)
  have h1 : √x ≤ √(x + 1) := Real.sqrt_le_sqrt (by linarith)
  have a0 := Real.sq_sqrt (by linarith : 0 ≤ x)
  have a1 := Real.sq_sqrt (by linarith : 0 ≤ x + 1)
  set u := √x
  set v := √(x + 1)
  have hv : 0 < v := by linarith
  rw [← a1, div_sub_div _ _ h0.ne' hv.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (v - u) * (v + u) = 1 := by linear_combination a1 - a0
  have h2 : 1 ≤ (v - u) * (2 * v) := by nlinarith
  have h3 : u * v ≤ v ^ 2 := by nlinarith
  calc 1 * (u * v) ≤ v ^ 2 * 1 := by linarith
    _ ≤ v ^ 2 * ((v - u) * (2 * v)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- The error profile of the sums. -/
noncomputable def ep (Q : ℝ) (i : ℕ) : ℝ := if (i : ℝ) + 1 ≤ Q then 1 / ((i : ℝ) + 1) ^ 2 + 1 / Q
  else √Q / (((i : ℝ) + 1) * √((i : ℝ) + 1))

theorem ep_nonneg {Q : ℝ} (hQ : 1 ≤ Q) (i : ℕ) : 0 ≤ ep Q i := by
  unfold ep; split_ifs <;> positivity

theorem sum_ep {Q : ℝ} (hQ : 1 ≤ Q) (n : ℕ) : ∑ i ∈ range n, ep Q i ≤ 6 := by
  have Q0 : 0 < Q := by linarith
  have sQ : 1 ≤ √Q := Real.one_le_sqrt.2 hQ
  have key : ((n : ℝ) ≤ Q → ∑ i ∈ range n, ep Q i ≤ 2 - 1 / (n : ℝ) + n / Q) ∧
      (Q < n → ∑ i ∈ range n, ep Q i ≤ 6 - 2 * √Q / √n) := by
    induction n with
    | zero => constructor <;> intro h
              · norm_num
              · push_cast at h; linarith
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      constructor
      · intro h
        push_cast at h
        have h1 := i1 (by linarith)
        rw [sum_range_succ]
        have e : ep Q n = 1 / ((n : ℝ) + 1) ^ 2 + 1 / Q := by unfold ep; exact ite_eq_left h
        rw [e]
        have h2 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) ∨ n = 0 := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · exact Or.inr h0
          · left
            have h0 : (0 : ℝ) < n := by exact_mod_cast h0
            push_cast
            rw [show 1 / (n : ℝ) - 1 / (n + 1) = 1 / (n * (n + 1)) by field_simp; ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have h3 : ((n + 1 : ℕ) : ℝ) / Q = n / Q + 1 / Q := by push_cast; ring
        rw [h3]
        rcases h2 with h2 | rfl
        · linarith
        · simp; norm_num
      · intro h
        push_cast at h
        rw [sum_range_succ]
        have e : ep Q n = √Q / (((n : ℝ) + 1) * √((n : ℝ) + 1)) := by
          unfold ep; exact ite_eq_right (not_le.2 h)
        rw [e]
        push_cast
        rcases le_or_gt (n : ℝ) Q with h1 | h1
        · have s1 := i1 h1
          have h4 : (n : ℝ) / Q ≤ 1 := (div_le_one Q0).2 h1
          have h5 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
          have h6 : √Q / √((n : ℝ) + 1) ≤ 1 :=
            (div_le_one (Real.sqrt_pos.2 (by positivity))).2 (Real.sqrt_le_sqrt h.le)
          have h7 : √Q / (((n : ℝ) + 1) * √((n : ℝ) + 1)) ≤ √Q / √((n : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by positivity))
              (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
          rw [mul_div_assoc]; linarith
        · have s1 := i2 h1
          have := mul_le_mul_of_nonneg_left (inv_sqrt_step (hQ.trans h1.le)) (Real.sqrt_nonneg Q)
          have e1 : √Q * (1 / (((n : ℝ) + 1) * √((n : ℝ) + 1))) =
            √Q / (((n : ℝ) + 1) * √((n : ℝ) + 1)) := by ring
          have e2 : √Q * (2 / √(n : ℝ) - 2 / √((n : ℝ) + 1)) =
            2 * √Q / √n - 2 * √Q / √((n : ℝ) + 1) := by ring
          linarith
  rcases le_or_gt (n : ℝ) Q with h | h
  · have h4 : (n : ℝ) / Q ≤ 1 := (div_le_one Q0).2 h
    have h5 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    linarith [key.1 h]
  · have : 0 ≤ 2 * √Q / √n := by positivity
    linarith [key.2 h]

/-- The Cauchy-Schwarz bound in terms of the two sums. -/
theorem dual_scalar {m Λ c₁ c₂ X S₁ S₂ σ : ℝ} (hm : 0 ≤ m) (hΛ : 0 ≤ Λ) (h1 : 0 ≤ c₁) (h2 : 0 < c₂)
    (hσ : 0 < σ) (hX : 0 ≤ X) (hS1 : σ * (m * Λ - c₁) ≤ S₁) (hS2 : S₂ ≤ σ ^ 2 * (2 * Λ + c₂))
    (h : S₁ ^ 2 ≤ X * S₂) : m ^ 2 / 2 * Λ - (m * c₁ + m ^ 2 * c₂ / 4) ≤ X := by
  rcases le_total (m * Λ) c₁ with hc | hc
  · have := mul_le_mul_of_nonneg_left hc hm
    have : 0 ≤ m ^ 2 * c₂ := by positivity
    have : 0 ≤ m * c₁ := by positivity
    nlinarith
  · by_contra hcon
    push Not at hcon
    have a1 : (σ * (m * Λ - c₁)) ^ 2 ≤ S₁ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hσ.le (by linarith)) hS1 2
    have a2 := mul_le_mul_of_nonneg_left hS2 hX
    have a3 : σ ^ 2 * (m * Λ - c₁) ^ 2 ≤ σ ^ 2 * (X * (2 * Λ + c₂)) := by
      rw [← mul_pow]; linarith
    have a4 := le_of_mul_le_mul_left a3 (by positivity)
    have a5 := mul_lt_mul_of_pos_right hcon (by linarith : 0 < 2 * Λ + c₂)
    have a6 : 0 ≤ (m * c₁ + m ^ 2 * c₂ / 4) * c₂ := by positivity
    nlinarith [sq_nonneg c₁]

/-! ### The products of the models -/

theorem bT_model (K i : ℕ) :
    bM K i * TM K i = √(sM K) * ((K + 1) * gM (K + 1) i / (i + K + 1)) := by
  have h1 := bM_pos K i
  have h2 := TM_pos K i
  have h3 := sM_pos K
  have h4 := gM_pos (K + 1) i
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt h3.le, bM_sq, TM_sq]
  have e : uu K i = gM (K + 1) i * (i + 2 * K + 2) / (i + K + 1) ^ 2 := by
    unfold uu gM
    rw [show i + (K + 1) = i + K + 1 by ring, show i + K + 1 + (K + 1) = i + 2 * K + 1 + 1 by ring,
      Nat.factorial_succ (i + K), Nat.factorial_succ (i + 2 * K + 1)]
    push_cast; field_simp; ring
  rw [e]
  field_simp

theorem gM_bounds (K i : ℕ) :
    1 - ((K : ℝ) + 1) ^ 2 / (i + 1) ≤ gM (K + 1) i ∧ gM (K + 1) i ≤ 1 := by
  have := fact_ratio (K + 1) (K + 1) i
  push_cast at this
  rw [← pow_two] at this
  exact this

/-- `b_i T_i` in the model is `σ (m/(i+1) + O(1/(i+1)²))`. -/
theorem bT_bounds (K i : ℕ) : bM K i * TM K i ≤ √(sM K) * ((K + 1) / (i + 1)) ∧
    √(sM K) * ((K + 1) / (i + 1) - (K + 1) ^ 2 * (K + 2) / (i + 1) ^ 2) ≤ bM K i * TM K i := by
  obtain ⟨g1, g2⟩ := gM_bounds K i
  have g0 := (gM_pos (K + 1) i).le
  have s0 := Real.sqrt_nonneg (sM K)
  have hi : (0 : ℝ) ≤ i := by positivity
  have hK : (0 : ℝ) ≤ K := by positivity
  rw [bT_model]
  constructor
  · refine mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)) s0
    exact mul_le_of_le_one_right (by positivity) g2
  · refine mul_le_mul_of_nonneg_left ?_ s0
    have h1 : 1 / ((i : ℝ) + 1) - K / (i + 1) ^ 2 ≤ 1 / (i + K + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hi hK, mul_nonneg (mul_nonneg hK hK) hi, mul_nonneg hK hK]
    have h2 : 1 / ((i : ℝ) + K + 1) ≤ 1 / (i + 1) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    have h3 : (1 - gM (K + 1) i) * (1 / ((i : ℝ) + K + 1)) ≤ (K + 1) ^ 2 / (i + 1) * (1 / (i + 1)) :=
      mul_le_mul (by linarith) h2 (by positivity) (by positivity)
    have h4 : ((K : ℝ) + 1) * gM (K + 1) i / (i + K + 1) = (K + 1) * (1 / (i + K + 1) -
      (1 - gM (K + 1) i) * (1 / ((i : ℝ) + K + 1))) := by ring
    have h5 : ((K : ℝ) + 1) / (i + 1) - (K + 1) ^ 2 * (K + 2) / (i + 1) ^ 2 =
        (K + 1) * (1 / (i + 1) - (K + 1) * (K + 2) / (i + 1) ^ 2) := by ring
    rw [h4, h5]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h6 : ((K : ℝ) + 1) * (K + 2) / (i + 1) ^ 2 =
        K / (i + 1) ^ 2 + (K + 1) ^ 2 / (i + 1) * (1 / (i + 1)) + 1 / (i + 1) ^ 2 := by
      field_simp; ring
    have h7 : (0 : ℝ) ≤ 1 / (i + 1) ^ 2 := by positivity
    rw [h6]; linarith

/-- The size of the model coefficients. -/
theorem bM_le (K i : ℕ) : bM K i ≤ (K + 2) ^ 2 / (((i : ℝ) + 1) * √((i : ℝ) + 1)) := by
  have hi : (0 : ℝ) ≤ i := by positivity
  have hK : (0 : ℝ) ≤ K := by positivity
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)]
  have h := (model_cost K i).1
  have h1 : ((i : ℝ) + 1) ^ 2 * bM K i ^ 2 ≤
      ((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1) * bM K i ^ 2 :=
    mul_le_mul_of_nonneg_right (by push_cast; nlinarith) (sq_nonneg _)
  have h2 := h1.trans h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h2
  calc _ = ((i : ℝ) + 1) ^ 2 * bM K i ^ 2 * (i + 1) := by ring
    _ ≤ _ := h2
    _ ≤ _ := by nlinarith [mul_nonneg hK hK, mul_nonneg (mul_nonneg hK hK) hK, pow_nonneg hK 4]

theorem TM_le (K i : ℕ) : TM K i ^ 2 ≤ sM K * (2 * i + 2 * K + 3) := by
  rw [TM_sq]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) (gM_bounds K i).2)
    (sM_pos K).le

/-! ### The functional -/

section
variable {K e K₀ a r : ℕ} {L : ℝ}

/-- The constants of the window: `D₀² = D`. -/
noncomputable def dW (K K₀ : ℕ) : ℝ := 6 * (K + 1 : ℕ) + 3 * K₀ + 12
noncomputable def cW (K e K₀ : ℕ) : ℝ := 4 * dW K K₀ ^ 2 + 4 * e + 2 * (K + 1 : ℕ)
noncomputable def cW' (K e K₀ : ℕ) : ℝ :=
  (dW K K₀ ^ 2) ^ 2 + 2 * dW K K₀ ^ 2 + 2 * (dW K K₀ ^ 2) ^ 3 + 3 * cW K e K₀

theorem dW_ge (K K₀ : ℕ) : 18 ≤ dW K K₀ := by
  unfold dW; push_cast
  have : (0 : ℝ) ≤ K := by positivity
  have : (0 : ℝ) ≤ K₀ := by positivity
  linarith

theorem cW_pos (K e K₀ : ℕ) : 0 < cW K e K₀ ∧ 0 < cW' K e K₀ := by
  have := dW_ge K K₀
  have h : 0 < cW K e K₀ := by unfold cW; positivity
  exact ⟨h, by unfold cW'; positivity⟩

noncomputable abbrev Tf (K a r : ℕ) (L : ℝ) (i : ℕ) : ℝ :=
  TT (hL (K + 1) L) (vL ((a + 1 : ℕ) : ℝ) L) K r i

/-- The window `i + 1 ≤ D₀ √L - …`. -/
theorem Tf_window (P : Par (K + 1) e K₀ a r L) {q : ℝ} (q2 : q ^ 2 = L) (q1 : 3 * cW K e K₀ ≤ q)
    {i : ℕ} (hi : i ≤ r) (hw : (i : ℝ) + 1 + (K + 1 : ℕ) + K₀ ≤ dW K K₀ * q) :
    (1 - i * (cW' K e K₀ / q)) * TM K i ≤ Tf K a r L i ∧
      Tf K a r L i ≤ Real.exp (i * (cW' K e K₀ / q)) * TM K i := by
  refine P.TT_window (D := dW K K₀ ^ 2) (C := cW K e K₀) ?_ rfl rfl q2 q1 hi ?_
  · have := dW_ge K K₀; nlinarith
  · rw [← q2, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hw 2

/-- (9.3): the functional is at most `O(σ L^(1/4))`. -/
theorem Tf_le (P : Par (K + 1) e K₀ a r L) {q : ℝ} (q2 : q ^ 2 = L) (q1 : 3 * cW K e K₀ ≤ q)
    {i : ℕ} (hi : i ≤ r) :
    Tf K a r L i ^ 2 ≤ Real.exp (dW K K₀ * cW' K e K₀) ^ 2 * (sM K * (2 * dW K K₀ * q)) := by
  obtain ⟨c0, c0'⟩ := cW_pos K e K₀
  have d0 := dW_ge K K₀
  have q0 : 0 < q := by linarith
  have q3 : 1 ≤ q := by
    have : 1 ≤ cW K e K₀ := by unfold cW; nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e),
      (Nat.cast_nonneg (K + 1) : (0 : ℝ) ≤ (K + 1 : ℕ))]
    linarith
  have s0 := sM_pos K
  have K0 : (0 : ℝ) ≤ K := by positivity
  have K00 : (0 : ℝ) ≤ K₀ := by positivity
  -- inside the window
  have inside : ∀ i ≤ r, (i : ℝ) + 1 + (K + 1 : ℕ) + K₀ ≤ dW K K₀ * q → Tf K a r L i ^ 2 ≤
      Real.exp (dW K K₀ * cW' K e K₀) ^ 2 * (sM K * (2 * dW K K₀ * q)) := by
    intro i hi hw
    have t := (Tf_window P q2 q1 hi hw).2
    have t0 : 0 ≤ Tf K a r L i := P.TT_nonneg K hi
    have i0 : (0 : ℝ) ≤ i := by positivity
    have e1 : Real.exp (i * (cW' K e K₀ / q)) ≤ Real.exp (dW K K₀ * cW' K e K₀) := by
      refine Real.exp_le_exp.2 ?_
      rw [← mul_div_assoc, div_le_iff₀ q0]
      have : (i : ℝ) ≤ dW K K₀ * q := by push_cast at hw; linarith
      calc _ ≤ dW K K₀ * q * cW' K e K₀ := mul_le_mul_of_nonneg_right this c0'.le
        _ = _ := by ring
    have t1 := t.trans (mul_le_mul_of_nonneg_right e1 (TM_pos K i).le)
    refine (pow_le_pow_left₀ t0 t1 2).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ((TM_le K i).trans (mul_le_mul_of_nonneg_left ?_ s0.le))
      (sq_nonneg _)
    push_cast at hw; linarith
  induction i with
  | zero =>
    refine inside 0 hi ?_
    have : dW K K₀ * 1 ≤ dW K K₀ * q := mul_le_mul_of_nonneg_left q3 (by linarith)
    have e : dW K K₀ = 6 * (K + 1 : ℕ) + 3 * K₀ + 12 := rfl
    push_cast at *; linarith
  | succ i ih =>
    have i0 : (0 : ℝ) ≤ i := by positivity
    rcases le_total (((i + 1 : ℕ) : ℝ) + 1 + (K + 1 : ℕ) + K₀) (dW K K₀ * q) with h | h
    · exact inside _ hi h
    · have big : (5 * ((K : ℝ) + 1) + 2 * K₀ + 10) * q ≤ (i : ℝ) + 1 := by
        have e : dW K K₀ * q = (5 * ((K : ℝ) + 1) + 2 * K₀ + 10) * q + (K + 1 + K₀ + 2) * q := by
          unfold dW; push_cast; ring
        have : (K + 1 + K₀ + 2 : ℝ) * 1 ≤ (K + 1 + K₀ + 2) * q :=
          mul_le_mul_of_nonneg_left q3 (by positivity)
        push_cast at h; linarith
      have m1 : Tf K a r L (i + 1) ≤ Tf K a r L i := by
        refine P.TT_mono K hi ?_ ?_
        · rw [← q2]
          have h1 : 5 * ((K : ℝ) + 1) * q ≤ (i : ℝ) + 1 := by
            have : 0 ≤ (2 * K₀ + 10 : ℝ) * q := by positivity
            linarith
          refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h1 2)
          have : (0 : ℝ) ≤ K * q ^ 2 := by positivity
          have : (0 : ℝ) ≤ K ^ 2 * q ^ 2 := by positivity
          push_cast; nlinarith [sq_nonneg q]
        · have h1 : (2 * K₀ + 10 : ℝ) ≤ i + 1 := by
            have a1 : (2 * K₀ + 10 : ℝ) * 1 ≤ (2 * K₀ + 10) * q :=
              mul_le_mul_of_nonneg_left q3 (by positivity)
            have a2 : 0 ≤ 5 * ((K : ℝ) + 1) * q := by positivity
            linarith
          exact_mod_cast h1
      exact (pow_le_pow_left₀ (P.TT_nonneg K hi) m1 2).trans (ih (by omega))

end

end SharpSlope
