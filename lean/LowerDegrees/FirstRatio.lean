/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.1: the ratios of consecutive polynomials
outside the grid, against the ratios of the frozen model. The variable is `e^{-t} = s`, `c = s + 1/s`.
-/
import Mathlib

namespace LowerDegrees

open Finset

/-- The successive monic ratios for the squared links `w`. -/
noncomputable def fstR (c : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => c
  | j + 1 => c - w (j + 1) / fstR c w j

/-- The larger fixed point for the squared link `1 - u`. -/
noncomputable def fstF (s u : ℝ) : ℝ := (s + 1 / s) / 2 + √(((1 / s - s) / 2) ^ 2 + u)

section
variable {s : ℝ}

theorem fstR_bounds (h0 : 0 < s) (_h1 : s ≤ 1) {w : ℕ → ℝ} {n : ℕ} (hw : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ w j ∧ w j ≤ 1) :
    ∀ j ≤ n, 1 / s ≤ fstR (s + 1 / s) w j ∧ fstR (s + 1 / s) w j ≤ s + 1 / s := by
  intro j
  have i0 : 0 < 1 / s := by positivity
  induction j with
  | zero => intro _; exact ⟨by unfold fstR; linarith, le_rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨a, -⟩ := ih (by omega)
    obtain ⟨w0, w1⟩ := hw (j + 1) (by omega) hj
    have p : 0 < fstR (s + 1 / s) w j := by linarith
    have q : w (j + 1) / fstR (s + 1 / s) w j ≤ s := by
      rw [div_le_iff₀ p]
      have := mul_le_mul_of_nonneg_left a h0.le
      rw [mul_one_div_cancel h0.ne'] at this
      linarith
    have q0 : 0 ≤ w (j + 1) / fstR (s + 1 / s) w j := by positivity
    unfold fstR
    constructor <;> linarith

theorem fstF_sq {u : ℝ} (h0 : 0 < s) (hu : 0 ≤ u) : fstF s u * (s + 1 / s - fstF s u) = 1 - u := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ ((1 / s - s) / 2) ^ 2 + u)
  have e : s * (1 / s) = 1 := mul_one_div_cancel h0.ne'
  unfold fstF
  linear_combination -h + e

theorem fstF_mono {u v : ℝ} (h : u ≤ v) : fstF s u ≤ fstF s v := by
  unfold fstF; gcongr

theorem fstF_low {u : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (hu : 0 ≤ u) : 1 / s ≤ fstF s u := by
  have i1 : 1 ≤ 1 / s := by rw [le_div_iff₀ h0]; linarith
  have : (1 / s - s) / 2 ≤ √(((1 / s - s) / 2) ^ 2 + u) := Real.le_sqrt_of_sq_le (by linarith)
  unfold fstF; linarith

theorem fstF_high {u : ℝ} (h0 : 0 < s) (_h1 : s ≤ 1) (hu : u ≤ 1) : fstF s u ≤ s + 1 / s := by
  have e : s * (1 / s) = 1 := mul_one_div_cancel h0.ne'
  have : √(((1 / s - s) / 2) ^ 2 + u) ≤ (s + 1 / s) / 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  unfold fstF; linarith

theorem fstF_sqrt {u : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (hu : 0 ≤ u) : fstF s u - 1 / s ≤ √u := by
  have i1 : 1 ≤ 1 / s := by rw [le_div_iff₀ h0]; linarith
  have q := Real.sqrt_nonneg u
  have : √(((1 / s - s) / 2) ^ 2 + u) ≤ (1 / s - s) / 2 + √u := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith [Real.sq_sqrt hu, mul_nonneg (by linarith : 0 ≤ (1 / s - s) / 2) q]
  unfold fstF; linarith

/-- `√(σ² + e + x²) - √(σ² + e + y²) ≤ x - y`. -/
theorem fstF_lip {x y e : ℝ} (he : 0 ≤ e) (hxy : y ≤ x) :
    fstF s (e + x ^ 2) - fstF s (e + y ^ 2) ≤ x - y := by
  unfold fstF
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ((1 / s - s) / 2) ^ 2 + e := ⟨_, rfl⟩
  have σ0 : 0 ≤ σ := by rw [hσ]; positivity
  rw [← add_assoc, ← add_assoc, ← hσ]
  have : √(σ + x ^ 2) ≤ √(σ + y ^ 2) + (x - y) := by
    refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (by linarith), ?_⟩
    have h1 := Real.sq_sqrt (by positivity : 0 ≤ σ + y ^ 2)
    have h2 : y ≤ √(σ + y ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ x - y)]
  linarith

/-! ### The horizontal ratios -/

theorem fstR_low {h u : ℕ → ℝ} {n : ℕ} (h0 : 0 < s) (h1 : s ≤ 1)
    (hh : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ h j ∧ h j ≤ 1) (hu : ∀ j ≤ n, 0 ≤ u j ∧ u j ≤ 1) :
    ∀ j ≤ n, fstR (s + 1 / s) h j ≤ fstR (s + 1 / s) (fun j => (1 - u j) * h j) j := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    have i1 := ih (by omega)
    have b := (fstR_bounds h0 h1 hh j (by omega)).1
    have p : 0 < fstR (s + 1 / s) h j := lt_of_lt_of_le (by positivity) b
    obtain ⟨a0, a1⟩ := hh (j + 1) (by omega) hj
    obtain ⟨u0, u1⟩ := hu (j + 1) hj
    unfold fstR
    refine sub_le_sub_left (div_le_div₀ a0 ?_ p i1) _
    nlinarith

theorem fstR_high {h u : ℕ → ℝ} {n : ℕ} (h0 : 0 < s) (h1 : s ≤ 1)
    (hh : ∀ j, 1 ≤ j → j ≤ n → 0 ≤ h j ∧ h j ≤ 1) (hu : ∀ j ≤ n, 0 ≤ u j ∧ u j ≤ 1)
    (hmono : ∀ j < n, u j ≤ u (j + 1)) :
    ∀ j ≤ n, fstR (s + 1 / s) (fun j => (1 - u j) * h j) j ≤ fstR (s + 1 / s) h j + (fstF s (u j) - 1 / s) := by
  intro j
  induction j with
  | zero =>
    intro hn
    have := fstF_low h0 h1 (hu 0 hn).1
    unfold fstR; linarith
  | succ j ih =>
    intro hj
    have i1 := ih (by omega)
    have low := fstR_low h0 h1 hh hu j (by omega)
    have b := (fstR_bounds h0 h1 hh j (by omega)).1
    have i0 : 0 < 1 / s := by positivity
    obtain ⟨a0, a1⟩ := hh (j + 1) (by omega) hj
    obtain ⟨u0, u1⟩ := hu (j + 1) hj
    have m := fstF_mono (s := s) (hmono j (by omega))
    have fl := fstF_low h0 h1 u0
    have fe := fstF_sq h0 u0
    obtain ⟨x, hx⟩ : ∃ x, x = fstR (s + 1 / s) h j := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = fstR (s + 1 / s) (fun j => (1 - u j) * h j) j := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = fstF s (u (j + 1)) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = u (j + 1) := ⟨_, rfl⟩
    rw [← hF, ← hv] at fe
    unfold fstR
    rw [← hx] at b i1 low ⊢
    rw [← hX] at i1 low ⊢
    rw [← hF] at m fl ⊢
    rw [← hv] at u0 u1 ⊢
    have x0 : 0 < x := by linarith
    have X0 : 0 < X := by linarith
    have F0 : 0 < F := by linarith
    have hXx : X ≤ x + (F - 1 / s) := by linarith
    have es : s * (1 / s) = 1 := mul_one_div_cancel h0.ne'
    -- the bracket
    have k1 : 1 / x - (1 - v) / X ≤ F - 1 / s := by
      have t1 : (1 - v) / (x + (F - 1 / s)) ≤ (1 - v) / X := div_le_div_of_nonneg_left (by linarith) X0 hXx
      have y0 : 0 < x + (F - 1 / s) := by linarith
      have t2 : (1 - v) / F = s + 1 / s - F := by rw [div_eq_iff F0.ne']; linarith
      have t3 : (1 - v) / F - (1 - v) / (x + (F - 1 / s)) ≤ s - 1 / x := by
        have e1 : (1 - v) / F - (1 - v) / (x + (F - 1 / s)) =
            (x - 1 / s) * ((1 - v) / (F * (x + (F - 1 / s)))) := by
          obtain ⟨W, hW⟩ : ∃ W, W = x + (F - 1 / s) := ⟨_, rfl⟩
          rw [← hW] at y0 ⊢
          rw [show x - 1 / s = W - F by rw [hW]; ring]
          field_simp
        have e2 : s - 1 / x = (x - 1 / s) * (s / x) := by field_simp
        rw [e1, e2]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [div_le_div_iff₀ (by positivity) x0]
        have g1 : x ≤ x + (F - 1 / s) := by linarith
        have g2 : 1 ≤ s * F := by rw [← es]; exact mul_le_mul_of_nonneg_left fl h0.le
        calc (1 - v) * x ≤ 1 * x := mul_le_mul_of_nonneg_right (by linarith) x0.le
          _ ≤ (s * F) * (x + (F - 1 / s)) := mul_le_mul g2 g1 x0.le (by positivity)
          _ = _ := by ring
      linarith
    have k2 : h (j + 1) * (1 / x - (1 - v) / X) ≤ F - 1 / s :=
      (mul_le_mul_of_nonneg_left k1 a0).trans (mul_le_of_le_one_left (by linarith) a1)
    have e : h (j + 1) * (1 / x - (1 - v) / X) = h (j + 1) / x - (1 - v) * h (j + 1) / X := by ring
    linarith

/-! ### The vertical ratios -/

/-- The deficit against the fixed point, summed over the line. `U j = (E + (2j - α)²)/β²`. -/
theorem fstY_sum {V U : ℕ → ℝ} {r : ℕ} (h0 : 0 < s) (h1 : s ≤ 1) (hU : ∀ j ≤ r, 0 ≤ U j ∧ U j ≤ 1)
    (hV : ∀ j < r, 1 ≤ j → max 0 (fstF s (U (j + 1)) - fstF s (U j)) ≤ V (j + 1) - V j) (hV1 : 0 ≤ V 1) :
    ∀ k < r, (1 - s ^ 2) * ∑ j ∈ range (k + 1), max 0 (fstF s (U (j + 1)) - fstR (s + 1 / s) (fun j => 1 - U j) j) +
      s ^ 2 * max 0 (fstF s (U (k + 1)) - fstR (s + 1 / s) (fun j => 1 - U j) k) ≤ V (k + 1) := by
  intro k
  have i0 : 0 < 1 / s := by positivity
  induction k with
  | zero =>
    intro hk
    have := fstF_high h0 h1 (hU 1 hk).2
    have z : max 0 (fstF s (U (0 + 1)) - fstR (s + 1 / s) (fun j => 1 - U j) 0) = 0 :=
      max_eq_left (by unfold fstR; simpa using this)
    rw [zero_add, sum_range_one, z]; simpa using hV1
  | succ k ih =>
    intro hk
    have i1 := ih (by omega)
    have v := hV (k + 1) hk (by omega)
    obtain ⟨u0, u1⟩ := hU (k + 1) hk.le
    have b := (fstR_bounds (w := fun j => 1 - U j) (n := r) h0 h1
      (fun j _ hj => ⟨by linarith [(hU j hj).2], by linarith [(hU j hj).1]⟩) k (by omega)).1
    have fl := fstF_low h0 h1 u0
    have fe := fstF_sq h0 u0
    rw [sum_range_succ]
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ range (k + 1),
      max 0 (fstF s (U (j + 1)) - fstR (s + 1 / s) (fun j => 1 - U j) j) := ⟨_, rfl⟩
    rw [← hS] at i1 ⊢
    have key : max 0 (fstF s (U (k + 1 + 1)) - fstR (s + 1 / s) (fun j => 1 - U j) (k + 1)) ≤
        s ^ 2 * max 0 (fstF s (U (k + 1)) - fstR (s + 1 / s) (fun j => 1 - U j) k) +
          max 0 (fstF s (U (k + 1 + 1)) - fstF s (U (k + 1))) := by
      refine max_le (by positivity) ?_
      obtain ⟨F, hF⟩ : ∃ F, F = fstF s (U (k + 1)) := ⟨_, rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y, Y = fstR (s + 1 / s) (fun j => 1 - U j) k := ⟨_, rfl⟩
      have eY : fstR (s + 1 / s) (fun j => 1 - U j) (k + 1) = s + 1 / s - (1 - U (k + 1)) / Y := by rw [hY]; rfl
      rw [eY, ← hY, ← hF]
      rw [← hF] at fl fe
      rw [← hY] at b
      have F0 : 0 < F := by linarith
      have Y0 : 0 < Y := by linarith
      have e : F - (s + 1 / s - (1 - U (k + 1)) / Y) = (1 - U (k + 1)) / (F * Y) * (F - Y) := by
        rw [← fe]; field_simp; ring
      have c0 : 0 ≤ (1 - U (k + 1)) / (F * Y) := div_nonneg (by linarith) (by positivity)
      have c1 : (1 - U (k + 1)) / (F * Y) ≤ s ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have es : s * (1 / s) = 1 := mul_one_div_cancel h0.ne'
        have g1 : 1 ≤ s * F := by rw [← es]; exact mul_le_mul_of_nonneg_left fl h0.le
        have g2 : 1 ≤ s * Y := by rw [← es]; exact mul_le_mul_of_nonneg_left b h0.le
        have := mul_le_mul g1 g2 zero_le_one (by positivity)
        linarith
      have m1 := le_max_right 0 (F - Y)
      have m0 := le_max_left 0 (F - Y)
      have m2 := le_max_right 0 (fstF s (U (k + 1 + 1)) - F)
      have t1 := mul_le_mul_of_nonneg_left m1 c0
      have t2 := mul_le_mul_of_nonneg_right c1 m0
      linarith
    linarith

/-- An upper bound from a supersolution, `d = r - j`. -/
theorem fstY_high {U : ℕ → ℝ} {Φ : ℕ → ℝ} {r : ℕ} (h0 : 0 < s) (h1 : s ≤ 1) (hU : ∀ j ≤ r, 0 ≤ U j ∧ U j ≤ 1)
    (hU0 : U 0 = 1) (hΦ0 : ∀ d, 0 ≤ Φ d) (hΦ : ∀ d ≤ r, U (r - d) + s ^ 2 * Φ (d + 1) ≤ Φ d) :
    ∀ j ≤ r, fstR (s + 1 / s) (fun j => 1 - U j) j ≤ 1 / s + Φ (r - j) := by
  intro j
  have i0 : 0 < 1 / s := by positivity
  induction j with
  | zero =>
    intro _
    have := hΦ r le_rfl
    rw [Nat.sub_self, hU0] at this
    have q : 0 ≤ s ^ 2 * Φ (r + 1) := mul_nonneg (sq_nonneg _) (hΦ0 _)
    unfold fstR; rw [Nat.sub_zero]; linarith
  | succ j ih =>
    intro hj
    have i1 := ih (by omega)
    have b := (fstR_bounds (w := fun j => 1 - U j) (n := r) h0 h1
      (fun j _ hj => ⟨by linarith [(hU j hj).2], by linarith [(hU j hj).1]⟩) j (by omega)).1
    obtain ⟨u0, u1⟩ := hU (j + 1) hj
    have p := hΦ (r - (j + 1)) (by omega)
    rw [show r - (r - (j + 1)) = j + 1 by omega, show r - (j + 1) + 1 = r - j by omega] at p
    obtain ⟨ε, hε⟩ : ∃ ε, ε = Φ (r - j) := ⟨_, rfl⟩
    have ε0 : 0 ≤ ε := hε ▸ hΦ0 _
    rw [← hε] at i1 p
    obtain ⟨Y, hY⟩ : ∃ Y, Y = fstR (s + 1 / s) (fun j => 1 - U j) j := ⟨_, rfl⟩
    have eY : fstR (s + 1 / s) (fun j => 1 - U j) (j + 1) = s + 1 / s - (1 - U (j + 1)) / Y := by rw [hY]; rfl
    rw [eY]
    rw [← hY] at i1 b
    have Y0 : 0 < Y := by linarith
    have t : s - s ^ 2 * ε - U (j + 1) ≤ (1 - U (j + 1)) / Y := by
      refine le_trans ?_ (div_le_div_of_nonneg_left (by linarith) Y0 i1)
      rw [le_div_iff₀ (by positivity)]
      have es : s * (1 / s) = 1 := mul_one_div_cancel h0.ne'
      have e1 : (s - s ^ 2 * ε - U (j + 1)) * (1 / s + ε) =
          1 - (s * ε) ^ 2 * 1 * (s / s) - U (j + 1) * (1 / s + ε) + (s ^ 2 * ε ^ 2 - s ^ 2 * ε ^ 2) := by
        field_simp; ring
      rw [e1]
      have i1' : 1 ≤ 1 / s := by rw [le_div_iff₀ h0]; linarith
      have : U (j + 1) * 1 ≤ U (j + 1) * (1 / s + ε) := mul_le_mul_of_nonneg_left (by linarith) u0
      have q : 0 ≤ (s * ε) ^ 2 * 1 * (s / s) := by positivity
      linarith
    linarith

end

/-! ### A rearrangement -/

/-- The numbers `|2j - α|` on an interval with `n` integers dominate `0, 1, …, n - 1` after sorting. -/
theorem first_rearrange {α : ℝ} {G : ℝ → ℝ} {D : ℝ} (hpos : ∀ x, 0 ≤ x → x ≤ D → 0 < G x)
    (hG : ∀ x y, 0 ≤ x → x ≤ y → y ≤ D → G x ≤ G y) : ∀ n p : ℕ,
    (∀ k < n, |2 * ((p + k : ℕ) : ℝ) - α| ≤ D) →
    ∏ k ∈ range n, G k ≤ ∏ k ∈ range n, G |2 * ((p + k : ℕ) : ℝ) - α| := by
  intro n
  induction n with
  | zero => intro p _; simp
  | succ n ih =>
    intro p hD
    have g0 : 0 ≤ ∏ k ∈ range n, G k := by
      refine prod_nonneg fun k hk => (hpos _ (Nat.cast_nonneg k) ?_).le
      have hk := mem_range.1 hk
      -- some point is at distance at least `n`
      have h1 := hD 0 (by omega)
      have h2 := hD n (by omega)
      have h3 := neg_abs_le (2 * ((p + 0 : ℕ) : ℝ) - α)
      have h4 := le_abs_self (2 * ((p + n : ℕ) : ℝ) - α)
      have : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      push_cast at h1 h2 h3 h4
      linarith
    rcases le_or_gt (n : ℝ) |2 * ((p + n : ℕ) : ℝ) - α| with h | h
    · rw [prod_range_succ, prod_range_succ]
      have hn := hD n (by omega)
      exact mul_le_mul (ih p fun k hk => hD k (by omega)) (hG _ _ (Nat.cast_nonneg n) h hn)
        (hpos _ (Nat.cast_nonneg n) (h.trans hn)).le
        (prod_nonneg fun k hk => (hpos _ (abs_nonneg _) (hD k (by have := mem_range.1 hk; omega))).le)
    · have h' : (n : ℝ) ≤ |2 * ((p + 0 : ℕ) : ℝ) - α| := by
        have h3 := neg_abs_le (2 * ((p + 0 : ℕ) : ℝ) - α)
        have h4 := le_abs_self (2 * ((p + n : ℕ) : ℝ) - α)
        push_cast at h h3 h4 ⊢
        linarith
      rw [prod_range_succ, prod_range_succ']
      have hn := hD 0 (by omega)
      have e : ∏ k ∈ range n, G |2 * ((p + (k + 1) : ℕ) : ℝ) - α| =
          ∏ k ∈ range n, G |2 * ((p + 1 + k : ℕ) : ℝ) - α| :=
        prod_congr rfl fun k _ => by rw [show p + (k + 1) = p + 1 + k by ring]
      rw [e]
      exact mul_le_mul (ih (p + 1) fun k hk => by
          have := hD (k + 1) (by omega)
          rwa [show p + (k + 1) = p + 1 + k by ring] at this)
        (hG _ _ (Nat.cast_nonneg n) h' hn) (hpos _ (Nat.cast_nonneg n) (h'.trans hn)).le
        (prod_nonneg fun k hk => (hpos _ (abs_nonneg _) (by
          have := hD (k + 1) (by have := mem_range.1 hk; omega)
          rwa [show p + (k + 1) = p + 1 + k by ring] at this)).le)

end LowerDegrees
