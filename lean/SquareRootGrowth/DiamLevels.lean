/-
"Square-root growth for four outer spins of bounded diameter", Theorem 1.1, the upper bound for each fixed level:
products of tents with separated supports, more of them than the length of the free first row.
-/
import SquareRootGrowth.DiamReduce
import SquareRootGrowth.GrowthLevels

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- A link away from `ℓ = 0` is half of the length of the chain up to a bounded error. -/
lemma lk_dev {b n t E : ℝ} (hn : 0 ≤ n) (hnE : n ^ 2 ≤ E) (hnt : n ≤ t) (ht : 1 ≤ t) (htb : t ≤ b) :
    |√(linkSq b n t) - b / 2| ≤ t ^ 2 / b + (E + 1) * b / t ^ 2 := by
  have hb : 0 < b := by linarith
  have h3 : (0 : ℝ) < 4 * t ^ 2 - 1 := by nlinarith
  have hbt : t ^ 2 ≤ b ^ 2 := by nlinarith
  have hE : 0 ≤ E := (sq_nonneg n).trans hnE
  have h0 : 0 ≤ linkSq b n t := div_nonneg (mul_nonneg (by linarith) (by nlinarith)) h3.le
  refine dev_of_sq (Real.sqrt_nonneg _) hb ?_
  rw [Real.sq_sqrt h0]
  have e : linkSq b n t - b ^ 2 / 4 = -(t ^ 2 / 4) + (b ^ 2 - t ^ 2) * (1 / 4 - n ^ 2) / (4 * t ^ 2 - 1) := by
    have h : linkSq b n t = (b ^ 2 - t ^ 2) / 4 + (b ^ 2 - t ^ 2) * (1 / 4 - n ^ 2) / (4 * t ^ 2 - 1) := by
      unfold linkSq
      rw [div_eq_iff h3.ne', add_mul, div_mul_cancel₀ _ h3.ne']; ring
    rw [h]; ring
  have e2 : (t ^ 2 / b + (E + 1) * b / t ^ 2) * b / 2 = t ^ 2 / 2 + (E + 1) * b ^ 2 / (2 * t ^ 2) := by
    field_simp
  have h4 : |(b ^ 2 - t ^ 2) * (1 / 4 - n ^ 2) / (4 * t ^ 2 - 1)| ≤ (E + 1) * b ^ 2 / (2 * t ^ 2) := by
    rw [abs_div, abs_of_pos h3, abs_mul, abs_of_nonneg (by linarith : 0 ≤ b ^ 2 - t ^ 2)]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith)
    have h5 : |1 / 4 - n ^ 2| ≤ E + 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg n]
    calc _ ≤ b ^ 2 * (E + 1) := mul_le_mul (by nlinarith) h5 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [e, e2]
  have h5 := abs_le.1 h4
  have h6 := sq_nonneg t
  rw [abs_le]; constructor <;> linarith

/-- The numbers of the trial blocks: the scale `s` against the common spin and the lengths of the chains. -/
structure Scale (c : Spins) (N s : ℕ) (E p₀ p₁ : ℝ) : Prop where
  pos : 1 ≤ s
  low : 8 * s ≤ c.S
  high : c.S ≤ 16 * s
  hp₀ : 0 < p₀
  hp₁ : 0 < p₁
  bot : p₀ * c.b ≤ (s : ℝ) ^ 2 ∧ p₀ * c.a ≤ (s : ℝ) ^ 2
  top : (s : ℝ) ^ 2 ≤ p₁ * c.b ∧ (s : ℝ) ^ 2 ≤ p₁ * c.a
  m_le : c.m ^ 2 ≤ E
  n_le : c.n ^ 2 ≤ E
  ms : 2 * c.m ≤ s
  ns : 2 * c.n ≤ s
  ab : |c.a - c.b| ≤ E
  cap : (4 * N + 13 : ℝ) * s ≤ c.a ∧ (4 * N + 13 : ℝ) * s ≤ c.b

variable {c : Spins} {N s : ℕ} {E p₀ p₁ : ℝ}

/-- The bound of the link errors. -/
noncomputable def dv (N : ℕ) (E p₀ p₁ : ℝ) : ℝ := (4 * N + 13) ^ 2 * p₁ + (E + 1) / p₀ + E

lemma dv_aux {b n t : ℝ} (hs : 1 ≤ s) (hp : 0 < p₀) (hn0 : 0 ≤ n) (hnE : n ^ 2 ≤ E) (hns : 2 * n ≤ s)
    (hbot : p₀ * b ≤ (s : ℝ) ^ 2) (htop : (s : ℝ) ^ 2 ≤ p₁ * b) (hcap : (4 * N + 13 : ℝ) * s ≤ b)
    (h1 : s ≤ t) (h2 : t ≤ (4 * N + 13) * s) :
    |√(linkSq b n t) - b / 2| ≤ (4 * N + 13) ^ 2 * p₁ + (E + 1) / p₀ := by
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hE : 0 ≤ E := (sq_nonneg n).trans hnE
  have hb : 0 < b := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  refine (lk_dev hn0 hnE (by linarith) (by linarith) (h2.trans hcap)).trans (add_le_add ?_ ?_)
  · rw [div_le_iff₀ hb]
    calc t ^ 2 ≤ ((4 * N + 13) * s) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = (4 * N + 13) ^ 2 * (s : ℝ) ^ 2 := by ring
      _ ≤ (4 * N + 13) ^ 2 * (p₁ * b) := mul_le_mul_of_nonneg_left htop (by positivity)
      _ = _ := by ring
  · rw [div_le_div_iff₀ (by nlinarith) hp]
    have h3 : (s : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    calc _ = (E + 1) * (p₀ * b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hbot.trans h3) (by linarith)

lemma dv_x (h : Scale c N s E p₀ p₁) {t : ℝ} (h1 : s ≤ t) (h2 : t ≤ (4 * N + 13) * s) :
    |xk c t - c.b / 2| ≤ dv N E p₀ p₁ := by
  have hE : 0 ≤ E := (abs_nonneg _).trans h.ab
  have := dv_aux h.pos h.hp₀ (by unfold Spins.n; positivity) h.n_le h.ns h.bot.1 h.top.1 h.cap.2 h1 h2
  unfold xk dv; linarith

lemma dv_y (h : Scale c N s E p₀ p₁) {t : ℝ} (h1 : s ≤ t) (h2 : t ≤ (4 * N + 13) * s) :
    |yl c t - c.b / 2| ≤ dv N E p₀ p₁ := by
  have h3 := abs_le.1 (dv_aux h.pos h.hp₀ (by unfold Spins.m; positivity) h.m_le h.ms h.bot.2 h.top.2 h.cap.1 h1 h2)
  have h4 := abs_le.1 h.ab
  unfold yl dv; rw [abs_le]; constructor <;> linarith

lemma block_le {j : ℕ} (hj : j < N) : 4 * s * j + 4 * s ≤ 4 * N * s := by
  calc 4 * s * j + 4 * s = 4 * s * (j + 1) := by ring
    _ ≤ 4 * s * N := Nat.mul_le_mul_left _ hj
    _ = _ := by ring

/-- A block stays inside the rectangle. -/
lemma block_nds (hc : Fit c) (h : Scale c N s E p₀ p₁) {j i l : ℕ} (hj : j < N) (hi1 : 4 * s * j + s < i)
    (hi2 : i < 4 * s * j + 3 * s) (hl1 : s < l) (hl2 : l < 3 * s) : (i, l) ∈ nds c := by
  have hb := block_le (s := s) hj
  have h1 := h.low; have h2 := h.high
  have hm : (4 : ℝ) * c.m ≤ 2 * s := by linarith [h.ms]
  have hn : (4 : ℝ) * c.n ≤ 2 * s := by linarith [h.ns]
  have m1 : |(c.a₂ : ℤ) - c.a₃| ≤ s := by
    have : 2 * |(c.a₂ : ℝ) - c.a₃| ≤ 2 * s := by unfold Spins.m at hm; linarith
    exact_mod_cast (show |(c.a₂ : ℝ) - c.a₃| ≤ s by linarith)
  have n1 : |(c.a₄ : ℤ) - c.a₅| ≤ s := by
    have : 2 * |(c.a₄ : ℝ) - c.a₅| ≤ 2 * s := by unfold Spins.n at hn; linarith
    exact_mod_cast (show |(c.a₄ : ℝ) - c.a₅| ≤ s by linarith)
  have a1 : 2 * (4 * N + 13) * s ≤ c.a₂ + c.a₃ + 2 := by
    have := h.cap.1; unfold Spins.a at this
    exact_mod_cast (show (2 * (4 * N + 13) * s : ℝ) ≤ c.a₂ + c.a₃ + 2 by linarith)
  have b1 : 2 * (4 * N + 13) * s ≤ c.a₄ + c.a₅ + 2 := by
    have := h.cap.2; unfold Spins.b at this
    exact_mod_cast (show (2 * (4 * N + 13) * s : ℝ) ≤ c.a₄ + c.a₅ + 2 by linarith)
  have e : 2 * (4 * N + 13) * s = 2 * (4 * N * s) + 26 * s := by ring
  rw [abs_le] at m1 n1
  rw [mem_nds hc]
  have := h.pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

lemma trialW_onNds (hc : Fit c) (h : Scale c N s E p₀ p₁) {j : ℕ} (hj : j < N) : OnNds c (trialW s j) := by
  intro i l hp
  refine trialW_zero h.pos ?_
  by_contra hcon
  push Not at hcon
  exact hp (block_nds hc h hj hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2)

/-- The outputs of one block. -/
lemma block_cell (h : Scale c N s E p₀ p₁) {j : ℕ} (hj : j < N) {i l : ℕ} (hi1 : 4 * s * j + s ≤ i)
    (hi2 : i < 4 * s * j + 3 * s) (hl1 : s ≤ l) (hl2 : 2 * l ≤ c.S) :
    |czZ c (trialW s j) i l| ≤ 1 / (2 * p₀) + 4 * dv N E p₀ p₁ := by
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast h.pos
  have hs0 : (0 : ℝ) < s := by linarith
  have hb := block_le (s := s) hj
  have h2 := h.high
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hir : (i : ℝ) + 1 ≤ 4 * N * s := by exact_mod_cast (show i + 1 ≤ 4 * N * s by omega)
  have hir1 : (s : ℝ) ≤ i := by exact_mod_cast (show s ≤ i by omega)
  have hlr1 : (s : ℝ) ≤ l := by exact_mod_cast hl1
  have hlr2 : (2 : ℝ) * l ≤ c.S := by exact_mod_cast hl2
  have hSr : (c.S : ℝ) ≤ 16 * s := by exact_mod_cast h2
  have hb0 : 0 < c.b := by have := h.cap.2; nlinarith
  have hZ := four_bound (A := c.b / 2) (e := 1 / s) (δ := dv N E p₀ p₁) (by positivity)
    (dv_x h (t := (i : ℝ) + l + 1) (by linarith) (by nlinarith)) (dv_x h (t := (i : ℝ) + l) (by linarith) (by nlinarith))
    (dv_y h (t := ll c.S i l) (by unfold ll; linarith) (by unfold ll; nlinarith))
    (dv_y h (t := ll c.S i l + 1) (by unfold ll; linarith) (by unfold ll; nlinarith))
    (tent_nonneg s ((i : ℝ) - 4 * s * j)) (tent_le_one _ _) (tent_nonneg s ((i : ℝ) - 4 * s * j + 1))
    (tent_le_one _ _) (tent_nonneg s (l : ℝ)) (tent_le_one _ _) (tent_nonneg s ((l : ℝ) + 1)) (tent_le_one _ _)
    (tent_lip hs0 _) (tent_lip hs0 _)
  have e : c.b / 2 * (1 / s * (1 / s)) ≤ 1 / (2 * p₀) := by
    have hp := h.hp₀
    rw [show c.b / 2 * (1 / s * (1 / s)) = c.b / (2 * (s : ℝ) ^ 2) by field_simp, div_le_div_iff₀ (by positivity)
      (by positivity)]
    linarith [h.bot.1]
  unfold czZ trialW
  push_cast
  rw [show (i : ℝ) + 1 - 4 * s * j = i - 4 * s * j + 1 by ring]
  exact hZ.trans (by linarith)

lemma block_cell_zero (hs : 0 < s) {j i l : ℕ} (hz : ¬(4 * s * j + s ≤ i ∧ i < 4 * s * j + 3 * s ∧ s ≤ l)) :
    czZ c (trialW s j) i l = 0 := by
  have : ∀ i' l', i ≤ i' → i' ≤ i + 1 → l ≤ l' → l' ≤ l + 1 → trialW s j i' l' = 0 :=
    fun i' l' _ _ _ _ => trialW_zero hs (by omega)
  unfold czZ
  rw [this i l (by omega) (by omega) (by omega) (by omega), this (i + 1) l (by omega) (by omega) (by omega) (by omega),
    this i (l + 1) (by omega) (by omega) (by omega) (by omega),
    this (i + 1) (l + 1) (by omega) (by omega) (by omega) (by omega)]
  ring

lemma Do_le {S i l : ℕ} {Q : ℝ} (hl : 2 * l ≤ S) (_hS : 1 ≤ S) (h : 2 * (i : ℝ) + S + 2 ≤ Q) : Do S i l ≤ Q ^ 2 := by
  have h1 := (dd_two (2 * i) (S - 2 * l) (2 * l) (by omega)).2
  have e : ((S - 2 * l : ℕ) : ℝ) = S - 2 * l := by push_cast [hl]; ring
  rw [e] at h1
  have hl' : (2 : ℝ) * l ≤ S := by exact_mod_cast hl
  have h2 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  push_cast at h1
  exact h1.trans (four_factor (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith))

lemma Ds_le {S i l : ℕ} {Q : ℝ} (hi : 1 ≤ i) (hl0 : 1 ≤ l) (hl : 2 * l ≤ S + 1) (hS : 1 ≤ S)
    (h : 2 * (i : ℝ) + S + 2 ≤ Q) : Ds S i l ≤ Q ^ 2 := by
  have h1 := (dd_two (2 * i - 1) (S + 1 - 2 * l) (2 * l - 1) (by omega)).2
  have e : ((S + 1 - 2 * l : ℕ) : ℝ) = S + 1 - 2 * l := by push_cast [hl]; ring
  have e1 : ((2 * i - 1 : ℕ) : ℝ) = 2 * i - 1 := by push_cast [show 1 ≤ 2 * i by omega]; ring
  have e3 : ((2 * l - 1 : ℕ) : ℝ) = 2 * l - 1 := by push_cast [show 1 ≤ 2 * l by omega]; ring
  rw [e, e1, e3] at h1
  have hl' : (2 : ℝ) * l ≤ S + 1 := by exact_mod_cast hl
  have h2 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h3 : (1 : ℝ) ≤ l := by exact_mod_cast hl0
  exact h1.trans (four_factor (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith))

end SquareRootGrowth.Diam
