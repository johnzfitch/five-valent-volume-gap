/-
"The Volume Gap at Five-Valent Vertices", Appendix D: the parts of the slice `j₁ = 1` that do not
use the pencil itself. The discrete Hardy inequality (Lemma D.1), the ground-state substitution for
sums over a chain, and the inequality for integers behind the lower bound for two different pairs.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace VolumeGap

open Finset

/-! ### Lemma D.1 -/

/-- One step of the sum of `1 / √τ`: `a / √(t + a) ≤ 2 (√(t + a) - √t)`. -/
lemma div_sqrt_le_sub {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) :
    a ≤ 2 * √(t + a) * (√(t + a) - √t) := by
  have h1 := Real.sq_sqrt ht
  have h2 := Real.sq_sqrt (add_nonneg ht ha)
  nlinarith [sq_nonneg (√(t + a) - √t)]

/-- The proof of `discrete_hardy`, with the weights `√τ`. -/
theorem discrete_hardy_aux {n : ℕ} {A μ : ℕ → ℝ} (hA : ∀ k < n, 0 < A k) (hμ : ∀ k < n, 0 ≤ μ k)
    {Bd : ℝ} (hB : ∀ k < n, (∑ j ∈ range (k + 1), 1 / A j) * ∑ j ∈ Ico k n, μ j ≤ Bd)
    {Φ : ℕ → ℝ} (h0 : Φ 0 = 0) :
    ∑ k ∈ range n, μ k * Φ (k + 1) ^ 2 ≤ 4 * Bd * ∑ k ∈ range n, A k * (Φ (k + 1) - Φ k) ^ 2 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, τ = fun k => ∑ j ∈ range k, 1 / A j := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ, M = fun k => ∑ j ∈ Ico k n, μ j := ⟨_, rfl⟩
  have hτs : ∀ k, τ (k + 1) = τ k + 1 / A k := fun k => by rw [hτ]; exact sum_range_succ _ _
  have hτ0 : ∀ k ≤ n, 0 ≤ τ k := fun k hk => by
    rw [hτ]
    exact sum_nonneg fun j hj => (one_div_pos.2 (hA j (by have := mem_range.1 hj; omega))).le
  have hτp : ∀ k < n, 0 < τ (k + 1) := fun k hk => by
    rw [hτs]; exact add_pos_of_nonneg_of_pos (hτ0 k hk.le) (one_div_pos.2 (hA k hk))
  have hMs : ∀ k < n, M k = M (k + 1) + μ k := fun k hk => by
    rw [hM]; dsimp only; rw [sum_eq_sum_Ico_succ_bot hk, add_comm]
  have hM0 : ∀ k, 0 ≤ M k := fun k => by
    rw [hM]; exact sum_nonneg fun j hj => hμ j (mem_Ico.1 hj).2
  have hB' : ∀ k < n, τ (k + 1) * M k ≤ Bd := fun k hk => by rw [hτ, hM]; exact hB k hk
  -- the weighted Cauchy-Schwarz inequality
  have hS : ∀ k ≤ n, ∑ j ∈ range k, 1 / (A j * √(τ (j + 1))) ≤ 2 * √(τ k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hp := Real.sqrt_pos.2 (hτp k hk)
      have h1 := div_sqrt_le_sub (hτ0 k (by omega)) (one_div_pos.2 (hA k hk)).le
      rw [← hτs] at h1
      have h2 : 1 / (A k * √(τ (k + 1))) ≤ 2 * (√(τ (k + 1)) - √(τ k)) := by
        rw [← div_div, div_le_iff₀ hp]; linarith
      rw [sum_range_succ]
      linarith [ih (by omega)]
  have hCS : ∀ k < n, Φ (k + 1) ^ 2 ≤ 2 * √(τ (k + 1)) *
      ∑ j ∈ range (k + 1), A j * (Φ (j + 1) - Φ j) ^ 2 * √(τ (j + 1)) := by
    intro k hk
    have h1 : Φ (k + 1) = ∑ j ∈ range (k + 1), (Φ (j + 1) - Φ j) := by
      rw [sum_range_sub, h0, sub_zero]
    have hlt : ∀ j ∈ range (k + 1), j < n := fun j hj => by have := mem_range.1 hj; omega
    have h2 : (∑ j ∈ range (k + 1), (Φ (j + 1) - Φ j)) ^ 2 ≤
        (∑ j ∈ range (k + 1), 1 / (A j * √(τ (j + 1)))) *
          ∑ j ∈ range (k + 1), A j * (Φ (j + 1) - Φ j) ^ 2 * √(τ (j + 1)) := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j hj => ?_) (fun j hj => ?_) fun j hj => ?_
      · have := hA j (hlt j hj); positivity
      · have := hA j (hlt j hj); positivity
      · have h3 := hA j (hlt j hj)
        have h4 := Real.sqrt_pos.2 (hτp j (hlt j hj))
        refine le_of_eq ?_
        field_simp
    rw [← h1] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (hS _ hk) (sum_nonneg fun j hj => ?_))
    have := hA j (hlt j hj); positivity
  -- the tails
  have hT1 : ∀ k < n, μ k * √(τ (k + 1)) ≤ 2 * √Bd * (√(M k) - √(M (k + 1))) := by
    intro k hk
    have hμk := hμ k hk
    have h1 := div_sqrt_le_sub (hM0 (k + 1)) hμk
    rw [← hMs k hk] at h1
    rcases (hM0 k).eq_or_lt with h | h
    · have h2 := hMs k hk
      have h3 := hM0 (k + 1)
      have h4 : μ k = 0 := by linarith
      have h5 : M (k + 1) = 0 := by linarith
      rw [h4, ← h, h5]; simp
    · have hp := Real.sqrt_pos.2 h
      have h2 : √(τ (k + 1)) * √(M k) ≤ √Bd := by
        rw [← Real.sqrt_mul (hτp k hk).le]; exact Real.sqrt_le_sqrt (hB' k hk)
      refine le_of_mul_le_mul_right ?_ hp
      calc μ k * √(τ (k + 1)) * √(M k) = μ k * (√(τ (k + 1)) * √(M k)) := by ring
        _ ≤ μ k * √Bd := mul_le_mul_of_nonneg_left h2 hμk
        _ ≤ (2 * √(M k) * (√(M k) - √(M (k + 1)))) * √Bd :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = _ := by ring
  have hT : ∀ d j, j + d = n → ∑ k ∈ Ico j n, μ k * √(τ (k + 1)) ≤ 2 * √Bd * √(M j) := by
    intro d
    induction d with
    | zero => intro j hj; rw [show j = n by omega]; simp; positivity
    | succ d ih =>
      intro j hj
      rw [sum_eq_sum_Ico_succ_bot (show j < n by omega)]
      linarith [ih (j + 1) (by omega), hT1 j (by omega)]
  have hT2 : ∀ j < n, √(τ (j + 1)) * ∑ k ∈ Ico j n, μ k * √(τ (k + 1)) ≤ 2 * Bd := by
    intro j hj
    have hBd : 0 ≤ Bd := (mul_nonneg (hτp j hj).le (hM0 j)).trans (hB' j hj)
    have h2 : √(τ (j + 1)) * √(M j) ≤ √Bd := by
      rw [← Real.sqrt_mul (hτp j hj).le]; exact Real.sqrt_le_sqrt (hB' j hj)
    calc _ ≤ √(τ (j + 1)) * (2 * √Bd * √(M j)) :=
          mul_le_mul_of_nonneg_left (hT (n - j) j (by omega)) (Real.sqrt_nonneg _)
      _ = 2 * √Bd * (√(τ (j + 1)) * √(M j)) := by ring
      _ ≤ 2 * √Bd * √Bd := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * Bd := by rw [mul_assoc, Real.mul_self_sqrt hBd]
  calc ∑ k ∈ range n, μ k * Φ (k + 1) ^ 2
      ≤ ∑ k ∈ range n, ∑ j ∈ range (k + 1),
          2 * (μ k * √(τ (k + 1))) * (A j * (Φ (j + 1) - Φ j) ^ 2 * √(τ (j + 1))) := by
        refine sum_le_sum fun k hk => ?_
        have hk := mem_range.1 hk
        rw [← mul_sum]
        calc _ ≤ μ k * _ := mul_le_mul_of_nonneg_left (hCS k hk) (hμ k hk)
          _ = _ := by ring
    _ = ∑ j ∈ range n, ∑ k ∈ Ico j n,
          2 * (μ k * √(τ (k + 1))) * (A j * (Φ (j + 1) - Φ j) ^ 2 * √(τ (j + 1))) := by
        refine sum_comm' fun k j => ?_
        simp only [mem_range, mem_Ico]; omega
    _ ≤ ∑ j ∈ range n, 4 * Bd * (A j * (Φ (j + 1) - Φ j) ^ 2) := by
        refine sum_le_sum fun j hj => ?_
        have hj := mem_range.1 hj
        have hAj := hA j hj
        have h1 := mul_le_mul_of_nonneg_left (hT2 j hj)
          (show 0 ≤ 2 * (A j * (Φ (j + 1) - Φ j) ^ 2) by positivity)
        rw [← sum_mul, ← mul_sum]
        linarith
    _ = _ := (mul_sum _ _ _).symm

/-! ### Sums over a chain -/

/-- Summation by parts. -/
lemma sum_by_parts (f K : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (n + 1), f i * (K (i + 1) - K i) =
      ∑ i ∈ range n, (f i - f (i + 1)) * K (i + 1) + f n * K (n + 1) - f 0 * K 0 := by
  induction n with
  | zero => simp; ring
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ _ n]; ring

/-- The ground-state substitution on one edge, for a comparison function `w ≥ 0` with the values
`u`, `w` at the ends. -/
lemma sub_mul_sub_le_sq {x y u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hx : u = 0 → x = 0)
    (hy : w = 0 → y = 0) : (w - u) * (y ^ 2 / w - x ^ 2 / u) ≤ (y - x) ^ 2 := by
  rcases hu.eq_or_lt with h | h
  · rw [← h, hx h.symm]
    rcases hw.eq_or_lt with h' | h'
    · rw [← h', hy h'.symm]; simp
    · field_simp; simp
  · rcases hw.eq_or_lt with h' | h'
    · rw [← h', hy h'.symm]; field_simp; simp
    · have : (y - x) ^ 2 - (w - u) * (y ^ 2 / w - x ^ 2 / u) = (y * u - x * w) ^ 2 / (u * w) := by
        field_simp; ring
      have : 0 ≤ (y * u - x * w) ^ 2 / (u * w) := by positivity
      linarith

/-- On one edge the form dominates `|P₁ - P₂| |y² - x²| / (4 e)`. -/
lemma edge_lower {r s e x y g : ℝ} (he : 0 < e)
    (hg : |g| ≤ |r ^ 2 - s ^ 2|) :
    g / (4 * e) * (y ^ 2 - x ^ 2) ≤
      (r + s) ^ 2 / (8 * e) * (y - x) ^ 2 + (r - s) ^ 2 / (8 * e) * (y + x) ^ 2 := by
  have h1 : g * (y ^ 2 - x ^ 2) ≤ |r ^ 2 - s ^ 2| * |y ^ 2 - x ^ 2| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hg (abs_nonneg _)
  have h2 : 2 * (|r ^ 2 - s ^ 2| * |y ^ 2 - x ^ 2|) ≤
      ((r + s) * (y - x)) ^ 2 + ((r - s) * (y + x)) ^ 2 := by
    rw [← abs_mul, show (r ^ 2 - s ^ 2) * (y ^ 2 - x ^ 2) =
      ((r + s) * (y - x)) * ((r - s) * (y + x)) by ring, abs_mul]
    nlinarith [sq_nonneg (|(r + s) * (y - x)| - |(r - s) * (y + x)|),
      sq_abs ((r + s) * (y - x)), sq_abs ((r - s) * (y + x))]
  have h3 : (r + s) ^ 2 / (8 * e) * (y - x) ^ 2 + (r - s) ^ 2 / (8 * e) * (y + x) ^ 2 -
      g / (4 * e) * (y ^ 2 - x ^ 2) =
      (((r + s) * (y - x)) ^ 2 + ((r - s) * (y + x)) ^ 2 - 2 * (g * (y ^ 2 - x ^ 2))) / (8 * e) := by
    field_simp; ring
  have h4 : 0 ≤ (((r + s) * (y - x)) ^ 2 + ((r - s) * (y + x)) ^ 2 -
      2 * (g * (y ^ 2 - x ^ 2))) / (8 * e) := div_nonneg (by linarith) (by positivity)
  linarith

/-! ### The inequality for two different pairs -/

/-- `pairs_ineq` for `N₁ ≤ N₂`. -/
lemma pairs_ineq_aux {N₁ N₂ m₁ m₂ L : ℤ} (hN : N₁ ≤ N₂) (h1 : 0 ≤ m₁) (h2 : 0 ≤ m₂) (h3 : m₁ ≤ L)
    (h4 : m₂ ≤ L) (h5 : L + 2 ≤ N₁) (hL : 1 ≤ L) (p1 : N₁ % 2 = L % 2) (p2 : N₂ % 2 = L % 2)
    (p3 : m₁ % 2 = L % 2) (p4 : m₂ % 2 = L % 2) (hne : N₁ = N₂ → m₁ < m₂) :
    32 * (L + 1) ≤ |N₂ ^ 2 + m₂ ^ 2 - N₁ ^ 2 - m₁ ^ 2| * (L * (L + 2)) +
      |N₂ ^ 2 * m₂ ^ 2 - N₁ ^ 2 * m₁ ^ 2| := by
  have hx : 0 ≤ L * (L + 2) := by positivity
  have key : ∀ σ π : ℤ, |σ| ≤ 1 → |π| ≤ 1 →
      σ * (N₂ ^ 2 + m₂ ^ 2 - N₁ ^ 2 - m₁ ^ 2) * (L * (L + 2)) +
        π * (N₂ ^ 2 * m₂ ^ 2 - N₁ ^ 2 * m₁ ^ 2) ≤
      |N₂ ^ 2 + m₂ ^ 2 - N₁ ^ 2 - m₁ ^ 2| * (L * (L + 2)) +
        |N₂ ^ 2 * m₂ ^ 2 - N₁ ^ 2 * m₁ ^ 2| := by
    intro σ π hσ hπ
    have a : ∀ s z : ℤ, |s| ≤ 1 → s * z ≤ |z| := fun s z hs => by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]; nlinarith [abs_nonneg z]
    exact add_le_add (mul_le_mul_of_nonneg_right (a _ _ hσ) hx) (a _ _ hπ)
  rcases hN.eq_or_lt with rfl | hN'
  · -- equal `n`
    have hm := hne rfl
    have hL2 : 2 ≤ L := by omega
    refine le_trans ?_ (key 1 1 (by norm_num) (by norm_num))
    have hv : 4 ≤ m₂ ^ 2 - m₁ ^ 2 := by nlinarith [show m₁ + 2 ≤ m₂ by omega]
    have hN2 : (L + 2) ^ 2 ≤ N₁ ^ 2 := by nlinarith
    have : 4 * (L * (L + 2) + (L + 2) ^ 2) ≤ (m₂ ^ 2 - m₁ ^ 2) * (L * (L + 2) + N₁ ^ 2) :=
      mul_le_mul hv (by linarith) (by positivity) (by linarith)
    nlinarith
  · have hu : 4 * L + 12 ≤ N₂ ^ 2 - N₁ ^ 2 := by nlinarith [show N₁ + 2 ≤ N₂ by omega]
    have hN2 : (L + 2) ^ 2 ≤ N₁ ^ 2 := by nlinarith
    rcases le_or_gt m₁ m₂ with hm | hm
    · refine le_trans ?_ (key 1 1 (by norm_num) (by norm_num))
      have hv : 0 ≤ m₂ ^ 2 - m₁ ^ 2 := by nlinarith
      have e : 1 * (N₂ ^ 2 + m₂ ^ 2 - N₁ ^ 2 - m₁ ^ 2) * (L * (L + 2)) +
          1 * (N₂ ^ 2 * m₂ ^ 2 - N₁ ^ 2 * m₁ ^ 2) =
          (N₂ ^ 2 - N₁ ^ 2) * (L * (L + 2) + m₂ ^ 2) +
            (m₂ ^ 2 - m₁ ^ 2) * (L * (L + 2) + N₁ ^ 2) := by ring
      rw [e]
      have h6 : 0 ≤ (m₂ ^ 2 - m₁ ^ 2) * (L * (L + 2) + N₁ ^ 2) := by positivity
      rcases (show L = 1 ∨ 2 ≤ L by omega) with rfl | hL2
      · have : 1 ≤ m₂ := by omega
        nlinarith
      · have h7 : (4 * L + 12) * (L * (L + 2)) ≤
            (N₂ ^ 2 - N₁ ^ 2) * (L * (L + 2) + m₂ ^ 2) :=
          mul_le_mul hu (by nlinarith) hx (by linarith)
        nlinarith
    · have hL2 : 2 ≤ L := by omega
      have hm2 : m₂ ^ 2 ≤ (L - 2) ^ 2 := by nlinarith [show m₂ ≤ L - 2 by omega]
      have hv : 0 < m₁ ^ 2 - m₂ ^ 2 := by nlinarith
      rcases le_or_gt (m₁ ^ 2 - m₂ ^ 2) (N₂ ^ 2 - N₁ ^ 2) with h | h
      · refine le_trans ?_ (key 1 (-1) (by norm_num) (by norm_num))
        have e : 1 * (N₂ ^ 2 + m₂ ^ 2 - N₁ ^ 2 - m₁ ^ 2) * (L * (L + 2)) +
            -1 * (N₂ ^ 2 * m₂ ^ 2 - N₁ ^ 2 * m₁ ^ 2) =
            (N₂ ^ 2 - N₁ ^ 2) * (L * (L + 2) - m₂ ^ 2) +
              (m₁ ^ 2 - m₂ ^ 2) * (N₁ ^ 2 - L * (L + 2)) := by ring
        rw [e]
        have h6 : 0 ≤ (m₁ ^ 2 - m₂ ^ 2) * (N₁ ^ 2 - L * (L + 2)) :=
          mul_nonneg hv.le (by nlinarith)
        have h7 : (4 * L + 12) * (6 * L - 4) ≤ (N₂ ^ 2 - N₁ ^ 2) * (L * (L + 2) - m₂ ^ 2) :=
          mul_le_mul hu (by nlinarith) (by linarith) (by linarith)
        nlinarith
      · refine le_trans ?_ (key (-1) (-1) (by norm_num) (by norm_num))
        have e : -1 * (N₂ ^ 2 + m₂ ^ 2 - N₁ ^ 2 - m₁ ^ 2) * (L * (L + 2)) +
            -1 * (N₂ ^ 2 * m₂ ^ 2 - N₁ ^ 2 * m₁ ^ 2) =
            (N₂ ^ 2 - N₁ ^ 2) * (N₁ ^ 2 - m₂ ^ 2) +
              (m₁ ^ 2 - m₂ ^ 2 - (N₂ ^ 2 - N₁ ^ 2)) * (L * (L + 2) + N₁ ^ 2) := by ring
        rw [e]
        have h6 : 0 ≤ (m₁ ^ 2 - m₂ ^ 2 - (N₂ ^ 2 - N₁ ^ 2)) * (L * (L + 2) + N₁ ^ 2) :=
          mul_nonneg (by linarith) (by positivity)
        have h7 : (4 * L + 12) * (8 * L) ≤ (N₂ ^ 2 - N₁ ^ 2) * (N₁ ^ 2 - m₂ ^ 2) :=
          mul_le_mul hu (by nlinarith) (by linarith) (by linarith)
        nlinarith

/-- For two different pairs, in doubled labels `N_i = 2 n_i`, `m_i`, and every label `L = 2 ℓ` of a
diagonal site: `|α| ℓ(ℓ+1) + |β| ≥ 2 (2ℓ + 1)`, multiplied by `16`. -/
lemma pairs_ineq {N₁ N₂ m₁ m₂ L : ℤ} (h1 : 0 ≤ m₁) (h2 : 0 ≤ m₂) (h3 : m₁ ≤ L)
    (h4 : m₂ ≤ L) (h5 : L + 2 ≤ N₁) (h6 : L + 2 ≤ N₂) (hL : 1 ≤ L) (p1 : N₁ % 2 = L % 2)
    (p2 : N₂ % 2 = L % 2) (p3 : m₁ % 2 = L % 2) (p4 : m₂ % 2 = L % 2)
    (hne : ¬(N₁ = N₂ ∧ m₁ = m₂)) :
    32 * (L + 1) ≤ |N₂ ^ 2 + m₂ ^ 2 - N₁ ^ 2 - m₁ ^ 2| * (L * (L + 2)) +
      |N₂ ^ 2 * m₂ ^ 2 - N₁ ^ 2 * m₁ ^ 2| := by
  by_cases h : N₁ < N₂ ∨ (N₁ = N₂ ∧ m₁ < m₂)
  · exact pairs_ineq_aux (by omega) h1 h2 h3 h4 h5 hL p1 p2 p3 p4 (by omega)
  · have := pairs_ineq_aux (N₁ := N₂) (N₂ := N₁) (m₁ := m₂) (m₂ := m₁) (by omega) h2 h1 h4 h3 h6 hL
      p2 p1 p4 p3 (by omega)
    rw [abs_sub_comm (N₂ ^ 2 * m₂ ^ 2), show N₂ ^ 2 + m₂ ^ 2 - N₁ ^ 2 - m₁ ^ 2 =
      -(N₁ ^ 2 + m₁ ^ 2 - N₂ ^ 2 - m₂ ^ 2) by ring, abs_neg]
    exact this

end VolumeGap
