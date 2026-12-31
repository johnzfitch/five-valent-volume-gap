/-
"The Sharp Slope on Every Fixed-Difference Ray", Proposition 8.1 (the cost of the transfer) and
Theorem 9.1 (the logarithm is necessary).
-/
import SharpSlope.Extension
import SharpSlope.TailMain

namespace SharpSlope

open Finset VolumeGap ThreeSpin Filter Topology

/-! ### FROZEN definitions and statements -/

/-- `N = B / (η_C + |r - a|)`, `a = A + 1/2`, `η_C = √(C² - a²)`, in doubled labels. -/
noncomputable def tailN (b m a r : ℕ) : ℝ :=
  (b : ℝ) / (√(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) + |2 * (r : ℝ) - (a + 1)|)

/-- **Proposition 8.1**, the bound `𝒞 = O_m(1 + log(1 + N))`. -/
theorem transfer_cost_le {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, ∀ a b r : ℕ, 1 ≤ a → a < b → a % 2 = b % 2 →
    r ≤ a → shellCost m r (transfer b m a r m) ≤ K * (1 + Real.log (1 + tailN b m a r)) := by
  obtain ⟨K, hK, h⟩ := transfer_cost_log hm
  refine ⟨(m : ℝ) ^ 2 / 2 + K, fun a b r _ hab hpar hr => ?_⟩
  have h1 := (abs_le.1 (h a b r (by omega) hr)).2
  rw [show tailN b m a r = 1 / lam b m a r from tailN_eq b m a r]
  have l0 := (lam_bounds (m := m) (by omega : a + 2 ≤ b) hr hm).1
  have h2 : 0 < 1 / lam b m a r := by positivity
  have h3 : Real.log (1 / lam b m a r) ≤ Real.log (1 + 1 / lam b m a r) :=
    Real.log_le_log h2 (by linarith)
  have h4 : 0 ≤ Real.log (1 + 1 / lam b m a r) := Real.log_nonneg (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (m : ℝ) ^ 2 / 2)
  have h6 := mul_nonneg hK h4
  have h7 : 0 ≤ (m : ℝ) ^ 2 / 2 := by positivity
  linarith

/-- **Proposition 8.1**, the asymptotics `𝒞 ∼ (m²/2) log N` as `N → ∞`. -/
theorem transfer_cost_asymp {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ a b r : ℕ, 1 ≤ a →
    a < b → a % 2 = b % 2 → r ≤ a → K ≤ tailN b m a r →
      |shellCost m r (transfer b m a r m) - (m : ℝ) ^ 2 / 2 * Real.log (tailN b m a r)| ≤
        ε * Real.log (tailN b m a r) := by
  obtain ⟨K, hK, h⟩ := transfer_cost_log hm
  refine ⟨Real.exp (K / ε), fun a b r _ hab hpar hr hN => ?_⟩
  have h1 := h a b r (by omega) hr
  rw [show tailN b m a r = 1 / lam b m a r from tailN_eq b m a r] at hN ⊢
  refine h1.trans ?_
  have := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hN)).2 hN
  rwa [div_le_iff₀ hε, mul_comm] at this

/-- **Theorem 9.1.** For fixed `m ≥ 1`, `B - A ≥ 1` and `|r - A| ≤ K₀`, as `B → ∞`: every representation
costs at least `(m²/4 - ε) log B`, the transfer costs at most `(m²/4 + ε) log B`. -/
theorem logarithm_necessary {m e K₀ : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ a r : ℕ, B₀ ≤ a → r ≤ a → |2 * (r : ℤ) - a| ≤ K₀ →
      shellCost m r (transfer (a + 2 * e) m a r m) ≤ ((m : ℝ) ^ 2 / 4 + ε) * Real.log a ∧
      ∀ x : ℕ → ℝ, Represents (a + 2 * e) m a r x →
        ((m : ℝ) ^ 2 / 4 - ε) * Real.log a ≤ shellCost m r x := by
  obtain ⟨B₁, R₁, hB₁, hR₁, h1⟩ := necessary_log (K₀ := K₀) hm he
  obtain ⟨R₂, hR₂, h2⟩ := transfer_log hm he
  refine ⟨B₁ + ⌈Real.exp ((R₁ + R₂) / ε)⌉₊, fun a r ha hr hrK => ?_⟩
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have h3 : (R₁ + R₂) / ε ≤ Real.log a := (Real.le_log_iff_exp_le ha0).2
    ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp ((R₁ + R₂) / ε)⌉₊ ≤ a)))
  rw [div_le_iff₀ hε] at h3
  refine ⟨?_, fun x hx => ?_⟩
  · have := h2 a r (by omega) hr
    linarith
  · have := h1 a r (by omega) hr hrK (by omega) x hx
    linarith

/-- **Theorem 9.1**, uniqueness of the leading term: a representation with this leading cost differs
from the transfer by `o(log B)`. -/
theorem optimal_unique {m e K₀ : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ a r : ℕ, B₀ ≤ a → r ≤ a → |2 * (r : ℤ) - a| ≤ K₀ →
      ∀ x : ℕ → ℝ, Represents (a + 2 * e) m a r x →
        shellCost m r x ≤ ((m : ℝ) ^ 2 / 4 + δ) * Real.log a →
          shellCost m r (fun i => x i - transfer (a + 2 * e) m a r m i) ≤ ε * Real.log a := by
  obtain ⟨B₁, R₁, hB₁, hR₁, h1⟩ := necessary_log (K₀ := K₀) hm he
  obtain ⟨R₂, hR₂, h2⟩ := transfer_log hm he
  refine ⟨B₁ + ⌈Real.exp ((8 * R₁ + 4 * R₂) / ε)⌉₊, ε / 4, by linarith,
    fun a r ha hr hrK x hx hxc => ?_⟩
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have h3 : (8 * R₁ + 4 * R₂) / ε ≤ Real.log a := (Real.le_log_iff_exp_le ha0).2
    ((Nat.le_ceil _).trans
      (by exact_mod_cast (by omega : ⌈Real.exp ((8 * R₁ + 4 * R₂) / ε)⌉₊ ≤ a)))
  rw [div_le_iff₀ hε] at h3
  have h4 := h2 a r (by omega) hr
  have rep := represents_aux (m := m) (r := r) (by omega : 1 ≤ a + 2 * e) (by omega) (by omega) hr
  have h5 := h1 a r (by omega) hr hrK (by omega) _ (represents_mid hx rep)
  rw [cost_parallel]
  linarith

end SharpSlope
