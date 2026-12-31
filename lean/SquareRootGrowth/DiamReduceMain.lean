/-
"Square-root growth for four outer spins of bounded diameter", Theorem 1.1: the gap and the count follow from two
estimates for arrays, `ArrGap` and `ArrCount`, in an order of the outer spins of our choice.
-/
import SquareRootGrowth.DiamWindow

namespace SquareRootGrowth.Diam

open Finset UniformGap VolumeGap

/-- The coercive estimate for arrays orthogonal to the kernel, in some admissible order of the outer spins. -/
def ArrGap (D : ℕ) (c₀ c₁ : ℝ) : Prop := ∃ κ : ℝ, 0 < κ ∧ ∃ b₀ : ℕ, ∀ S a b c d : ℕ, b₀ ≤ b →
  InWindow D c₀ c₁ S a b c d → ∃ σ, Fit (ord S a b c d σ) ∧ ∀ w, OnNds (ord S a b c d σ) w →
    (∀ v, OnNds (ord S a b c d σ) v → forceD (ord S a b c d σ) v = 0 → innD (ord S a b c d σ) w v = 0) →
      (κ * ((S : ℝ) / 2) * √((b : ℝ) / 2)) ^ 2 * massD (ord S a b c d σ) w ≤ 4 * forceD (ord S a b c d σ) w

/-- The strict estimate for arrays that satisfy a bounded number of linear conditions. -/
def ArrCount (D : ℕ) (c₀ c₁ M : ℝ) : Prop := ∃ n b₀ : ℕ, ∀ S a b c d : ℕ, b₀ ≤ b →
  InWindow D c₀ c₁ S a b c d → ∃ σ, Fit (ord S a b c d σ) ∧ ∃ P : Fin n → ℕ × ℕ → ℝ,
    ∀ w, OnNds (ord S a b c d σ) w → (∀ j, ∑ p ∈ nds (ord S a b c d σ), P j p * w p.1 p.2 = 0) →
      0 < massD (ord S a b c d σ) w →
        (M * ((b : ℝ) / 2)) ^ 2 * massD (ord S a b c d σ) w < 4 * forceD (ord S a b c d σ) w

/-- `diameter_gap` from the estimate for arrays. -/
theorem _root_.SquareRootGrowth.diameter_gap_of_arr (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) (h : ArrGap D c₀ c₁) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ b₀ : ℕ, ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      gridMatrix 2 2 S a b c d ≠ 0 ∧
        GapAtLeast (gridMatrix 2 2 S a b c d) (κ * ((S : ℝ) / 2) * √((b : ℝ) / 2)) := by
  obtain ⟨κ, hκ, b₀, h⟩ := h
  obtain ⟨b₁, h2⟩ := diameter_ne_zero D h0 h1
  refine ⟨κ, hκ, max b₀ b₁, fun S a b c d hb hw =>
    ⟨h2 S a b c d ((le_max_right _ _).trans hb) hw, ?_⟩⟩
  obtain ⟨σ, hfit, h3⟩ := h S a b c d ((le_max_left _ _).trans hb) hw
  exact (ord_gap S a b c d σ _).1 (gap_of_arr hfit (by positivity) h3)

/-- `diameter_count` from the estimate for arrays. -/
theorem _root_.SquareRootGrowth.diameter_count_of_arr (D : ℕ) {c₀ c₁ : ℝ} (M : ℝ) (h : ArrCount D c₀ c₁ M) :
    ∃ n b₀ : ℕ, ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      levelCount (gridMatrix 2 2 S a b c d) (M * ((b : ℝ) / 2)) ≤ n := by
  obtain ⟨n, b₀, h⟩ := h
  refine ⟨n, b₀, fun S a b c d hb hw => ?_⟩
  obtain ⟨σ, hfit, P, h3⟩ := h S a b c d hb hw
  rw [ord_level S a b c d σ]
  exact count_of_arr hfit P h3

end SquareRootGrowth.Diam
