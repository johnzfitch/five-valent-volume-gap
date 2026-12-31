/-
The square-root growth drafts: "growth.tex" (the family `(j - 1/2, j, j, j)`) and its supplement
"The Crossover for Four Spins of Bounded Diameter" ("diameter.tex").
-/
import SquareRootGrowth.Defs
import SquareRootGrowth.GrowthLevels
import SquareRootGrowth.GrowthMain
import SquareRootGrowth.TrialMain
import SquareRootGrowth.CertCheck
import SquareRootGrowth.DiamReduceMain
import SquareRootGrowth.DiamAssembly
import SquareRootGrowth.DiamBaseMain
import SquareRootGrowth.DiamFirstMain
import SquareRootGrowth.DiamMixedMain
import SquareRootGrowth.DiamTailMain
import SquareRootGrowth.DiamCount

namespace SquareRootGrowth

open Matrix Finset VolumeGap MeasureTheory

/-! ### FROZEN statements: "growth.tex" -/

/-- **Theorem 1.1**, the lower bound `q/J ≥ κ √j` in the window `c₀ ≤ K/√a ≤ c₁`. -/
theorem family_gap {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) : ∃ κ : ℝ, 0 < κ ∧ ∃ a₀ : ℕ, ∀ K a : ℕ,
    a₀ ≤ a → c₀ * √a ≤ K → K ≤ c₁ * √a → GapAtLeast (familyMatrix K a) (κ * familyScale K a) := by
  exact family_gap' h0 h1

/-- **Theorem 1.1**, the upper bound for each fixed level: at least `n` positive levels lie below
`C J √j`. -/
theorem family_levels {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) (n : ℕ) : ∃ C : ℝ, ∃ a₀ : ℕ, ∀ K a : ℕ,
    a₀ ≤ a → c₀ * √a ≤ K → K ≤ c₁ * √a → n ≤ levelCount (familyMatrix K a) (C * familyScale K a) := by
  exact family_levels' h0 h1 n

/-- **Theorem 1.1**, the count: the number of positive levels below `M a` is bounded. -/
theorem family_count {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) (M : ℝ) : ∃ n a₀ : ℕ, ∀ K a : ℕ,
    a₀ ≤ a → c₀ * √a ≤ K → K ≤ c₁ * √a → levelCount (familyMatrix K a) (M * a) ≤ n := by
  exact family_count' h0 h1 M

/-- **Theorem 1.2**, the trial inequality (3) for `K/√a → c`. -/
theorem family_trial {c : ℝ} (hc : 0 < c) {F : ℝ × ℝ → ℝ} (hF : IsTrial F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a₀ : ℕ, ∀ K a : ℕ, a₀ ≤ a → |K / √a - c| ≤ δ →
      qmin (familyMatrix K a) / familyScale K a ≤
        2 * √2 / c * (stripNorm (stripOp c F) / stripNorm F) + ε := by
  exact family_trial' hc hF hε

/-- **Theorem 1.2**, the number (4) for `J ~ 2√j`, that is `K/√a → √2`. The trial function is that of
`trialCertificate`, whose two norms the kernel computes. -/
theorem family_number : ∃ η : ℝ, η < 3137237 / 1000000 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ a₀ : ℕ, ∀ K a : ℕ, a₀ ≤ a → |K / √a - √2| ≤ δ →
      qmin (familyMatrix K a) / familyScale K a ≤ η := by
  exact family_number' trialCertificate

/-! ### FROZEN statements: "diameter.tex", Theorem 1.1

The doubled outer spins are `a ≤ b ≤ c ≤ d`, so `B = b/2`; `S = 2J`. -/

theorem diameter_gap (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) : ∃ κ : ℝ, 0 < κ ∧ ∃ b₀ : ℕ,
    ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      gridMatrix 2 2 S a b c d ≠ 0 ∧
        GapAtLeast (gridMatrix 2 2 S a b c d) (κ * ((S : ℝ) / 2) * √((b : ℝ) / 2)) := by
  exact diameter_gap_of_faces D h0 h1 ⟨fun q _ => Diam.firstCorner q D _, Diam.baseBand D _, Diam.tailBound D _⟩
    fun q _ => Diam.mixedMoments q D _

theorem diameter_levels (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) (n : ℕ) : ∃ C : ℝ, ∃ b₀ : ℕ,
    ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      n ≤ levelCount (gridMatrix 2 2 S a b c d) (C * ((S : ℝ) / 2) * √((b : ℝ) / 2)) := by
  exact diameter_levels' D h0 h1 n

theorem diameter_count (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (_h1 : c₀ < c₁) (M : ℝ) : ∃ n b₀ : ℕ,
    ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      levelCount (gridMatrix 2 2 S a b c d) (M * ((b : ℝ) / 2)) ≤ n := by
  exact diameter_count_of_faces D h0 ⟨fun q _ => Diam.firstCorner q D _, Diam.baseBand D _, Diam.tailBound D _⟩ M

/-- **"diameter.tex", Theorem 1.1**, for the outer spins in any order: `o` lists them in increasing order, and `σ` is any order
of the legs. The three parts are the lower bound, the upper bound of the `n`th positive level, and the count. -/
theorem diameter_any_order (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) :
    (∃ κ : ℝ, 0 < κ ∧ ∃ b₀ : ℕ, ∀ (S : ℕ) (o : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)), b₀ ≤ o 1 →
      InWindow D c₀ c₁ S (o 0) (o 1) (o 2) (o 3) →
        gridMatrix 2 2 S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3)) ≠ 0 ∧
          GapAtLeast (gridMatrix 2 2 S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3)))
            (κ * ((S : ℝ) / 2) * √((o 1 : ℝ) / 2))) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∃ b₀ : ℕ, ∀ (S : ℕ) (o : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)), b₀ ≤ o 1 →
      InWindow D c₀ c₁ S (o 0) (o 1) (o 2) (o 3) →
        n ≤ levelCount (gridMatrix 2 2 S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3))) (C * ((S : ℝ) / 2) * √((o 1 : ℝ) / 2))) ∧
    ∀ M : ℝ, ∃ n b₀ : ℕ, ∀ (S : ℕ) (o : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)), b₀ ≤ o 1 →
      InWindow D c₀ c₁ S (o 0) (o 1) (o 2) (o 3) →
        levelCount (gridMatrix 2 2 S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3))) (M * ((o 1 : ℝ) / 2)) ≤ n := by
  refine ⟨?_, fun n => ?_, fun M => ?_⟩
  · obtain ⟨κ, hκ, b₀, h⟩ := diameter_gap D h0 h1
    obtain ⟨C, b₁, h'⟩ := diameter_levels D h0 h1 1
    refine ⟨κ, hκ, max b₀ b₁, fun S o σ hb hw => ⟨?_, (gap_perm S o σ _).2 (h S _ _ _ _ (le_of_max_le_left hb) hw).2⟩⟩
    have := h' S _ _ _ _ (le_of_max_le_right hb) hw
    rw [← Diam.levelCount_perm S o σ] at this
    exact Diam.ne_zero_of_levelCount (Nat.succ_le_iff.1 this)
  · obtain ⟨C, b₀, h⟩ := diameter_levels D h0 h1 n
    exact ⟨C, b₀, fun S o σ hb hw => (Diam.levelCount_perm S o σ _).symm ▸ h S _ _ _ _ hb hw⟩
  · obtain ⟨n, b₀, h⟩ := diameter_count D h0 h1 M
    exact ⟨n, b₀, fun S o σ hb hw => (Diam.levelCount_perm S o σ _).symm ▸ h S _ _ _ _ hb hw⟩

end SquareRootGrowth
