/-
"The Sharp Five-Valent Gap at Common Spin One Half" (`uniform_gap/sharp/sharp.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
-/
import SharpHalfGap.Phase
import SharpHalfGap.Sharp

namespace Papers.Sharp

section

open SharpHalfGap
open Matrix Finset Module.End VolumeGap

/-- **Theorem 1.1** (The least gap at each largest spin): Let `1 ≤ a ≤ b ≤ c ≤ M` be doubled spins with `2 ≤ M` and `a + b + c + M` odd, and let `8T`
be the grid matrix at `j₁ = 1/2` for the pairing `(a, M | b, c)`. If `8T ≠ 0` then `q_min ≥ Q_M`, with equality exactly for `a = M - 1`, `b = c = M`.
-/
theorem theorem_1_1_sharp_gap {a b c M : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcM : c ≤ M)
    (hM : 2 ≤ M) (hpar : (1 + a + M + b + c) % 2 = 0) (hne : gridMatrix 2 2 1 a M b c ≠ 0) :
    sharpQ M ≤ qmin (gridMatrix 2 2 1 a M b c) ∧
      (qmin (gridMatrix 2 2 1 a M b c) = sharpQ M ↔ a = M - 1 ∧ b = M ∧ c = M) :=
  SharpHalfGap.sharp_gap ha hab hbc hcM hM hpar hne

/-- **Theorem 1.1**: `Q_M` is strictly increasing on `M ≥ 2`. -/
theorem theorem_1_1_sharpQ_strictMonoOn :
    StrictMonoOn sharpQ (Set.Ici 2) :=
  SharpHalfGap.sharpQ_strictMonoOn

/-- **Theorem 1.1**: `Q_2 = 2 √(18 - 2 √41)`. -/
theorem theorem_1_1_sharpQ_two :
    sharpQ 2 = 2 * √(18 - 2 * √41) :=
  SharpHalfGap.sharpQ_two

/-- **Theorem 1.1**: On the slice `j₁ = 1/2`, in the pairing `(a, M | b, c)`, every nonzero eigenvalue of `8T` has modulus at least `2 √(18 - 2 √41)`,
with equality only at `(1/2; 1/2, 1, 1, 1)`. -/
theorem theorem_1_1_sharp_gap_all {a b c M : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcM : c ≤ M)
    (hpar : (1 + a + M + b + c) % 2 = 0) (hne : gridMatrix 2 2 1 a M b c ≠ 0) :
    2 * √(18 - 2 * √41) ≤ qmin (gridMatrix 2 2 1 a M b c) ∧
      (qmin (gridMatrix 2 2 1 a M b c) = 2 * √(18 - 2 * √41) ↔ a = 1 ∧ b = 2 ∧ c = 2 ∧ M = 2) :=
  SharpHalfGap.sharp_gap_all ha hab hbc hcM hpar hne

end

section

open SharpHalfGap
open Matrix Finset VolumeGap Filter Topology

/-- **Theorem 1.2** (The low spectrum at large spin): each family has `M` positive eigenvalues. -/
theorem theorem_1_2_phase_card {d M : ℕ} (hd : d = 1 ∨ d = 2) (hM : 2 ≤ M) :
    (univ.filter fun i => 0 < (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i).card
      = M :=
  SharpHalfGap.phase_card hd hM

/-- **Theorem 1.2**: the quantisation condition (1.3), uniform for `ω ≤ W`. -/
theorem theorem_1_2_phase_quantisation {d : ℕ} (hd : d = 1 ∨ d = 2) {W : ℝ} (hW : 0 < W) :
    ∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ (k : ℕ) (q : ℝ), 1 ≤ k →
      IsPosLevel (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian) k q →
      q / (2 * d * (M + 1)) ≤ W →
      |q / (2 * d * (M + 1)) * phaseEll d M + phaseDelta d (q / (2 * d * (M + 1)) / d) - phaseAlpha k| ≤
        K * Real.log (M + 1) / √(M + 1) :=
  SharpHalfGap.phase_quantisation hd hW

/-- **Theorem 1.2**: the count: `W ℓ_d/π + O_W(1)` positive eigenvalues have `ω ≤ W`. -/
theorem theorem_1_2_phase_count {d : ℕ} (hd : d = 1 ∨ d = 2) {W : ℝ} (hW : 0 < W) :
    ∃ K : ℝ, ∀ M : ℕ, 2 ≤ M →
      |((univ.filter fun i =>
          0 < (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i ∧
            (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian).eigenvalues i /
              (2 * d * (M + 1)) ≤ W).card : ℝ) - W * phaseEll d M / Real.pi| ≤ K :=
  SharpHalfGap.phase_count hd hW

/-- **Theorem 1.2**: the expansion (1.4) of each fixed level. -/
theorem theorem_1_2_phase_expansion {d : ℕ} (hd : d = 1 ∨ d = 2) {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ q : ℝ,
      IsPosLevel (gridMatrix_isHermitian : (phaseMatrix d M).IsHermitian) k q →
      |2 * d * phaseAlpha k * (M + 1) / q - phaseEll d M -
        (12 - d) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * phaseAlpha k ^ 2 /
          (3 * (d : ℝ) ^ 3 * phaseEll d M ^ 2)| ≤ K / phaseEll d M ^ 4 :=
  SharpHalfGap.phase_expansion hd hk

/-- **Theorem 1.2**: the two limits after the theorem: `q log M / M → π` and `2π`. -/
theorem theorem_1_2_phase_limit {d : ℕ} (hd : d = 1 ∨ d = 2) :
    Tendsto (fun M : ℕ => qmin (phaseMatrix d M) * Real.log M / M) atTop (𝓝 (d * Real.pi)) :=
  SharpHalfGap.phase_limit hd

end

end Papers.Sharp
