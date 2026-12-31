/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (the gap at equal weights) with Theorems 6.14, 6.15 and
7.3. One finite computation of the paper, for case (h) of Theorem 6.1, enters as the named proposition `EqualWeightComputations`.
-/
import VolumeGap.Permute
import VolumeGap.StarkWindows
import VolumeGap.SpinOne
import VolumeGap.SharpSlopeFamily
import SharpHalfGap.Sharp
import VolumeGap.EqualWeightsHalf
import VolumeGap.EqualWeightsBoundedMain
import VolumeGap.BoundedLegsKernel
import VolumeGap.EqualWeightsFree
import VolumeGap.EqualWeightsFive
import VolumeGap.HeronStarkSharp
import VolumeGap.ThreeHalvesSmall

namespace VolumeGap

/-! ### FROZEN definitions: the finite computations -/

/-- The gap `q ≥ g` for the doubled common spin `S` and all positive doubled outer spins at most `N`. (For a
spin zero on an outer leg it can fail: the gap at `(1; 1, 1, 0, 1)` is `2√3`.) -/
def FiniteGap (S N : ℕ) (g : ℝ) : Prop :=
  ∀ a b c d : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → a ≤ N → b ≤ N → c ≤ N → d ≤ N →
    GapAtLeast (gridMatrix 2 2 S a b c d) g

/-- What case (h) of Theorem 6.1 takes from computers: all spins at most `19`, with a common spin `3 ≤ j₁ ≤ 19`. The common spins
`1/2` to `5/2` are proved. -/
def EqualWeightComputations : Prop := ∀ S, 6 ≤ S → S ≤ 38 → FiniteGap S 38 4.5579607

/-! ### FROZEN statements -/

/-- **Theorem 6.14 (the slice `j₁ = 3/2`)**: `q ≥ 3.7`. No hypothesis. -/
theorem three_halves_gap {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    GapAtLeast (gridMatrix 2 2 3 a b c d) 3.7 :=
  three_halves_gap' ha hb hc hd

/-- **Theorem 6.14**, the second claim: `q ≥ 7.18` if the outer spins are at most `20`. No hypothesis. -/
theorem three_halves_gap_twenty {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : a ≤ 40 ∧ b ≤ 40 ∧ c ≤ 40 ∧ d ≤ 40) : GapAtLeast (gridMatrix 2 2 3 a b c d) 7.18 :=
  three_halves_small ha hb hc hd h

/-- **Theorem 6.15 (the slice `j₁ = 2`)**: `q ≥ 4.5579607`. No hypothesis. -/
theorem spin_two_gap {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    GapAtLeast (gridMatrix 2 2 4 a b c d) 4.5579607 :=
  spin_two_gap' ha hb hc hd

/-- **Theorem 7.3 (linear law on three bounded legs)**: if three of the legs `2, …, 5` have spin at most `3`,
then `q ≥ 4.5579607` and `q ≥ 8ν₀ j₁ - 1370`. The finite calculation is `boundedLegsCheck`, in the kernel. -/
theorem bounded_legs_gap {S : ℕ} {a : Fin 4 → ℕ} (hS : 1 ≤ S)
    (ha1 : ∀ k, 1 ≤ a k) (i : Fin 4) (ha : ∀ k, k ≠ i → a k ≤ 6) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) 4.5579607 ∧
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (8 * slopeNu * ((S : ℝ) / 2) - 1370) := by
  exact bounded_legs_gap_pos boundedLegsCheck hS ha1 i ha

/-- **Theorem 7.3**, the constants `97` and `453` for spins at most `1` and at most `2`. -/
theorem bounded_legs_small {S : ℕ} {a : Fin 4 → ℕ} (i : Fin 4) (ha1 : ∀ k, k ≠ i → 1 ≤ a k) :
    ((∀ k, k ≠ i → a k ≤ 2) →
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (8 * slopeNu * ((S : ℝ) / 2) - 97)) ∧
    ((∀ k, k ≠ i → a k ≤ 4) →
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (8 * slopeNu * ((S : ℝ) / 2) - 453)) := by
  exact bounded_legs_small_pos i ha1

/-- **Theorem 6.1 (the gap at equal weights)**, cases (a) to (g), for positive spins `S = 2j₁` and `a`. No hypothesis. The
constant of (a) is the sharp one of "The Sharp Five-Valent Gap at Common Spin One Half". In (e) the pairing is a permutation
`σ` of the legs, and `heronMu` is the constant `μ` of Lemma 6.4 for its region; the lower bound of `2√μ` is stated as a
bound of the gap, because `μ` is a minimum over an empty set if the region has one colour. The last sentence of (e) is
`closedCase_iff`. -/
theorem equal_weight_gap {S : ℕ} {a : Fin 4 → ℕ} (hS : 1 ≤ S)
    (ha : ∀ i, 1 ≤ a i) :
    let q := GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3))
    (S = 1 → q 4.5579607) ∧ (S = 2 → q 4.558) ∧ (S = 3 → q 3.7) ∧ (S = 4 → q 4.5579607) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (κ : Bool),
      ColourClosed S (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) κ →
      ((min (a (σ 0)) (a (σ 1)) + min (a (σ 2)) (a (σ 3))) % 2 = 1 ∨ min (a (σ 0)) (a (σ 1)) = 1 ∨
        min (a (σ 2)) (a (σ 3)) = 1) →
      q (4 * √(2 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi)) ∧
        ∀ φ ω : ℤ → ℝ, HeronFactors S φ ω → q (2 * √(heronMu φ ω S (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3))))) ∧
    ((∃ i, a i = 1) → 2 ≤ S → q (4 * √2)) ∧
    (∀ i, (∀ k, k ≠ i → a k ≤ 6) → q 4.5579607 ∧ q (8 * slopeNu * ((S : ℝ) / 2) - 1370)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact spin_half_gap ha
  · rintro rfl
    exact spin_one_gap _ _ _ _
  · rintro rfl
    exact three_halves_gap (ha 0) (ha 1) (ha 2) (ha 3)
  · rintro rfl
    exact spin_two_gap (ha 0) (ha 1) (ha 2) (ha 3)
  · intro σ κ hκ hσ
    exact ⟨(gap_perm S a σ _).1 (closed_region hκ hσ).2, fun φ ω h => (tone_closed h a σ ⟨⟨κ, hκ⟩, hσ⟩).1⟩
  · intro h1 hS2 μ hμ h0
    refine le_trans ?_ (ladder_gap hS2 ha h1 μ hμ h0)
    split_ifs
    · exact le_rfl
    · nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · intro i hi
    exact bounded_legs_gap hS ha i hi

/-- **Theorem 6.1**, case (h): all spins at most `19`, or `j₁ = 5/2` and all spins at most `35`. For the common spins `3`
to `19` this is the finite computation of the paper, taken as the hypothesis `h`. -/
theorem equal_weight_gap_small (h : EqualWeightComputations) {S : ℕ} {a : Fin 4 → ℕ} (hS : 1 ≤ S) (ha : ∀ i, 1 ≤ a i)
    (hr : (S ≤ 38 ∧ ∀ i, a i ≤ 38) ∨ (S = 5 ∧ ∀ i, a i ≤ 70)) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) 4.5579607 := by
  rcases hr with ⟨hS38, h38⟩ | ⟨rfl, h70⟩
  · by_cases h6 : 6 ≤ S
    · exact h S h6 hS38 _ _ _ _ (ha 0) (ha 1) (ha 2) (ha 3) (h38 0) (h38 1) (h38 2) (h38 3)
    · have h40 : ∀ i, a i ≤ 40 := fun i => (h38 i).trans (by norm_num)
      have h70 : ∀ i, a i ≤ 70 := fun i => (h38 i).trans (by norm_num)
      obtain rfl | rfl | rfl | rfl | rfl : S = 1 ∨ S = 2 ∨ S = 3 ∨ S = 4 ∨ S = 5 := by omega
      · exact spin_half_gap ha
      · exact fun μ hμ h0 => le_trans (by norm_num) (spin_one_gap _ _ _ _ μ hμ h0)
      · exact fun μ hμ h0 => le_trans (by norm_num)
          (three_halves_gap_twenty (ha 0) (ha 1) (ha 2) (ha 3) ⟨h40 0, h40 1, h40 2, h40 3⟩ μ hμ h0)
      · exact spin_two_gap (ha 0) (ha 1) (ha 2) (ha 3)
      · exact five_halves_small (ha 0) (ha 1) (ha 2) (ha 3) ⟨h70 0, h70 1, h70 2, h70 3⟩
  · exact five_halves_small (ha 0) (ha 1) (ha 2) (ha 3) ⟨h70 0, h70 1, h70 2, h70 3⟩

end VolumeGap
