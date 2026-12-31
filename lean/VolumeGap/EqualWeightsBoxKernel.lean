/-
The slices `j₁ = 3/2` and `j₁ = 2`, middle range: what the kernel has to check for one range of sums.
-/
import VolumeGap.EqualWeightsBoxCode

namespace VolumeGap

/-- The runs of the checker that cover the sum `v - 2` of the first pair. -/
def MidOK (S G G' L1 L2 s s' : ℤ) (v : ℕ) : Prop := ∃ (V0 V1 : ℕ) (z a K a' K' a'' K'' : ℤ),
  72 ≤ V0 ∧ V0 ≤ v ∧ v ≤ V1 ∧ (0 < z ∧ z ≤ 16) ∧ (0 < a ∧ 0 < K) ∧ (0 < a' ∧ 0 < K') ∧ (0 < a'' ∧ 0 < K'') ∧
  cover (farB (S - 2) G L1 L2 z a K) 60 V0 V1 2 V1 = true ∧
  cover (longB s s' G' z a' K') 60 V0 V1 4 V1 = true ∧
  cover (nearB (S - 2) G a'' K'') 60 V0 V1 2 V1 = true

/-- The constants for `S = 3` and `S = 4`. -/
abbrev MidT (v : ℕ) : Prop := MidOK 3 1141 1141 4 1 2 3 v
abbrev MidD (v : ℕ) : Prop := MidOK 4 1299 866 6 12 0 0 v

end VolumeGap
