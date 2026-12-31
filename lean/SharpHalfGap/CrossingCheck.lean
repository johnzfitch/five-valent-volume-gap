/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1 without a hypothesis: the finite
calculation, evaluated by the kernel in `CrossUp0 ... CrossUp5` (`10844 ≤ M < 50000`) and
`CrossDn0 ... CrossDn5` (`2 ≤ M ≤ 10843`), and the crossing at `M = 10844`.
-/
import SharpHalfGap.CrossBlock
import SharpHalfGap.CrossUp0
import SharpHalfGap.CrossUp1
import SharpHalfGap.CrossUp2
import SharpHalfGap.CrossUp3
import SharpHalfGap.CrossUp4
import SharpHalfGap.CrossUp5
import SharpHalfGap.CrossDn0
import SharpHalfGap.CrossDn1
import SharpHalfGap.CrossDn2
import SharpHalfGap.CrossDn3
import SharpHalfGap.CrossDn4
import SharpHalfGap.CrossDn5

namespace SharpHalfGap

open VolumeGap

/-- **The finite calculation of Appendix A**, in the kernel. -/
theorem crossingCheck : CrossingCheck := by
  have u0 := upRun_sound crossUp0 (by norm_num) (by norm_num) log_base_up
  have u1 := upRun_sound crossUp1 (by norm_num) (by norm_num) u0.2
  have u2 := upRun_sound crossUp2 (by norm_num) (by norm_num) u1.2
  have u3 := upRun_sound crossUp3 (by norm_num) (by norm_num) u2.2
  have u4 := upRun_sound crossUp4 (by norm_num) (by norm_num) u3.2
  have u5 := upRun_sound crossUp5 (by norm_num) (by norm_num) u4.2
  have d0 := dnRun_sound crossDn0 (by norm_num) log_base_dn
  have d1 := dnRun_sound crossDn1 (by norm_num) d0.2
  have d2 := dnRun_sound crossDn2 (by norm_num) d1.2
  have d3 := dnRun_sound crossDn3 (by norm_num) d2.2
  have d4 := dnRun_sound crossDn4 (by norm_num) d3.2
  have d5 := dnRun_sound crossDn5 (by norm_num) d4.2
  constructor
  · intro M h1 h2
    rcases Nat.lt_or_ge 10821 M with h | h
    · exact d0.1 M h (by omega)
    rcases Nat.lt_or_ge 10788 M with h | h
    · exact d1.1 M h (by omega)
    rcases Nat.lt_or_ge 10727 M with h | h
    · exact d2.1 M h (by omega)
    rcases Nat.lt_or_ge 10580 M with h | h
    · exact d3.1 M h (by omega)
    rcases Nat.lt_or_ge 10055 M with h | h
    · exact d4.1 M h (by omega)
    exact d5.1 M (by omega) h
  · intro M h1 h2
    rcases Nat.lt_or_ge M 10871 with h | h
    · exact u0.1 M (by omega) h
    rcases Nat.lt_or_ge M 10920 with h | h
    · exact u1.1 M (by omega) h
    rcases Nat.lt_or_ge M 11048 with h | h
    · exact u2.1 M (by omega) h
    rcases Nat.lt_or_ge M 11560 with h | h
    · exact u3.1 M (by omega) h
    rcases Nat.lt_or_ge M 22779 with h | h
    · exact u4.1 M (by omega) h
    exact u5.1 M h h2

/-- **Proposition A.1**: `q log M / M` is below `π` for `2 ≤ M ≤ 10843` and above `π` from `M = 10844` on. -/
theorem crossing' {M : ℕ} (hM : 2 ≤ M) :
    (M ≤ 10843 → qmin (phaseMatrix 1 M) * Real.log M / M < Real.pi) ∧
      (10844 ≤ M → Real.pi < qmin (phaseMatrix 1 M) * Real.log M / M) :=
  crossing crossingCheck hM

end SharpHalfGap
