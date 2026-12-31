/-
"The Volume Gap at Five-Valent Vertices", the slice `j₁ = 5/2` with doubled outer spins at most `70`: the gap `4.5579607`,
by three stages of Theorem F.2 for each block of legs, with integer certificates checked by the kernel.
-/
import VolumeGap.EqualWeightsFiveRows
import VolumeGap.EqualWeightsFiveKernelB1
import VolumeGap.EqualWeightsFiveKernelB2
import VolumeGap.EqualWeightsFiveKernelB3
import VolumeGap.EqualWeightsFiveKernelB4
import VolumeGap.EqualWeightsFiveKernelX1
import VolumeGap.EqualWeightsFiveKernelX2
import VolumeGap.EqualWeightsFiveKernelX3
import VolumeGap.EqualWeightsFiveKernelX4
import VolumeGap.EqualWeightsFiveKernelX5
import VolumeGap.EqualWeightsFiveKernelX6
import VolumeGap.EqualWeightsFiveKernelC1

namespace VolumeGap

lemma sweepB_all (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 70) : sweepB a = true := by
  rcases Nat.lt_or_ge a 48 with h | h
  · exact allT_iff fiveB_1 a (by omega) (by omega)
  rcases Nat.lt_or_ge a 58 with h | h
  · exact allT_iff fiveB_48 a (by omega) (by omega)
  rcases Nat.lt_or_ge a 65 with h | h
  · exact allT_iff fiveB_58 a (by omega) (by omega)
  exact allT_iff fiveB_65 a (by omega) (by omega)

lemma sweepX_all (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 70) : sweepX a = true := by
  rcases Nat.lt_or_ge a 38 with h | h
  · exact allT_iff fiveX_1 a (by omega) (by omega)
  rcases Nat.lt_or_ge a 45 with h | h
  · exact allT_iff fiveX_38 a (by omega) (by omega)
  rcases Nat.lt_or_ge a 49 with h | h
  · exact allT_iff fiveX_45 a (by omega) (by omega)
  rcases Nat.lt_or_ge a 54 with h | h
  · exact allT_iff fiveX_49 a (by omega) (by omega)
  rcases Nat.lt_or_ge a 59 with h | h
  · exact allT_iff fiveX_54 a (by omega) (by omega)
  exact allT_iff fiveX_59 a (by omega) (by omega)

lemma sweepC_all (a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ 70) : sweepC a = true := allT_iff fiveC_1 a h1 (by omega)

/-- **The slice `j₁ = 5/2`, doubled outer spins at most `70`**: `q ≥ 4.5579607`, without hypotheses. -/
theorem five_halves_small {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : a ≤ 70 ∧ b ≤ 70 ∧ c ≤ 70 ∧ d ≤ 70) : GapAtLeast (gridMatrix 2 2 5 a b c d) 4.5579607 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have key : ∀ x : Fin 4 → ℕ, (∀ i, 1 ≤ x i ∧ x i ≤ 70) → GapAtLeast (gridMatrix 2 2 5 (x 0) (x 1) (x 2) (x 3)) 4.5579607 := by
    intro x hx
    have hm : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
    exact (gap_perm 5 x (Tuple.sort x) _).1 (five_sorted sweepB_all sweepX_all sweepC_all (a := x ∘ Tuple.sort x)
      (hm (by decide)) (hm (by decide)) (hm (by decide)) (hx _).1 (hx _).2)
  exact key ![a, b, c, d] (by intro i; fin_cases i <;> exact ⟨by assumption, by assumption⟩)

end VolumeGap
