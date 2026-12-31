/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.14, second claim: every tuple with `j₁ = 3/2` and outer spins at most
`20` satisfies `q ≥ 7.18`. The proof is the two-chain inequality of Appendix E with a rational test of the two chains,
evaluated by the kernel for all sorted tuples (`ThreeHalvesSmallKernel1`, `ThreeHalvesSmallKernel2`).
-/
import VolumeGap.ThreeHalvesSmallSound
import VolumeGap.ThreeHalvesSmallKernel1
import VolumeGap.ThreeHalvesSmallKernel2

namespace VolumeGap

theorem three_halves_small_sorted {a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 40) :
    GapAtLeast (gridMatrix 2 2 3 a b c d) 7.18 := by
  have ha' : a ≤ 40 := by omega
  interval_cases a
  · exact thBlock_sound thBlock_1 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_2 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_3 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_4 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_5 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_6 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_7 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_8 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_9 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_10 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_11 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_12 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_13 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_14 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_15 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_16 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_17 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_18 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_19 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_20 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_21 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_22 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_23 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_24 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_25 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_26 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_27 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_28 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_29 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_30 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_31 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_32 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_33 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_34 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_35 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_36 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_37 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_38 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_39 (by norm_num) hab hbc hcd hd hab (by omega)
  · exact thBlock_sound thBlock_40 (by norm_num) hab hbc hcd hd hab (by omega)

/-- **Theorem 6.14, second claim.** The arguments are the doubled outer spins, in any order; a tuple of the wrong parity or
with an empty region has the empty matrix. -/
theorem three_halves_small {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : a ≤ 40 ∧ b ≤ 40 ∧ c ≤ 40 ∧ d ≤ 40) : GapAtLeast (gridMatrix 2 2 3 a b c d) 7.18 := by
  let t : Fin 4 → ℕ := ![a, b, c, d]
  have h1 : ∀ i, 1 ≤ t i := by intro i; fin_cases i <;> assumption
  have h2 : ∀ i, t i ≤ 40 := by intro i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
  have hm : Monotone (t ∘ Tuple.sort t) := Tuple.monotone_sort t
  exact (gap_perm 3 t (Tuple.sort t) _).1
    (three_halves_small_sorted (h1 _) (hm (by decide)) (hm (by decide)) (hm (by decide)) (h2 _))

end VolumeGap
