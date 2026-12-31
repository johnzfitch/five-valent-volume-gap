/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 7.3 (the program `small.py`): the finite calculation
`SmallTriples` for the finite-spin region, checked by the kernel with the checkers of `ThreeSpin/Shells*`.
-/
import SharpSlope.Defs
import SharpSlope.SmallKernelRow
import SharpSlope.SmallKernelPoly1
import SharpSlope.SmallKernelPoly2
import SharpSlope.SmallKernelPoly3
import ThreeSpin.ShellsCheck

namespace SharpSlope

open ThreeSpin ThreeSpin.Sh

namespace Small

theorem exAll : ∀ a, 19 ≤ a → a ≤ 40 → ∀ k < 5, ∀ c < 3, exP a k c = true := by
  intro a h1 h2
  interval_cases a
  exacts [ex19, ex20, ex21, ex22, ex23, ex24, ex25, ex26, ex27, ex28, ex29, ex30, ex31, ex32, ex33, ex34, ex35,
    ex36, ex37, ex38, ex39, ex40]

/-- the size of the table of the polynomial tests -/
theorem exIv_size : ∀ a < 41, 19 ≤ a → (exTab.getD (a - 19) []).length ≤ 5 ∧
    ∀ k < 5, (exIv a k).2 + 1 ≤ (exIv a k).1 + 24 := by
  decide +kernel

theorem exP_sound {a k m : ℕ} (h1 : 19 ≤ a) (h2 : a ≤ 40) (h3 : (exIv a k).1 ≤ m) (h4 : m ≤ (exIv a k).2) :
    ∀ r ≤ a, ∃ t : ℕ → ℚ, ShellTest (a + 2 + 2 * k) m a r fun i => (t i : ℝ) := by
  obtain ⟨s1, s2⟩ := exIv_size a (by omega) h1
  have hk : k < 5 := by
    by_contra hk
    have : exIv a k = (1, 0) := by
      unfold exIv
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this] at h3 h4
    omega
  have hs := s2 k hk
  have h := exAll a h1 h2 k hk ((m - (exIv a k).1) / 8) (by omega)
  unfold exP at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · have h := Nat.le_of_ble_eq_true h
    omega
  · refine checkA_sound (by omega) h (List.mem_map.2 ⟨(m - (exIv a k).1) % 8, List.mem_range.2 ?_, ?_⟩)
      (by omega) (by omega)
    · have := Nat.mod_lt (m - (exIv a k).1) (show 0 < 8 by omega)
      omega
    · rw [Prod.mk.injEq]
      exact ⟨rfl, by omega⟩

theorem rowsS_sound {a b m : ℕ} (h : rowsS b = true) (h1 : 1 ≤ a) (hm : 2 ≤ m) (hmb : m < b) (h2 : a ≤ rowMx b m)
    (h3 : rowMx b m % 2 = a % 2) (h4 : rowMx b m ≤ b) (h5 : b % 2 = a % 2) : RowTest a b m := by
  unfold rowsS at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq] at h
  have := h (m - 2) (by omega)
  rw [show m - 2 + 2 = m by omega] at this
  rcases this with h' | h'
  · omega
  · exact RowTest.mono h2 h3.symm (rowB_sound h4 (by omega) h')

end Small

open SharpSlope.Small

/-- **The finite calculation of Section 7.3.** -/
theorem smallTriples : SmallTriples := by
  intro a b m h1 h2 h3 h4 h5 h6
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 2 + 2 * k := ⟨(b - (a + 2)) / 2, by omega⟩
  have h := covAll h1 h3 h6 h5
  unfold covS at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨g1, g2⟩, g3⟩ | ⟨g0, ⟨⟨g1, g2⟩, g3⟩ | ⟨⟨g1, g2⟩, g3⟩⟩
  · exact .inl (rowsS_sound (rowAll _ (by omega) h3) h1 h5 h6 g1 g2 g3 h4)
  · exact .inr ⟨g0, shP_sound g1 (by omega) g2 g3⟩
  · exact .inr ⟨g0, exP_sound g1 (by omega) g2 g3⟩

end SharpSlope
