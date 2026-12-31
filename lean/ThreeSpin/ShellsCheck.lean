/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the finite calculation `FiniteShells`,
checked by the kernel (`decide +kernel` in the files `ShellsKernel*`).

`covA_sound`: every candidate passes the moment test or the ratio test, or is in one of two tables.
`rowsB_sound`: the entries of the first table pass the row test.
`checkA_sound`: the entries of the second table have the lists of the polynomial test. The checker computes the
lists by a recurrence in the degree (`ShellsLift`), which is proved, so that no identity is tested at the nodes.
-/
import ThreeSpin.ShellsSound
import ThreeSpin.ShellsKernelCover
import ThreeSpin.ShellsKernelRow1
import ThreeSpin.ShellsKernelRow2
import ThreeSpin.ShellsKernelPoly1
import ThreeSpin.ShellsKernelPoly2
import ThreeSpin.ShellsKernelPoly3
import ThreeSpin.ShellsKernelPoly4
import ThreeSpin.ShellsKernelPoly5
import ThreeSpin.ShellsKernelPoly6
import ThreeSpin.ShellsKernelPoly7

namespace ThreeSpin

open Sh

namespace Sh

theorem shAll : ∀ a, 20 ≤ a → a ≤ 40 → ∀ k < 7, ∀ c < 5, shP a k c = true := by
  intro a h1 h2
  interval_cases a
  exacts [sh20, sh21, sh22, sh23, sh24, sh25, sh26, sh27, sh28, sh29, sh30, sh31, sh32, sh33, sh34, sh35, sh36,
    sh37, sh38, sh39, sh40]

/-- the size of the table of the polynomial tests -/
theorem shIv_size : ∀ a < 41, 20 ≤ a → (shTab.getD (a - 20) []).length ≤ 7 ∧
    ∀ k < 7, (shIv a k).2 + 1 ≤ (shIv a k).1 + 40 := by
  decide +kernel

theorem shP_sound {a k m : ℕ} (h1 : 20 ≤ a) (h2 : a ≤ 40) (h3 : (shIv a k).1 ≤ m) (h4 : m ≤ (shIv a k).2) :
    ∀ r ≤ a, ∃ t : ℕ → ℚ, ShellTest (a + 2 + 2 * k) m a r fun i => (t i : ℝ) := by
  obtain ⟨s1, s2⟩ := shIv_size a (by omega) h1
  have hk : k < 7 := by
    by_contra hk
    have : shIv a k = (1, 0) := by
      unfold shIv
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this] at h3 h4
    omega
  have hs := s2 k hk
  have h := shAll a h1 h2 k hk ((m - (shIv a k).1) / 8) (by omega)
  unfold shP at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · have h := Nat.le_of_ble_eq_true h
    omega
  · refine checkA_sound (by omega) h (List.mem_map.2 ⟨(m - (shIv a k).1) % 8, List.mem_range.2 ?_, ?_⟩)
      (by omega) (by omega)
    · have := Nat.mod_lt (m - (shIv a k).1) (show 0 < 8 by omega)
      omega
    · rw [Prod.mk.injEq]
      exact ⟨rfl, by omega⟩

theorem rowMax_large {b m : ℕ} (h : 86 < b) : rowMax b m = 0 := by
  unfold rowMax
  have e : rowTab.length ≤ b - 12 := by
    have : rowTab.length = 75 := by decide +kernel
    omega
  rw [List.getD_eq_getElem?_getD (l := rowTab), List.getElem?_eq_none e]; rfl

/-- For `b < 12` the first list of the table is read, with the entries `10`. -/
theorem rowMax_small {b m : ℕ} (h : b < 12) (hb : rowMax b m ≤ b) (h2 : rowMax b m % 2 = b % 2) (hm : 3 ≤ m)
    (hmb : m < b) (h0 : 0 < rowMax b m) : b = 10 ∧ m < 10 := by
  have e : rowMax b m = rowMax 12 m := by unfold rowMax; rw [show b - 12 = 0 by omega]
  have T : ∀ m < 11, 3 ≤ m → rowMax 12 m = 10 ∨ rowMax 12 m = 0 := by decide +kernel
  rcases T m (by omega) hm with t | t <;> omega

end Sh

/-- **The finite calculation of Section 6.3.** -/
theorem finiteShells : FiniteShells := by
  intro a b m h1 h2 h3 h4 h5 h6 h7
  have hb : b ≤ 800 := by
    have : a ^ 2 ≤ 40 ^ 2 := Nat.pow_le_pow_left h2 2
    omega
  rcases covA_sound (cov a h1 h2) h3 hb h5 h6 h7 with h | h | ⟨g1, g2, g3⟩ | ⟨k, rfl, g1, g2, g3⟩
  · exact .inl h
  · exact .inr (.inl h)
  · rcases Nat.lt_or_ge b 12 with i1 | i1
    · -- the ratio test holds for `b = 10`
      obtain ⟨rfl, hm⟩ := rowMax_small i1 g3 (by omega) h6 h7 (by omega)
      have T : ∀ m < 10, 3 ≤ m → wedB m (rWn 10 0 m) (rWn 10 6 m) = true ∧ wedB m (rWn 10 0 m) (rWn 10 8 m) = true := by
        decide +kernel
      have h8 : a = 6 ∨ a = 8 := by
        have : ¬ a ≤ 4 := fun h => by
          have : a ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left h 2
          omega
        omega
      rcases h8 with rfl | rfl
      · exact .inr (.inl (wedB_sound (by omega) (T m hm h6).1))
      · exact .inr (.inl (wedB_sound (by omega) (T m hm h6).2))
    · have i2 : b ≤ 86 := by
        by_contra hc
        have := rowMax_large (m := m) (show 86 < b by omega)
        omega
      refine .inr (.inr (.inl (rowsB_sound ?_ h1 h6 g1 g2 g3 h5)))
      rcases Nat.lt_or_ge 60 b with h | h
      · exact row2 b (by omega) i2
      · exact row1 b i1 h
  · exact .inr (.inr (.inr (shP_sound g1 h2 g2 g3)))

end ThreeSpin
