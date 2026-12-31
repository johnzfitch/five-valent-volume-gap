/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 7.3 (the program `small.py`):
the cover of all triples and the row tests, in the kernel.
-/
import SharpSlope.SmallTab
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Notation

namespace SharpSlope.Small

set_option Elab.async false
set_option maxHeartbeats 800000

theorem covBool : ((List.range 41).all fun a => (List.range 20).all fun k => Nat.blt 42 (a + 2 + 2 * k) ||
    Nat.beq a 0 || (List.range (a + 2 + 2 * k)).all fun m => Nat.blt m 2 || covS a k m) = true := by
  decide +kernel

theorem covAll {a k m : ℕ} (h1 : 1 ≤ a) (h3 : a + 2 + 2 * k ≤ 42) (h6 : m < a + 2 + 2 * k) (h5 : 2 ≤ m) :
    covS a k m = true := by
  have h := covBool
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h a (by omega) k (by omega) with (h | h) | h
  · have := Nat.le_of_ble_eq_true h; omega
  · omega
  · rcases h m h6 with h | h
    · have := Nat.le_of_ble_eq_true h; omega
    · exact h

theorem rowAll : ∀ b, 3 ≤ b → b ≤ 42 → rowsS b = true := by
  intro b h1 h2
  interval_cases b <;> decide +kernel

end SharpSlope.Small
