/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 7.3 (the program `small.py`):
the polynomial tests for `35 ≤ a ≤ 40`, in the kernel.
-/
import SharpSlope.SmallTab
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Notation

namespace SharpSlope.Small

set_option Elab.async false
set_option maxHeartbeats 800000

theorem ex35 : ∀ k < 5, ∀ c < 3, exP 35 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex36 : ∀ k < 5, ∀ c < 3, exP 36 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex37 : ∀ k < 5, ∀ c < 3, exP 37 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex38 : ∀ k < 5, ∀ c < 3, exP 38 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex39 : ∀ k < 5, ∀ c < 3, exP 39 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex40 : ∀ k < 5, ∀ c < 3, exP 40 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

end SharpSlope.Small
