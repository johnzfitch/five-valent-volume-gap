/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 7.3 (the program `small.py`):
the polynomial tests for `31 ≤ a ≤ 34`, in the kernel.
-/
import SharpSlope.SmallTab
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Notation

namespace SharpSlope.Small

set_option Elab.async false
set_option maxHeartbeats 800000

theorem ex31 : ∀ k < 5, ∀ c < 3, exP 31 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex32 : ∀ k < 5, ∀ c < 3, exP 32 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex33 : ∀ k < 5, ∀ c < 3, exP 33 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex34 : ∀ k < 5, ∀ c < 3, exP 34 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

end SharpSlope.Small
