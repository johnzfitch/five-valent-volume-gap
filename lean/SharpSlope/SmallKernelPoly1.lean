/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 7.3 (the program `small.py`):
the polynomial tests for `19 ≤ a ≤ 30`, in the kernel.
-/
import SharpSlope.SmallTab
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Notation

namespace SharpSlope.Small

set_option Elab.async false
set_option maxHeartbeats 800000

theorem ex19 : ∀ k < 5, ∀ c < 3, exP 19 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex20 : ∀ k < 5, ∀ c < 3, exP 20 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex21 : ∀ k < 5, ∀ c < 3, exP 21 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex22 : ∀ k < 5, ∀ c < 3, exP 22 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex23 : ∀ k < 5, ∀ c < 3, exP 23 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex24 : ∀ k < 5, ∀ c < 3, exP 24 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex25 : ∀ k < 5, ∀ c < 3, exP 25 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex26 : ∀ k < 5, ∀ c < 3, exP 26 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex27 : ∀ k < 5, ∀ c < 3, exP 27 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex28 : ∀ k < 5, ∀ c < 3, exP 28 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex29 : ∀ k < 5, ∀ c < 3, exP 29 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem ex30 : ∀ k < 5, ∀ c < 3, exP 30 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

end SharpSlope.Small
