/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the finite calculation in the kernel,
the polynomial tests for `29 ≤ a ≤ 32`.
-/
import ThreeSpin.ShellsTab
import Mathlib.Tactic.IntervalCases

namespace ThreeSpin.Sh

set_option Elab.async false
set_option maxHeartbeats 800000

theorem sh29 : ∀ k < 7, ∀ c < 5, shP 29 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh30 : ∀ k < 7, ∀ c < 5, shP 30 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh31 : ∀ k < 7, ∀ c < 5, shP 31 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh32 : ∀ k < 7, ∀ c < 5, shP 32 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

end ThreeSpin.Sh
