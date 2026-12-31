/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the finite calculation in the kernel,
the polynomial tests for `36 ≤ a ≤ 37`.
-/
import ThreeSpin.ShellsTab
import Mathlib.Tactic.IntervalCases

namespace ThreeSpin.Sh

set_option Elab.async false
set_option maxHeartbeats 800000

theorem sh36 : ∀ k < 7, ∀ c < 5, shP 36 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh37 : ∀ k < 7, ∀ c < 5, shP 37 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

end ThreeSpin.Sh
