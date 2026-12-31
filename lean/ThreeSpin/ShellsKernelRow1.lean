/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the finite calculation in the kernel,
the row tests for `b ≤ 60`.
-/
import ThreeSpin.ShellsTab
import Mathlib.Tactic.IntervalCases

namespace ThreeSpin.Sh

set_option Elab.async false
set_option maxHeartbeats 800000

theorem row1 : ∀ b, 12 ≤ b → b ≤ 60 → rowsB b = true := by
  intro b h1 h2
  interval_cases b <;> decide +kernel

end ThreeSpin.Sh
