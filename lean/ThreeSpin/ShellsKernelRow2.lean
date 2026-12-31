/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the finite calculation in the kernel,
the row tests for `61 ≤ b ≤ 86`.
-/
import ThreeSpin.ShellsTab
import Mathlib.Tactic.IntervalCases

namespace ThreeSpin.Sh

set_option Elab.async false
set_option maxHeartbeats 800000

theorem row2 : ∀ b, 61 ≤ b → b ≤ 86 → rowsB b = true := by
  intro b h1 h2
  interval_cases b <;> decide +kernel

end ThreeSpin.Sh
