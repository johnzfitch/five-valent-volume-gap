/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the finite calculation in the kernel,
the cover of all candidates by the tests.
-/
import ThreeSpin.ShellsTab
import Mathlib.Tactic.IntervalCases

namespace ThreeSpin.Sh

set_option Elab.async false
set_option maxHeartbeats 800000

theorem cov : ∀ a, 1 ≤ a → a ≤ 40 → covA a = true := by
  intro a h1 h2
  interval_cases a <;> decide +kernel

end ThreeSpin.Sh
