/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the finite calculation in the kernel,
the polynomial tests for `20 ≤ a ≤ 28`.
-/
import ThreeSpin.ShellsTab
import Mathlib.Tactic.IntervalCases

namespace ThreeSpin.Sh

set_option Elab.async false
set_option maxHeartbeats 800000

theorem sh20 : ∀ k < 7, ∀ c < 5, shP 20 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh21 : ∀ k < 7, ∀ c < 5, shP 21 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh22 : ∀ k < 7, ∀ c < 5, shP 22 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh23 : ∀ k < 7, ∀ c < 5, shP 23 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh24 : ∀ k < 7, ∀ c < 5, shP 24 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh25 : ∀ k < 7, ∀ c < 5, shP 25 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh26 : ∀ k < 7, ∀ c < 5, shP 26 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh27 : ∀ k < 7, ∀ c < 5, shP 27 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

theorem sh28 : ∀ k < 7, ∀ c < 5, shP 28 k c = true := by
  intro k hk c hc
  interval_cases k <;> interval_cases c <;> decide +kernel

end ThreeSpin.Sh
