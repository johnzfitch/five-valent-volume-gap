/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6: the second-moment test with the
other pairing, and the polynomial test that is independent of the magnetic weight.
-/
import ThreeSpin.WideMoment
import ThreeSpin.WideFull

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

/-! ### FROZEN statements -/

/-- **Proposition 6.1 (a second-moment test)**, with the pair `(A, B)` and the spectator `C`. -/
theorem ray_moment {a b c : ℕ} (hab : a < b) (hbc : b < c) (h1 : a % 2 = b % 2) (h2 : b % 2 = c % 2)
    (h : MomentTest a b c) {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix a b c M)) μ) (h0 : μ ≠ 0) : 5 / 4 < |μ| := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 2 * k := ⟨(b - a) / 2, by omega⟩
  have hR : ((c : ℝ) / 2) ^ 2 ≤ (5 * k - 1) * ((c : ℝ) / 2 * (c / 2 + 1) / 2 - casG a k) := by
    unfold MomentTest at h
    have h' := (Rat.cast_le (K := ℝ)).2 h
    push_cast at h'
    refine h'.trans (le_of_eq ?_)
    unfold casG; ring
  have := ray_moment_sq (by omega) (by omega) (by omega) hR hμ h0
  have h2 : (5 / 4 : ℝ) ^ 2 < |μ| ^ 2 := by rw [sq_abs]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg μ) h2

/-- **Proposition 6.1**, last sentence. -/
theorem moment_of_three_mul_le {a b c : ℕ} (hab : a < b) (h1 : a % 2 = b % 2) (ha : 1 ≤ a)
    (h : 3 * b ≤ c) : MomentTest a b c := by
  have h2 : (a : ℚ) + 2 ≤ b := by exact_mod_cast (by omega : a + 2 ≤ b)
  have h3 : 3 * (b : ℚ) ≤ c := by exact_mod_cast h
  have h4 : (1 : ℚ) ≤ a := by exact_mod_cast ha
  unfold MomentTest
  have e1 : (4 : ℚ) ≤ 5 * (((b : ℚ) - a) / 2) - 1 := by linarith
  have e2 : (c : ℚ) ^ 2 / 16 ≤ (c : ℚ) / 2 * (c / 2 + 1) / 2 - (a : ℚ) / 2 * (a / 2 + 1) -
      (b : ℚ) / 2 * (b / 2 + 1) := by nlinarith
  have e3 : (0 : ℚ) ≤ (c : ℚ) ^ 2 / 16 := by positivity
  nlinarith [mul_le_mul e1 e2 e3 (by linarith)]

/-- **Lemma 6.2 (a sufficient polynomial test)**, for every magnetic weight. -/
theorem ray_lift {a b m : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (ha : 1 ≤ a) (hm : 3 ≤ m)
    (h : ∀ r ≤ a, ∃ t : ℕ → ℝ, ShellTestFull b m a r t) {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) : 5 / 4 < |μ| := by
  have := ray_lift_sq hab hpar ha hm h hμ h0
  have h2 : (5 / 4 : ℝ) ^ 2 < |μ| ^ 2 := by rw [sq_abs]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg μ) h2

/-- A list for the lower half of the degrees is a list for all degrees. -/
theorem ShellTest.full {b m a r : ℕ} {t : ℕ → ℝ} (h : ShellTest b m a r t) :
    ShellTestFull b m a r fun i => if i ≤ r / 2 then t i else 0 := by
  have key : ∀ f : ℕ → ℝ, ∑ i ∈ range (r + 1), (if i ≤ r / 2 then f i else 0) =
      ∑ i ∈ range (r / 2 + 1), f i := fun f => by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i; simp only [mem_filter, mem_range]; omega
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [h.1 y hy, ← key]
    exact sum_congr rfl fun i _ => by dsimp only; split_ifs <;> simp
  · refine le_trans (le_of_eq ?_) h.2
    congr 1
    rw [← key]
    exact sum_congr rfl fun i _ => by dsimp only; split_ifs <;> simp

end ThreeSpin
