/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Sections 4 and 5: three spins
`A < B < C` of one class modulo one, `m = C - B`, `c = b + 2m` in doubled labels.
-/
import ThreeSpin.InverseOne
import ThreeSpin.InverseTwoEnd

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

lemma lt_abs_of_sq {μ : ℝ} (h : 25 / 16 < μ ^ 2) : 5 / 4 < |μ| := by
  rw [← sq_abs] at h; nlinarith [abs_nonneg μ]

/-! ### FROZEN statements -/

/-- Section 4.1, the bound (11): `λ⁻² ≤ (R + 1/4)/(2m + 1)`. -/
theorem ray_row_bound {a b m : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m) {M : ℤ} {R : ℝ}
    (hR : ∀ y ∈ nodes a, (rayR b m y : ℝ) ≤ R) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) :
    2 * (m : ℝ) + 1 ≤ (R + 1 / 4) * μ ^ 2 := ray_row hab hpar hR hμ h0

/-- Section 4.1, the implication (12). -/
theorem ray_wedge {a b m : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m)
    (h : WedgeTest a b m) {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) : 5 / 4 < |μ| := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hab' : |(a : ℝ)| ≤ b := by
    rw [abs_of_nonneg (Nat.cast_nonneg a)]; exact_mod_cast hab.le
  have hWa := wR_pos (m := m) hab'
  have hw : wR b m 0 / wR b m a ≤ 3 / 2 * m := by
    rw [div_le_iff₀ hWa]
    have : ((rayW b m 0 : ℚ) : ℝ) ≤ ((3 / 2 * m * rayW b m a : ℚ) : ℝ) := by exact_mod_cast h
    rw [Rat.cast_mul, rayW_cast, rayW_cast] at this
    push_cast at this
    exact this
  have key := ray_row_bound hab hpar hm (R := 5 / 4 * m) (fun y hy => ?_) hμ h0
  · refine lt_abs_of_sq ?_
    nlinarith
  · have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    refine (rayR_le_wedge hab hpar hy).trans ?_
    calc Real.pi ^ 2 / 12 * (wR b m 0 / wR b m a) ≤ Real.pi ^ 2 / 12 * (3 / 2 * (m : ℝ)) := by gcongr
      _ = Real.pi ^ 2 / 8 * m := by ring
      _ ≤ 5 / 4 * (m : ℝ) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

/-- Section 4.1, the case `m ≥ 2` and `A² ≤ B`. -/
theorem wedge_of_sq_le {a b m : ℕ} (hab : a < b) (hm : 2 ≤ m) (h : a ^ 2 ≤ 2 * b) :
    WedgeTest a b m := by
  have ha : (a : ℚ) ^ 2 ≤ 2 * b := by exact_mod_cast h
  have hab' : (a : ℚ) + 1 ≤ b := by exact_mod_cast hab
  have ha0 : (0 : ℚ) ≤ a := Nat.cast_nonneg a
  have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
  have key : ∀ n : ℕ, 0 < rayW b n a ∧ rayW b n 0 * b ≤ rayW b n a * (b + 2 * n) := fun n => by
    induction n with
    | zero => simp [rayW]
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      unfold rayW at *
      rw [prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega)]
      push_cast at *
      set P := ∏ j ∈ Icc 1 n, (((b : ℚ) + 2 * j) ^ 2 - (a : ℚ) ^ 2)
      set P₀ := ∏ j ∈ Icc 1 n, (((b : ℚ) + 2 * j) ^ 2 - (0 : ℚ) ^ 2)
      have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
      have hc : 0 < ((b : ℚ) + 2 * (n + 1)) ^ 2 - (a : ℚ) ^ 2 := by nlinarith
      refine ⟨mul_pos i1 hc, ?_⟩
      set c : ℚ := b + 2 * (n + 1) with hcd
      have hc0 : 0 < c := by linarith
      have e : (b : ℚ) + 2 * n = c - 2 := by rw [hcd]; ring
      rw [e] at i2
      calc P₀ * (c ^ 2 - 0 ^ 2) * b = (P₀ * b) * c ^ 2 := by ring
        _ ≤ (P * (c - 2)) * c ^ 2 := by gcongr
        _ = P * (c ^ 2 * (c - 2)) := by ring
        _ ≤ P * ((c ^ 2 - (a : ℚ) ^ 2) * c) := mul_le_mul_of_nonneg_left (by nlinarith) i1.le
        _ = _ := by ring
  obtain ⟨k1, k2⟩ := key m
  unfold WedgeTest
  rcases Nat.lt_or_ge b 2 with hb | hb
  · obtain rfl : a = 0 := by omega
    push_cast at *
    nlinarith
  · have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
    refine le_of_mul_le_mul_right (k2.trans ?_) (by linarith : (0 : ℚ) < b)
    calc rayW b m a * (b + 2 * m) ≤ rayW b m a * (3 / 2 * m * b) := by gcongr; nlinarith
      _ = _ := by ring

/-- Section 4.1, the last case: if `A + |M| ≤ m` the full rectangle is retained, and `λ ≥ 2√2`. -/
theorem ray_contained {a b m : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m) {M : ℤ}
    (h : (a : ℤ) + |M| ≤ 2 * m) : GapAtLeast (rayMatrix b (b + 2 * m) a M) (2 * √2) := fun μ hμ h0 => by
  have := ray_full hab hpar hm h hμ h0
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg μ) |>.2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]; linarith

/-- **Proposition 4.2 (two spins differing by one).** -/
theorem ray_one {a b : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (ha : 1 ≤ a) {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2) a M)) μ) (h0 : μ ≠ 0) : 5 / 4 < |μ| := by
  exact lt_abs_of_sq (ray_one_sq hab hpar hμ h0)

/-- **Proposition 5.1 (two spins differing by two).** -/
theorem ray_two {a b : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (ha : 1 ≤ a) {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 4) a M)) μ) (h0 : μ ≠ 0) : 5 / 4 < |μ| := by
  exact lt_abs_of_sq (ray_two_sq hab hpar ha hμ h0)

end ThreeSpin
