/-
The right end, part 12: the bounds of the kernels `T(ν, j, k)`, uniform in `ν`.
-/
import PrescribedMean.RightKer

namespace PrescribedMean.Right

open Set Filter Topology

theorem sS_bound (i : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∃ C, 0 ≤ C ∧ ∀ (ν : ℤ) (a ξ : ℝ), 2 * i ≤ ν → 0 ≤ a → a ≤ 1 → -B ≤ ξ → |sS ν a ξ| * (1 + |ξ|) ^ i ≤ C := by
  obtain ⟨C, hC, h⟩ := phi_decay i
  refine ⟨2 ^ i * (1 + C) + Real.exp B * (1 + B) ^ i, by positivity, fun ν a ξ hν ha ha1 hξ => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, ν = ((m + 2 * i : ℕ) : ℤ) := ⟨(ν - 2 * i).toNat, by push_cast; omega⟩
  rw [sS_nat, abs_mul, abs_of_nonneg (pow_nonneg ha _)]
  have hf : ∀ n : ℕ, (1 : ℝ) ≤ n.factorial := fun n => by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos _)
  rcases le_total 0 ξ with h0 | h0
  · have hz : 0 ≤ a * ξ := mul_nonneg ha h0
    rw [abs_of_nonneg h0]
    set P := |phi (m + 2 * i) (a * ξ)|
    have hP : 0 ≤ P := abs_nonneg _
    have hP1 : P ≤ 1 := (abs_phi_le hz).trans (div_le_one_of_le₀ (hf _) (by positivity))
    have hP2 : (a * ξ) ^ i * P ≤ C := (le_mul_of_one_le_right (by positivity) (hf m)).trans (h m _ hz)
    have h2 : (1 + ξ) ^ i ≤ 2 ^ i * (1 + ξ ^ i) := by
      rcases le_total 1 ξ with h | h
      · calc (1 + ξ) ^ i ≤ (2 * ξ) ^ i := by gcongr; linarith
          _ = 2 ^ i * ξ ^ i := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
      · calc (1 + ξ) ^ i ≤ (2 * 1) ^ i := by gcongr; linarith
          _ = 2 ^ i * 1 := by simp
          _ ≤ _ := by gcongr; linarith [pow_nonneg h0 i]
    have h3 : a ^ (m + 2 * i) * P ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ ha ha1) hP1 hP zero_le_one
        _ = 1 := one_mul 1
    have h4 : a ^ (m + 2 * i) * P * ξ ^ i ≤ C := by
      calc a ^ (m + 2 * i) * P * ξ ^ i = a ^ (m + i) * ((a * ξ) ^ i * P) := by rw [mul_pow]; ring
        _ ≤ 1 * C := mul_le_mul (pow_le_one₀ ha ha1) hP2 (by positivity) zero_le_one
        _ = C := one_mul C
    calc a ^ (m + 2 * i) * P * (1 + ξ) ^ i ≤ a ^ (m + 2 * i) * P * (2 ^ i * (1 + ξ ^ i)) := by gcongr
      _ = 2 ^ i * (a ^ (m + 2 * i) * P + a ^ (m + 2 * i) * P * ξ ^ i) := by ring
      _ ≤ 2 ^ i * (1 + C) := by gcongr
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · rw [abs_of_nonpos h0]
    have h1 : |phi (m + 2 * i) (a * ξ)| ≤ Real.exp B := by
      refine (abs_phi_le_exp _ _).trans (Real.exp_le_exp.2 ?_)
      rw [abs_mul, abs_of_nonneg ha, abs_of_nonpos h0]
      nlinarith
    calc _ ≤ 1 * Real.exp B * (1 + B) ^ i := by
          have h5 : 0 ≤ -ξ := by linarith
          gcongr
          · exact pow_le_one₀ ha ha1
          · linarith
      _ = Real.exp B * (1 + B) ^ i := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

variable {σ : ℝ}

theorem TT_bound_aux (hσ : |σ| = 1) (i : ℕ) {B : ℝ} (hB : 0 ≤ B) (k : ℕ) : ∀ J : ℕ, ∃ D, 0 ≤ D ∧ ∀ (ν : ℤ) (j : ℕ) (u v ξ : ℝ), 2 * i + k ≤ ν → j ≤ J → 0 ≤ u → |v| ≤ 1 → -B ≤ ξ →
    |TT σ ν j k u v ξ| * (1 + |ξ|) ^ i ≤ D * (1 + u) ^ k := by
  obtain ⟨C, hC, h⟩ := sS_bound i hB
  induction k with
  | zero =>
    refine fun J => ⟨C, hC, fun ν j u v ξ hν _ _ hv hξ => ?_⟩
    have hv2 : v ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hv
    rw [TT_zero, abs_mul, abs_pow, pow_zero, mul_one]
    calc |v| ^ j * |sS ν ((1 - v ^ 2) / 8) ξ| * (1 + |ξ|) ^ i ≤ 1 * |sS ν ((1 - v ^ 2) / 8) ξ| * (1 + |ξ|) ^ i := by gcongr; exact pow_le_one₀ (abs_nonneg _) hv
      _ = |sS ν ((1 - v ^ 2) / 8) ξ| * (1 + |ξ|) ^ i := by ring
      _ ≤ C := h ν _ ξ (by simpa using hν) (by linarith) (by nlinarith [sq_nonneg v]) hξ
  | succ k ih =>
    intro J
    obtain ⟨D, hD, hb⟩ := ih (J + 1)
    refine ⟨(J + 2) * D, by positivity, fun ν j u v ξ hν hj hu hv hξ => ?_⟩
    push_cast at hν
    have b1 := hb ν (j - 1) u v ξ (by linarith) (by omega) hu hv hξ
    have b2 := hb (ν - 1) (j + 1) u v ξ (by linarith) (by omega) hu hv hξ
    have b3 := hb ν j u v ξ (by linarith) (by omega) hu hv hξ
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj
    set w := (1 + |ξ|) ^ i
    have hw : 0 ≤ w := by positivity
    set Q := D * (1 + u) ^ k
    have hQ : 0 ≤ Q := by positivity
    have e : |TT σ ν j (k + 1) u v ξ| ≤ j * |TT σ ν (j - 1) k u v ξ| + 1 / 4 * |TT σ (ν - 1) (j + 1) k u v ξ| + u / 2 * |TT σ ν j k u v ξ| := by
      rw [TT_succ]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [abs_mul, Nat.abs_cast]
      · rw [abs_mul]; norm_num
      · rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg (by positivity)]
    calc |TT σ ν j (k + 1) u v ξ| * w ≤ (j * |TT σ ν (j - 1) k u v ξ| + 1 / 4 * |TT σ (ν - 1) (j + 1) k u v ξ| + u / 2 * |TT σ ν j k u v ξ|) * w := by gcongr
      _ = j * (|TT σ ν (j - 1) k u v ξ| * w) + 1 / 4 * (|TT σ (ν - 1) (j + 1) k u v ξ| * w) + u / 2 * (|TT σ ν j k u v ξ| * w) := by ring
      _ ≤ J * Q + 1 / 4 * Q + u / 2 * Q := by gcongr
      _ ≤ (J + 2) * Q * (1 + u) := by nlinarith [mul_nonneg hQ hu, mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hQ) hu]
      _ = _ := by simp only [Q]; ring

/-- The bound for `j = 0`. -/
theorem TT_bound (hσ : |σ| = 1) (i k : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∃ D, 0 ≤ D ∧ ∀ (ν : ℤ) (u v ξ : ℝ), 2 * i + k ≤ ν → 0 ≤ u → |v| ≤ 1 → -B ≤ ξ →
    |TT σ ν 0 k u v ξ| ≤ D * (1 + u) ^ k / (1 + |ξ|) ^ i := by
  obtain ⟨D, hD, h⟩ := TT_bound_aux hσ i hB k 0
  exact ⟨D, hD, fun ν u v ξ hν hu hv hξ => (le_div_iff₀ (by positivity)).2 (h ν 0 u v ξ hν le_rfl hu hv hξ)⟩

end PrescribedMean.Right
