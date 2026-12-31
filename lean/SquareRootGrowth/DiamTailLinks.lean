/-
"Square-root growth for four outer spins of bounded diameter", Section 6: above a large fixed multiple of `K` the
two links of the spins satisfy the bounds which the energy and the transport use.
-/
import SquareRootGrowth.DiamTailDiag

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- The correction to `b² - t²` in four times the square of a link. -/
noncomputable def crr (b n t : ℝ) : ℝ := (1 - 4 * n ^ 2) * ((b ^ 2 - t ^ 2) / (4 * t ^ 2 - 1))

lemma four_link {b n t : ℝ} (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 1 ≤ t) (htb : t ≤ b) :
    4 * √(linkSq b n t) ^ 2 = b ^ 2 - t ^ 2 + crr b n t := by
  have h3 : (0 : ℝ) < 4 * t ^ 2 - 1 := by nlinarith
  have h0 : 0 ≤ linkSq b n t := div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) h3.le
  rw [Real.sq_sqrt h0]
  unfold linkSq crr
  field_simp
  ring

/-- The correction is small. -/
lemma crr_le {b n t s D : ℝ} (hn : 0 ≤ n) (hnD : n ≤ D) (hs : 0 < s) (hst : s ≤ t) (ht : 1 ≤ t) (htb : t ≤ b) :
    |crr b n t| ≤ (4 * D ^ 2 + 1) * (b ^ 2 / s ^ 2) := by
  have h3 : (0 : ℝ) < 4 * t ^ 2 - 1 := by nlinarith
  have h1 : |1 - 4 * n ^ 2| ≤ 4 * D ^ 2 + 1 := by
    have := pow_le_pow_left₀ hn hnD 2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg n]
  have h2 : 0 ≤ (b ^ 2 - t ^ 2) / (4 * t ^ 2 - 1) := div_nonneg (by nlinarith) h3.le
  have hs2 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs.le hst 2
  have h4 : (b ^ 2 - t ^ 2) / (4 * t ^ 2 - 1) ≤ b ^ 2 / s ^ 2 :=
    div_le_div₀ (sq_nonneg _) (by nlinarith) (by positivity) (by nlinarith)
  unfold crr
  rw [abs_mul, abs_of_nonneg h2]
  exact mul_le_mul h1 h4 h2 (by positivity)

/-- The difference of two consecutive corrections. -/
lemma crr_diff {b n t s D : ℝ} (hn : 0 ≤ n) (hnD : n ≤ D) (hs : 0 < s) (hst : s ≤ t) (ht : 1 ≤ t) (htb : t + 1 ≤ b) :
    |crr b n t - crr b n (t + 1)| ≤ (4 * D ^ 2 + 1) * (2 * b ^ 2 / s ^ 3) := by
  have h3 : (0 : ℝ) < 4 * t ^ 2 - 1 := by nlinarith
  have h3' : (0 : ℝ) < 4 * (t + 1) ^ 2 - 1 := by nlinarith
  have h1 : |1 - 4 * n ^ 2| ≤ 4 * D ^ 2 + 1 := by
    have := pow_le_pow_left₀ hn hnD 2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg n]
  have e : crr b n t - crr b n (t + 1) =
      (1 - 4 * n ^ 2) * ((b ^ 2 - 1 / 4) * (8 * t + 4) / ((4 * t ^ 2 - 1) * (4 * (t + 1) ^ 2 - 1))) := by
    unfold crr; field_simp; ring
  have hb : 0 ≤ b ^ 2 - 1 / 4 := by nlinarith
  have h2 : 0 ≤ (b ^ 2 - 1 / 4) * (8 * t + 4) / ((4 * t ^ 2 - 1) * (4 * (t + 1) ^ 2 - 1)) :=
    div_nonneg (mul_nonneg hb (by linarith)) (by positivity)
  have hs3 : s ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hs.le hst 3
  have h4 : (b ^ 2 - 1 / 4) * (8 * t + 4) / ((4 * t ^ 2 - 1) * (4 * (t + 1) ^ 2 - 1)) ≤ 2 * b ^ 2 / s ^ 3 := by
    have h5 : (b ^ 2 - 1 / 4) * (8 * t + 4) / ((4 * t ^ 2 - 1) * (4 * (t + 1) ^ 2 - 1)) ≤ 2 * b ^ 2 / t ^ 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : (8 * t + 4) * t ^ 3 ≤ 2 * ((4 * t ^ 2 - 1) * (4 * (t + 1) ^ 2 - 1)) := by
        have p1 : 3 * t ^ 2 ≤ 4 * t ^ 2 - 1 := by nlinarith
        have p2 : 4 * t ^ 2 ≤ 4 * (t + 1) ^ 2 - 1 := by nlinarith
        have p3 := mul_le_mul p1 p2 (by positivity) h3.le
        have p4 : t ^ 3 ≤ t ^ 4 := pow_le_pow_right₀ ht (by norm_num)
        nlinarith
      calc (b ^ 2 - 1 / 4) * (8 * t + 4) * t ^ 3 = (b ^ 2 - 1 / 4) * ((8 * t + 4) * t ^ 3) := by ring
        _ ≤ b ^ 2 * (2 * ((4 * t ^ 2 - 1) * (4 * (t + 1) ^ 2 - 1))) :=
            mul_le_mul (by linarith) h6 (by positivity) (sq_nonneg _)
        _ = _ := by ring
    exact h5.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hs3)
  rw [e, abs_mul, abs_of_nonneg h2]
  exact mul_le_mul h1 h4 h2 (by positivity)

/-- The number of columns, the number of rows, and the two links of the spins. -/
def cK (c : Spins) : ℕ := c.S / 2 + 1
def ca (c : Spins) : ℕ := (c.a₄ + c.a₅) / 2 + 1
noncomputable def cx' (c : Spins) (n : ℕ) : ℝ := xk c n
noncomputable def cy' (c : Spins) (m : ℤ) : ℝ := yl c ((c.S : ℝ) / 2 + m)

lemma zc_eq (c : Spins) (w : ℕ → ℕ → ℝ) (i l : ℕ) : zc (cx' c) (cy' c) w i l = czZ c w i l := by
  unfold zc czZ cx' cy' ll
  push_cast
  rw [show (c.S : ℝ) / 2 + (i - l) = c.S / 2 + i - l by ring, show (c.S : ℝ) / 2 + (i - l + 1) = c.S / 2 + i - l + 1 by ring]

lemma ca_eq {c : Spins} (h : Fit c) : (ca c : ℝ) = c.b := by
  have h1 : 2 * ca c = c.a₄ + c.a₅ + 2 := by unfold ca; have := h.k_even; omega
  have h2 : 2 * (ca c : ℝ) = c.a₄ + c.a₅ + 2 := by exact_mod_cast h1
  unfold Spins.b; linarith

/-- The shift `σ = K - (S + 1) / 2`, which is `0` or `1/2`. -/
lemma cK_eq (c : Spins) : ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 / 2 ∧ (c.S : ℝ) / 2 = cK c - 1 / 2 - σ ∧ kap c = cK c - σ := by
  refine ⟨cK c - 1 / 2 - c.S / 2, ?_, ?_, by ring, by unfold kap; ring⟩
  · have : c.S + 1 ≤ 2 * cK c := by unfold cK; omega
    have : (c.S : ℝ) + 1 ≤ 2 * cK c := by exact_mod_cast this
    linarith
  · have : 2 * cK c ≤ c.S + 2 := by unfold cK; omega
    have : 2 * (cK c : ℝ) ≤ c.S + 2 := by exact_mod_cast this
    linarith

lemma kap_cK (c : Spins) : kap c ≤ cK c ∧ (cK c : ℝ) ≤ 2 * kap c := by
  obtain ⟨σ, h1, h2, -, h4⟩ := cK_eq c
  have : (1 : ℝ) ≤ cK c := by exact_mod_cast (show 1 ≤ cK c by unfold cK; omega)
  constructor <;> linarith

end SquareRootGrowth.Diam
