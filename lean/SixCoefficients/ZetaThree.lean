/-
Apéry's theorem, used in "Six Coefficients of One Level" (`uniform_gap/growth/patterns/waves/six.tex`), Section 2: `ζ(3)` is irrational. The paper
cites it. It is not in Mathlib v4.35.0, so it is proved here.

The proof is Apéry's, with no integrals. `ZetaRec`: the recurrence of the two sequences `a`, `b`. `ZetaSize`: `0 < a n * ζ(3) - b n ≤ 6 / a n`, and
`a n` grows at least like `32 ^ n`. `ZetaIntegral`: `a n` and `2 * lcm (1..n) ^ 3 * b n` are integers. `ZetaLcm`: `lcm (1..n) ≤ C * 3.1 ^ n`.
Since `3.1 ^ 3 = 29.791 < 32`, a fraction `ζ(3) = p / q` would give a positive integer below 1.
-/
import Mathlib
import SixCoefficients.ZetaLcm
import SixCoefficients.ZetaIntegral
import SixCoefficients.ZetaSize

namespace SixCoefficients

/-- With a fraction in place of `ζ(3)`, the linear forms cannot be small. -/
theorem Zeta.form_ge {x : ℚ} (n : ℕ) (h : 0 < Zeta.a n * (x : ℝ) - Zeta.b n) :
    1 ≤ 2 * (Nat.lcmUpto n : ℝ) ^ 3 * x.den * (Zeta.a n * (x : ℝ) - Zeta.b n) := by
  have hD : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  have hq : (0 : ℝ) < x.den := by exact_mod_cast x.pos
  have hx : (x : ℝ) * x.den = x.num := by exact_mod_cast Rat.mul_den_eq_num x
  have hm : 2 * (Nat.lcmUpto n : ℝ) ^ 3 * x.den * (Zeta.a n * (x : ℝ) - Zeta.b n) ∈ Zeta.ints := by
    have h1 : (x.num : ℝ) ∈ Zeta.ints := ⟨x.num, by simp⟩
    have h2 := Zeta.ints.mul_mem (Zeta.ints.mul_mem (Zeta.nat_mem 2) (Zeta.ints.pow_mem (Zeta.nat_mem (Nat.lcmUpto n)) 3))
      (Zeta.ints.mul_mem (Zeta.a_mem n) h1)
    have h3 := Zeta.ints.sub_mem h2 (Zeta.ints.mul_mem (Zeta.nat_mem x.den) (Zeta.b_mem n))
    convert h3 using 1
    rw [← hx]; push_cast; ring
  obtain ⟨z, hz⟩ := hm
  have hp : 0 < 2 * (Nat.lcmUpto n : ℝ) ^ 3 * x.den * (Zeta.a n * (x : ℝ) - Zeta.b n) := by positivity
  rw [← hz] at hp ⊢
  simp only [eq_intCast] at hp ⊢
  have : 0 < z := by exact_mod_cast hp
  exact_mod_cast this

/-! ### FROZEN statement -/

/-- **Apéry's theorem.** -/
theorem zeta_three_irrational : Irrational (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) := by
  rintro ⟨x, hx⟩
  obtain ⟨C, hC, hl⟩ := Zeta.lcm_bound
  have hq : (0 : ℝ) < x.den := by exact_mod_cast x.pos
  have key : ∀ n : ℕ, 1 ≤ 12 * x.den * (C * (31 / 10) ^ 47) ^ 3 * (29791 / 32000 : ℝ) ^ n := by
    intro n
    have h := Zeta.form_bounds (n + 46)
    rw [← hx] at h
    have h1 := Zeta.form_ge (n + 46 + 1) h.1
    have h2 := Zeta.a_growth n
    have h3 := hl (n + 46 + 1)
    have h4 : 6 / Zeta.a (n + 46 + 1) ≤ 6 / 32 ^ n := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
    calc (1 : ℝ) ≤ _ := h1
      _ ≤ 2 * (C * (31 / 10) ^ (n + 46 + 1)) ^ 3 * x.den * (6 / 32 ^ n) := by
          have := h.1.le
          have := h.2.trans h4
          gcongr
      _ = _ := by
          rw [show (29791 / 32000 : ℝ) = (31 / 10) ^ 3 / 32 by norm_num, show n + 46 + 1 = n + 47 by omega]
          generalize (31 / 10 : ℝ) = y
          rw [div_pow, pow_add, ← pow_mul, mul_comm 3 n, pow_mul]
          ring
  have ht : Filter.Tendsto (fun n : ℕ => 12 * x.den * (C * (31 / 10) ^ 47) ^ 3 * (29791 / 32000 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (29791 / 32000 : ℝ) < 1)).const_mul
      (12 * x.den * (C * (31 / 10) ^ 47) ^ 3)
  exact absurd (ge_of_tendsto' ht key) (by norm_num)

end SixCoefficients
