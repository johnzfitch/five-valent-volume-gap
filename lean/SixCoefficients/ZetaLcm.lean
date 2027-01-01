/-
A bound for the least common multiple of `1, ..., N`, used in the proof of Apéry's theorem: `lcmUpto N ≤ C * 3.1 ^ N`.

The multinomial number `M = (42 n)! / ((21 n)! (14 n)! (6 n)! n!)` satisfies `lcmUpto (42 n) ∣ lcmUpto n * M`, because `1/2 + 1/3 + 1/7 = 41/42`;
and `M ≤ (2^21 * 3^14 * 7^6 * 42) ^ n` by the binomial theorem. (The numbers 2, 3, 7, 42 are those of Hanson's proof of `lcm (1..n) < 3 ^ n`.)
-/
import Mathlib

namespace SixCoefficients.Zeta

open Finset Nat Chebyshev

/-- The logarithm counts the powers of `p` below `N`. -/
theorem log_eq_sum {p N b : ℕ} (hp : p.Prime) (hN : N ≠ 0) (hb : Nat.log p N < b) :
    Nat.log p N = ∑ i ∈ Ico 1 b, if p ^ i ≤ N then 1 else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have : (Ico 1 b).filter (fun i => p ^ i ≤ N) = Ico 1 (Nat.log p N + 1) := by
    ext i
    simp only [mem_filter, mem_Ico, ← Nat.le_log_iff_pow_le hp.one_lt hN]
    omega
  rw [this]; simp

/-- The inequality between integer parts. -/
theorem floor_ineq (n q : ℕ) (hq : 0 < q) :
    (if q ≤ 42 * n then 1 else 0) + (21 * n / q + 14 * n / q + 6 * n / q + n / q) ≤
      (if q ≤ n then 1 else 0) + 42 * n / q := by
  have e1 : 2 * (21 * n / q) ≤ 42 * n / q := by
    rw [Nat.le_div_iff_mul_le hq]; nlinarith [Nat.div_mul_le_self (21 * n) q]
  have e2 : 3 * (14 * n / q) ≤ 42 * n / q := by
    rw [Nat.le_div_iff_mul_le hq]; nlinarith [Nat.div_mul_le_self (14 * n) q]
  have e3 : 7 * (6 * n / q) ≤ 42 * n / q := by
    rw [Nat.le_div_iff_mul_le hq]; nlinarith [Nat.div_mul_le_self (6 * n) q]
  have e4 : 42 * (n / q) ≤ 42 * n / q := by
    rw [Nat.le_div_iff_mul_le hq]; nlinarith [Nat.div_mul_le_self n q]
  by_cases h1 : q ≤ n
  · have : q ≤ 42 * n := by omega
    simp only [h1, this, ite_true]; omega
  · have h0 : n / q = 0 := Nat.div_eq_of_lt (by omega)
    by_cases h2 : q ≤ 42 * n
    · have : 1 ≤ 42 * n / q := (Nat.one_le_div_iff hq).2 h2
      simp only [h1, h2, ite_true, ite_false]; omega
    · simp only [h1, h2, ite_false]; omega

theorem lcm_dvd (n : ℕ) (hn : n ≠ 0) :
    lcmUpto (42 * n) * ((21 * n)! * (14 * n)! * (6 * n)! * n !) ∣ lcmUpto n * (42 * n)! := by
  have f := Nat.factorial_ne_zero
  have l := lcmUpto_ne_zero
  rw [← Nat.factorization_prime_le_iff_dvd (by simp [f, l]) (by simp [f, l])]
  intro p hp
  have hb : ∀ m ≤ 42 * n, Nat.log p m < Nat.log p (42 * n) + 1 := fun m hm =>
    Nat.lt_succ_of_le (Nat.log_mono_right hm)
  rw [Nat.factorization_mul (l _) (by simp [f]), Nat.factorization_mul (by simp [f]) (f _),
    Nat.factorization_mul (by simp [f]) (f _), Nat.factorization_mul (f _) (f _),
    Nat.factorization_mul (l _) (f _)]
  simp only [Finsupp.add_apply, factorization_lcmUpto _ hp]
  rw [Nat.factorization_factorial hp (hb (21 * n) (by omega)), Nat.factorization_factorial hp (hb (14 * n) (by omega)),
    Nat.factorization_factorial hp (hb (6 * n) (by omega)), Nat.factorization_factorial hp (hb n (by omega)),
    Nat.factorization_factorial hp (hb (42 * n) le_rfl)]
  nth_rewrite 1 [log_eq_sum hp (by omega) (hb (42 * n) le_rfl)]
  rw [log_eq_sum hp hn (hb n (by omega))]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => floor_ineq n (p ^ i) (pow_pos hp.pos i)

/-- One term of the binomial theorem. -/
theorem choose_mul_le (a b n : ℕ) :
    ((a + b) * n).choose (a * n) * (a ^ a * b ^ b) ^ n ≤ ((a + b) ^ (a + b)) ^ n := by
  have h := Finset.single_le_sum (f := fun m => a ^ m * b ^ ((a + b) * n - m) * ((a + b) * n).choose m)
    (s := range ((a + b) * n + 1)) (fun _ _ => Nat.zero_le _) (a := a * n)
    (by rw [Finset.mem_range]; nlinarith [Nat.zero_le (b * n)])
  have e : (a + b) * n - a * n = b * n := by rw [add_mul]; omega
  simp only [e] at h
  calc _ = a ^ (a * n) * b ^ (b * n) * ((a + b) * n).choose (a * n) := by
        rw [mul_pow, ← pow_mul, ← pow_mul]; ring
    _ ≤ _ := h
    _ = (a + b) ^ ((a + b) * n) := by rw [add_pow]; simp
    _ = _ := by rw [← pow_mul]

theorem lcm_step (n : ℕ) (hn : n ≠ 0) :
    lcmUpto (42 * n) ≤ lcmUpto n * (2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 42) ^ n := by
  set A := (42 * n).choose (21 * n)
  set B := (21 * n).choose (14 * n)
  set C := (7 * n).choose (6 * n)
  have hA : A * ((21 * n)! * (21 * n)!) = (42 * n)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show 21 * n ≤ 42 * n by omega)
    rw [show 42 * n - 21 * n = 21 * n by omega] at this; rw [← this]; ring
  have hB : B * ((14 * n)! * (7 * n)!) = (21 * n)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show 14 * n ≤ 21 * n by omega)
    rw [show 21 * n - 14 * n = 7 * n by omega] at this; rw [← this]; ring
  have hC : C * ((6 * n)! * n !) = (7 * n)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show 6 * n ≤ 7 * n by omega)
    rw [show 7 * n - 6 * n = n by omega] at this; rw [← this]; ring
  have h1 : lcmUpto (42 * n) ≤ lcmUpto n * (A * B * C) := by
    have hd := Nat.le_of_dvd (Nat.mul_pos (lcmUpto_pos _) (Nat.factorial_pos _)) (lcm_dvd n hn)
    have hM : (42 * n)! = A * B * C * ((21 * n)! * (14 * n)! * (6 * n)! * n !) := by
      calc (42 * n)! = A * ((21 * n)! * (21 * n)!) := hA.symm
        _ = A * ((21 * n)! * (B * ((14 * n)! * (C * ((6 * n)! * n !))))) := by rw [hC, hB]
        _ = _ := by ring
    rw [hM] at hd
    exact Nat.le_of_mul_le_mul_right (hd.trans_eq (mul_assoc _ _ _).symm) (by positivity)
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  have a1 : A * (21 ^ 21 * 21 ^ 21) ^ n ≤ (42 ^ 42) ^ n := choose_mul_le 21 21 n
  have a2 : B * (14 ^ 14 * 7 ^ 7) ^ n ≤ (21 ^ 21) ^ n := choose_mul_le 14 7 n
  have a3 : C * (6 ^ 6 * 1 ^ 1) ^ n ≤ (7 ^ 7) ^ n := choose_mul_le 6 1 n
  have h := Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
  refine Nat.le_of_mul_le_mul_right (c := ((21 ^ 21 * 21 ^ 21) * (14 ^ 14 * 7 ^ 7) * (6 ^ 6 * 1 ^ 1)) ^ n) ?_ (by positivity)
  calc _ = A * (21 ^ 21 * 21 ^ 21) ^ n * (B * (14 ^ 14 * 7 ^ 7) ^ n) * (C * (6 ^ 6 * 1 ^ 1) ^ n) := by
        rw [mul_pow, mul_pow (21 ^ 21 * 21 ^ 21)]; ring
    _ ≤ _ := h
    _ = _ := by rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num

theorem lcmUpto_mono : Monotone lcmUpto := fun _ n h =>
  Nat.le_of_dvd (lcmUpto_pos n) (Finset.lcm_mono (Finset.Icc_subset_Icc_right h))

/-- **The bound for the least common multiple**: `lcm (1..N) ≤ C * 3.1 ^ N`. -/
theorem lcm_bound : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (lcmUpto N : ℝ) ≤ C * (31 / 10) ^ N := by
  refine ⟨lcmUpto 3444, by exact_mod_cast lcmUpto_pos _, fun N => ?_⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    have hD : (0 : ℝ) < lcmUpto 3444 := by exact_mod_cast lcmUpto_pos _
    by_cases hN : N ≤ 3444
    · have h1 : (lcmUpto N : ℝ) ≤ lcmUpto 3444 := by exact_mod_cast lcmUpto_mono hN
      exact h1.trans (le_mul_of_one_le_right hD.le (one_le_pow₀ (by norm_num)))
    · obtain ⟨n, hn1, hn2⟩ : ∃ n, N ≤ 42 * n ∧ 42 * n ≤ N + 41 := ⟨(N + 41) / 42, by omega, by omega⟩
      have h1 : (lcmUpto N : ℝ) ≤ lcmUpto n * (2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 42) ^ n := by
        exact_mod_cast (lcmUpto_mono hn1).trans (lcm_step n (by omega))
      have h2 : ((31 / 10 : ℝ) * (2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 42)) ^ n ≤ (31 / 10) ^ N := by
        refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
        calc (((31 / 10 : ℝ) * (2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 42)) ^ n) ^ 2
            = (((31 / 10 : ℝ) * (2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 42)) ^ 2) ^ n := pow_right_comm _ _ _
          _ ≤ ((31 / 10) ^ 83) ^ n := by gcongr; norm_num
          _ ≤ (31 / 10) ^ (2 * N) := by
              rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
          _ = _ := by rw [mul_comm, pow_mul]
      calc (lcmUpto N : ℝ) ≤ lcmUpto n * (2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 42) ^ n := h1
        _ ≤ (lcmUpto 3444 * (31 / 10) ^ n) * (2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 42) ^ n := by
            gcongr; exact ih n (by omega)
        _ = lcmUpto 3444 * ((31 / 10 : ℝ) * (2 ^ 21 * 3 ^ 14 * 7 ^ 6 * 42)) ^ n := by rw [mul_pow (31 / 10 : ℝ), mul_assoc]
        _ ≤ _ := by gcongr

end SixCoefficients.Zeta
