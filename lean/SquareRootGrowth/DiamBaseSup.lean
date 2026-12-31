/-
"Square-root growth for four outer spins of bounded diameter", Section 5 and equation (regular): the normalized
functions `(sin θ)^{(M+1)/2} d_n Q_n(cos θ)` are bounded, uniformly in `n` and `θ`.
-/
import SquareRootGrowth.DiamBaseChain

namespace SquareRootGrowth.Diam.Wave

variable {M : ℕ}

/-- The functions with the symmetric links. -/
noncomputable def uf (M : ℕ) (x : ℝ) (n : ℕ) : ℝ := √(wd M n) * Q M x n

/-- The quadratic form of two neighbours, for the symmetric links. -/
noncomputable def ff (M : ℕ) (x : ℝ) (n : ℕ) : ℝ := uf M x (n + 1) ^ 2 - 2 * x * uf M x n * uf M x (n + 1) + uf M x n ^ 2

lemma ff_low {x s : ℝ} (hx : x ^ 2 + s ^ 2 = 1) (n : ℕ) :
    (s * uf M x n) ^ 2 ≤ ff M x n ∧ (s * uf M x (n + 1)) ^ 2 ≤ ff M x n := by
  have e : s ^ 2 = 1 - x ^ 2 := by linarith
  unfold ff
  constructor <;> rw [mul_pow, e]
  · nlinarith [sq_nonneg (uf M x (n + 1) - x * uf M x n)]
  · nlinarith [sq_nonneg (uf M x n - x * uf M x (n + 1))]

set_option maxHeartbeats 800000 in
lemma ff_step {x s : ℝ} (hs : 0 < s) (hx : x ^ 2 + s ^ 2 = 1) (n : ℕ) :
    √(ff M x (n + 1)) ≤ √(ff M x n) * (1 + 2 * (M + 3) * ((M : ℝ) ^ 2 + 1) / s * (1 / ((n : ℝ) + 1) ^ 2)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  obtain ⟨l1, l2⟩ := ff_low (M := M) hx n
  set G := √(ff M x n) with hG
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hF0 : 0 ≤ ff M x n := (sq_nonneg _).trans l1
  have hG2 : G ^ 2 = ff M x n := Real.sq_sqrt hF0
  have b1 : |uf M x n| ≤ G / s := by
    rw [le_div_iff₀ hs, mul_comm, ← abs_of_pos hs, ← abs_mul]
    exact abs_le_of_sq_le_sq (by rw [hG2]; exact l1) hG0
  have b2 : |uf M x (n + 1)| ≤ G / s := by
    rw [le_div_iff₀ hs, mul_comm, ← abs_of_pos hs, ← abs_mul]
    exact abs_le_of_sq_le_sq (by rw [hG2]; exact l2) hG0
  set E := uf M x (n + 2) - 2 * x * uf M x (n + 1) + uf M x n with hE
  have hr := u_rec (M := M) x n
  have ha := lkk_pos (M := M) (n + 1)
  have hE1 : lkk M (n + 1) * E = x * uf M x (n + 1) * (1 - 2 * lkk M (n + 1)) + uf M x n * (lkk M (n + 1) - lkk M n) := by
    rw [hE]; unfold uf; linear_combination hr
  set T : ℝ := ((M : ℝ) ^ 2 + 1) / (n + 1) ^ 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have d1 := lkk_dev (M := M) n
  have d2 : |2 * lkk M (n + 1) - 1| ≤ T := by
    refine (lkk_dev (M := M) (n + 1)).trans ?_
    rw [hT]; push_cast; gcongr; linarith
  have d3 : |1 - 2 * lkk M (n + 1)| ≤ T := by rw [abs_sub_comm]; exact d2
  have d4 : |lkk M (n + 1) - lkk M n| ≤ T := by
    have h1 := abs_le.1 d1; have h2 := abs_le.1 d2
    rw [abs_le]; constructor <;> linarith
  have hx1 : |x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have hGs : 0 ≤ G / s := by positivity
  have hE2 : lkk M (n + 1) * |E| ≤ 2 * T * (G / s) := by
    rw [← abs_of_pos ha, ← abs_mul, hE1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have q1 : |x| * |uf M x (n + 1)| * |1 - 2 * lkk M (n + 1)| ≤ 1 * (G / s) * T := by gcongr
    have q2 : |uf M x n| * |lkk M (n + 1) - lkk M n| ≤ G / s * T := by gcongr
    linarith
  have hE3 : |E| ≤ (M + 3) * (2 * T * (G / s)) := by
    have h1 := lkk_low (M := M) (n + 1)
    have h2 : 1 / ((M : ℝ) + 3) * |E| ≤ 2 * T * (G / s) :=
      (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans hE2
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at h2
    exact h2
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e1 : G * (1 + 2 * (M + 3) * ((M : ℝ) ^ 2 + 1) / s * (1 / ((n : ℝ) + 1) ^ 2)) = G + (M + 3) * (2 * T * (G / s)) := by
    rw [hT]; ring
  rw [e1]
  set W := x * uf M x (n + 1) - uf M x n with hW
  have hW2 : |W| ≤ G := by
    refine abs_le_of_sq_le_sq ?_ hG0
    rw [hG2, hW]; unfold ff
    have : 0 ≤ s ^ 2 * uf M x (n + 1) ^ 2 := by positivity
    have e : s ^ 2 = 1 - x ^ 2 := by linarith
    rw [e] at this
    linarith
  have e2 : ff M x (n + 1) = G ^ 2 + 2 * W * E + E ^ 2 := by
    rw [hG2, hW, hE]; unfold ff; ring
  rw [e2]
  have h5 : W * E ≤ G * |E| := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
  have h6 : E ^ 2 = |E| ^ 2 := (sq_abs E).symm
  have h7 : 0 ≤ |E| := abs_nonneg E
  calc _ ≤ (G + |E|) ^ 2 := by
        rw [h6, show (G + |E|) ^ 2 = G ^ 2 + 2 * (G * |E|) + |E| ^ 2 by ring]; linarith
    _ ≤ _ := by gcongr

lemma ff_iter {x s : ℝ} (hs : 0 < s) (hx : x ^ 2 + s ^ 2 = 1) {b : ℕ} (hb : 1 ≤ b) (n : ℕ) (hn : b ≤ n) :
    √(ff M x n) ≤ √(ff M x b) * Real.exp (2 * (M + 3) * ((M : ℝ) ^ 2 + 1) / s * (1 / b - 1 / n)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    refine (ff_step hs hx n).trans ?_
    set K : ℝ := 2 * (M + 3) * ((M : ℝ) ^ 2 + 1) / s with hK
    have hK0 : 0 ≤ K := by positivity
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hb.trans hn
    have h1 : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / n - 1 / (n + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 1 + K * (1 / ((n : ℝ) + 1) ^ 2) ≤ Real.exp (K * (1 / n - 1 / (n + 1))) := by
      rw [add_comm]
      refine le_trans ?_ (Real.add_one_le_exp _)
      gcongr
    calc _ ≤ √(ff M x b) * Real.exp (K * (1 / b - 1 / n)) * Real.exp (K * (1 / n - 1 / (n + 1))) := by
          refine mul_le_mul ih h2 (by positivity) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

/-- The constant of the uniform bound. -/
noncomputable def cM (M : ℕ) : ℝ :=
  2 * 4 ^ (M + 1) * (((M : ℝ) + 4) ^ 2 + 2) * Real.exp (4 * (M + 3) * ((M : ℝ) ^ 2 + 1))

lemma cM_pos (M : ℕ) : 0 < cM M := by unfold cM; positivity

lemma sup_pos {x s : ℝ} (hs : 0 < s) (hx : x ^ 2 + s ^ 2 = 1) (hx0 : 0 ≤ x) (n : ℕ) :
    s ^ (M + 1) * uf M x n ^ 2 ≤ cM M := by
  have hs1 : s ≤ 1 := by nlinarith
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set b := ⌈1 / s⌉₊ with hbd
  have hb1 : 1 / s ≤ b := Nat.le_ceil _
  have hb2 : (b : ℝ) < 1 / s + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs' : 1 / s * s = 1 := by field_simp
  have hb : 1 ≤ b := by
    have : (1 : ℝ) ≤ b := le_trans (by rw [le_div_iff₀ hs]; linarith) hb1
    exact_mod_cast this
  have hbs : ((b : ℝ) + 2) * s ≤ 4 := by nlinarith
  have hQ : ∀ k, Q M x k ^ 2 ≤ 1 := fun k => Q_sq_le (by nlinarith) k
  have hexp : 1 ≤ Real.exp (4 * (M + 3) * ((M : ℝ) ^ 2 + 1)) := Real.one_le_exp (by positivity)
  have hw : ∀ k ≤ b + 1, s ^ (M + 1) * wd M k ≤ 2 * 4 ^ (M + 1) := by
    intro k hk
    have hk' : (k : ℝ) ≤ b + 1 := by exact_mod_cast hk
    calc _ ≤ s ^ (M + 1) * (2 * ((k : ℝ) + 1) ^ (M + 1)) := by gcongr; exact wd_le k
      _ = 2 * (((k : ℝ) + 1) * s) ^ (M + 1) := by rw [mul_pow]; ring
      _ ≤ 2 * 4 ^ (M + 1) := by
          gcongr
          exact (mul_le_mul_of_nonneg_right (by linarith) hs.le).trans hbs
  have hu : ∀ k, uf M x k ^ 2 ≤ wd M k := fun k => by
    unfold uf; rw [mul_pow, Real.sq_sqrt (wd_pos k).le]
    exact mul_le_of_le_one_right (wd_pos k).le (hQ k)
  have h4 : (0 : ℝ) < 2 * 4 ^ (M + 1) := by positivity
  rcases le_or_gt n (b + 1) with hn | hn
  · calc _ ≤ s ^ (M + 1) * wd M n := by gcongr; exact hu n
      _ ≤ 2 * 4 ^ (M + 1) := hw n hn
      _ ≤ 2 * 4 ^ (M + 1) * (((M : ℝ) + 4) ^ 2 + 2) := le_mul_of_one_le_right h4.le (by nlinarith)
      _ ≤ cM M := le_mul_of_one_le_right (by positivity) hexp
  -- the initial value at `b`
  set W := √(wd M (b + 1)) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hW2 : W ^ 2 = wd M (b + 1) := Real.sq_sqrt (wd_pos _).le
  obtain ⟨r1, r2⟩ := rt_step (M := M) b
  have q1 := Real.sqrt_nonneg (wd M b)
  have hQ1 : ∀ k, |Q M x k| ≤ 1 := fun k => abs_le_of_sq_le_sq (by have := hQ k; linarith) (by norm_num)
  have h1x : 1 - x ≤ s ^ 2 := by nlinarith
  have hstep : |Q M x (b + 1) - Q M x b| ≤ 2 * s := (Q_step hs hx hx0 b).trans (by nlinarith)
  have hbi : 1 / ((b : ℝ) + 1) ≤ s := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hdu : |uf M x (b + 1) - uf M x b| ≤ (M + 4) * s * W := by
    have e : uf M x (b + 1) - uf M x b = W * (Q M x (b + 1) - Q M x b) + (W - √(wd M b)) * Q M x b := by
      unfold uf; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hW0, abs_of_nonneg (sub_nonneg.2 r1)]
    have p1 : W * |Q M x (b + 1) - Q M x b| ≤ W * (2 * s) := by gcongr
    have p2 : (W - √(wd M b)) * |Q M x b| ≤ (M + 2) * s * W * 1 := by
      refine mul_le_mul (r2.trans ?_) (hQ1 b) (abs_nonneg _) (by positivity)
      calc _ = (M + 2) * (1 / ((b : ℝ) + 1)) * √(wd M b) := by ring
        _ ≤ _ := by gcongr
    linarith
  have hu' : ∀ k ≤ b + 1, b ≤ k → |uf M x k| ≤ W := by
    intro k hk hk'
    unfold uf
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have : √(wd M k) ≤ W := by
      rcases (show k = b ∨ k = b + 1 by omega) with rfl | rfl
      · exact r1
      · exact le_rfl
    calc _ ≤ W * 1 := mul_le_mul this (hQ1 k) (abs_nonneg _) hW0
      _ = W := mul_one _
  have hF : ff M x b ≤ (((M : ℝ) + 4) ^ 2 + 2) * (s * W) ^ 2 := by
    have e : ff M x b = (uf M x (b + 1) - uf M x b) ^ 2 + 2 * (1 - x) * (uf M x b * uf M x (b + 1)) := by
      unfold ff; ring
    have p1 : (uf M x (b + 1) - uf M x b) ^ 2 ≤ ((M + 4) * s * W) ^ 2 := sq_le_sq' (abs_le.1 hdu).1 (abs_le.1 hdu).2
    have p2 : uf M x b * uf M x (b + 1) ≤ W * W := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul (hu' b (by omega) le_rfl) (hu' _ le_rfl (by omega)) (abs_nonneg _) hW0)
    have hx2 : 0 ≤ 1 - x := by nlinarith
    have p3 : 2 * (1 - x) * (uf M x b * uf M x (b + 1)) ≤ 2 * s ^ 2 * (W * W) := by
      calc _ ≤ 2 * (1 - x) * (W * W) := by gcongr
        _ ≤ _ := by gcongr
    rw [e]; nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hit := ff_iter (M := M) hs hx hb m (by omega)
  have hm0 : 0 ≤ ff M x m := (sq_nonneg _).trans (ff_low hx m).1
  have hb0 : 0 ≤ ff M x b := (sq_nonneg _).trans (ff_low hx b).1
  have hex : 2 * (M + 3) * ((M : ℝ) ^ 2 + 1) / s * (1 / b - 1 / m) ≤ 2 * (M + 3) * ((M : ℝ) ^ 2 + 1) := by
    have h1 : (1 : ℝ) / b - 1 / m ≤ s := by
      have : (0 : ℝ) ≤ 1 / m := by positivity
      have h2 : 1 / (b : ℝ) ≤ s := by rw [div_le_iff₀ (by exact_mod_cast hb)]; nlinarith
      linarith
    calc _ ≤ 2 * (M + 3) * ((M : ℝ) ^ 2 + 1) / s * s := by gcongr
      _ = _ := by field_simp
  have hG : ff M x m ≤ ff M x b * Real.exp (4 * (M + 3) * ((M : ℝ) ^ 2 + 1)) := by
    have h1 := hit.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hex) (Real.sqrt_nonneg _))
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt hm0, Real.sq_sqrt hb0, ← Real.exp_nat_mul] at h2
    refine h2.trans (le_of_eq ?_)
    congr 2; push_cast; ring
  have hfin : s ^ 2 * (s ^ (M + 1) * uf M x (m + 1) ^ 2) ≤ s ^ 2 * cM M := by
    calc _ = s ^ (M + 1) * (s * uf M x (m + 1)) ^ 2 := by ring
      _ ≤ s ^ (M + 1) * (ff M x b * Real.exp (4 * (M + 3) * ((M : ℝ) ^ 2 + 1))) := by
          gcongr; exact (ff_low hx m).2.trans hG
      _ ≤ s ^ (M + 1) * ((((M : ℝ) + 4) ^ 2 + 2) * (s * W) ^ 2 * Real.exp (4 * (M + 3) * ((M : ℝ) ^ 2 + 1))) := by gcongr
      _ = s ^ 2 * ((s ^ (M + 1) * wd M (b + 1)) * (((M : ℝ) + 4) ^ 2 + 2) *
            Real.exp (4 * (M + 3) * ((M : ℝ) ^ 2 + 1))) := by rw [← hW2]; ring
      _ ≤ _ := by
          unfold cM
          have := hw (b + 1) le_rfl
          have h9 : 0 ≤ (((M : ℝ) + 4) ^ 2 + 2) * Real.exp (4 * (M + 3) * ((M : ℝ) ^ 2 + 1)) := by positivity
          have := mul_le_mul_of_nonneg_right this h9
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
  exact le_of_mul_le_mul_left hfin (by positivity)

lemma Q_neg (x : ℝ) (n : ℕ) : Q M (-x) n = (-1) ^ n * Q M x n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Q_zero]
    | 1 => simp [Q_one]
    | n + 2 => rw [Q, Q, ih (n + 1) (by omega), ih n (by omega)]; ring

/-- **The uniform bound.** -/
theorem sup_bound {x s : ℝ} (hs : 0 < s) (hx : x ^ 2 + s ^ 2 = 1) (n : ℕ) : s ^ (M + 1) * uf M x n ^ 2 ≤ cM M := by
  rcases le_total 0 x with h | h
  · exact sup_pos hs hx h n
  · have := sup_pos (M := M) (x := -x) hs (by rw [neg_sq]; exact hx) (by linarith) n
    have e : uf M (-x) n ^ 2 = uf M x n ^ 2 := by
      unfold uf; rw [Q_neg, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    rwa [e] at this

end SquareRootGrowth.Diam.Wave
