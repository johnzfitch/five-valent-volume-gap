/-
"Two Reflections at Fixed Common Spin", the low levels, part 7: the amplitudes of a vector with a small output are bounded on all rows, and the mass near the
high end is bounded.
-/
import TwoReflections.LowMass

namespace TwoReflections.Low

open Finset Real VolumeGap Mode Filter Topology

/-- Growth along a sequence. -/
lemma gron {u e g : ℕ → ℝ} (n : ℕ) (hu : 0 ≤ u 0) (he : ∀ i < n, 0 ≤ e i) (hg : ∀ i < n, 0 ≤ g i) (h : ∀ i < n, u (i + 1) ≤ (1 + e i) * u i + g i) :
    u n ≤ exp (∑ i ∈ range n, e i) * (u 0 + ∑ i ∈ range n, g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (fun i hi => he i (by omega)) (fun i hi => hg i (by omega)) fun i hi => h i (by omega)
    have h2 := h n (Nat.lt_succ_self n)
    have h3 := he n (Nat.lt_succ_self n)
    have h4 := hg n (Nat.lt_succ_self n)
    rw [sum_range_succ, sum_range_succ, exp_add]
    have h5 : 1 + e n ≤ exp (e n) := by linarith [add_one_le_exp (e n)]
    have h6 : 1 ≤ exp (∑ i ∈ range n, e i) * exp (e n) := by
      rw [← exp_add]; exact one_le_exp (add_nonneg (sum_nonneg fun i hi => he i (by have := mem_range.1 hi; omega)) h3)
    have h7 : 0 ≤ exp (∑ i ∈ range n, e i) * (u 0 + ∑ i ∈ range n, g i) :=
      mul_nonneg (exp_pos _).le (add_nonneg hu (sum_nonneg fun i hi => hg i (by have := mem_range.1 hi; omega)))
    calc _ ≤ (1 + e n) * u n + g n := h2
      _ ≤ (1 + e n) * (exp (∑ i ∈ range n, e i) * (u 0 + ∑ i ∈ range n, g i)) + g n := by gcongr
      _ ≤ exp (e n) * (exp (∑ i ∈ range n, e i) * (u 0 + ∑ i ∈ range n, g i)) + exp (∑ i ∈ range n, e i) * exp (e n) * g n :=
          add_le_add (mul_le_mul_of_nonneg_right h5 h7) (le_mul_of_one_le_left h4 h6)
      _ = _ := by ring

/-- The two directions of a step. -/
lemma two_way {s t e g : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e) (he1 : e ≤ 1 / 2) (hg : 0 ≤ g) (h : |t - s| ≤ g + e * (s + t)) :
    t ≤ (1 + 4 * e) * s + 2 * g ∧ s ≤ (1 + 4 * e) * t + 2 * g := by
  have h1 := abs_le.1 h
  constructor
  · have h2 : (1 - e) * t ≤ (1 + e) * s + g := by linarith [h1.2]
    have h3 : 0 ≤ (1 - 2 * e) * e * s := by have : 0 ≤ 1 - 2 * e := by linarith
                                            positivity
    have h4 : 0 ≤ (1 - 2 * e) * g := by have : 0 ≤ 1 - 2 * e := by linarith
                                        positivity
    have h5 : (1 - e) * t ≤ (1 - e) * ((1 + 4 * e) * s + 2 * g) := by linarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  · have h2 : (1 - e) * s ≤ (1 + e) * t + g := by linarith [h1.1]
    have h3 : 0 ≤ (1 - 2 * e) * e * t := by have : 0 ≤ 1 - 2 * e := by linarith
                                            positivity
    have h4 : 0 ≤ (1 - 2 * e) * g := by have : 0 ≤ 1 - 2 * e := by linarith
                                        positivity
    have h5 : (1 - e) * s ≤ (1 - e) * ((1 + 4 * e) * t + 2 * g) := by linarith
    exact le_of_mul_le_mul_left h5 (by linarith)

/-- Growth in both directions on an interval of rows. -/
lemma gron_two {t e g : ℕ → ℝ} {a b : ℕ} (ht : ∀ i, 0 ≤ t i) (he : ∀ i, 0 ≤ e i) (hg : ∀ i, 0 ≤ g i) (he1 : ∀ i, a ≤ i → i < b → e i ≤ 1 / 2)
    (h : ∀ i, a ≤ i → i < b → |t (i + 1) - t i| ≤ g i + e i * (t i + t (i + 1))) {i j : ℕ} (hi : a ≤ i ∧ i ≤ b) (hj : a ≤ j ∧ j ≤ b) :
    t j ≤ exp (4 * ∑ i ∈ range b, e i) * (t i + 2 * ∑ i ∈ range b, g i) := by
  have fin : ∀ {A B A' B' : ℝ}, 0 ≤ B → A ≤ A' → B ≤ B' → exp A * (t i + B) ≤ exp A' * (t i + B') := fun {A B A' B'} h0 h1 h2 =>
    mul_le_mul (exp_le_exp.2 h1) (by linarith) (by linarith [ht i]) (exp_pos _).le
  rcases le_total i j with hij | hij
  · have h1 := gron (u := fun k => t (i + k)) (e := fun k => 4 * e (i + k)) (g := fun k => 2 * g (i + k)) (j - i) (ht _) (fun k _ => by linarith [he (i + k)])
      (fun k _ => by linarith [hg (i + k)]) fun k hk => (two_way (ht _) (ht _) (he _) (he1 (i + k) (by omega) (by omega)) (hg _) (h (i + k) (by omega) (by omega))).1
    rw [add_zero, show i + (j - i) = j by omega, ← mul_sum, ← mul_sum] at h1
    have sub : ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) → ∑ k ∈ range (j - i), f (i + k) ≤ ∑ k ∈ range b, f k := fun f hf => by
      rw [← sum_Ico_eq_sum_range]
      exact sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [mem_Ico] at hk; rw [mem_range]; omega) fun k _ _ => hf k
    exact h1.trans (fin (mul_nonneg two_pos.le (sum_nonneg fun k _ => hg _)) (by linarith [sub e he]) (by linarith [sub g hg]))
  · have h1 := gron (u := fun k => t (i - k)) (e := fun k => 4 * e (i - 1 - k)) (g := fun k => 2 * g (i - 1 - k)) (i - j) (ht _) (fun k _ => by linarith [he (i - 1 - k)])
      (fun k _ => by linarith [hg (i - 1 - k)]) fun k hk => by
        have := (two_way (ht _) (ht _) (he _) (he1 (i - 1 - k) (by omega) (by omega)) (hg _) (h (i - 1 - k) (by omega) (by omega))).2
        rw [show i - 1 - k + 1 = i - k by omega] at this
        rwa [show i - (k + 1) = i - 1 - k by omega]
    rw [Nat.sub_zero, show i - (i - j) = j by omega, ← mul_sum, ← mul_sum] at h1
    have sub : ∀ f : ℕ → ℝ, (∀ i, 0 ≤ f i) → ∑ k ∈ range (i - j), f (i - 1 - k) ≤ ∑ k ∈ range b, f k := fun f hf => by
      rw [show ∑ k ∈ range (i - j), f (i - 1 - k) = ∑ k ∈ (range (i - j)).image fun k => i - 1 - k, f k by
        rw [sum_image]; intro u hu v hv huv; simp only [coe_range, Set.mem_Iio] at hu hv; dsimp only at huv; omega]
      refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hf k
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hk
      rw [mem_range] at hu ⊢; omega
    exact h1.trans (fin (mul_nonneg two_pos.le (sum_nonneg fun k _ => hg _)) (by linarith [sub e he]) (by linarith [sub g hg]))

lemma rk_ge (S i : ℕ) : (i : ℝ) + 1 ≤ rk S i := by unfold rk; linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]

/-- The harmonic sum over the rows. -/
lemma harm_le (S n : ℕ) : ∑ i ∈ range n, 1 / rk S i ≤ 1 + Real.log n := by
  refine le_trans ?_ (harmonic_le_one_add_log n)
  rw [harmonic]; push_cast
  refine sum_le_sum fun i _ => ?_
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity) (rk_ge S i)

lemma harm_ge (S a n : ℕ) : Real.log (rk S (a + n) / rk S a) ≤ ∑ i ∈ range n, 1 / rk S (a + i) := by
  induction n with
  | zero => simp [div_self (rk_pos S a).ne']
  | succ n ih =>
    have h0 := rk_pos S a
    have h1 := rk_pos S (a + n)
    have h2 := rk_pos S (a + (n + 1))
    have e : rk S (a + (n + 1)) = rk S (a + n) + 1 := by unfold rk; push_cast; ring
    rw [sum_range_succ]
    have h3 : Real.log (rk S (a + (n + 1)) / rk S a) = Real.log (rk S (a + n) / rk S a) + Real.log (rk S (a + (n + 1)) / rk S (a + n)) := by
      rw [← log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have h4 := log_le_sub_one_of_pos (show 0 < rk S (a + (n + 1)) / rk S (a + n) by positivity)
    have h5 : rk S (a + (n + 1)) / rk S (a + n) - 1 = 1 / rk S (a + n) := by rw [e]; field_simp; ring
    linarith

lemma sq_harm (S n : ℕ) : ∑ i ∈ range n, 1 / rk S i ^ 2 ≤ 3 := by
  have h : ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 3 - 2 / ((n : ℝ) + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      have : 1 / ((n : ℝ) + 1) ^ 2 ≤ 2 / (n + 1) - 2 / (n + 2) := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) ≤ n * ((n : ℝ) + 1) by positivity, show (0 : ℝ) ≤ n * ((n : ℝ) + 1) * n by positivity]
      push_cast
      rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
      linarith
  refine (sum_le_sum fun i _ => ?_).trans (h.trans (by linarith [show 0 ≤ 2 / ((n : ℝ) + 1) by positivity]))
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (rk_ge S i) 2)

end TwoReflections.Low
