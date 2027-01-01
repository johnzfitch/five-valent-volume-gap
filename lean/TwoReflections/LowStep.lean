/-
"Two Reflections at Fixed Common Spin", the low levels, part 3: the amplitudes in one row from the output and the amplitudes in the next row.
-/
import TwoReflections.LowLink

namespace TwoReflections.Low

open Finset Real VolumeGap Mode

lemma geo {b : ℕ → ℝ} {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (J : ℕ) (h0 : b 0 ≤ q * r) (h : ∀ j, j + 1 ≤ J → b (j + 1) ≤ q * (b j + r)) :
    ∀ j ≤ J, b j ≤ (2 * q) ^ (j + 1) * r := by
  intro j
  induction j with
  | zero => intro _; rw [zero_add, pow_one]; nlinarith
  | succ j ih =>
    intro hj
    have h1 := h j hj
    have h2 := ih (by omega)
    have h3 : (1 : ℝ) ≤ (2 * q) ^ (j + 1) := one_le_pow₀ (by linarith)
    have h4 : q * (b j + r) ≤ q * ((2 * q) ^ (j + 1) * r + (2 * q) ^ (j + 1) * r) :=
      mul_le_mul_of_nonneg_left (add_le_add h2 (le_mul_of_one_le_left hr h3)) (by linarith)
    calc _ ≤ _ := h1.trans h4
      _ = _ := by rw [pow_succ (2 * q) (j + 1)]; ring

variable {S m dn x y z w : ℕ} {lam : ℤ} {M D : ℝ}

/-- The sum of the amplitudes in a row. -/
noncomputable def T (S : ℕ) (a : ℕ → ℕ → ℝ) (k : ℕ) : ℝ := ∑ n ∈ range (S + 1), |a n k|

open Classical in
/-- The sum of the outputs in a row. -/
noncomputable def G (S x y z w : ℕ) (a : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ range (S + 1), if outSite S n k ∈ gridSite S x y z w then |out S x y z w a n k| else 0

lemma T_nonneg (S : ℕ) (a : ℕ → ℕ → ℝ) (k : ℕ) : 0 ≤ T S a k := sum_nonneg fun _ _ => abs_nonneg _

lemma le_T {S : ℕ} (a : ℕ → ℕ → ℝ) {n : ℕ} (hn : n ≤ S) (k : ℕ) : |a n k| ≤ T S a k :=
  single_le_sum (f := fun n => |a n k|) (fun _ _ => abs_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hn))

lemma G_nonneg (S x y z w : ℕ) (a : ℕ → ℕ → ℝ) (k : ℕ) : 0 ≤ G S x y z w a k := sum_nonneg fun _ _ => by split_ifs <;> positivity

lemma le_G (a : ℕ → ℕ → ℝ) {n k : ℕ} (hn : n ≤ S) (h : outSite S n k ∈ gridSite S x y z w) : |out S x y z w a n k| ≤ G S x y z w a k := by
  classical
  have := single_le_sum (f := fun n => if outSite S n k ∈ gridSite S x y z w then |out S x y z w a n k| else 0) (fun _ _ => by split_ifs <;> positivity)
    (mem_range.2 (Nat.lt_succ_of_le hn))
  unfold G
  rwa [ite_eq_left h] at this

/-- The amplitudes on the even diagonals vanish. -/
lemma amp_even (hp : HalfStrip.HasPattern m dn lam x y z w) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {n : ℕ} (hn : n % 2 = 0) (k : ℕ) : amp S F n k = 0 := by
  refine amp_zero_of F hF fun h => ?_
  have h1 := (mem_gridSite.1 h).1.2.2.2
  have h2 := hp.1
  unfold srcSite at h1
  dsimp only at h1
  rcases abs_cases ((x : ℤ) - y) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> omega

/-- One output from the two diagonals next to it. -/
lemma Tm_bound (a : ℕ → ℕ → ℝ) {j k : ℕ} (hj : 2 * j + 1 ≤ S) (hs : outSite S (2 * j) k ∈ gridSite S x y z w) :
    |Tm S x y z w a (2 * j + 1) k| ≤ G S x y z w a k + if j = 0 then 0 else (S + 1) * |Tp S x y z w a (2 * j - 1) k| := by
  have h1 := le_G a (show 2 * j ≤ S by omega) hs
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjS : (2 * j + 1 : ℝ) ≤ S := by exact_mod_cast hj
  have h2 : (1 : ℝ) * |Tm S x y z w a (2 * j + 1) k| ≤ |((2 * j : ℕ) + 1 : ℝ) * Tm S x y z w a (2 * j + 1) k| := by
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < ((2 * j : ℕ) : ℝ) + 1 by positivity)]
    exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (abs_nonneg _)
  rw [one_mul] at h2
  refine h2.trans ?_
  unfold out at h1
  by_cases h0 : j = 0
  · rw [ite_eq_left h0]; rw [ite_eq_left (by omega), sub_zero] at h1; linarith
  · rw [ite_eq_right h0]
    rw [ite_eq_right (by omega)] at h1
    have h3 : |((S : ℝ) - (2 * j : ℕ) + 1) * Tp S x y z w a (2 * j - 1) k| ≤ (S + 1) * |Tp S x y z w a (2 * j - 1) k| := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (S : ℝ) - (2 * j : ℕ) + 1 by push_cast; linarith)]
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (abs_nonneg _)
    have h4 := abs_sub_abs_le_abs_sub (((2 * j : ℕ) + 1 : ℝ) * Tm S x y z w a (2 * j + 1) k) (((S : ℝ) - (2 * j : ℕ) + 1) * Tp S x y z w a (2 * j - 1) k)
    linarith

lemma odd_T {S : ℕ} {a : ℕ → ℕ → ℝ} {k : ℕ} (h0 : ∀ n, n % 2 = 0 → a n k = 0) {B : ℝ} (hB0 : 0 ≤ B) (h : ∀ j, 2 * j + 1 ≤ S → |a (2 * j + 1) k| ≤ B) :
    T S a k ≤ (S + 1) * B := by
  have h1 : ∀ n ∈ range (S + 1), |a n k| ≤ B := fun n hn => by
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · rw [h0 n h2, abs_zero]; exact hB0
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      exact h j (by rw [mem_range] at hn; omega)
  refine (sum_le_sum h1).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **The step towards the low end**, on all rows below `(1 - θ) M`. -/
theorem step_down (hS : 0 < S) (hp : HalfStrip.HasPattern m dn lam x y z w) (hdn : dn % 2 = S % 2) (P : Pat S lam x y z w M D) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : 8 * D ≤ θ * M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {k : ℕ} (hk : rk S k ≤ (1 - θ) * M) :
    T S (amp S F) k ≤ (S + 1) * ((2 * (64 * (S + 2) * D / θ)) ^ (S + 1) * (G S x y z w (amp S F) k / M + T S (amp S F) (k + 1))) := by
  have hD := P.one
  have hM0 : 0 < M := by by_contra! h; nlinarith
  have hDM : D ≤ M := by nlinarith
  set a := amp S F with ha
  set r := G S x y z w a k / M + T S a (k + 1) with hr
  have hr0 : 0 ≤ r := add_nonneg (div_nonneg (G_nonneg _ _ _ _ _ _ _) hM0.le) (T_nonneg _ _ _)
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  set q := 64 * (S + 2) * D / θ with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hθ]; nlinarith
  have key : ∀ j, 2 * j + 1 ≤ S → |a (2 * j + 1) k| ≤ q * ((if j = 0 then 0 else |a (2 * j - 1) k|) + r) := fun j hj => by
    have hrhs : 0 ≤ q * ((if j = 0 then 0 else |a (2 * j - 1) k|) + r) := mul_nonneg (by linarith) (add_nonneg (by split_ifs <;> positivity) hr0)
    by_cases h0 : a (2 * j + 1) k = 0
    · rw [h0, abs_zero]; exact hrhs
    have hs : outSite S (2 * j) k ∈ gridSite S x y z w := by
      have h1 := mem_gridSite.1 (show srcSite S (2 * j + 1) k ∈ gridSite S x y z w by by_contra h'; exact h0 (amp_zero_of F hF h'))
      have h2 : S - (2 * j + 1 : ℕ) + 3 + 2 * k ≤ (z : ℤ) + w := by
        have r2 := (abs_le.1 P.right).1
        have sp := P.spin
        have : ((S : ℝ) - (2 * j + 1 : ℕ) + 3 + 2 * k) ≤ z + w := by unfold rk at hk; push_cast; nlinarith
        exact_mod_cast this
      rw [mem_gridSite]
      unfold srcSite at h1; unfold outSite
      dsimp only at h1 ⊢
      push_cast at h1 h2 ⊢
      omega
    have b1 := lk_lower P hθ hθ1 hM hF hj h0 hk
    obtain ⟨-, b2, -, -⟩ := lk_amp hS P hDM hF (2 * j + 1) k hj
    have b3 := b2 _ (.inr rfl)
    have b4 := Tm_bound a hj hs
    have b5 : θ / (8 * D) * M * |a (2 * j + 1) k| ≤ |lk S z w (ql S (2 * j + 1) k) (uk S k) * a (2 * j + 1) k| := by
      rw [abs_mul, abs_of_nonneg (lk_nonneg _ _ _ _ _)]; exact mul_le_mul_of_nonneg_right b1 (abs_nonneg _)
    have b6 : |lk S z w (ql S (2 * j + 1) k) (uk S k) * a (2 * j + 1) k| ≤ |Tm S x y z w a (2 * j + 1) k| + 4 * M * |a (2 * j + 1) (k + 1)| := by
      have e : lk S z w (ql S (2 * j + 1) k) (uk S k) * a (2 * j + 1) k = lk S x y (pl (2 * j + 1) k) (uk S k + 1) * a (2 * j + 1) (k + 1) - Tm S x y z w a (2 * j + 1) k := by
        unfold Tm; ring
      rw [e]; exact (abs_sub _ _).trans (by linarith)
    have b7 : (if j = 0 then 0 else (S + 1) * |Tp S x y z w a (2 * j - 1) k|) ≤ (S + 1) * (4 * M * ((if j = 0 then 0 else |a (2 * j - 1) k|) + T S a (k + 1))) := by
      by_cases h1 : j = 0
      · rw [ite_eq_left h1, ite_eq_left h1]; have := T_nonneg S a (k + 1); positivity
      · rw [ite_eq_right h1, ite_eq_right h1]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        obtain ⟨c1, -, -, c4⟩ := lk_amp hS P hDM hF (2 * j - 1) k (by omega)
        have c5 := mul_le_mul_of_nonneg_left (le_T a (show 2 * j - 1 ≤ S by omega) (k + 1)) (show 0 ≤ 4 * M by positivity)
        unfold Tp
        refine (abs_sub _ _).trans ((add_le_add (c1 _ (.inl rfl)) (c4 _ (.inr rfl))).trans ?_)
        linarith
    have b8 := mul_le_mul_of_nonneg_left (le_T a hj (k + 1)) (show 0 ≤ 4 * M by positivity)
    set A' := (if j = 0 then 0 else |a (2 * j - 1) k|) with hA'
    have hA0 : 0 ≤ A' := by rw [hA']; split_ifs <;> positivity
    have hT := T_nonneg S a (k + 1)
    have hG := G_nonneg S x y z w a k
    have b9 : θ / (8 * D) * M * |a (2 * j + 1) k| ≤ 8 * (S + 2) * M * (A' + r) := by
      have e : 8 * (S + 2) * M * (A' + r) = 8 * (S + 2) * M * A' + 8 * (S + 2) * G S x y z w a k + 8 * (S + 2) * M * T S a (k + 1) := by rw [hr]; field_simp; ring
      rw [e]
      have t1 : 0 ≤ (S : ℝ) * M * A' := by positivity
      have t2 : 0 ≤ (S : ℝ) * G S x y z w a k := by positivity
      have t3 : 0 ≤ (S : ℝ) * M * T S a (k + 1) := by positivity
      have t4 : 0 ≤ M * A' := by positivity
      have t5 : 0 ≤ M * T S a (k + 1) := by positivity
      linarith
    have b10 : |a (2 * j + 1) k| = 8 * D / (θ * M) * (θ / (8 * D) * M * |a (2 * j + 1) k|) := by field_simp
    rw [b10]
    refine (mul_le_mul_of_nonneg_left b9 (by positivity)).trans_eq ?_
    rw [hq]; field_simp; ring
  have h1 := geo (b := fun j => |a (2 * j + 1) k|) hq1 hr0 ((S - 1) / 2) (by simpa using key 0 (by omega)) (fun j hj => by
    have := key (j + 1) (by omega)
    rwa [ite_eq_right (Nat.succ_ne_zero j), show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at this)
  have h2 : (1 : ℝ) ≤ 2 * q := by linarith
  refine odd_T (fun n hn => amp_even hp hF hn k) (by positivity) fun j hj => (h1 j (by omega)).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2 (by omega)) hr0

/-- **The step in the middle.** -/
theorem step_mid (hS : 0 < S) (hp : HalfStrip.HasPattern m dn lam x y z w) (hdn : dn % 2 = S % 2) (P : Pat S lam x y z w M D) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : 8 * D ≤ θ * M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {k : ℕ} (hk0 : 8 * D ≤ rk S k) (hk1 : (m : ℝ) + dn + S ≤ k) (hk : rk S k ≤ (1 - θ) * M) {n : ℕ} (hn : n ≤ S) :
    |amp S F n (k + 1) - amp S F n k| ≤ 2 / √θ * (2 * (S + 2)) ^ (S + 1) * (80 * D ^ 2 / √θ) *
      (G S x y z w (amp S F) k / M + (1 / M + 1 / rk S k ^ 2) * (T S (amp S F) k + T S (amp S F) (k + 1))) := by
  have hD := P.one
  have hM0 : 0 < M := by by_contra! h; nlinarith
  set a := amp S F with ha
  have hN0 : 0 < rk S k := rk_pos S k
  have hsθ : 0 < √θ := sqrt_pos.2 hθ
  have hsθ1 : √θ ≤ 1 := sqrt_le_one.2 hθ1
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  obtain ⟨w1, w2, -⟩ := lk_mid (n := 0) P hθ hθ1 hM (Nat.zero_le _) hk0 hk
  have links := fun (n : ℕ) (hn : n ≤ S) => (lk_mid (n := n) P hθ hθ1 hM hn hk0 hk).2.2
  set W := √(M ^ 2 - rk S k ^ 2) with hW
  set E := 40 * D ^ 2 / √θ * (1 + M / rk S k ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hT0 := T_nonneg S a k
  have hT1 := T_nonneg S a (k + 1)
  have hG := G_nonneg S x y z w a k
  have hW0 : 0 < W := lt_of_lt_of_le (by positivity) w1
  set r := G S x y z w a k + 2 * E * (T S a k + T S a (k + 1)) with hr
  have hr0 : 0 ≤ r := by positivity
  have near : ∀ n ≤ S, |Tm S x y z w a n k - W * (a n (k + 1) - a n k)| ≤ E * (T S a k + T S a (k + 1)) ∧
      |Tp S x y z w a n k - W * (a n k - a n (k + 1))| ≤ E * (T S a k + T S a (k + 1)) := fun n hn => by
    obtain ⟨c1, c2⟩ := links n hn _ (.inl rfl)
    obtain ⟨c3, c4⟩ := links n hn _ (.inr rfl)
    have t0 := le_T a hn k
    have t1 := le_T a hn (k + 1)
    constructor
    · have e : Tm S x y z w a n k - W * (a n (k + 1) - a n k) = (lk S x y (pl n k) (uk S k + 1) - W) * a n (k + 1) - (lk S z w (ql S n k) (uk S k) - W) * a n k := by unfold Tm; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul c3 t1 (abs_nonneg _) hE0, mul_le_mul c2 t0 (abs_nonneg _) hE0]
    · have e : Tp S x y z w a n k - W * (a n k - a n (k + 1)) = (lk S x y (pl n k) (uk S k) - W) * a n k - (lk S z w (ql S n k) (uk S k + 1) - W) * a n (k + 1) := by unfold Tp; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      linarith [mul_le_mul c1 t0 (abs_nonneg _) hE0, mul_le_mul c4 t1 (abs_nonneg _) hE0]
  have site : ∀ j, 2 * j + 1 ≤ S → outSite S (2 * j) k ∈ gridSite S x y z w := fun j hj => by
    have r1 := (abs_le.1 P.left).1
    have r2 := (abs_le.1 P.right).1
    have sp := P.spin
    have hk1' : m + dn + S ≤ k := by exact_mod_cast hk1
    have hθM : θ * M ≤ M := mul_le_of_le_one_left hM0.le hθ1
    have h2 : 2 * S + 6 + 2 * k ≤ z + w := by
      have : (2 * S + 6 + 2 * k : ℝ) ≤ z + w := by unfold rk at hk; linarith
      exact_mod_cast this
    have h3 : 2 * S + 6 + 2 * k ≤ x + y := by
      have : (2 * S + 6 + 2 * k : ℝ) ≤ x + y := by unfold rk at hk; linarith
      exact_mod_cast this
    obtain ⟨p1, p2, -⟩ := hp
    rw [mem_gridSite]
    unfold outSite
    dsimp only
    push_cast
    rcases abs_cases ((x : ℤ) - y) with ⟨q1, -⟩ | ⟨q1, -⟩ <;> rcases abs_cases ((z : ℤ) - w) with ⟨q2, -⟩ | ⟨q2, -⟩ <;> omega
  have key : ∀ j, 2 * j + 1 ≤ S → W * |a (2 * j + 1) (k + 1) - a (2 * j + 1) k| ≤
      (S + 2) * ((if j = 0 then 0 else W * |a (2 * j - 1) (k + 1) - a (2 * j - 1) k|) + r) := fun j hj => by
    have b1 := Tm_bound a hj (site j hj)
    have b2 : W * |a (2 * j + 1) (k + 1) - a (2 * j + 1) k| ≤ |Tm S x y z w a (2 * j + 1) k| + E * (T S a k + T S a (k + 1)) := by
      rw [show W * |a (2 * j + 1) (k + 1) - a (2 * j + 1) k| = |W * (a (2 * j + 1) (k + 1) - a (2 * j + 1) k)| by rw [abs_mul, abs_of_pos hW0]]
      have := abs_sub_abs_le_abs_sub (W * (a (2 * j + 1) (k + 1) - a (2 * j + 1) k)) (Tm S x y z w a (2 * j + 1) k)
      rw [abs_sub_comm] at this
      linarith [(near _ hj).1]
    by_cases h1 : j = 0
    · rw [ite_eq_left h1] at b1 ⊢
      have : r ≤ (S + 2) * r := le_mul_of_one_le_left hr0 (by linarith)
      have h5 : 0 ≤ E * (T S a k + T S a (k + 1)) := by positivity
      linarith
    · rw [ite_eq_right h1] at b1 ⊢
      have b3 : |Tp S x y z w a (2 * j - 1) k| ≤ W * |a (2 * j - 1) (k + 1) - a (2 * j - 1) k| + E * (T S a k + T S a (k + 1)) := by
        have h4 := (near (2 * j - 1) (by omega)).2
        have h5 := abs_sub_abs_le_abs_sub (Tp S x y z w a (2 * j - 1) k) (W * (a (2 * j - 1) k - a (2 * j - 1) (k + 1)))
        rw [abs_mul, abs_of_pos hW0, abs_sub_comm (a (2 * j - 1) k)] at h5
        linarith
      have b4 := mul_le_mul_of_nonneg_left b3 (show (0 : ℝ) ≤ S + 1 by positivity)
      set V := W * |a (2 * j - 1) (k + 1) - a (2 * j - 1) k| with hV
      have hV0 : 0 ≤ V := by positivity
      have hX0 : 0 ≤ E * (T S a k + T S a (k + 1)) := by positivity
      have hX1 : 0 ≤ (S : ℝ) * (E * (T S a k + T S a (k + 1))) := by positivity
      have hX2 : 0 ≤ (S : ℝ) * G S x y z w a k := by positivity
      rw [hr]
      linarith
  have h1 := geo (b := fun j => W * |a (2 * j + 1) (k + 1) - a (2 * j + 1) k|) (show (1 : ℝ) ≤ S + 2 by linarith) hr0 ((S - 1) / 2) (by simpa using key 0 (by omega)) (fun j hj => by
    have := key (j + 1) (by omega)
    rwa [ite_eq_right (Nat.succ_ne_zero j), show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at this)
  have hr1 : r ≤ 80 * D ^ 2 / √θ * M * (G S x y z w a k / M + (1 / M + 1 / rk S k ^ 2) * (T S a k + T S a (k + 1))) := by
    have e : 80 * D ^ 2 / √θ * M * (G S x y z w a k / M + (1 / M + 1 / rk S k ^ 2) * (T S a k + T S a (k + 1))) =
        80 * D ^ 2 / √θ * G S x y z w a k + 2 * E * (T S a k + T S a (k + 1)) := by rw [hE]; field_simp; ring
    rw [e, hr]
    have : 1 ≤ 80 * D ^ 2 / √θ := by rw [le_div_iff₀ hsθ]; nlinarith
    linarith [mul_le_mul_of_nonneg_right this hG]
  set r' := G S x y z w a k / M + (1 / M + 1 / rk S k ^ 2) * (T S a k + T S a (k + 1)) with hr'
  have hr0' : 0 ≤ r' := by positivity
  rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
  · rw [ha, amp_even hp hF h2, amp_even hp hF h2, sub_zero, abs_zero]; positivity
  · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
    have h3 := h1 j (by omega)
    have h4 : ((2 : ℝ) * (S + 2)) ^ (j + 1) ≤ (2 * (S + 2)) ^ (S + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h5 : √θ / 2 * M * |a (2 * j + 1) (k + 1) - a (2 * j + 1) k| ≤ (2 * (S + 2)) ^ (S + 1) * (80 * D ^ 2 / √θ * M * r') :=
      (mul_le_mul_of_nonneg_right w1 (abs_nonneg _)).trans (h3.trans (mul_le_mul h4 hr1 hr0 (by positivity)))
    have h6 : |a (2 * j + 1) (k + 1) - a (2 * j + 1) k| = 2 / (√θ * M) * (√θ / 2 * M * |a (2 * j + 1) (k + 1) - a (2 * j + 1) k|) := by field_simp
    rw [h6]
    refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
    field_simp

end TwoReflections.Low
