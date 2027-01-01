/-
"Two Reflections at Fixed Common Spin", the low levels, part 8: the bound for all amplitudes.
-/
import TwoReflections.LowSup

namespace TwoReflections.Low

open Finset Real VolumeGap Mode Filter Topology

variable {S m dn x y z w : ℕ} {lam : ℤ} {M D : ℝ}

/-- The assumptions on a vector: `Σ T² / N ≤ A L` and `Σ N G² ≤ A M² / L`, `L = log M`. -/
structure Small (S x y z w : ℕ) (M A : ℝ) (F : ℤ × ℤ → ℝ) (Z : ℕ) : Prop where
  src : IsSrc S x y z w F
  zero : ∀ n ≤ S, ∀ k, Z ≤ k → amp S F n k = 0
  len : (Z : ℝ) ≤ 3 * M
  mass : ∑ k ∈ range Z, T S (amp S F) k ^ 2 / rk S k ≤ A * Real.log M
  out : ∑ k ∈ range Z, (rk S k + 1 / 2) * G S x y z w (amp S F) k ^ 2 ≤ A * M ^ 2 / Real.log M

/-- The sum of the outputs over all rows. -/
lemma sum_G {F : ℤ × ℤ → ℝ} {Z : ℕ} {A : ℝ} (hA : 0 ≤ A) (hM : 1 < M) (hL : 3 ≤ Real.log M) (H : Small S x y z w M A F Z) {b : ℕ} (hb : b ≤ Z) :
    ∑ k ∈ range b, G S x y z w (amp S F) k / M ≤ A + 3 := by
  have hM0 : 0 < M := by linarith
  have hr : ∀ k, 0 < rk S k + 1 / 2 := fun k => by linarith [rk_pos S k]
  have h1 : (∑ k ∈ range b, G S x y z w (amp S F) k) ^ 2 ≤ (∑ k ∈ range b, (rk S k + 1 / 2) * G S x y z w (amp S F) k ^ 2) * ∑ k ∈ range b, 1 / (rk S k + 1 / 2) :=
    sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun k _ => mul_nonneg (hr k).le (sq_nonneg _)) (fun k _ => by have := hr k; positivity)
      fun k _ => by rw [mul_right_comm, mul_one_div_cancel (hr k).ne', one_mul]
  have h2 : ∑ k ∈ range b, (rk S k + 1 / 2) * G S x y z w (amp S F) k ^ 2 ≤ A * M ^ 2 / Real.log M :=
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hb) fun k _ _ => mul_nonneg (hr k).le (sq_nonneg _)).trans H.out
  have h3 : ∑ k ∈ range b, 1 / (rk S k + 1 / 2) ≤ 2 * Real.log M := by
    have h4 : ∑ k ∈ range b, 1 / (rk S k + 1 / 2) ≤ ∑ k ∈ range b, 1 / rk S k := sum_le_sum fun k _ => one_div_le_one_div_of_le (rk_pos S k) (by linarith)
    refine h4.trans ((harm_le S b).trans ?_)
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0; simp; linarith
    have h5 : Real.log b ≤ Real.log (3 * M) := log_le_log (by exact_mod_cast h0) ((by exact_mod_cast hb : (b : ℝ) ≤ Z).trans H.len)
    rw [log_mul (by norm_num) hM0.ne'] at h5
    have h6 : Real.log 3 ≤ 2 := by have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    linarith
  have h4 := h1.trans (mul_le_mul h2 h3 (sum_nonneg fun k _ => by have := hr k; positivity) (by positivity))
  have h5 : A * M ^ 2 / Real.log M * (2 * Real.log M) = 2 * A * M ^ 2 := by field_simp
  rw [h5] at h4
  rw [← sum_div, div_le_iff₀ hM0]
  refine le_of_sq_le_sq (h4.trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- A row in the middle with bounded amplitudes. -/
lemma good_row {F : ℤ × ℤ → ℝ} {Z : ℕ} {A : ℝ} (hA : 0 ≤ A) (hL : 0 < Real.log M) (H : Small S x y z w M A F Z) {a n : ℕ} (hn : a + n ≤ Z)
    (hlen : Real.log M / 2 ≤ Real.log (rk S (a + n) / rk S a)) : ∃ i < n, T S (amp S F) (a + i) ≤ 2 * A + 2 := by
  by_contra! h
  have h1 : ∑ i ∈ range n, (2 * A + 2) ^ 2 * (1 / rk S (a + i)) ≤ ∑ i ∈ range n, T S (amp S F) (a + i) ^ 2 / rk S (a + i) := sum_le_sum fun i hi => by
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h i (mem_range.1 hi)).le 2) (rk_pos _ _).le
  have h2 : ∑ i ∈ range n, T S (amp S F) (a + i) ^ 2 / rk S (a + i) ≤ A * Real.log M := by
    refine le_trans ?_ H.mass
    have := sum_Ico_eq_sum_range (fun k => T S (amp S F) k ^ 2 / rk S k) a (a + n)
    rw [Nat.add_sub_cancel_left] at this
    rw [← this]
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [mem_Ico] at hk; rw [mem_range]; omega) fun k _ _ => div_nonneg (sq_nonneg _) (rk_pos _ _).le
  rw [← mul_sum] at h1
  have h3 := mul_le_mul_of_nonneg_left (hlen.trans (harm_ge S a n)) (show 0 ≤ (2 * A + 2) ^ 2 by positivity)
  have h4 : A * Real.log M < (2 * A + 2) ^ 2 * (Real.log M / 2) := by nlinarith [mul_pos (show 0 < (2 * A + 2) ^ 2 / 2 - A by nlinarith) hL]
  linarith

/-- A longer range of rows does not change the assumptions. -/
lemma Small.extend {F : ℤ × ℤ → ℝ} {Z b : ℕ} {A : ℝ} (H : Small S x y z w M A F Z) (hb : (b : ℝ) ≤ 3 * M) : Small S x y z w M A F (max Z b) := by
  have hz : ∀ i, Z ≤ i → ∀ n, amp S F n i = 0 := fun i hi n => by
    by_cases h : n ≤ S
    · exact H.zero n h i hi
    · have : S.choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
      unfold amp; rw [this]; simp
  have hT : ∀ i, Z ≤ i → T S (amp S F) i = 0 := fun i hi => sum_eq_zero fun n _ => by rw [hz i hi n, abs_zero]
  have hG : ∀ i, Z ≤ i → G S x y z w (amp S F) i = 0 := fun i hi => by
    refine sum_eq_zero fun n _ => ?_
    have h1 := hz i hi
    have h2 := hz (i + 1) (by omega)
    have h3 : ∀ n, Tm S x y z w (amp S F) n i = 0 := fun n => by unfold Tm; rw [h1, h2]; ring
    have h4 : ∀ n, Tp S x y z w (amp S F) n i = 0 := fun n => by unfold Tp; rw [h1, h2]; ring
    have : Low.out S x y z w (amp S F) n i = 0 := by unfold Low.out; rw [h3, h4]; simp
    rw [this, abs_zero, ite_self]
  have ext : ∀ f : ℕ → ℝ, (∀ i, Z ≤ i → f i = 0) → ∑ k ∈ range (max Z b), f k = ∑ k ∈ range Z, f k := fun f hf =>
    (sum_subset (range_subset_range.2 (le_max_left _ _)) fun i _ hi => hf i (by rw [mem_range] at hi; omega)).symm
  refine ⟨H.src, fun n hn k hk => H.zero n hn k ((le_max_left _ _).trans hk), ?_, ?_, ?_⟩
  · rw [Nat.cast_max]; exact max_le H.len hb
  · rw [ext _ fun i hi => by rw [hT i hi, zero_pow two_ne_zero, zero_div]]; exact H.mass
  · rw [ext _ fun i hi => by rw [hG i hi, zero_pow two_ne_zero, mul_zero]]; exact H.out

/-- The constant of one step in the middle. -/
noncomputable def cs (S : ℕ) (D θ : ℝ) : ℝ := (S + 1) * (2 / √θ * (2 * (S + 2)) ^ (S + 1) * (80 * D ^ 2 / √θ))

lemma cs_pos (S : ℕ) (hD : 1 ≤ D) {θ : ℝ} (hθ : 0 < θ) : 0 < cs S D θ := by have := sqrt_pos.2 hθ; unfold cs; positivity

lemma step_T (hS : 0 < S) (hp : HalfStrip.HasPattern m dn lam x y z w) (hdn : dn % 2 = S % 2) (P : Pat S lam x y z w M D) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : 8 * D ≤ θ * M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {i : ℕ} (h0 : 8 * D ≤ rk S i) (h1 : (m : ℝ) + dn + S ≤ i) (h2 : rk S i ≤ (1 - θ) * M) :
    |T S (amp S F) (i + 1) - T S (amp S F) i| ≤ cs S D θ * (G S x y z w (amp S F) i / M) +
      cs S D θ * (1 / M + 1 / rk S i ^ 2) * (T S (amp S F) i + T S (amp S F) (i + 1)) := by
  have h3 := sum_le_sum fun n (hn : n ∈ range (S + 1)) =>
    (abs_abs_sub_abs_le _ _).trans (step_mid hS hp hdn P hθ hθ1 hM hF h0 h1 h2 (Nat.lt_succ_iff.1 (mem_range.1 hn)))
  rw [sum_const, card_range, nsmul_eq_mul] at h3
  have h4 : |T S (amp S F) (i + 1) - T S (amp S F) i| ≤ ∑ n ∈ range (S + 1), |(|amp S F n (i + 1)| - |amp S F n i|)| := by
    unfold T; rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  refine h4.trans (h3.trans (le_of_eq ?_))
  unfold cs; push_cast; ring

/-- The bound on the rows in the middle. -/
lemma mid_bound (hS : 0 < S) (hp : HalfStrip.HasPattern m dn lam x y z w) (hdn : dn % 2 = S % 2) (P : Pat S lam x y z w M D) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hM : 8 * D ≤ θ * M) (hM' : 4 * cs S D θ ≤ M) (hL : 3 ≤ Real.log M) {A : ℝ} (hA : 0 ≤ A) {F : ℤ × ℤ → ℝ} {Z : ℕ} (H : Small S x y z w M A F Z) {a b : ℕ}
    (ha : 8 * D + m + dn + S + 4 * cs S D θ ≤ a) (hab : a < b) (hbZ : b ≤ Z) (hb : rk S b ≤ (1 - θ) * M)
    (hlen : Real.log M / 2 ≤ Real.log (rk S b / rk S a)) {j : ℕ} (h1 : a ≤ j) (h2 : j ≤ b) :
    T S (amp S F) j ≤ exp (4 * (cs S D θ * 6)) * (2 * A + 2 + 2 * (cs S D θ * (A + 3))) := by
  have hD := P.one
  have hc := cs_pos S hD hθ
  have hM0 : 0 < M := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hdn0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hM1 : 1 < M := by have := log_le_sub_one_of_pos hM0; linarith
  have ht0 := T_nonneg S (amp S F)
  have hg0 : ∀ i, 0 ≤ G S x y z w (amp S F) i / M := fun i => div_nonneg (G_nonneg _ _ _ _ _ _ _) hM0.le
  obtain ⟨i₀, hi₀, hgood⟩ := good_row hA (by linarith) H (a := a) (n := b - a) (by omega) (by rwa [show a + (b - a) = b by omega])
  have h3 := gron_two (t := T S (amp S F)) (e := fun i => cs S D θ * (1 / M + 1 / rk S i ^ 2)) (g := fun i => cs S D θ * (G S x y z w (amp S F) i / M)) (a := a) (b := b)
    ht0 (fun i => by have := rk_pos S i; positivity) (fun i => mul_nonneg hc.le (hg0 i)) (fun i hi _ => by
      have hia : (a : ℝ) ≤ i := by exact_mod_cast hi
      have h4 := rk_ge S i
      have h5 : 4 * cs S D θ ≤ rk S i := by linarith
      have h6 : 1 ≤ rk S i := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      have h7 : cs S D θ * (1 / M) ≤ 1 / 4 := by rw [mul_one_div, div_le_iff₀ hM0]; linarith
      have h8 : cs S D θ * (1 / rk S i ^ 2) ≤ 1 / 4 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
      rw [mul_add]; linarith) (fun i hi hib => by
      have hia : (a : ℝ) ≤ i := by exact_mod_cast hi
      have hib' : (i : ℝ) ≤ b := by exact_mod_cast hib.le
      have h4 := rk_ge S i
      exact step_T hS hp hdn P hθ hθ1 hM H.src (by linarith) (by linarith) (le_trans (by unfold rk; linarith) hb)) (i := a + i₀) (j := j)
        ⟨by omega, by omega⟩ ⟨h1, h2⟩
  refine h3.trans ?_
  have h4 : ∑ i ∈ range b, cs S D θ * (1 / M + 1 / rk S i ^ 2) ≤ cs S D θ * 6 := by
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h5 : (b : ℝ) * (1 / M) ≤ 3 := by
      rw [mul_one_div, div_le_iff₀ hM0]; exact (by exact_mod_cast hbZ : (b : ℝ) ≤ Z).trans H.len
    linarith [sq_harm S b]
  have h5 : ∑ i ∈ range b, cs S D θ * (G S x y z w (amp S F) i / M) ≤ cs S D θ * (A + 3) := by
    rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_G hA hM1 hL H hbZ) hc.le
  exact mul_le_mul (exp_le_exp.2 (by linarith)) (by linarith) (add_nonneg (ht0 _) (mul_nonneg two_pos.le (sum_nonneg fun i _ => mul_nonneg hc.le (hg0 i)))) (exp_pos _).le

/-- The constant of one step down. -/
noncomputable def qd (S : ℕ) (D θ : ℝ) : ℝ := (S + 1) * (2 * (64 * (S + 2) * D / θ)) ^ (S + 1)

lemma qd_ge (S : ℕ) (hD : 1 ≤ D) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : 1 ≤ qd S D θ := by
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have h1 : 1 ≤ 2 * (64 * (S + 2) * D / θ) := by
    rw [← mul_div_assoc, le_div_iff₀ hθ]; nlinarith [mul_nonneg hS0 (show 0 ≤ D by linarith)]
  have := one_le_pow₀ (n := S + 1) h1
  exact one_le_mul_of_one_le_of_one_le (by linarith) this

lemma down {t : ℕ → ℝ} {q r X : ℝ} {a : ℕ} (hq : 1 ≤ q) (hrX : r ≤ X) (hX : 0 ≤ X) (h0 : t a ≤ X) (h : ∀ i < a, t i ≤ q * (r + t (i + 1))) :
    ∀ j ≤ a, t (a - j) ≤ (2 * q) ^ j * X := by
  intro j
  induction j with
  | zero => intro _; simpa using h0
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h (a - (j + 1)) (by omega)
    rw [show a - (j + 1) + 1 = a - j by omega] at h2
    have h3 : X ≤ (2 * q) ^ j * X := le_mul_of_one_le_left hX (one_le_pow₀ (by linarith))
    refine h2.trans ?_
    calc q * (r + t (a - j)) ≤ q * ((2 * q) ^ j * X + (2 * q) ^ j * X) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = _ := by rw [pow_succ]; ring

/-- **The amplitudes are bounded.** -/
theorem amp_bound (S m dn : ℕ) (hS : 0 < S) (hdn : dn % 2 = S % 2) (hD : 1 ≤ D) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4) {A : ℝ} (hA : 0 ≤ A) : ∃ C : ℝ, 1 ≤ C ∧ ∃ M₀ : ℝ,
    ∀ (x y z w : ℕ) (lam : ℤ) (M : ℝ), M₀ ≤ M → HalfStrip.HasPattern m dn lam x y z w → Pat S lam x y z w M D → ∀ F Z, Small S x y z w M A F Z →
      ∀ k, rk S k ≤ (1 - θ) * M → T S (amp S F) k ≤ C := by
  have hc := cs_pos S hD hθ
  have hq1 := qd_ge S hD hθ (by linarith)
  obtain ⟨a, ha⟩ := exists_nat_ge (8 * D + m + dn + S + 4 * cs S D θ)
  set C₂ : ℝ := exp (4 * (cs S D θ * 6)) * (2 * A + 2 + 2 * (cs S D θ * (A + 3))) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hra := rk_pos S a
  have he3 := exp_pos (3 : ℝ)
  have hDθ : 0 < 8 * D / θ := by positivity
  have h2q : 1 ≤ 2 * qd S D θ := by linarith
  refine ⟨(2 * qd S D θ) ^ a * (C₂ + (A + 3) + 1), one_le_mul_of_one_le_of_one_le (one_le_pow₀ h2q) (by linarith),
    (2 * rk S a) ^ 2 + 8 * D / θ + 4 * cs S D θ + 8 * (rk S a + 2) + exp 3, fun x y z w lam M hM hp P F Z H k hk => ?_⟩
  have hsq := sq_nonneg (2 * rk S a)
  have hM0 : 0 < M := by linarith
  have hM16 : 16 ≤ M := by linarith
  have hL : 3 ≤ Real.log M := (le_log_iff_exp_le hM0).2 (by linarith)
  have hθM : 8 * D ≤ θ * M := by
    have : 8 * D / θ ≤ M := by linarith
    rw [div_le_iff₀ hθ] at this; linarith
  have hhalf : M / 2 ≤ (1 - θ) * M - 1 := by nlinarith
  obtain ⟨b, hb1, hb2⟩ : ∃ b : ℕ, rk S b ≤ (1 - θ) * M ∧ (1 - θ) * M - 1 < rk S b := by
    have h0 : rk S 0 ≤ rk S a := by unfold rk; push_cast; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    have e : ∀ b : ℕ, rk S b = rk S 0 + b := fun b => by unfold rk; push_cast; ring
    refine ⟨⌊(1 - θ) * M - rk S 0⌋₊, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ (1 - θ) * M - rk S 0 by linarith)
      rw [e]; linarith
    · have := Nat.lt_floor_add_one ((1 - θ) * M - rk S 0)
      rw [e]; linarith
  have hab : a < b := by
    have h1 : rk S a < rk S b := by linarith
    unfold rk at h1
    exact_mod_cast (by linarith : (a : ℝ) < b)
  have hlen : Real.log M / 2 ≤ Real.log (rk S b / rk S a) := by
    have h1 : √M ≤ rk S b / rk S a := by
      rw [le_div_iff₀ hra]
      have h2 : 2 * rk S a ≤ √M := le_sqrt_of_sq_le (by linarith)
      nlinarith [sq_sqrt hM0.le, sqrt_nonneg M]
    rw [← log_sqrt hM0.le]; exact log_le_log (sqrt_pos.2 hM0) h1
  have hb3 : (b : ℝ) ≤ 3 * M := by have := rk_ge S b; nlinarith
  have H' := H.extend hb3
  have mid := fun j (h1 : a ≤ j) (h2 : j ≤ b) => mid_bound hS hp hdn P hθ (by linarith) hθM (by linarith) hL hA H' ha hab (le_max_right Z b) hb1 hlen h1 h2
  have hX : (0 : ℝ) ≤ C₂ + (A + 3) + 1 := by linarith
  have hpow : ∀ j ≤ a, (2 * qd S D θ) ^ j * (C₂ + (A + 3) + 1) ≤ (2 * qd S D θ) ^ a * (C₂ + (A + 3) + 1) := fun j hj =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2q hj) hX
  rcases le_total a k with hak | hak
  · have hkb : k ≤ b := by
      have h1 : rk S k < rk S b + 1 := by linarith
      unfold rk at h1
      have h2 : (k : ℝ) < b + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast h2)
    have h1 := hpow 0 (Nat.zero_le _)
    rw [pow_zero, one_mul] at h1
    linarith [mid k hak hkb]
  · have h1 := down (t := T S (amp S F)) (q := qd S D θ) (r := A + 3) (X := C₂ + (A + 3) + 1) (a := a) hq1 (by linarith) hX (by linarith [mid a le_rfl hab.le]) fun i hi => by
      have hri : rk S i ≤ rk S b := by
        have : (i : ℝ) ≤ b := by exact_mod_cast (hi.trans hab).le
        unfold rk; linarith
      have h2 := step_down hS hp hdn P hθ (by linarith) hθM H.src (hri.trans hb1)
      have hM1 : 1 < M := by linarith
      have h3 := (single_le_sum (f := fun i => G S x y z w (amp S F) i / M) (fun i _ => div_nonneg (G_nonneg _ _ _ _ _ _ _) hM0.le) (mem_range.2 (hi.trans hab))).trans
        (sum_G hA hM1 hL H' (le_max_right Z b))
      have h4 : T S (amp S F) i ≤ qd S D θ * (G S x y z w (amp S F) i / M + T S (amp S F) (i + 1)) := by unfold qd; rw [mul_assoc]; exact h2
      exact h4.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have h2 := h1 (a - k) (Nat.sub_le _ _)
    rw [show a - (a - k) = k by omega] at h2
    exact h2.trans (hpow _ (Nat.sub_le _ _))

end TwoReflections.Low
