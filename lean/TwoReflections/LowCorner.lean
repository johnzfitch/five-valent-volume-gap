/-
"Two Reflections at Fixed Common Spin", the low levels, part 5: the mass next to the high end is small against the amplitudes in one row and the output.
-/
import TwoReflections.LowFlux

namespace TwoReflections.Low

open Finset Real VolumeGap Mode

lemma sum_tri (f : ℕ → ℝ) (n : ℕ) : ∑ j ∈ range n, ∑ i ∈ range (j + 1), f i = ∑ i ∈ range n, ((n : ℝ) - i) * f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ f n, sum_range_succ (fun i => (((n + 1 : ℕ) : ℝ) - i) * f i) n, ← add_assoc, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun i _ => by push_cast; ring
    · push_cast; ring

/-- A sum of squares from the first value and the weighted differences. -/
lemma hardy (A : ℕ → ℝ) (N : ℕ) : ∑ j ∈ range N, A (j + 1) ^ 2 ≤ N * (2 * A 0 ^ 2 + 2 * ∑ i ∈ range N, ((N : ℝ) - i) * (A (i + 1) - A i) ^ 2) := by
  set E := ∑ i ∈ range N, ((N : ℝ) - i) * (A (i + 1) - A i) ^ 2 with hE
  have pos : ∀ i ∈ range N, (0 : ℝ) < N - i := fun i hi => sub_pos.2 (by exact_mod_cast mem_range.1 hi)
  have h1 : ∀ j ∈ range N, A (j + 1) ^ 2 ≤ 2 * A 0 ^ 2 + 2 * (E * ∑ i ∈ range (j + 1), 1 / ((N : ℝ) - i)) := fun j hj => by
    have hsub : range (j + 1) ⊆ range N := range_subset_range.2 (by rw [mem_range] at hj; omega)
    have h2 : A (j + 1) - A 0 = ∑ i ∈ range (j + 1), (A (i + 1) - A i) := (sum_range_sub A (j + 1)).symm
    have h3 : (∑ i ∈ range (j + 1), (A (i + 1) - A i)) ^ 2 ≤ (∑ i ∈ range (j + 1), ((N : ℝ) - i) * (A (i + 1) - A i) ^ 2) * ∑ i ∈ range (j + 1), 1 / ((N : ℝ) - i) :=
      sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun i hi => mul_nonneg (pos i (hsub hi)).le (sq_nonneg _)) (fun i hi => by have := pos i (hsub hi); positivity)
        fun i hi => by have := (pos i (hsub hi)).ne'; field_simp
    have h4 : ∑ i ∈ range (j + 1), ((N : ℝ) - i) * (A (i + 1) - A i) ^ 2 ≤ E :=
      sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => mul_nonneg (pos i hi).le (sq_nonneg _)
    have h5 : 0 ≤ ∑ i ∈ range (j + 1), 1 / ((N : ℝ) - i) := sum_nonneg fun i hi => by have := pos i (hsub hi); positivity
    have h6 := h3.trans (mul_le_mul_of_nonneg_right h4 h5)
    rw [← h2] at h6
    nlinarith [sq_nonneg (A (j + 1) - 2 * A 0)]
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← mul_sum, sum_tri]
  have h2 : ∑ i ∈ range N, ((N : ℝ) - i) * (1 / ((N : ℝ) - i)) = N := by
    rw [sum_congr rfl fun i hi => mul_one_div_cancel (pos i hi).ne']; simp
  rw [h2]; ring

variable {S m dn x y z w : ℕ} {lam : ℤ} {M D : ℝ}

/-- Near the high end an output from one diagonal vanishes if it is outside the grid. -/
lemma Tm_zero (hdn : dn % 2 = S % 2) (hp : HalfStrip.HasPattern m dn lam x y z w) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {j k : ℕ} (hj : 2 * j + 1 ≤ S)
    (hk : m + dn ≤ k) (hs : outSite S (2 * j) k ∉ gridSite S x y z w) : Tm S x y z w (amp S F) (2 * j + 1) k = 0 := by
  obtain ⟨p1, p2, -⟩ := hp
  have h1 : amp S F (2 * j + 1) (k + 1) = 0 := amp_zero_of F hF fun h => hs (by
    rw [mem_gridSite] at h ⊢
    unfold srcSite at h; unfold outSite
    dsimp only at h ⊢
    push_cast at h ⊢
    rcases abs_cases ((x : ℤ) - y) with ⟨q1, -⟩ | ⟨q1, -⟩ <;> rcases abs_cases ((z : ℤ) - w) with ⟨q2, -⟩ | ⟨q2, -⟩ <;> omega)
  by_cases h0 : amp S F (2 * j + 1) k = 0
  · unfold Tm; rw [h0, h1]; ring
  have h2 : (S : ℤ) - 2 * j + 2 * k = z + w := by
    have h := mem_gridSite.1 (show srcSite S (2 * j + 1) k ∈ gridSite S x y z w by by_contra h'; exact h0 (amp_zero_of F hF h'))
    by_contra h3
    refine hs ?_
    rw [mem_gridSite]
    unfold srcSite at h; unfold outSite
    dsimp only at h ⊢
    push_cast at h ⊢
    omega
  have h3 : ql S (2 * j + 1) k = ((z : ℝ) + w) / 2 + 1 := by
    have : ((S : ℝ) - 2 * j + 2 * k) = z + w := by exact_mod_cast h2
    unfold ql; push_cast; linarith
  have h4 : lk S z w (ql S (2 * j + 1) k) (uk S k) = 0 := by unfold lk sd; rw [h3, sub_self, sqrt_zero, zero_mul]
  unfold Tm; rw [h1, h4]; ring

/-- The mass of a diagonal below the row `K`, with the first row. -/
noncomputable def Bd (S : ℕ) (a : ℕ → ℕ → ℝ) (M : ℝ) (K Z : ℕ) : ℝ := ∑ n ∈ range (S + 1), (∑ i ∈ range Z, a n (K + i + 1) ^ 2 + M * a n K ^ 2)

/-- **All outputs of single diagonals** near the high end. -/
theorem corner_flux (hdn : dn % 2 = S % 2) (hp : HalfStrip.HasPattern m dn lam x y z w) (P : Pat S lam x y z w M D) (hM : 64 * D ≤ M) {F : ℤ × ℤ → ℝ}
    (hF : IsSrc S x y z w F) {K : ℕ} (hK : M / 2 ≤ rk S K) (hKm : m + dn ≤ K) {Z : ℕ} (hZ : ∀ n ≤ S, amp S F n (K + Z) = 0) :
    ∀ n ≤ S, ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * (Tm S x y z w (amp S F) n (K + i) ^ 2 + Tp S x y z w (amp S F) n (K + i) ^ 2) ≤
      2 * (2 * (2 * (S + 1) ^ 2)) ^ (S + 1) * (2 * ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * G S x y z w (amp S F) (K + i) ^ 2 + 2100 * D ^ 2 * M * Bd S (amp S F) M K Z) := by
  have hD := P.one
  have hM0 : 0 < M := by linarith
  set a := amp S F with ha
  have hrk : ∀ i, 0 < rk S (K + i) + 1 / 2 := fun i => by linarith [rk_pos S (K + i)]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  set em : ℕ → ℝ := fun n => ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * Tm S x y z w a n (K + i) ^ 2 with hem
  set ep : ℕ → ℝ := fun n => ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * Tp S x y z w a n (K + i) ^ 2 with hep
  set Eo := ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * G S x y z w a (K + i) ^ 2 with hEo
  have hEo0 : 0 ≤ Eo := sum_nonneg fun i _ => mul_nonneg (hrk i).le (sq_nonneg _)
  have hep0 : ∀ n, 0 ≤ ep n := fun n => sum_nonneg fun i _ => mul_nonneg (hrk i).le (sq_nonneg _)
  have hem0 : ∀ n, 0 ≤ em n := fun n => sum_nonneg fun i _ => mul_nonneg (hrk i).le (sq_nonneg _)
  have hB0 : ∀ n, 0 ≤ ∑ i ∈ range Z, a n (K + i + 1) ^ 2 + M * a n K ^ 2 := fun n => add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hM0.le (sq_nonneg _))
  set V := 2100 * D ^ 2 * M * Bd S a M K Z with hV
  have hV0 : 0 ≤ V := mul_nonneg (by positivity) (sum_nonneg fun n _ => hB0 n)
  have fl : ∀ n ≤ S, ep n ≤ em n + V := fun n hn => by
    refine (flux P hM hF hn hK (hZ n hn)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    exact single_le_sum (f := fun n => ∑ i ∈ range Z, a n (K + i + 1) ^ 2 + M * a n K ^ 2) (fun n _ => hB0 n) (mem_range.2 (Nat.lt_succ_of_le hn))
  have st : ∀ j, 2 * j + 1 ≤ S → em (2 * j + 1) ≤ 2 * Eo + if j = 0 then 0 else 2 * (S + 1) ^ 2 * ep (2 * j - 1) := fun j hj => by
    have h1 : ∀ i, Tm S x y z w a (2 * j + 1) (K + i) ^ 2 ≤ 2 * G S x y z w a (K + i) ^ 2 + if j = 0 then 0 else 2 * (S + 1) ^ 2 * Tp S x y z w a (2 * j - 1) (K + i) ^ 2 := fun i => by
      by_cases hs : outSite S (2 * j) (K + i) ∈ gridSite S x y z w
      · have h2 := Tm_bound a hj hs
        have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs] at h3
        refine h3.trans ?_
        split_ifs
        · nlinarith [sq_nonneg (G S x y z w a (K + i))]
        · rw [show 2 * ((S : ℝ) + 1) ^ 2 * Tp S x y z w a (2 * j - 1) (K + i) ^ 2 = 2 * ((S + 1) * |Tp S x y z w a (2 * j - 1) (K + i)|) ^ 2 by rw [mul_pow, sq_abs]; ring]
          nlinarith [sq_nonneg (G S x y z w a (K + i) - (S + 1) * |Tp S x y z w a (2 * j - 1) (K + i)|)]
      · rw [ha, Tm_zero hdn hp hF hj (by omega) hs, zero_pow two_ne_zero]
        split_ifs <;> positivity
    have h2 := sum_le_sum fun i (_ : i ∈ range Z) => mul_le_mul_of_nonneg_left (h1 i) (hrk i).le
    refine h2.trans (le_of_eq ?_)
    split_ifs
    · rw [hEo, mul_sum, add_zero]; exact sum_congr rfl fun i _ => by ring
    · rw [hEo, hep, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  set q : ℝ := 2 * (S + 1) ^ 2 with hq
  have hq1 : 1 ≤ q := by rw [hq]; nlinarith
  set r := 2 * Eo + V with hr
  have hr0 : 0 ≤ r := by positivity
  have h1 := geo (b := fun j => ep (2 * j + 1)) hq1 hr0 ((S - 1) / 2) (by
      by_cases hS1 : 1 ≤ S
      · have h2 := st 0 (by omega)
        have h3 := fl 1 hS1
        simp only [mul_zero, zero_add, ↓reduceIte, add_zero] at h2 ⊢
        have : r ≤ q * r := le_mul_of_one_le_left hr0 hq1
        linarith
      · have h2 : ep (2 * 0 + 1) = 0 := by
          have : ∀ k, a 1 k = 0 := fun k => by
            have : S.choose 1 = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [ha, amp, this]; simp
          rw [hep]; simp only [mul_zero, zero_add]
          exact sum_eq_zero fun i _ => by unfold Tp; rw [this, this]; ring
        rw [h2]; positivity) fun j hj => by
    have h2 := st (j + 1) (by omega)
    have h3 := fl (2 * (j + 1) + 1) (by omega)
    rw [ite_eq_right (Nat.succ_ne_zero j), show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at h2
    have : r ≤ q * r := le_mul_of_one_le_left hr0 hq1
    have e : q * (ep (2 * j + 1) + r) = q * ep (2 * j + 1) + q * r := mul_add _ _ _
    rw [e]; linarith
  have h2q : (1 : ℝ) ≤ 2 * q := by linarith
  have hQ : ∀ e, 0 ≤ (2 * q) ^ e := fun e => by positivity
  have fin : ∀ n ≤ S, em n + ep n ≤ 2 * (2 * q) ^ (S + 1) * r := fun n hn => by
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · have h0 : ∀ k, a n k = 0 := fun k => amp_even hp hF h2 k
      have e1 : em n = 0 := sum_eq_zero fun i _ => by unfold Tm; rw [h0, h0]; ring
      have e2 : ep n = 0 := sum_eq_zero fun i _ => by unfold Tp; rw [h0, h0]; ring
      rw [e1, e2, add_zero]; positivity
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      have b1 : ep (2 * j + 1) ≤ (2 * q) ^ (S + 1) * r := (h1 j (by omega)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2q (by omega)) hr0)
      have b2 : em (2 * j + 1) ≤ (2 * q) ^ (S + 1) * r := by
        refine (st j hn).trans ?_
        by_cases h0 : j = 0
        · rw [ite_eq_left h0]
          have : r ≤ (2 * q) ^ (S + 1) * r := le_mul_of_one_le_left hr0 (one_le_pow₀ h2q)
          linarith
        · rw [ite_eq_right h0]
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]
          have b3 := h1 i (by omega)
          have b4 : (2 * q) ^ (i + 2) ≤ (2 * q) ^ (S + 1) := pow_le_pow_right₀ h2q (by omega)
          have b5 : r ≤ (2 * q) ^ (i + 1) * r := le_mul_of_one_le_left hr0 (one_le_pow₀ h2q)
          have b6 : q * ep (2 * i + 1) ≤ q * ((2 * q) ^ (i + 1) * r) := mul_le_mul_of_nonneg_left b3 (by linarith)
          have b7 : r ≤ q * ((2 * q) ^ (i + 1) * r) := b5.trans (le_mul_of_one_le_left (by positivity) hq1)
          have b8 : q * ((2 * q) ^ (i + 1) * r) + q * ((2 * q) ^ (i + 1) * r) = (2 * q) ^ (i + 2) * r := by rw [pow_succ (2 * q) (i + 1)]; ring
          linarith [mul_le_mul_of_nonneg_right b4 hr0]
      linarith
  intro n hn
  refine le_trans (le_of_eq ?_) (fin n hn)
  rw [hem, hep, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

end TwoReflections.Low
