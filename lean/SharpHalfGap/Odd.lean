/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 2.3: odd dimension, `a + M > b + c`.
Here `a = K + x`, `b = K + y`, `c = K + e`, `M = K + 1 + x + y + e`, and the chain has `2 K + 1`
sites.
-/
import SharpHalfGap.OddLemma
import SharpHalfGap.Average

namespace SharpHalfGap

open Matrix Finset VolumeGap

/-- `i (D - i)` at `i + 1`, `D = K + 1`. -/
def pp (K i : ℕ) : ℝ := ((i : ℝ) + 1) * (K - i)

lemma pp_pos {K i : ℕ} (h : i < K) : 0 < pp K i := by
  have : (i : ℝ) + 1 ≤ K := by exact_mod_cast h
  exact mul_pos (by positivity) (by linarith)

/-- The matrix `R`. -/
noncomputable def kR (K : ℕ) (W : ℕ → ℝ) (i k : ℕ) : ℝ :=
  if i ≤ k then 1 / (√(pp K i) * √(W (k + 1))) else 0

/-- The Gram matrix of a kernel `1_{i ≤ k} α_i β_k`. -/
lemma gram_upper {α β : ℕ → ℝ} {G : ℕ → ℕ → ℝ} {n i i' : ℕ}
    (hG : ∀ i k, k < n → G i k = if i ≤ k then α i * β k else 0) (h : max i i' ≤ n) :
    ∑ k ∈ range n, G i k * G i' k =
      α i * α i' * ∑ k ∈ range (n - max i i'), β (max i i' + k) ^ 2 := by
  rw [← sum_Ico_eq_sum_range (fun k => β k ^ 2), range_eq_Ico,
    ← sum_Ico_consecutive _ (Nat.zero_le (max i i')) h, sum_eq_zero, zero_add, mul_sum]
  · refine sum_congr rfl fun k hk => ?_
    rw [mem_Ico] at hk
    rw [hG i k hk.2, hG i' k hk.2, ite_eq_left (by omega), ite_eq_left (by omega)]
    ring
  · intro k hk
    rw [mem_Ico] at hk
    rw [hG i k (by omega), hG i' k (by omega)]
    by_cases h1 : i ≤ k
    · rw [ite_eq_right (show ¬ i' ≤ k by omega), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

variable {K x y e : ℕ}

/-- **The comparison of the Gram matrices** in odd dimension; it is strict in every entry. -/
lemma odd_gram (hxy : x ≤ y) (hye : y ≤ e) {M : ℕ} (hM : M = K + (1 + x + y + e)) {i i' : ℕ}
    (hi : i < K) (hi' : i' < K) :
    ∑ k ∈ range K, kR K (oW K x y e) i k * kR K (oW K x y e) i' k <
      ∑ j ∈ range M, kF M j i * kF M j i' := by
  rw [gram_upper (α := fun i => 1 / √(pp K i)) (β := fun k => 1 / √(oW K x y e (k + 1)))
      (fun i k _ => by rw [kR, one_div_mul_one_div]) (by omega),
    gram_upper (G := fun i j => kF M j i) (α := fun i => 1 / √(vv M i)) (β := fun k => 1 / √(uu M k))
      (fun i k _ => by
        rw [kF, Real.sqrt_mul (uu_pos M k).le, one_div_mul_one_div, mul_comm (√(vv M i))])
      (by omega)]
  set L := max i i' with hL
  have hLK : L < K := by omega
  have hiL : i ≤ L := le_max_left _ _
  have hiL' : i' ≤ L := le_max_right _ _
  obtain ⟨n, hn⟩ : ∃ n, K = L + n := ⟨K - L, by omega⟩
  have hn1 : 1 ≤ n := by omega
  -- the strict bound for the weights
  have h1 : ∑ k ∈ range (K - L), (1 / √(oW K x y e (L + k + 1))) ^ 2 <
      ∑ k ∈ range n, gg M (((L : ℝ) + 1) + ((1 + x + y + e : ℕ) : ℝ) / 2 + k) := by
    rw [show K - L = n by omega]
    refine sum_lt_sum_of_nonempty ⟨0, mem_range.2 hn1⟩ fun k hk => ?_
    rw [mem_range] at hk
    have h := oW_gt (K := K) (i := L + k + 1) (by omega) hxy hye
    have h0 : (0 : ℝ) < ((L + k + 1 : ℕ) + (1 + x + y + e : ℝ) / 2) *
      ((K : ℝ) + 1 + x + y + e + 1 + ((L + k + 1 : ℕ) + (1 + x + y + e : ℝ) / 2)) := by positivity
    rw [div_pow, one_pow, Real.sq_sqrt (h0.trans h).le]
    refine (one_div_lt_one_div_of_lt h0 h).trans_le (le_of_eq ?_)
    rw [gg, hM]
    push_cast
    congr 1
    ring
  have h2 := avg_le (gg_convex M) (show (0 : ℝ) < (L : ℝ) + 1 by positivity) (1 + x + y + e) n hn1
  have h3 : ∑ k ∈ range (n + (1 + x + y + e)), gg M ((L : ℝ) + 1 + k) =
      ∑ k ∈ range (M - L), (1 / √(uu M (L + k))) ^ 2 := by
    rw [show M - L = n + (1 + x + y + e) by omega]
    refine sum_congr rfl fun k _ => ?_
    rw [div_pow, one_pow, Real.sq_sqrt (uu_pos _ _).le, gg, uu]
    push_cast
    congr 1
    ring
  rw [h3] at h2
  set S1 := ∑ k ∈ range (K - L), (1 / √(oW K x y e (L + k + 1))) ^ 2
  set S2 := ∑ k ∈ range n, gg M (((L : ℝ) + 1) + ((1 + x + y + e : ℕ) : ℝ) / 2 + k)
  set S3 := ∑ k ∈ range (M - L), (1 / √(uu M (L + k))) ^ 2
  have hS3 : 0 ≤ S3 := sum_nonneg fun _ _ => sq_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  set m : ℝ := ((1 + x + y + e : ℕ) : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  -- the factor `(M + 1 - i) / (D - i)` increases with `i`
  have fac : ∀ i ≤ L, √(vv M i) * √n ≤ √(pp K i) * √(n + m) := by
    intro i hiL
    have r1 : (i : ℝ) ≤ L := by exact_mod_cast hiL
    have hv : 0 ≤ vv M i := (vv_pos (by omega)).le
    have hp : 0 ≤ pp K i := (pp_pos (by omega)).le
    rw [← Real.sqrt_mul hv, ← Real.sqrt_mul hp]
    refine Real.sqrt_le_sqrt ?_
    have eK : (K : ℝ) = L + n := by exact_mod_cast hn
    have eM : (M : ℝ) = L + n + m := by rw [hM, hn, hm]; push_cast; ring
    rw [vv, pp, eK, eM]
    have : ((i : ℝ) + 1) * (L + n - i) * (n + m) - (i + 1) * (L + n + m + 1 - (i + 1)) * n =
        (i + 1) * (m * (L - i)) := by ring
    have h4 : 0 ≤ ((i : ℝ) + 1) * (m * (L - i)) :=
      mul_nonneg (by positivity) (mul_nonneg hm0 (by linarith))
    linarith
  have hp1 := Real.sqrt_pos.2 (pp_pos hi)
  have hp2 := Real.sqrt_pos.2 (pp_pos hi')
  have hv1 := Real.sqrt_pos.2 (vv_pos (show i < M by omega))
  have hv2 := Real.sqrt_pos.2 (vv_pos (show i' < M by omega))
  have hf := mul_le_mul (fac i hiL) (fac i' hiL') (by positivity) (by positivity)
  have q1 : √(n : ℝ) * √n = n := Real.mul_self_sqrt hn0.le
  have q2 : √((n : ℝ) + m) * √(n + m) = n + m := Real.mul_self_sqrt (by positivity)
  have hf' : √(vv M i) * √(vv M i') * n ≤ √(pp K i) * √(pp K i') * (n + m) := by
    calc √(vv M i) * √(vv M i') * n = √(vv M i) * √n * (√(vv M i') * √n) := by
          linear_combination (-(√(vv M i) * √(vv M i'))) * q1
      _ ≤ _ := hf
      _ = _ := by linear_combination (√(pp K i) * √(pp K i')) * q2
  rw [one_div_mul_one_div, one_div_mul_one_div, one_div_mul_eq_div, one_div_mul_eq_div,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  have hnm : 0 < (n : ℝ) + m := by positivity
  refine lt_of_mul_lt_mul_right ?_ hnm.le
  calc S1 * (√(vv M i) * √(vv M i')) * (n + m)
      < S2 * (√(vv M i) * √(vv M i')) * (n + m) := by gcongr
    _ = (n + m) * S2 * (√(vv M i) * √(vv M i')) := by ring
    _ ≤ n * S3 * (√(vv M i) * √(vv M i')) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = S3 * (√(vv M i) * √(vv M i') * n) := by ring
    _ ≤ S3 * (√(pp K i) * √(pp K i') * (n + m)) := mul_le_mul_of_nonneg_left hf' hS3
    _ = _ := by ring

/-- **Odd dimension**: `Q_M < q_min`. -/
theorem odd_bound (hxy : x ≤ y) (hye : y ≤ e) {M : ℕ} (hM : M = K + (1 + x + y + e))
    (hne : jacobi (2 * K + 1) (fun k => halfLink 2 2 (K + x) (K + x + (1 + y + e)) (K + y) (K + e)
      (1 + y + e + k)) ≠ 0) :
    4 < nF M ^ 2 * qmin (jacobi (2 * K + 1) fun k =>
      halfLink 2 2 (K + x) (K + x + (1 + y + e)) (K + y) (K + e) (1 + y + e + k)) ^ 2 := by
  set C : ℕ → ℝ := fun k =>
    halfLink 2 2 (K + x) (K + x + (1 + y + e)) (K + y) (K + e) (1 + y + e + k) with hC
  set q := qmin (jacobi (2 * K + 1) C) with hq
  obtain ⟨z, hz0, hz, hpos, heq⟩ := exists_odd_vector hne
  rw [show (2 * K + 1) / 2 + 1 = K + 1 by omega, sum_range_succ', hz0, zero_pow two_ne_zero,
    add_zero] at hpos heq
  rw [show (2 * K + 1 + 1) / 2 = K + 1 by omega, ← hq] at heq
  have hzK : z (K + 1) = 0 := hz _ (by omega)
  have hlem := odd_lemma (K := K) (x := x) (y := y) (e := e) hzK (c := C)
    (fun i _ => link_even (K + x) (K + y) (K + e) (1 + y + e) i)
    (fun i _ => link_odd (K + x) (K + y) (K + e) (1 + y + e) i)
  rw [heq] at hlem
  have hW : ∀ k < K, 0 < oW K x y e (k + 1) := fun k hk =>
    lt_trans (by positivity) (oW_gt (by omega) hxy hye)
  set w : ℕ → ℝ := fun i => |z (i + 1)| with hw
  set r : ℕ → ℝ := fun k => √(oW K x y e (k + 1)) * (oV K z (k + 1) - oV K z (k + 2)) with hr
  have hwsq : ∑ i ∈ range K, w i ^ 2 = ∑ i ∈ range K, z (i + 1) ^ 2 :=
    sum_congr rfl fun i _ => sq_abs _
  have hrsq : ∑ k ∈ range K, r k ^ 2 ≤ 1 / 4 * (q ^ 2 * ∑ i ∈ range K, w i ^ 2) := by
    rw [hwsq]
    refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) hlem
    simp only [hr]
    rw [mul_pow, Real.sq_sqrt (hW k (mem_range.1 hk)).le]
  have hwr : ∀ i < K, w i ≤ ∑ k ∈ range K, kR K (oW K x y e) i k * r k := by
    intro i hi
    have hp := Real.sqrt_pos.2 (pp_pos hi)
    have e1 : ∑ k ∈ range K, kR K (oW K x y e) i k * r k =
        1 / √(pp K i) * ∑ k ∈ Ico i K, (oV K z (k + 1) - oV K z (k + 2)) := by
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le i) hi.le, sum_eq_zero, zero_add,
        mul_sum]
      · refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        have := Real.sqrt_pos.2 (hW k hk.2)
        simp only [kR, ite_eq_left hk.1, hr]
        field_simp
      · intro k hk
        rw [mem_Ico] at hk
        rw [kR, ite_eq_right (by omega), zero_mul]
    have e2 : ∑ k ∈ Ico i K, (oV K z (k + 1) - oV K z (k + 2)) = oV K z (i + 1) - oV K z (K + 1) := by
      have := sum_Ico_sub (fun k => oV K z (k + 1)) hi.le
      rw [← neg_inj, ← sum_neg_distrib]
      simp only [neg_sub]
      exact this
    have e3 : oV K z (K + 1) = 0 := by rw [oV, hzK]; simp
    have e4 : oV K z (i + 1) = √(pp K i) * w i := by
      rw [oV, pp]; push_cast; congr 2; ring
    rw [e1, e2, e3, sub_zero, e4]
    refine le_of_eq ?_
    field_simp
  rw [← hwsq] at hpos
  have hex : ∃ i < K, w i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hpos.ne' (sum_eq_zero fun i hi => by rw [hcon i (mem_range.1 hi)]; norm_num)
  have hgram := gram_compare_lt (x := w) (n := K) (H := fun i j => kF M j i)
    (G := kR K (oW K x y e)) (m := K) (m' := M) (fun i _ => abs_nonneg _)
    (fun i hi k hk => (odd_gram hxy hye hM hi hk).le) (fun i hi => odd_gram hxy hye hM hi hi) hex
  have hb := kF_bound M fun i => if i < K then w i else 0
  have hKM : range K ⊆ range M := range_subset_range.2 (by omega)
  have f1 : ∀ j, ∑ i ∈ range M, kF M j i * (if i < K then w i else 0) =
      ∑ i ∈ range K, kF M j i * w i := fun j => by
    rw [← sum_subset hKM fun i _ hi => by rw [mem_range] at hi; rw [ite_eq_right hi, mul_zero]]
    exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]
  have f2 : ∑ i ∈ range M, (if i < K then w i else 0) ^ 2 = ∑ i ∈ range K, w i ^ 2 := by
    rw [← sum_subset hKM fun i _ hi => by
      rw [mem_range] at hi; rw [ite_eq_right hi, zero_pow two_ne_zero]]
    exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]
  simp only [f1, f2] at hb
  have := dual_lt (fun i _ => abs_nonneg _) hwr (hgram.trans_le hb)
  have h5 := this.trans_le (mul_le_mul_of_nonneg_left hrsq (sq_nonneg (nF M)))
  refine lt_of_mul_lt_mul_right ?_ hpos.le
  linarith

end SharpHalfGap
