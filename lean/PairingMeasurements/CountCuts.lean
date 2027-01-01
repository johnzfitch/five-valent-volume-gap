/-
Two moving cuts (`digammas.tex`, Lemma 7.1), in a discrete form.

A vector `v` is decomposed in two ways, `v = ∑ v_i = ∑ w_j`, into orthogonal pieces, the bands of the two logarithms. If `|⟨v_i, w_j⟩| ≤ C e^{i+j-N} ‖v_i‖ ‖w_j‖`,
then the sum over `n` of `‖v - ∑_{i<n} v_i - ∑_{j<N-n} w_j‖²` is at most `∑ i ‖v_i‖² + ∑ j ‖w_j‖² - N ‖v‖²` plus a constant times `‖v‖²`.
-/
import Mathlib

namespace PairingMeasurements.Cuts

open Finset

/-- The factor `1/2`; `e^{-1} ≤ 1/2`. A weighted sum over smaller indices is bounded in `ℓ²`. -/
lemma young (a : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ range K, (∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) * a i) ^ 2 ≤ ∑ i ∈ range K, a i ^ 2 := by
  have h1 : ∀ n, (∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) * a i) ^ 2 ≤ ∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) * a i ^ 2 := fun n => by
    have hg : ∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) ≤ 1 := by
      have : ∀ n : ℕ, ∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) = 1 - (1 / 2) ^ n := fun n => by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ]
          have : ∑ i ∈ range n, (1 / 2 : ℝ) ^ (n + 1 - i) = 1 / 2 * ∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) := by
            rw [mul_sum]
            refine sum_congr rfl fun i hi => ?_
            rw [Nat.succ_sub (mem_range.1 hi).le, pow_succ]; ring
          rw [this, ih, Nat.add_sub_cancel_left, pow_succ]; ring
      rw [this]; linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) n]
    have hc := sum_mul_sq_le_sq_mul_sq (range n) (fun i => √((1 / 2 : ℝ) ^ (n - i))) (fun i => √((1 / 2 : ℝ) ^ (n - i)) * a i)
    have e1 : ∀ i, √((1 / 2 : ℝ) ^ (n - i)) * (√((1 / 2 : ℝ) ^ (n - i)) * a i) = (1 / 2 : ℝ) ^ (n - i) * a i := fun i => by
      rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
    have e2 : ∀ i, √((1 / 2 : ℝ) ^ (n - i)) ^ 2 = (1 / 2 : ℝ) ^ (n - i) := fun i => Real.sq_sqrt (by positivity)
    simp only [e1, mul_pow, e2] at hc
    refine hc.trans ((mul_le_mul_of_nonneg_right hg (sum_nonneg fun i _ => by positivity)).trans (one_mul _).le)
  refine (sum_le_sum fun n _ => h1 n).trans ?_
  have h2 : ∑ n ∈ range K, ∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) * a i ^ 2 = ∑ i ∈ range K, ∑ n ∈ (range K).filter (i < ·), (1 / 2 : ℝ) ^ (n - i) * a i ^ 2 := by
    refine sum_comm' fun n i => ?_
    simp only [mem_range, mem_filter]
    omega
  rw [h2]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (one_mul _).le
  have h3 : ∑ n ∈ (range K).filter (i < ·), (1 / 2 : ℝ) ^ (n - i) ≤ ∑ m ∈ range K, (1 / 2 : ℝ) ^ (m + 1) := by
    have e : (range K).filter (i < ·) = (range (K - i - 1)).image (· + (i + 1)) := by
      ext n
      simp only [mem_filter, mem_range, mem_image]
      exact ⟨fun h => ⟨n - (i + 1), by omega, by omega⟩, by rintro ⟨m, hm, rfl⟩; omega⟩
    rw [e, sum_image fun _ _ _ _ h => by simpa using h]
    have e2 : ∀ m, m + (i + 1) - i = m + 1 := fun m => by omega
    simp_rw [e2]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity
  refine h3.trans ?_
  have h4 : ∀ K : ℕ, ∑ m ∈ range K, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2) ^ K := fun K => by
    induction K with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  rw [h4]; linarith [pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) K]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The pieces of `v`: orthogonal, with the sum `v`, and zero from the index `K` on. -/
structure Pieces (v : E) (K : ℕ) (p : ℕ → E) : Prop where
  orth : ∀ i j, i ≠ j → inner ℂ (p i) (p j) = 0
  total : ∑ i ∈ range K, p i = v
  zero : ∀ i, K ≤ i → p i = 0

variable {v : E} {K : ℕ} {p q : ℕ → E}

lemma Pieces.inner_part (h : Pieces v K p) (i : ℕ) : inner ℂ (p i) v = ((‖p i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← h.total, inner_sum]
  by_cases hi : i < K
  · rw [sum_eq_single_of_mem i (mem_range.2 hi) fun j _ hj => h.orth i j (Ne.symm hj), inner_self_eq_norm_sq_to_K]; norm_cast
  · rw [h.zero i (not_lt.1 hi)]; simp

lemma Pieces.norm_sum (h : Pieces v K p) (s : Finset ℕ) : ‖∑ i ∈ s, p i‖ ^ 2 = ∑ i ∈ s, ‖p i‖ ^ 2 := by
  have h1 : inner ℂ (∑ i ∈ s, p i) (∑ i ∈ s, p i) = ((∑ i ∈ s, ‖p i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    push_cast
    refine sum_congr rfl fun i hi => ?_
    rw [inner_sum, sum_eq_single_of_mem i hi fun j _ hj => h.orth i j (Ne.symm hj), inner_self_eq_norm_sq_to_K]; norm_cast
  rw [inner_self_eq_norm_sq_to_K] at h1
  exact Complex.ofReal_injective (by simpa using h1)

lemma Pieces.norm_eq (h : Pieces v K p) : ‖v‖ ^ 2 = ∑ i ∈ range K, ‖p i‖ ^ 2 := by rw [← h.norm_sum, h.total]

lemma Pieces.inner_sum_part (h : Pieces v K p) (s : Finset ℕ) : inner ℂ (∑ i ∈ s, p i) v = ((‖∑ i ∈ s, p i‖ ^ 2 : ℝ) : ℂ) := by
  rw [h.norm_sum, sum_inner]; push_cast
  exact sum_congr rfl fun i _ => by rw [h.inner_part]; push_cast; rfl

/-- The defect of the two cuts at `n`. -/
def defect (v : E) (p q : ℕ → E) (N n : ℕ) : E := v - ∑ i ∈ range n, p i - ∑ j ∈ range (N - n), q j

lemma defect_sq (hp : Pieces v K p) (hq : Pieces v K q) (N n : ℕ) :
    ‖defect v p q N n‖ ^ 2 = ‖v‖ ^ 2 - ∑ i ∈ range n, ‖p i‖ ^ 2 - ∑ j ∈ range (N - n), ‖q j‖ ^ 2 +
      2 * (inner ℂ (∑ i ∈ range n, p i) (∑ j ∈ range (N - n), q j)).re := by
  rw [← hp.norm_sum, ← hq.norm_sum]
  have h1 := hp.inner_sum_part (range n)
  have h2 := hq.inner_sum_part (range (N - n))
  unfold defect
  generalize ∑ i ∈ range n, p i = x at h1 ⊢
  generalize ∑ j ∈ range (N - n), q j = y at h2 ⊢
  have e1 : RCLike.re (inner ℂ v x) = ‖x‖ ^ 2 := by rw [inner_re_symm, h1]; exact Complex.ofReal_re _
  have e2 : RCLike.re (inner ℂ (v - x) y) = ‖y‖ ^ 2 - (inner ℂ x y).re := by
    rw [inner_sub_left, map_sub, inner_re_symm, h2]; congr 1
  rw [@norm_sub_sq ℂ, @norm_sub_sq ℂ, e1, e2]; ring

/-- **Two moving cuts.** -/
theorem cuts (hp : Pieces v K p) (hq : Pieces v K q) {C : ℝ} (hC : 0 ≤ C) (N : ℕ)
    (hpq : ∀ i j, i + j < N → ‖inner ℂ (p i) (q j)‖ ≤ C * (1 / 2) ^ (N - (i + j)) * (‖p i‖ * ‖q j‖)) (R : ℕ) (hR : K ≤ R) (hN : N ≤ R) :
    ∑ n ∈ range R, ‖defect v p q N n‖ ^ 2 ≤ ∑ i ∈ range K, (i + 1) * ‖p i‖ ^ 2 + ∑ j ∈ range K, (j + 1) * ‖q j‖ ^ 2 - N * ‖v‖ ^ 2 + 2 * C * ‖v‖ ^ 2 := by
  -- the diagonal terms
  have h1 : ∀ i ∈ range K, ∑ n ∈ range R, (if i < n then ‖p i‖ ^ 2 else 0) = (R - (i + 1)) * ‖p i‖ ^ 2 := fun i hi => by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : (range R).filter (i < ·) = Ico (i + 1) R := by ext; simp; omega
    have hi' := mem_range.1 hi
    rw [this, Nat.card_Ico, Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : ∀ j ∈ range K, (N - (j + 1)) * ‖q j‖ ^ 2 ≤ ∑ n ∈ range R, (if j < N - n then ‖q j‖ ^ 2 else 0) := fun j hj => by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : (range R).filter (fun n => j < N - n) = range (N - j) := by ext; simp; omega
    rw [this, card_range]
    have h3 : N ≤ (N - j) + (j + 1) := by omega
    have h4 : (N : ℝ) ≤ (N - j : ℕ) + (j + 1) := by exact_mod_cast h3
    linarith
  have ext_sum : ∀ (r : ℕ → E) (_ : ∀ i, K ≤ i → r i = 0) (m : ℕ), ∑ i ∈ range m, ‖r i‖ ^ 2 = ∑ i ∈ range K, if i < m then ‖r i‖ ^ 2 else 0 := fun r hr m => by
    rw [← sum_filter]
    refine (sum_subset (fun i hi => ?_) fun i hi hi' => ?_).symm
    · simp only [mem_filter, mem_range] at hi ⊢; omega
    · simp only [mem_filter, mem_range] at hi hi'
      rw [hr i (by omega)]; simp
  have h3 : ∑ n ∈ range R, ∑ i ∈ range n, ‖p i‖ ^ 2 = ∑ i ∈ range K, (R - (i + 1)) * ‖p i‖ ^ 2 := by
    simp_rw [ext_sum p hp.zero]; rw [sum_comm]; exact sum_congr rfl h1
  have h4 : ∑ j ∈ range K, (N - (j + 1)) * ‖q j‖ ^ 2 ≤ ∑ n ∈ range R, ∑ j ∈ range (N - n), ‖q j‖ ^ 2 := by
    simp_rw [ext_sum q hq.zero]; rw [sum_comm]; exact sum_le_sum h2
  -- the cross terms
  have h5 : ∀ n ∈ range R, (inner ℂ (∑ i ∈ range n, p i) (∑ j ∈ range (N - n), q j)).re ≤
      C * ((∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) * ‖p i‖) * ∑ j ∈ range (N - n), (1 / 2 : ℝ) ^ (N - n - j) * ‖q j‖) := fun n _ => by
    refine (Complex.re_le_norm _).trans ?_
    rw [sum_inner]
    simp_rw [inner_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul_sum, mul_sum]
    refine sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hi' := mem_range.1 hi
    have hj' := mem_range.1 hj
    refine (hpq i j (by omega)).trans (le_of_eq ?_)
    rw [show N - (i + j) = (n - i) + (N - n - j) by omega, pow_add]; ring
  have h6 : ∑ n ∈ range R, (∑ j ∈ range (N - n), (1 / 2 : ℝ) ^ (N - n - j) * ‖q j‖) ^ 2 ≤ ‖v‖ ^ 2 := by
    have e : ∀ m, m ≤ R + 1 → ∑ n ∈ range m, (∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) * ‖q i‖) ^ 2 ≤ ‖v‖ ^ 2 := fun m _ => by
      refine (young (fun i => ‖q i‖) m).trans ?_
      rw [ext_sum q hq.zero, hq.norm_eq]
      refine sum_le_sum fun i _ => ?_
      split_ifs
      · exact le_rfl
      · positivity
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun m => (∑ i ∈ range m, (1 / 2 : ℝ) ^ (m - i) * ‖q i‖) ^ 2 := ⟨_, rfl⟩
    have e1 := e (N + 1) (by omega)
    have e2 : ∑ n ∈ range R, g (N - n) = ∑ n ∈ range (N + 1), g n := by
      have g0 : g 0 = 0 := by rw [hg]; simp
      rw [sum_range_succ', g0, add_zero, ← sum_range_reflect (fun n => g (n + 1)) N]
      symm
      refine (sum_congr rfl fun n hn => ?_).trans (sum_subset (range_subset_range.2 hN) fun n _ hn => ?_)
      · have := mem_range.1 hn
        rw [show N - 1 - n + 1 = N - n by omega]
      · rw [mem_range] at hn
        rw [show N - n = 0 by omega, g0]
    simp only [hg] at e2
    rw [e2]; exact e1
  have h7 : ∑ n ∈ range R, (∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) * ‖p i‖) ^ 2 ≤ ‖v‖ ^ 2 := by
    refine (young (fun i => ‖p i‖) R).trans ?_
    rw [ext_sum p hp.zero, hp.norm_eq]
    refine sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · positivity
  have h8 : ∑ n ∈ range R, 2 * (inner ℂ (∑ i ∈ range n, p i) (∑ j ∈ range (N - n), q j)).re ≤ 2 * C * ‖v‖ ^ 2 := by
    rw [← mul_sum, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum h5).trans ?_) (by norm_num)
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have : ∀ x y : ℝ, x * y ≤ (x ^ 2 + y ^ 2) / 2 := fun x y => by nlinarith [sq_nonneg (x - y)]
    refine (sum_le_sum fun n _ => this _ _).trans ?_
    rw [← sum_div, sum_add_distrib]; linarith
  simp_rw [defect_sq hp hq]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, h3, sum_const, card_range, nsmul_eq_mul]
  have e1 : ∑ i ∈ range K, (R - ((i : ℝ) + 1)) * ‖p i‖ ^ 2 = R * ‖v‖ ^ 2 - ∑ i ∈ range K, ((i : ℝ) + 1) * ‖p i‖ ^ 2 := by
    simp_rw [sub_mul]; rw [sum_sub_distrib, ← mul_sum, hp.norm_eq]
  have e2 : ∑ i ∈ range K, (N - ((i : ℝ) + 1)) * ‖q i‖ ^ 2 = N * ‖v‖ ^ 2 - ∑ i ∈ range K, ((i : ℝ) + 1) * ‖q i‖ ^ 2 := by
    simp_rw [sub_mul]; rw [sum_sub_distrib, ← mul_sum, hq.norm_eq]
  rw [e2] at h4
  rw [e1]
  linarith

end PairingMeasurements.Cuts
