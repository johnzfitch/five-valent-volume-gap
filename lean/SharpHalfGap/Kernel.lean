/-
"The Sharp Five-Valent Gap at Common Spin One Half": operator norms and Gram matrices for kernels
`G : ℕ → ℕ → ℝ` on index ranges, the strict comparison of Section 2.1, and the bridge to
`opNorm (sharpF M)`.
-/
import SharpHalfGap.Defs

namespace SharpHalfGap

open Matrix Finset

/-! ### Kernels on ranges -/

/-- `‖Gᵀ x‖² = ∑ x_i x_k (G Gᵀ)_{ik}`. -/
lemma sum_sq_eq_gram (G : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (n m : ℕ) :
    ∑ j ∈ range m, (∑ i ∈ range n, G i j * x i) ^ 2 =
      ∑ i ∈ range n, ∑ k ∈ range n, x i * x k * ∑ j ∈ range m, G i j * G k j := by
  simp_rw [sq, sum_mul_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring

/-- Entrywise comparison of Gram matrices on nonnegative vectors. -/
lemma gram_compare_le {G H : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {n m m' : ℕ} (hx : ∀ i < n, 0 ≤ x i)
    (h : ∀ i < n, ∀ k < n, ∑ j ∈ range m, G i j * G k j ≤ ∑ j ∈ range m', H i j * H k j) :
    ∑ j ∈ range m, (∑ i ∈ range n, G i j * x i) ^ 2 ≤
      ∑ j ∈ range m', (∑ i ∈ range n, H i j * x i) ^ 2 := by
  rw [sum_sq_eq_gram, sum_sq_eq_gram]
  refine sum_le_sum fun i hi => sum_le_sum fun k hk => ?_
  rw [mem_range] at hi hk
  exact mul_le_mul_of_nonneg_left (h i hi k hk) (mul_nonneg (hx i hi) (hx k hk))

/-- The strict form: the Gram matrices differ strictly on the diagonal and `x ≠ 0`. -/
lemma gram_compare_lt {G H : ℕ → ℕ → ℝ} {x : ℕ → ℝ} {n m m' : ℕ} (hx : ∀ i < n, 0 ≤ x i)
    (h : ∀ i < n, ∀ k < n, ∑ j ∈ range m, G i j * G k j ≤ ∑ j ∈ range m', H i j * H k j)
    (hd : ∀ i < n, ∑ j ∈ range m, G i j * G i j < ∑ j ∈ range m', H i j * H i j)
    (h0 : ∃ i < n, x i ≠ 0) :
    ∑ j ∈ range m, (∑ i ∈ range n, G i j * x i) ^ 2 <
      ∑ j ∈ range m', (∑ i ∈ range n, H i j * x i) ^ 2 := by
  rw [sum_sq_eq_gram, sum_sq_eq_gram]
  have key : ∀ i < n, ∀ k < n, x i * x k * ∑ j ∈ range m, G i j * G k j ≤
      x i * x k * ∑ j ∈ range m', H i j * H k j := fun i hi k hk =>
    mul_le_mul_of_nonneg_left (h i hi k hk) (mul_nonneg (hx i hi) (hx k hk))
  obtain ⟨i, hi, hxi⟩ := h0
  refine sum_lt_sum (fun i hi => sum_le_sum fun k hk =>
    key i (mem_range.1 hi) k (mem_range.1 hk)) ⟨i, mem_range.2 hi, ?_⟩
  exact sum_lt_sum (fun k hk => key i hi k (mem_range.1 hk))
    ⟨i, mem_range.2 hi, mul_lt_mul_of_pos_left (hd i hi) (mul_self_pos.2 hxi)⟩

/-- `‖z‖⁴ ≤ ‖r‖² ‖Gᵀ z‖²` if `0 ≤ z ≤ G r`. -/
lemma sq_sum_sq_le {G : ℕ → ℕ → ℝ} {z r : ℕ → ℝ} {n m : ℕ} (hz : ∀ i < n, 0 ≤ z i)
    (h : ∀ i < n, z i ≤ ∑ j ∈ range m, G i j * r j) :
    (∑ i ∈ range n, z i ^ 2) ^ 2 ≤
      (∑ j ∈ range m, r j ^ 2) * ∑ j ∈ range m, (∑ i ∈ range n, G i j * z i) ^ 2 := by
  have h1 : ∑ i ∈ range n, z i ^ 2 ≤ ∑ j ∈ range m, r j * ∑ i ∈ range n, G i j * z i := by
    calc ∑ i ∈ range n, z i ^ 2 ≤ ∑ i ∈ range n, z i * ∑ j ∈ range m, G i j * r j := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_range] at hi
          rw [sq]
          exact mul_le_mul_of_nonneg_left (h i hi) (hz i hi)
      _ = _ := by
          simp_rw [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  exact (pow_le_pow_left₀ (sum_nonneg fun i _ => sq_nonneg _) h1 2).trans
    (sum_mul_sq_le_sq_mul_sq _ _ _)

/-- From a bound for `Gᵀ z` to a bound for `z`, non-strict. -/
lemma dual_le {G : ℕ → ℕ → ℝ} {z r : ℕ → ℝ} {n m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ i < n, 0 ≤ z i) (h : ∀ i < n, z i ≤ ∑ j ∈ range m, G i j * r j)
    (hG : ∑ j ∈ range m, (∑ i ∈ range n, G i j * z i) ^ 2 ≤ C * ∑ i ∈ range n, z i ^ 2) :
    ∑ i ∈ range n, z i ^ 2 ≤ C * ∑ j ∈ range m, r j ^ 2 := by
  have h1 := sq_sum_sq_le hz h
  have hR : 0 ≤ ∑ j ∈ range m, r j ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hS : 0 ≤ ∑ i ∈ range n, z i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    have := mul_le_mul_of_nonneg_left hG hR
    nlinarith

/-- From a bound for `Gᵀ z` to a bound for `z`, strict. -/
lemma dual_lt {G : ℕ → ℕ → ℝ} {z r : ℕ → ℝ} {n m : ℕ} {C : ℝ}
    (hz : ∀ i < n, 0 ≤ z i) (h : ∀ i < n, z i ≤ ∑ j ∈ range m, G i j * r j)
    (hG : ∑ j ∈ range m, (∑ i ∈ range n, G i j * z i) ^ 2 < C * ∑ i ∈ range n, z i ^ 2) :
    ∑ i ∈ range n, z i ^ 2 < C * ∑ j ∈ range m, r j ^ 2 := by
  have h1 := sq_sum_sq_le hz h
  have hR : 0 ≤ ∑ j ∈ range m, r j ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hS : 0 ≤ ∑ i ∈ range n, z i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hT : 0 ≤ ∑ j ∈ range m, (∑ i ∈ range n, G i j * z i) ^ 2 :=
    sum_nonneg fun i _ => sq_nonneg _
  have h0 : 0 < ∑ i ∈ range n, z i ^ 2 := by
    refine hS.lt_of_ne fun h0 => ?_
    rw [← h0, mul_zero] at hG
    exact absurd hG (not_lt.2 hT)
  have hR' : 0 < ∑ j ∈ range m, r j ^ 2 := by
    refine hR.lt_of_ne fun h2 => ?_
    rw [← h2, zero_mul] at h1
    exact absurd h1 (not_le.2 (by positivity))
  refine lt_of_mul_lt_mul_right ?_ h0.le
  have := mul_lt_mul_of_pos_left hG hR'
  nlinarith

/-- A bound for `H` on all vectors is a bound for its transpose. -/
lemma transpose_bound {H : ℕ → ℕ → ℝ} {n m : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hH : ∀ x : ℕ → ℝ, ∑ i ∈ range n, (∑ j ∈ range m, H i j * x j) ^ 2 ≤
      C * ∑ j ∈ range m, x j ^ 2) (y : ℕ → ℝ) :
    ∑ j ∈ range m, (∑ i ∈ range n, H i j * y i) ^ 2 ≤ C * ∑ i ∈ range n, y i ^ 2 := by
  set w : ℕ → ℝ := fun j => ∑ i ∈ range n, H i j * y i with hw
  have h1 : ∑ j ∈ range m, w j ^ 2 = ∑ i ∈ range n, y i * ∑ j ∈ range m, H i j * w j := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sq]
    nth_rewrite 1 [hw]
    simp only [sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have h2 := sum_mul_sq_le_sq_mul_sq (range n) y fun i => ∑ j ∈ range m, H i j * w j
  rw [← h1] at h2
  have hR : 0 ≤ ∑ i ∈ range n, y i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have hS : 0 ≤ ∑ j ∈ range m, w j ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_right ?_ h0
    have := mul_le_mul_of_nonneg_left (hH w) hR
    nlinarith

/-- **The strict comparison with a principal submatrix.** Let `C` bound `H Hᵀ` on `n + 1` rows. A
vector `w` with `w n = 0` for which `(H Hᵀ w)_n > 0` is not a top vector. -/
lemma not_top_of_last {H : ℕ → ℕ → ℝ} {n m : ℕ} {C : ℝ} (hC : 0 < C)
    (hH : ∀ y : ℕ → ℝ, ∑ j ∈ range m, (∑ i ∈ range (n + 1), H i j * y i) ^ 2 ≤
      C * ∑ i ∈ range (n + 1), y i ^ 2) {w : ℕ → ℝ}
    (hpos : 0 < ∑ j ∈ range m, (∑ i ∈ range n, H i j * w i) * H n j) :
    ∑ j ∈ range m, (∑ i ∈ range n, H i j * w i) ^ 2 < C * ∑ i ∈ range n, w i ^ 2 := by
  by_contra hcon
  rw [not_lt] at hcon
  set B := ∑ j ∈ range m, (∑ i ∈ range n, H i j * w i) * H n j with hB
  have h := hH fun i => if i < n then w i else B / C
  simp only [sum_range_succ, lt_irrefl, ite_false] at h
  have e1 : ∀ j, ∑ i ∈ range n, H i j * (if i < n then w i else B / C) =
      ∑ i ∈ range n, H i j * w i := fun j =>
    sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]
  have e2 : ∑ i ∈ range n, (if i < n then w i else B / C) ^ 2 = ∑ i ∈ range n, w i ^ 2 :=
    sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.1 hi)]
  simp only [e1, e2] at h
  have e3 : ∑ j ∈ range m, (∑ i ∈ range n, H i j * w i + H n j * (B / C)) ^ 2 =
      ∑ j ∈ range m, (∑ i ∈ range n, H i j * w i) ^ 2 + 2 * (B / C) * B +
        (B / C) ^ 2 * ∑ j ∈ range m, H n j ^ 2 := by
    rw [hB, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [e3] at h
  have h4 : 0 ≤ (B / C) ^ 2 * ∑ j ∈ range m, H n j ^ 2 :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sq_nonneg _)
  have h5 : C * (B / C) ^ 2 = B / C * B := by field_simp
  have h6 : 0 < B / C * B := by positivity
  nlinarith

/-! ### The kernel of `F_M` -/

/-- `u_{i+1} = (i + 1)(M + 1 + (i + 1))`. -/
def uu (M : ℕ) (i : ℕ) : ℝ := ((i : ℝ) + 1) * (M + 1 + ((i : ℝ) + 1))

/-- `(j + 1)(M + 1 - (j + 1))`. -/
def vv (M : ℕ) (j : ℕ) : ℝ := ((j : ℝ) + 1) * (M + 1 - ((j : ℝ) + 1))

lemma uu_pos (M i : ℕ) : 0 < uu M i := by unfold uu; positivity

lemma vv_pos {M j : ℕ} (h : j < M) : 0 < vv M j := by
  have : (j : ℝ) + 1 ≤ M := by exact_mod_cast h
  unfold vv
  exact mul_pos (by positivity) (by linarith)

/-- `F_M` as a kernel on `ℕ`. -/
noncomputable def kF (M i j : ℕ) : ℝ := if j ≤ i then 1 / √(uu M i * vv M j) else 0

lemma kF_nonneg (M i j : ℕ) : 0 ≤ kF M i j := by unfold kF; split_ifs <;> positivity

lemma kF_pos {M i j : ℕ} (h : j ≤ i) (hj : j < M) : 0 < kF M i j := by
  rw [kF, ite_eq_left h]
  have := mul_pos (uu_pos M i) (vv_pos hj)
  positivity

lemma kF_sq {M i j : ℕ} (h : j ≤ i) (hj : j < M) : kF M i j ^ 2 = 1 / (uu M i * vv M j) := by
  rw [kF, ite_eq_left h, div_pow, one_pow, Real.sq_sqrt (mul_pos (uu_pos M i) (vv_pos hj)).le]

/-- `N = ‖F_M‖`. -/
noncomputable def nF (M : ℕ) : ℝ := opNorm (sharpF M)

lemma nF_nonneg (M : ℕ) : 0 ≤ nF M := norm_nonneg _

lemma norm_sq_toEuclideanLin (M : ℕ) (x : ℕ → ℝ) :
    ‖(toEuclideanLin (sharpF M)).toContinuousLinearMap (WithLp.toLp 2 fun j : Fin M => x j)‖ ^ 2 =
      ∑ i ∈ range M, (∑ j ∈ range M, kF M i j * x j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range
    (fun i => (∑ j ∈ range M, kF M i j * x j) ^ 2)]
  refine sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, ← Fin.sum_univ_eq_sum_range (fun j => kF M i j * x j)]
  rfl

/-- `‖F_M x‖² ≤ ‖F_M‖² ‖x‖²`. -/
lemma kF_bound (M : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range M, (∑ j ∈ range M, kF M i j * x j) ^ 2 ≤ nF M ^ 2 * ∑ j ∈ range M, x j ^ 2 := by
  have h := (toEuclideanLin (sharpF M)).toContinuousLinearMap.le_opNorm
    (WithLp.toLp 2 fun j : Fin M => x j)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sq_toEuclideanLin, mul_pow, EuclideanSpace.norm_sq_eq] at h2
  refine h2.trans (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun j => x j ^ 2)]
  simp [nF, opNorm]

/-- `‖F_M‖ ≤ C` if `‖F_M x‖² ≤ C² ‖x‖²` for all `x`. -/
lemma nF_le {M : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : ℕ → ℝ, ∑ i ∈ range M, (∑ j ∈ range M, kF M i j * x j) ^ 2 ≤
      C ^ 2 * ∑ j ∈ range M, x j ^ 2) : nF M ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x => ?_
  set X : ℕ → ℝ := fun j => if hj : j < M then x ⟨j, hj⟩ else 0 with hX
  have hx : x = WithLp.toLp 2 fun j : Fin M => X j := by
    ext j
    simp [hX]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hx, norm_sq_toEuclideanLin, mul_pow, EuclideanSpace.norm_sq_eq]
  refine (h X).trans (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range (fun j => X j ^ 2)]
  simp

/-- `‖F_Mᵀ y‖² ≤ ‖F_M‖² ‖y‖²`. -/
lemma kF_bound' (M : ℕ) (y : ℕ → ℝ) :
    ∑ j ∈ range M, (∑ i ∈ range M, kF M i j * y i) ^ 2 ≤ nF M ^ 2 * ∑ i ∈ range M, y i ^ 2 :=
  transpose_bound (sq_nonneg _) (kF_bound M) y

/-- The first column of `F_M` bounds the norm from below. -/
lemma first_column_le {M : ℕ} (hM : 0 < M) : ∑ i ∈ range M, kF M i 0 ^ 2 ≤ nF M ^ 2 := by
  have h := kF_bound M fun j => if j = 0 then 1 else 0
  simpa [ite_pow, hM] using h

lemma nF_pos {M : ℕ} (hM : 0 < M) : 0 < nF M := by
  have h : 0 < ∑ i ∈ range M, kF M i 0 ^ 2 :=
    sum_pos (fun i _ => pow_pos (kF_pos i.zero_le hM) 2) ⟨0, mem_range.2 hM⟩
  exact (nF_nonneg M).lt_of_ne fun h0 => by
    have := h.trans_le (first_column_le hM)
    rw [← h0] at this
    simp at this

end SharpHalfGap
