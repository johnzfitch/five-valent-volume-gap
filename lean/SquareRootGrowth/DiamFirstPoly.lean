/-
"Square-root growth for four outer spins of bounded diameter", Section 2: the rows of an array as polynomials, with the
`ℓ¹` norm of the coefficients. The norm of `(1 - X) V` is the variation of the row `V`.
-/
import Mathlib

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

/-- The sum of the absolute values of the coefficients. -/
noncomputable def nrm (V : ℝ[X]) : ℝ := ∑ i ∈ range (V.natDegree + 1), |V.coeff i|

lemma nrm_eq {V : ℝ[X]} {N : ℕ} (h : V.natDegree < N) : nrm V = ∑ i ∈ range N, |V.coeff i| := by
  unfold nrm
  refine sum_subset (range_subset_range.2 h) fun i _ hi => ?_
  rw [coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hi), abs_zero]

lemma nrm_nonneg (V : ℝ[X]) : 0 ≤ nrm V := sum_nonneg fun _ _ => abs_nonneg _

@[simp] lemma nrm_zero : nrm 0 = 0 := by simp [nrm]

lemma nrm_add_le (V W : ℝ[X]) : nrm (V + W) ≤ nrm V + nrm W := by
  set N := V.natDegree + W.natDegree + 1 with hN
  have h := natDegree_add_le V W
  rw [nrm_eq (N := N) (V := V + W) (by omega), nrm_eq (N := N) (V := V) (by omega), nrm_eq (N := N) (V := W) (by omega),
    ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact abs_add_le _ _

lemma nrm_C_mul (r : ℝ) (V : ℝ[X]) : nrm (C r * V) = |r| * nrm V := by
  rw [nrm_eq (N := V.natDegree + 1) (V := C r * V) (Nat.lt_succ_of_le (natDegree_C_mul_le r V)), nrm, mul_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_C_mul, abs_mul]

lemma nrm_neg (V : ℝ[X]) : nrm (-V) = nrm V := by
  have := nrm_C_mul (-1) V
  simpa using this

lemma nrm_sub_le (V W : ℝ[X]) : nrm (V - W) ≤ nrm V + nrm W := by
  rw [sub_eq_add_neg, ← nrm_neg W]; exact nrm_add_le _ _

lemma nrm_X_mul (V : ℝ[X]) : nrm (X * V) = nrm V := by
  have h : (X * V).natDegree < V.natDegree + 1 + 1 := by
    have := natDegree_mul_le (p := (X : ℝ[X])) (q := V)
    rw [natDegree_X] at this; omega
  rw [nrm_eq h, sum_range_succ', nrm]
  simp

lemma nrm_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) : nrm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (nrm_add_le _ _).trans (by linarith)

lemma nrm_X_pow_mul (n : ℕ) (V : ℝ[X]) : nrm (X ^ n * V) = nrm V := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, nrm_X_mul, ih]

lemma nrm_X_pow (n : ℕ) : nrm (X ^ n : ℝ[X]) = 1 := by
  have := nrm_X_pow_mul n 1
  rw [mul_one] at this; rw [this]; simp [nrm]

lemma nrm_dif_le (V : ℝ[X]) : nrm ((1 - X) * V) ≤ 2 * nrm V := by
  rw [sub_mul, one_mul]; refine (nrm_sub_le _ _).trans ?_; rw [nrm_X_mul]; linarith

lemma nrm_add_X_le (V : ℝ[X]) : nrm ((1 + X) * V) ≤ 2 * nrm V := by
  rw [add_mul, one_mul]; refine (nrm_add_le _ _).trans ?_; rw [nrm_X_mul]; linarith

lemma nrm_of_nonneg {V : ℝ[X]} (h : ∀ i, 0 ≤ V.coeff i) : nrm V = V.eval 1 := by
  rw [nrm, eval_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [abs_of_nonneg (h i)]; simp

/-- A coefficient is the sum of the differences before it. -/
lemma coeff_dif_sum (V : ℝ[X]) (i : ℕ) : ∑ j ∈ range (i + 1), ((1 - X) * V).coeff j = V.coeff i := by
  induction i with
  | zero => simp [sub_mul]
  | succ i ih => rw [sum_range_succ, ih, sub_mul, one_mul, coeff_sub, coeff_X_mul]; ring

/-- A coefficient is at most half the variation. -/
lemma coeff_le (V : ℝ[X]) (i : ℕ) : |V.coeff i| ≤ nrm ((1 - X) * V) / 2 := by
  set N := i + 1 + (((1 - X) * V).natDegree + V.natDegree + 1) with hN
  have h0 : ∑ j ∈ range N, ((1 - X) * V).coeff j = 0 := by
    rw [show N = (i + 1 + (((1 - X) * V).natDegree + V.natDegree)) + 1 by omega, coeff_dif_sum]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have h1 := coeff_dif_sum V i
  have h2 : ∑ j ∈ range N, ((1 - X) * V).coeff j = ∑ j ∈ range (i + 1), ((1 - X) * V).coeff j +
      ∑ j ∈ Ico (i + 1) N, ((1 - X) * V).coeff j := (sum_range_add_sum_Ico _ (by omega)).symm
  have h3 : nrm ((1 - X) * V) = ∑ j ∈ range (i + 1), |((1 - X) * V).coeff j| +
      ∑ j ∈ Ico (i + 1) N, |((1 - X) * V).coeff j| := by
    rw [nrm_eq (N := N) (by omega)]; exact (sum_range_add_sum_Ico _ (by omega)).symm
  have h4 := abs_sum_le_sum_abs (fun j => ((1 - X) * V).coeff j) (range (i + 1))
  have h5 := abs_sum_le_sum_abs (fun j => ((1 - X) * V).coeff j) (Ico (i + 1) N)
  have h6 : ∑ j ∈ Ico (i + 1) N, ((1 - X) * V).coeff j = -V.coeff i := by linarith
  rw [h1] at h4; rw [h6, abs_neg] at h5
  linarith

/-- The rows `1 ≤ i ≤ k`. -/
structure IsRow (k : ℕ) (V : ℝ[X]) : Prop where
  zero : V.coeff 0 = 0
  deg : V.natDegree ≤ k

lemma IsRow.nrm_le {k : ℕ} {V : ℝ[X]} (h : IsRow k V) : nrm V ≤ k * (nrm ((1 - X) * V) / 2) := by
  rw [nrm_eq (Nat.lt_succ_of_le h.deg), sum_range_succ', h.zero, abs_zero, add_zero]
  refine (sum_le_card_nsmul _ _ _ fun i _ => coeff_le V _).trans ?_
  rw [card_range, nsmul_eq_mul]

lemma IsRow.eq_zero {V : ℝ[X]} (h : IsRow 0 V) : V = 0 := by
  rw [eq_C_of_natDegree_le_zero h.deg, h.zero, C_0]

lemma isRow_zero (k : ℕ) : IsRow k 0 := ⟨by simp, by simp⟩

lemma IsRow.mono {k k' : ℕ} {V : ℝ[X]} (h : IsRow k V) (hk : k ≤ k') : IsRow k' V := ⟨h.zero, h.deg.trans hk⟩

lemma IsRow.add {k : ℕ} {V W : ℝ[X]} (h : IsRow k V) (h' : IsRow k W) : IsRow k (V + W) :=
  ⟨by rw [coeff_add, h.zero, h'.zero, add_zero], natDegree_add_le_of_degree_le h.deg h'.deg⟩

lemma IsRow.C_mul {k : ℕ} {V : ℝ[X]} (h : IsRow k V) (r : ℝ) : IsRow k (C r * V) :=
  ⟨by rw [coeff_C_mul, h.zero, mul_zero], (natDegree_C_mul_le _ _).trans h.deg⟩

lemma IsRow.sub {k : ℕ} {V W : ℝ[X]} (h : IsRow k V) (h' : IsRow k W) : IsRow k (V - W) :=
  ⟨by rw [coeff_sub, h.zero, h'.zero, sub_zero], (natDegree_sub_le _ _).trans (max_le h.deg h'.deg)⟩

lemma IsRow.X_mul {k : ℕ} {V : ℝ[X]} (h : IsRow k V) : IsRow (k + 1) (X * V) :=
  ⟨by simp, natDegree_mul_le.trans (by rw [natDegree_X]; have := h.deg; omega)⟩

lemma IsRow.sum {ι : Type*} {k : ℕ} (s : Finset ι) (f : ι → ℝ[X]) (h : ∀ i ∈ s, IsRow k (f i)) :
    IsRow k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRow_zero k
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma one_sub_X_ne : (1 - X : ℝ[X]) ≠ 0 := by
  intro h
  have := congrArg (fun P => P.coeff 0) h
  simp at this

/-- The antiderivative of a row with the sum zero. -/
lemma IsRow.anti {k : ℕ} {V : ℝ[X]} (h : IsRow (k + 1) V) (h1 : V.eval 1 = 0) :
    ∃ U, IsRow k U ∧ (1 - X) * U = V := by
  obtain ⟨W, hW⟩ := (dvd_iff_isRoot (p := V) (a := 1)).2 h1
  refine ⟨-W, ?_, ?_⟩
  · have e : V = (X - C 1) * W := hW
    refine ⟨?_, ?_⟩
    · have := h.zero
      rw [e, sub_mul, coeff_sub, C_1, one_mul] at this
      simp at this; simp [this]
    · by_cases h0 : W = 0
      · simp [h0]
      · have h2 := h.deg
        rw [e, natDegree_mul (X_sub_C_ne_zero 1) h0, natDegree_X_sub_C] at h2
        rw [natDegree_neg]; omega
  · rw [hW, C_1]; ring

end SquareRootGrowth.Diam.First
