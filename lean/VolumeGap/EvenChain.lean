/-
"The Volume Gap at Five-Valent Vertices": Lemma 5.1 (even chains) in full, and the invariance of
the spectrum under a renumbering of the sites.

A chain with `2K` sites and nonzero odd links is invertible (`injective_jacobi_even` in
`Basic.lean`). Here the inverse of its bidiagonal block is written down: `chainE c i j` is the
paper's `E_{ij}`, with the indices counted from `0`. From it follow the two bounds
`1 / ‖E‖_F ≤ q_min ≤ 1 / E_{ij}`.
-/
import VolumeGap.Basic

namespace VolumeGap

open Matrix Finset Module.End

/-! ### Renumbering the sites -/

section Reindex

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A renumbering of the sites does not change the eigenvalues. -/
theorem hasEigenvalue_submatrix (e : κ ≃ ι) (M : Matrix ι ι ℝ) {μ : ℝ} :
    HasEigenvalue (toLin' (M.submatrix e e)) μ ↔ HasEigenvalue (toLin' M) μ := by
  rw [hasEigenvalue_iff_mulVec, hasEigenvalue_iff_mulVec]
  have h : ∀ (x : ι → ℝ) (k : κ), (M.submatrix e e *ᵥ fun j => x (e j)) k = (M *ᵥ x) (e k) :=
    fun x k => e.sum_comp fun j => M (e k) j * x j
  constructor
  · rintro ⟨x, hx0, hx⟩
    refine ⟨fun i => x (e.symm i), fun h0 => hx0 ?_, ?_⟩
    · funext k
      simpa using congrFun h0 (e k)
    · funext i
      have := h (fun i => x (e.symm i)) (e.symm i)
      simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at this
      rw [← this, hx]
      rfl
  · rintro ⟨x, hx0, hx⟩
    refine ⟨fun k => x (e k), fun h0 => hx0 ?_, ?_⟩
    · funext i
      simpa using congrFun h0 (e.symm i)
    · funext k
      rw [h, hx]
      rfl

/-- A renumbering of the sites does not change the moduli of the nonzero eigenvalues. -/
theorem nonzeroModuli_submatrix (e : κ ≃ ι) (M : Matrix ι ι ℝ) :
    nonzeroModuli (M.submatrix e e) = nonzeroModuli M := by
  unfold nonzeroModuli
  simp only [hasEigenvalue_submatrix]

/-- A renumbering of the sites does not change `q_min`. -/
theorem qmin_submatrix (e : κ ≃ ι) (M : Matrix ι ι ℝ) : qmin (M.submatrix e e) = qmin M := by
  rw [qmin, nonzeroModuli_submatrix, qmin]

/-- A renumbering of the sites does not change the gap. -/
theorem gapAtLeast_submatrix (e : κ ≃ ι) (M : Matrix ι ι ℝ) {g : ℝ} :
    GapAtLeast (M.submatrix e e) g ↔ GapAtLeast M g := by
  unfold GapAtLeast
  simp only [hasEigenvalue_submatrix]

end Reindex

/-! ### The inverse of the bidiagonal block -/

/-- `E_{ij}` of Lemma 5.1, with the indices counted from `0`: for `j ≤ i` it is
`(1 / c_{2j+1}) ∏_{l = j+1}^{i} c_{2l} / c_{2l+1}`, and it is `0` for `i < j`. The paper's
`E_{ij}` is `chainE c (i - 1) (j - 1)`. -/
noncomputable def chainE (c : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j ≤ i then (c (2 * j + 1))⁻¹ * ∏ l ∈ Ioc j i, c (2 * l) / c (2 * l + 1) else 0

lemma chainE_self (c : ℕ → ℝ) (j : ℕ) : chainE c j j = (c (2 * j + 1))⁻¹ := by simp [chainE]

lemma chainE_of_lt (c : ℕ → ℝ) {i j : ℕ} (h : i < j) : chainE c i j = 0 :=
  ite_eq_right (not_le.2 h)

lemma chainE_succ (c : ℕ → ℝ) {i j : ℕ} (h : j ≤ i) :
    chainE c (i + 1) j = chainE c i j * (c (2 * (i + 1)) / c (2 * (i + 1) + 1)) := by
  rw [chainE, chainE, ite_eq_left h, ite_eq_left (h.trans i.le_succ),
    ← Finset.insert_Ioc_right_eq_Ioc_add_one h, prod_insert (by simp)]
  ring

lemma chainE_pos {c : ℕ → ℝ} {K : ℕ} (hc : ∀ k, 1 ≤ k → k < 2 * K → 0 < c k) {i j : ℕ}
    (hij : j ≤ i) (hi : i < K) : 0 < chainE c i j := by
  rw [chainE, ite_eq_left hij]
  refine mul_pos (inv_pos.2 (hc _ (by omega) (by omega))) (prod_pos fun l hl => ?_)
  rw [mem_Ioc] at hl
  exact div_pos (hc _ (by omega) (by omega)) (hc _ (by omega) (by omega))

/-- Forward substitution: if `z 0 = 0` and `r i = c_{2i} z_i + c_{2i+1} z_{i+1}` for `i < K`, then
`z_{i+1} = ∑_{j ≤ i} (-1)^{i+j} E_{ij} r_j`. This says `(B⁻¹)_{ij} = (-1)^{i-j} E_{ij}`. -/
theorem chain_forward {c z r : ℕ → ℝ} {K : ℕ} (hc : ∀ i < K, c (2 * i + 1) ≠ 0) (hz : z 0 = 0)
    (hr : ∀ i < K, r i = c (2 * i) * z i + c (2 * i + 1) * z (i + 1)) :
    ∀ i < K, z (i + 1) = ∑ j ∈ range (i + 1), (-1) ^ (i + j) * chainE c i j * r j := by
  intro i
  induction i with
  | zero =>
    intro h
    have h0 := hc 0 h
    rw [sum_range_one, chainE_self, hr 0 h, hz]
    simp only [mul_zero, zero_add] at h0 ⊢
    field_simp
  | succ i ih =>
    intro h
    have h1 := hc (i + 1) h
    have e : z (i + 1 + 1) = (r (i + 1) - c (2 * (i + 1)) * z (i + 1)) / c (2 * (i + 1) + 1) := by
      rw [hr (i + 1) h]
      field_simp
      ring
    rw [e, ih (by omega), sum_range_succ _ (i + 1), chainE_self, mul_sum, sub_div, sum_div,
      sub_eq_add_neg, add_comm, ← sum_neg_distrib]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      rw [chainE_succ c (by rw [mem_range] at hj; omega)]
      ring
    · rw [show i + 1 + (i + 1) = 2 * (i + 1) by ring, pow_mul]
      ring

/-- The squared Frobenius norm of `E`. -/
noncomputable def chainESq (c : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ i ∈ range K, ∑ j ∈ range K, chainE c i j ^ 2

lemma chainESq_pos {c : ℕ → ℝ} {K : ℕ} (hK : 0 < K) (hc : ∀ k, 1 ≤ k → k < 2 * K → 0 < c k) :
    0 < chainESq c K := by
  have h0 : 0 < chainE c 0 0 := chainE_pos hc le_rfl hK
  refine (pow_pos h0 2).trans_le ?_
  refine (single_le_sum (f := fun j => chainE c 0 j ^ 2) (fun j _ => sq_nonneg _)
    (mem_range.2 hK)).trans ?_
  exact single_le_sum (f := fun i => ∑ j ∈ range K, chainE c i j ^ 2)
    (fun i _ => sum_nonneg fun j _ => sq_nonneg _) (mem_range.2 hK)

/-- **Lemma 5.1, the lower bound.** `1 / ‖E‖_F ≤ |μ|` for every eigenvalue of an even chain. -/
theorem even_chain_gap {c : ℕ → ℝ} {K : ℕ} (hc : ∀ k, 1 ≤ k → k < 2 * K → 0 < c k) :
    GapAtLeast (jacobi (2 * K) c) (1 / √(chainESq c K)) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · intro μ hμ
    obtain ⟨x, hx0, -⟩ := hasEigenvalue_iff_mulVec.1 hμ
    exact absurd (funext fun i : Fin (2 * 0) => absurd i.2 (by omega)) hx0
  have hE := chainESq_pos hK hc
  refine jacobi_gap_of_odd_class (by positivity) fun z hz0 _ => ?_
  rw [show 2 * K / 2 = K by omega, show (2 * K + 1) / 2 = K by omega, sum_range_succ', hz0,
    div_pow, Real.sq_sqrt hE.le, one_pow, div_mul_eq_mul_div, div_le_iff₀ hE, one_mul,
    zero_pow two_ne_zero, add_zero]
  set r : ℕ → ℝ := fun i => c (2 * i) * z i + c (2 * i + 1) * z (i + 1) with hr
  have hfw := chain_forward (r := r) (K := K)
    (fun i hi => (hc (2 * i + 1) (by omega) (by omega)).ne') hz0 fun i _ => rfl
  rw [chainESq, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.1 hi
  have hext : z (i + 1) = ∑ j ∈ range K, ((-1) ^ (i + j) * chainE c i j) * r j := by
    rw [hfw i hi']
    refine sum_subset (range_subset_range.2 hi') fun j _ hj => ?_
    rw [chainE_of_lt c (by simpa using hj), mul_zero, zero_mul]
  rw [hext, mul_comm]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm (i + j) 2, pow_mul]
  simp

/-- An even chain with positive links is not the zero matrix. -/
lemma jacobi_even_ne_zero {c : ℕ → ℝ} {K : ℕ} (hK : 0 < K)
    (hc : ∀ k, 1 ≤ k → k < 2 * K → 0 < c k) : jacobi (2 * K) c ≠ 0 :=
  jacobi_ne_zero (by omega) (hc 1 le_rfl (by omega)).ne'

/-- **Lemma 5.1, the lower bound for `q_min`.** -/
theorem one_div_le_qmin_even_chain {c : ℕ → ℝ} {K : ℕ} (hK : 0 < K)
    (hc : ∀ k, 1 ≤ k → k < 2 * K → 0 < c k) :
    1 / √(chainESq c K) ≤ qmin (jacobi (2 * K) c) :=
  (gapAtLeast_iff_le_qmin (jacobi_even_ne_zero hK hc) (jacobi_isHermitian _ _)).1
    (even_chain_gap hc)

/-- The solution `z` of `B z = r`: `z_{i+1} = ∑_{j ≤ i} (-1)^{i+j} E_{ij} r_j` for `i < K`. -/
noncomputable def chainSol (c r : ℕ → ℝ) (K i : ℕ) : ℝ :=
  if i = 0 ∨ K < i then 0 else ∑ j ∈ range i, (-1) ^ (i - 1 + j) * chainE c (i - 1) j * r j

lemma chainSol_succ (c r : ℕ → ℝ) {K i : ℕ} (hi : i < K) :
    chainSol c r K (i + 1) =
      ∑ j ∈ range (i + 1), (-1) ^ (i + j) * chainE c i j * r j := by
  rw [chainSol, ite_eq_right (by omega), Nat.add_sub_cancel]

/-- `chainSol` solves the bidiagonal system. -/
lemma chainSol_spec {c r : ℕ → ℝ} {K : ℕ} (hc : ∀ i < K, c (2 * i + 1) ≠ 0) :
    ∀ i < K, c (2 * i) * chainSol c r K i + c (2 * i + 1) * chainSol c r K (i + 1) = r i := by
  intro i hi
  have h1 := hc i hi
  rcases i with _ | i
  · rw [chainSol_succ c r hi, sum_range_one, chainE_self, show chainSol c r K 0 = 0 by simp [chainSol]]
    field_simp
    simp
  · have e1 : ∑ j ∈ range (i + 1), (-1) ^ (i + 1 + j) * chainE c (i + 1) j * r j =
        -(c (2 * (i + 1)) / c (2 * (i + 1) + 1)) *
          ∑ j ∈ range (i + 1), (-1) ^ (i + j) * chainE c i j * r j := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [chainE_succ c (by rw [mem_range] at hj; omega)]
      ring
    have e2 : (-1 : ℝ) ^ (i + 1 + (i + 1)) = 1 := by rw [← two_mul, pow_mul]; simp
    rw [chainSol_succ c r hi, chainSol_succ c r (by omega), sum_range_succ _ (i + 1), e1, e2,
      chainE_self]
    field_simp
    ring

/-- **Lemma 5.1, upper bound from a source.** For every `r ≠ 0` on the `K` rows,
`q_min² ‖B⁻¹ r‖² ≤ ‖r‖²`. -/
theorem qmin_sq_mul_chainSol_le {c : ℕ → ℝ} {K : ℕ} (hc : ∀ k, 1 ≤ k → k < 2 * K → 0 < c k)
    (r : ℕ → ℝ) : qmin (jacobi (2 * K) c) ^ 2 * ∑ i ∈ range K, chainSol c r K (i + 1) ^ 2 ≤
      ∑ i ∈ range K, r i ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hodd : ∀ i < K, c (2 * i + 1) ≠ 0 := fun i hi => (hc _ (by omega) (by omega)).ne'
  have hH := jacobi_isHermitian (2 * K) c
  have h0 : chainSol c r K 0 = 0 := by simp [chainSol]
  have hbig : ∀ i, 2 * K < 2 * i → chainSol c r K i = 0 := fun i hi =>
    ite_eq_left (Or.inr (by omega))
  have hinj : Function.Injective (jacobi (2 * K) c).mulVec :=
    injective_jacobi_even (even_two_mul K) fun k hk hk' => (hc k hk'.pos hk).ne'
  have hq := (qmin_pos (jacobi_even_ne_zero hK hc) hH).le
  have := ((gapAtLeast_iff_le_qmin (jacobi_even_ne_zero hK hc) hH).2 le_rfl).le_sum_sq hH hinj hq
    (oddVec (2 * K) (chainSol c r K))
  rw [sum_sq_oddVec _ _ h0, sum_sq_jacobi_oddVec c h0 hbig, show 2 * K / 2 = K by omega,
    show (2 * K + 1) / 2 = K by omega, sum_range_succ', h0, zero_pow two_ne_zero, add_zero] at this
  refine this.trans (le_of_eq (sum_congr rfl fun i hi => ?_))
  rw [chainSol_spec hodd i (mem_range.1 hi)]

/-- **Lemma 5.1, the upper bound.** `q_min ≤ 1 / E_{ij}` for every entry on or below the
diagonal; the paper's `1 / E_{K1}` is the case `i = K - 1`, `j = 0`. -/
theorem qmin_even_chain_le {c : ℕ → ℝ} {K : ℕ} (hc : ∀ k, 1 ≤ k → k < 2 * K → 0 < c k) {i j : ℕ}
    (hij : j ≤ i) (hi : i < K) : qmin (jacobi (2 * K) c) ≤ 1 / chainE c i j := by
  have hE := chainE_pos hc hij hi
  have hq := (qmin_pos (jacobi_even_ne_zero (by omega) hc) (jacobi_isHermitian (2 * K) c)).le
  have h := qmin_sq_mul_chainSol_le hc fun k => if k = j then 1 else 0
  have h1 : ∑ k ∈ range K, (if k = j then (1 : ℝ) else 0) ^ 2 = 1 := by
    simp [ite_pow, show j < K by omega]
  have h2 : chainE c i j ^ 2 ≤
      ∑ k ∈ range K, chainSol c (fun k => if k = j then 1 else 0) K (k + 1) ^ 2 := by
    refine le_trans (le_of_eq ?_) (single_le_sum
      (f := fun k => chainSol c (fun k => if k = j then 1 else 0) K (k + 1) ^ 2)
      (fun k _ => sq_nonneg _) (mem_range.2 hi))
    rw [chainSol_succ c _ hi]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, show j < i + 1 by omega,
      ite_true]
    rw [mul_pow, ← pow_mul, mul_comm (i + j) 2, pow_mul]
    simp
  rw [h1] at h
  rw [le_div_iff₀ hE]
  refine (sq_le_one_iff₀ (mul_nonneg hq hE.le)).1 ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans h

end VolumeGap
