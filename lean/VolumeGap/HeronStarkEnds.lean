/-
"The Volume Gap at Five-Valent Vertices", Appendix B: the end weights of the Stark matrix (Lemma B.1)
and the one-sided Stark bound (Lemma 6.6).
-/
import VolumeGap.StarkSpectrum

namespace VolumeGap

open Matrix Finset Module.End

/-! ### The end weights decrease away from the middle -/

lemma starkDt_succ {N k : ℕ} (hk : k + 1 < N) {m : ℝ} (hm : 0 ≤ m) :
    starkDt N m (k + 1) * (m + N - k - 1) = (m + 1 + k) * starkDt N m k := by
  have hN : (k : ℝ) + 1 < N := by exact_mod_cast hk
  have e1 := Real.Gamma_add_one (s := m + 1 + k) (by positivity)
  have e2 := Real.Gamma_add_one (s := m + N - k - 1) (by linarith)
  rw [starkDt, starkDt, Nat.cast_add, Nat.cast_one, show m + 1 + ((k : ℝ) + 1) = m + 1 + k + 1 by ring,
    e1, show m + N - ((k : ℝ) + 1) = m + N - k - 1 by ring,
    show m + N - (k : ℝ) = m + N - k - 1 + 1 by ring, e2]
  ring_nf

lemma starkDq_succ {N k : ℕ} (hk : k + 1 < N) :
    starkDq N (k + 1) * ((N : ℝ) - 1 - k) = (k + 1) * starkDq N k := by
  obtain ⟨d, rfl⟩ : ∃ d, N = k + 2 + d := ⟨N - (k + 2), by omega⟩
  rw [starkDq, starkDq, show k + 2 + d - 1 - (k + 1) = d by omega,
    show k + 2 + d - 1 - k = d + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

lemma starkDt_rev {N k : ℕ} (hk : k < N) (m : ℝ) : starkDt N m (N - 1 - k) = starkDt N m k := by
  rw [starkDt, starkDt, mul_comm, show ((N - 1 - k : ℕ) : ℝ) = N - 1 - k by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring]
  congr 2 <;> ring

lemma starkDq_rev {N k : ℕ} (hk : k < N) : starkDq N (N - 1 - k) = starkDq N k := by
  rw [starkDq, starkDq, mul_comm, show N - 1 - (N - 1 - k) = k by omega]

/-- A sequence that is symmetric and increases up to the middle decreases in the modulus of the
node. -/
lemma le_of_abs_node {N : ℕ} {a : ℕ → ℝ} (hsymm : ∀ k < N, a (N - 1 - k) = a k)
    (hup : ∀ k, 2 * k + 2 ≤ N → a k ≤ a (k + 1)) {k l : ℕ} (hk : k < N) (hl : l < N)
    (h : |starkNode N k| ≤ |starkNode N l|) : a l ≤ a k := by
  have hfold : ∀ k < N, ∃ i, 2 * i + 1 ≤ N ∧ a i = a k ∧ |starkNode N k| = (N : ℝ) - 1 - 2 * i := by
    intro k hk
    by_cases h : 2 * k + 1 ≤ N
    · refine ⟨k, h, rfl, ?_⟩
      have : 2 * (k : ℝ) + 1 ≤ N := by exact_mod_cast h
      rw [starkNode, abs_of_nonpos (by linarith)]; ring
    · refine ⟨N - 1 - k, by omega, hsymm k hk, ?_⟩
      have : (N : ℝ) ≤ 2 * k + 1 := by exact_mod_cast (by omega : N ≤ 2 * k + 1)
      rw [starkNode, abs_of_nonneg (by linarith), show ((N - 1 - k : ℕ) : ℝ) = N - 1 - k by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring]
      ring
  obtain ⟨i, hi, hia, hin⟩ := hfold k hk
  obtain ⟨j, hj, hja, hjn⟩ := hfold l hl
  rw [hin, hjn] at h
  have hji : j ≤ i := by exact_mod_cast (by linarith : (j : ℝ) ≤ i)
  rw [← hia, ← hja]
  induction i, hji using Nat.le_induction with
  | base => exact le_rfl
  | succ i hij ih =>
    have hj' : (j : ℝ) ≤ i := by exact_mod_cast hij
    refine le_trans ?_ (hup i (by omega))
    clear hia hin
    revert ih
    intro _
    clear h
    -- monotone up to `i`
    have mono : ∀ d, 2 * (j + d) + 1 ≤ N → a j ≤ a (j + d) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ihd => intro hd; exact (ihd (by omega)).trans (hup (j + d) (by omega))
    have := mono (i - j) (by omega)
    rwa [show j + (i - j) = i by omega] at this

lemma bottom_up {N : ℕ} {m : ℝ} (hm : 0 ≤ m) (k : ℕ) (hk : 2 * k + 2 ≤ N) :
    starkDt N m k / starkDq N k ≤ starkDt N m (k + 1) / starkDq N (k + 1) := by
  have hN : 2 * (k : ℝ) + 2 ≤ N := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have t0 := starkDt_pos (N := N) (k := k) (by omega) hm
  have t1 := starkDt_pos (N := N) (k := k + 1) (by omega) hm
  have q0 := starkDq_pos N k
  have q1 := starkDq_pos N (k + 1)
  have et := starkDt_succ (N := N) (k := k) (by omega) hm
  have eq := starkDq_succ (N := N) (k := k) (by omega)
  rw [div_le_div_iff₀ q0 q1]
  have p1 : 0 < m + N - k - 1 := by linarith
  have p2 : 0 < (N : ℝ) - 1 - k := by linarith
  refine le_of_mul_le_mul_right ?_ (mul_pos p1 p2)
  rw [show starkDt N m k * starkDq N (k + 1) * ((m + N - k - 1) * (N - 1 - k)) =
      starkDt N m k * (m + N - k - 1) * (starkDq N (k + 1) * (N - 1 - k)) by ring, eq,
    show starkDt N m (k + 1) * starkDq N k * ((m + N - k - 1) * (N - 1 - k)) =
      starkDt N m (k + 1) * (m + N - k - 1) * starkDq N k * (N - 1 - k) by ring, et]
  have : (m + N - k - 1) * ((k : ℝ) + 1) ≤ (m + 1 + k) * (N - 1 - k) := by nlinarith
  calc _ = starkDt N m k * starkDq N k * ((m + N - k - 1) * ((k : ℝ) + 1)) := by ring
    _ ≤ starkDt N m k * starkDq N k * ((m + 1 + k) * (N - 1 - k)) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

lemma top_up {N : ℕ} {m : ℝ} (hm : 0 ≤ m) (k : ℕ) (hk : 2 * k + 2 ≤ N) :
    1 / (starkDq N k * starkDt N m k) ≤ 1 / (starkDq N (k + 1) * starkDt N m (k + 1)) := by
  have hN : 2 * (k : ℝ) + 2 ≤ N := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have t0 := starkDt_pos (N := N) (k := k) (by omega) hm
  have t1 := starkDt_pos (N := N) (k := k + 1) (by omega) hm
  have q0 := starkDq_pos N k
  have q1 := starkDq_pos N (k + 1)
  have et := starkDt_succ (N := N) (k := k) (by omega) hm
  have eq := starkDq_succ (N := N) (k := k) (by omega)
  refine one_div_le_one_div_of_le (mul_pos q1 t1) ?_
  have p1 : 0 < m + N - k - 1 := by linarith
  have p2 : 0 < (N : ℝ) - 1 - k := by linarith
  refine le_of_mul_le_mul_right ?_ (mul_pos p1 p2)
  rw [show starkDq N (k + 1) * starkDt N m (k + 1) * ((m + N - k - 1) * (N - 1 - k)) =
      starkDt N m (k + 1) * (m + N - k - 1) * (starkDq N (k + 1) * (N - 1 - k)) by ring, eq, et]
  have : (m + 1 + k) * ((k : ℝ) + 1) ≤ (m + N - k - 1) * (N - 1 - k) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) p1.le
  calc _ = starkDt N m k * starkDq N k * ((m + 1 + k) * ((k : ℝ) + 1)) := by ring
    _ ≤ starkDt N m k * starkDq N k * ((m + N - k - 1) * (N - 1 - k)) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- **Lemma B.1**, as it is used: a complete orthonormal eigenbasis of the Stark matrix whose two end
weights are positive and decrease in the modulus of the eigenvalue. -/
theorem stark_basis {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 ≤ m) :
    ∃ ψ : Fin N → Fin N → ℝ,
      (∀ k, stark N m *ᵥ ψ k = starkNode N k • ψ k) ∧
      (∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0) ∧
      (∀ k, 0 < ψ k ⟨0, hN⟩ ^ 2 ∧ 0 < ψ k ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ ^ 2) ∧
      ∀ k l : Fin N, |starkNode N k| ≤ |starkNode N l| →
        ψ l ⟨0, hN⟩ ^ 2 ≤ ψ k ⟨0, hN⟩ ^ 2 ∧
        ψ l ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ ^ 2 ≤ ψ k ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ ^ 2 := by
  obtain ⟨ψ, h1, h2, ⟨c, hc, hbot⟩, ⟨c', hc', htop⟩, -, -⟩ := stark_eigenbasis hN hm
  refine ⟨ψ, h1, fun i j => ?_, fun k => ?_, fun k l hkl => ?_⟩
  · have e : (Matrix.of ψ) * (Matrix.of ψ)ᵀ = 1 := by
      ext k l
      rw [Matrix.mul_apply, Matrix.one_apply, ← h2 k l]
      rfl
    have e0 : (Matrix.of ψ)ᵀ * (Matrix.of ψ) = 1 := mul_eq_one_comm.1 e
    have e' := congrFun (congrFun e0 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at e'
    exact e'
  · have t := starkDt_pos k.2 hm
    have q := starkDq_pos N k
    rw [hbot, htop]
    constructor <;> positivity
  · rw [hbot, hbot, htop, htop]
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ hc.le
      exact le_of_abs_node (a := fun k => starkDt N m k / starkDq N k)
        (fun k hk => by rw [starkDt_rev hk, starkDq_rev hk]) (bottom_up hm) k.2 l.2 hkl
    · refine mul_le_mul_of_nonneg_left ?_ hc'.le
      exact le_of_abs_node (a := fun k => 1 / (starkDq N k * starkDt N m k))
        (fun k hk => by rw [starkDt_rev hk, starkDq_rev hk]) (top_up hm) k.2 l.2 hkl

/-! ### Parseval -/

section Parseval

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {μ : ι → ℝ} {ψ : ι → ι → ℝ}

lemma parseval_of_complete (hcomp : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0)
    (x : ι → ℝ) : x ⬝ᵥ x = ∑ k, (ψ k ⬝ᵥ x) ^ 2 := by
  have : ∀ i, x i * x i = ∑ k, (ψ k ⬝ᵥ x) * (ψ k i * x i) := fun i => by
    nth_rewrite 1 [expand_of_complete hcomp x i]
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by ring
  rw [dotProduct, sum_congr rfl fun i _ => this i, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, sq]
  rfl

omit [DecidableEq ι] in
lemma coeff_mulVec (hM : M.IsHermitian) (hψ : ∀ k, M *ᵥ ψ k = μ k • ψ k) (x : ι → ℝ) (k : ι) :
    ψ k ⬝ᵥ (M *ᵥ x) = μ k * (ψ k ⬝ᵥ x) := by
  rw [dotProduct_mulVec_symm hM, hψ, smul_dotProduct, smul_eq_mul]

lemma parseval_shift (hM : M.IsHermitian) (hψ : ∀ k, M *ᵥ ψ k = μ k • ψ k)
    (hcomp : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0) (σ : ℝ) (x : ι → ℝ) :
    (M *ᵥ x + σ • x) ⬝ᵥ (M *ᵥ x + σ • x) = ∑ k, ((μ k + σ) * (ψ k ⬝ᵥ x)) ^ 2 := by
  rw [parseval_of_complete hcomp]
  refine sum_congr rfl fun k _ => ?_
  rw [dotProduct_add, coeff_mulVec hM hψ, dotProduct_smul, smul_eq_mul]
  ring

end Parseval

/-! ### The one-sided bound -/

/-- A quadratic form with one negative eigenvalue on the vectors orthogonal to `v`. -/
lemma form_nonneg_of_perp {ι : Type*} [Fintype ι] [DecidableEq ι] {q v c : ι → ℝ} (k₀ : ι)
    (h0 : q k₀ = -1) (hq : ∀ k, k ≠ k₀ → 0 < q k) (hv0 : 0 < v k₀ ^ 2)
    (hv : ∀ k, v k ^ 2 ≤ v k₀ ^ 2) (hsum : ∑ k, 1 / q k ≤ 0) (hc : ∑ k, c k * v k = 0) :
    0 ≤ ∑ k, q k * c k ^ 2 := by
  rw [← add_sum_erase _ _ (mem_univ k₀)] at hsum hc ⊢
  rw [h0] at hsum ⊢
  have hq' : ∀ k ∈ univ.erase k₀, 0 < q k := fun k hk => hq k (ne_of_mem_erase hk)
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ.erase k₀) (r := fun k => c k * v k)
    (f := fun k => q k * c k ^ 2) (g := fun k => v k ^ 2 / q k)
    (fun k hk => mul_nonneg (hq' k hk).le (sq_nonneg _))
    (fun k hk => div_nonneg (sq_nonneg _) (hq' k hk).le)
    (fun k hk => by have := (hq' k hk).ne'; exact le_of_eq (by field_simp))
  have hE : 0 ≤ ∑ k ∈ univ.erase k₀, q k * c k ^ 2 :=
    sum_nonneg fun k hk => mul_nonneg (hq' k hk).le (sq_nonneg _)
  have hB : ∑ k ∈ univ.erase k₀, v k ^ 2 / q k ≤ v k₀ ^ 2 := by
    calc _ ≤ ∑ k ∈ univ.erase k₀, v k₀ ^ 2 * (1 / q k) := sum_le_sum fun k hk => by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (hv k) (hq' k hk).le
      _ = v k₀ ^ 2 * ∑ k ∈ univ.erase k₀, 1 / q k := by rw [mul_sum]
      _ ≤ v k₀ ^ 2 * 1 := mul_le_mul_of_nonneg_left (by norm_num at hsum ⊢; linarith) hv0.le
      _ = _ := mul_one _
  have h2 : (c k₀ * v k₀) ^ 2 ≤ (∑ k ∈ univ.erase k₀, q k * c k ^ 2) * v k₀ ^ 2 := by
    rw [show c k₀ * v k₀ = -∑ k ∈ univ.erase k₀, c k * v k by linarith, neg_sq]
    exact cs.trans (mul_le_mul_of_nonneg_left hB hE)
  rw [mul_pow] at h2
  have := le_of_mul_le_mul_right h2 hv0
  linarith

lemma telescope_two (a : ℝ) (N : ℕ) (h : ∀ k ≤ N, a + 2 * (k : ℝ) ≠ 0) :
    ∑ k ∈ range N, 1 / ((a + 2 * (k : ℝ)) * (a + 2 * k + 2)) = 1 / 2 * (1 / a - 1 / (a + 2 * N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih fun k hk => h k (by omega)]
    have h1 := h N (by omega)
    have h2 := h (N + 1) le_rfl
    have h0 := h 0 (by omega)
    push_cast at h1 h2 h0 ⊢
    rw [mul_zero, add_zero] at h0
    rw [show a + 2 * ((N : ℝ) + 1) = a + 2 * N + 2 by ring] at h2 ⊢
    field_simp
    ring

/-- **Lemma 6.6** in the coordinates of the eigenbasis. -/
theorem one_sided_aux {N : ℕ} (hN : 0 < N) (hE : Even N) {m : ℝ} (hm : 0 ≤ m) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {x : Fin N → ℝ}
    (h0 : x ⟨0, hN⟩ = 0 ∨ x ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ = 0) :
    x ⬝ᵥ x ≤ (stark N m *ᵥ x + σ • x) ⬝ᵥ (stark N m *ᵥ x + σ • x) := by
  obtain ⟨ψ, h1, h2, hpos, hmono⟩ := stark_basis hN hm
  have hM : (stark N m).IsHermitian := jacobi_isHermitian _ _
  rw [parseval_shift hM h1 h2, parseval_of_complete h2, ← sub_nonneg, ← sum_sub_distrib]
  obtain ⟨r, hr⟩ := hE
  have hNr : (N : ℝ) = 2 * r := by rw [hr]; push_cast; ring
  -- the node `-σ`
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin N, starkNode N k₀ = -σ := by
    rcases hσ with rfl | rfl
    · refine ⟨⟨r - 1, by omega⟩, ?_⟩
      rw [starkNode, hNr]; push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
    · refine ⟨⟨r, by omega⟩, ?_⟩
      rw [starkNode, hNr]; push_cast; ring
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  -- nodes are odd integers
  have hodd : ∀ k : Fin N, ∃ z : ℤ, starkNode N k = 2 * z + 1 := fun k =>
    ⟨(k : ℤ) - r, by rw [starkNode, hNr]; push_cast; ring⟩
  have hge1 : ∀ k : Fin N, 1 ≤ |starkNode N k| := fun k => by
    obtain ⟨z, hz⟩ := hodd k
    rw [hz, show (2 * (z : ℝ) + 1) = ((2 * z + 1 : ℤ) : ℝ) by push_cast; ring]
    exact_mod_cast Int.one_le_abs (by omega)
  have hmid : ∀ k : Fin N, |starkNode N k₀| ≤ |starkNode N k| := fun k => by
    rw [hk₀, abs_neg, hσa]; exact hge1 k
  have hqpos : ∀ k : Fin N, k ≠ k₀ → 0 < (starkNode N k + σ) ^ 2 - 1 := fun k hk => by
    obtain ⟨z, hz⟩ := hodd k
    have hne : starkNode N k ≠ -σ := fun h => hk (starkNode_injective N (h.trans hk₀.symm))
    rcases hσ with rfl | rfl
    · have hz1 : z ≠ -1 := fun h => hne (by rw [hz, h]; norm_num)
      rw [hz, show (2 * (z : ℝ) + 1 + 1) ^ 2 - 1 = ((4 * (z + 1) ^ 2 - 1 : ℤ) : ℝ) by push_cast; ring]
      have : 0 < (z + 1) ^ 2 := by have : z + 1 ≠ 0 := (by omega); positivity
      exact_mod_cast (by omega : 0 < 4 * (z + 1) ^ 2 - 1)
    · have hz1 : z ≠ 0 := fun h => hne (by rw [hz, h]; norm_num)
      rw [hz, show (2 * (z : ℝ) + 1 + -1) ^ 2 - 1 = ((4 * z ^ 2 - 1 : ℤ) : ℝ) by push_cast; ring]
      have : 0 < z ^ 2 := by positivity
      exact_mod_cast (by omega : 0 < 4 * z ^ 2 - 1)
  have hsum : ∑ k : Fin N, 1 / ((starkNode N k + σ) ^ 2 - 1) ≤ 0 := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have hne : ∀ (e : ℤ) (k : ℕ), (2 * (e : ℝ) + 1) + 2 * k ≠ 0 := fun e k h => by
      have : (2 * e + 1 + 2 * k : ℤ) = 0 := by exact_mod_cast h
      omega
    rcases hσ with rfl | rfl
    · have t := telescope_two (2 * ((-r : ℤ) : ℝ) + 1) N fun k _ => hne _ _
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => 1 / ((starkNode N k + 1) ^ 2 - 1)) N,
        sum_congr rfl fun k _ => show 1 / ((starkNode N k + 1) ^ 2 - 1) = 1 /
          ((2 * ((-r : ℤ) : ℝ) + 1 + 2 * (k : ℝ)) * (2 * ((-r : ℤ) : ℝ) + 1 + 2 * k + 2)) by
          rw [starkNode, hNr]; push_cast; congr 1; ring, t, hNr]
      push_cast
      have a1 : 1 / (2 * -(r : ℝ) + 1) ≤ 0 := one_div_nonpos.2 (by linarith)
      have a2 : 0 ≤ 1 / (2 * -(r : ℝ) + 1 + 2 * (2 * r)) := one_div_nonneg.2 (by linarith)
      linarith
    · have t := telescope_two (2 * ((-r - 1 : ℤ) : ℝ) + 1) N fun k _ => hne _ _
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => 1 / ((starkNode N k + -1) ^ 2 - 1)) N,
        sum_congr rfl fun k _ => show 1 / ((starkNode N k + -1) ^ 2 - 1) = 1 /
          ((2 * ((-r - 1 : ℤ) : ℝ) + 1 + 2 * (k : ℝ)) * (2 * ((-r - 1 : ℤ) : ℝ) + 1 + 2 * k + 2)) by
          rw [starkNode, hNr]; push_cast; congr 1; ring, t, hNr]
      push_cast
      have a1 : 1 / (2 * (-(r : ℝ) - 1) + 1) ≤ 0 := one_div_nonpos.2 (by linarith)
      have a2 : 0 ≤ 1 / (2 * (-(r : ℝ) - 1) + 1 + 2 * (2 * r)) := one_div_nonneg.2 (by linarith)
      linarith
  have hq0 : (starkNode N k₀ + σ) ^ 2 - 1 = -1 := by rw [hk₀]; ring
  have goal : ∀ e : Fin N, x e = 0 → 0 < ψ k₀ e ^ 2 → (∀ k, ψ k e ^ 2 ≤ ψ k₀ e ^ 2) →
      0 ≤ ∑ k : Fin N, (((starkNode N k + σ) * (ψ k ⬝ᵥ x)) ^ 2 - (ψ k ⬝ᵥ x) ^ 2) := fun e he p1 p2 => by
    have := form_nonneg_of_perp (q := fun k : Fin N => (starkNode N k + σ) ^ 2 - 1) (v := fun k => ψ k e)
      (c := fun k => ψ k ⬝ᵥ x) k₀ hq0 hqpos p1 p2 hsum (by rw [← expand_of_complete h2 x e, he])
    refine this.trans_eq (sum_congr rfl fun k _ => ?_)
    ring
  rcases h0 with h | h
  · exact goal _ h (hpos k₀).1 fun k => (hmono k₀ k (hmid k)).1
  · exact goal _ h (hpos k₀).2 fun k => (hmono k₀ k (hmid k)).2

end VolumeGap
