/-
Helper for `FreeRow`: facts on a single Stark chain.

* `stark_norm`: the norm of the chain with `N` sites is at most `N - 1`.
* `chain_moment`: `⟨i| F(L/2) |0⟩ = 0` for a polynomial `F` of degree less than `i`.
* `monoPoly_eq_prod`, `prod_add_two_mul`: the node polynomial as a product.
* `alternating_sum_eq_zero`: a finite difference of order `d` of a polynomial of lower degree.
* `gammaPair_add`: `D_{t+s}(v) = D_t(v) ∏ ((t + j)² - v²)`.
-/
import VolumeGap.StarkSpectrum
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange

namespace UniformGap.FreeRowAux

open VolumeGap Finset Matrix Polynomial

/-- The action of a chain on a sequence. -/
noncomputable def chainOp (c X : ℕ → ℝ) (i : ℕ) : ℝ :=
  (if i = 0 then 0 else c i * X (i - 1)) + c (i + 1) * X (i + 1)

lemma stark_mulVec {N : ℕ} {m : ℝ} {X : ℕ → ℝ} (hX : ∀ k, N ≤ k → X k = 0) (i : Fin N) :
    (stark N m *ᵥ fun j : Fin N => X j) i = chainOp (starkLink N m) X i := by
  rw [stark_eq_jacobi, jacobi_mulVec_apply _ hX]; rfl

lemma parseval {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : ι → ι → ℝ}
    (hcomp : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0) (x : ι → ℝ) :
    ∑ i, x i ^ 2 = ∑ k, (ψ k ⬝ᵥ x) ^ 2 := by
  have h : ∀ i, x i ^ 2 = ∑ k, (ψ k ⬝ᵥ x) * (ψ k i * x i) := fun i => by
    rw [sq]; nth_rw 1 [expand_of_complete hcomp x i]
    rw [sum_mul]; exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl fun i _ => h i, sum_comm]
  exact sum_congr rfl fun k _ => by rw [← mul_sum, sq]; rfl

/-- The norm of a chain with `N` sites is at most `N - 1`. -/
theorem stark_norm {N : ℕ} {m : ℝ} (hm : 0 ≤ m) {X : ℕ → ℝ} (hX : ∀ k, N ≤ k → X k = 0) :
    ∑ i ∈ range N, chainOp (starkLink N m) X i ^ 2 ≤ ((N : ℝ) - 1) ^ 2 * ∑ i ∈ range N, X i ^ 2 := by
  obtain ⟨ψ, h1, -, h3⟩ := stark_exists_orthonormal N hm
  rw [← Fin.sum_univ_eq_sum_range (fun i => chainOp (starkLink N m) X i ^ 2),
    ← Fin.sum_univ_eq_sum_range (fun i => X i ^ 2)]
  simp_rw [← stark_mulVec (m := m) hX]
  rw [parseval h3, parseval h3 (fun i : Fin N => X i), mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hH : (stark N m).IsHermitian := jacobi_isHermitian _ _
  rw [dotProduct_mulVec_symm hH, h1,
    smul_dotProduct, smul_eq_mul, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hk : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  unfold starkNode
  nlinarith

/-- `⟨i| F(L/2) |0⟩ = 0` for `deg F < i`. -/
theorem chain_moment {N : ℕ} (hN : 1 ≤ N) {m : ℝ} {ψ : Fin N → Fin N → ℝ}
    (h1 : ∀ k, stark N m *ᵥ ψ k = starkNode N k • ψ k)
    (h3 : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0) (F : ℝ[X]) (i : Fin N)
    (hF : F.natDegree < i) :
    ∑ k, ψ k ⟨0, hN⟩ * ψ k i * F.eval (starkNode N k / 2) = 0 := by
  have key : ∀ r : ℕ, ∀ i : Fin N, r < i →
      ∑ k, ψ k ⟨0, hN⟩ * ψ k i * (starkNode N k / 2) ^ r = 0 := by
    intro r
    induction r with
    | zero =>
      intro i hi
      simp only [pow_zero, mul_one]
      rw [h3, ite_eq_right (fun h => by rw [← h] at hi; simp at hi)]
    | succ r ih =>
      intro i hi
      have hs : ∀ k : Fin N, starkNode N k * ψ k i = ∑ j, stark N m i j * ψ k j := fun k =>
        (congrFun (h1 k) i).symm
      calc _ = ∑ k : Fin N, ∑ j, 1 / 2 * stark N m i j * (ψ k ⟨0, hN⟩ * ψ k j * (starkNode N k / 2) ^ r) := by
            refine sum_congr rfl fun k _ => ?_
            rw [pow_succ]
            calc _ = 1 / 2 * (ψ k ⟨0, hN⟩ * (starkNode N k / 2) ^ r) * (starkNode N k * ψ k i) := by ring
              _ = _ := by rw [hs, mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = 0 := by
            rw [sum_comm]
            refine sum_eq_zero fun j _ => ?_
            rw [← mul_sum]
            by_cases hj : r < j
            · rw [ih j hj, mul_zero]
            · have : stark N m i j = 0 := by
                unfold stark jacobi
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              rw [this]; ring
  simp_rw [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun r hr => ?_
  have := key r i (by have := mem_range.1 hr; omega)
  calc _ = F.coeff r * ∑ k, ψ k ⟨0, hN⟩ * ψ k i * (starkNode N k / 2) ^ r := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [this, mul_zero]

/-- The node polynomial is the product over the nodes. -/
theorem monoPoly_eq_prod (N : ℕ) {m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    (monoPoly (starkS (m + N) m) N).eval x = ∏ k ∈ range N, (x - starkNode N k) := by
  have h : monoPoly (starkS (m + N) m) N = ∏ k ∈ range N, (X - C (starkNode N k)) := by
    obtain ⟨hmon, hdeg⟩ := monoPoly_monic_natDegree (starkS (m + N) m) N
    have hmon' : (∏ k ∈ range N, (X - C (starkNode N k))).Monic :=
      monic_prod_of_monic _ _ fun k _ => monic_X_sub_C _
    have hdeg' : (∏ k ∈ range N, (X - C (starkNode N k))).natDegree = N := by
      rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C _]; simp
    refine Polynomial.eq_of_degree_le_of_eval_index_eq (s := range N) (v := starkNode N) ?_ ?_ ?_ ?_ ?_
    · intro k _ l _ h
      simp only [starkNode] at h
      exact_mod_cast (by linarith : (k : ℝ) = l)
    · rw [degree_eq_natDegree hmon.ne_zero, hdeg, card_range]
    · rw [degree_eq_natDegree hmon.ne_zero, hdeg, degree_eq_natDegree hmon'.ne_zero, hdeg']
    · rw [hmon.leadingCoeff, hmon'.leadingCoeff]
    · intro k hk
      rw [show (monoPoly (starkS (m + N) m) N).eval (starkNode N k) = 0 from
        starkPoly_node (mem_range.1 hk) hm, eval_prod]
      exact (prod_eq_zero hk (by simp)).symm
  rw [h, eval_prod]; simp

/-- The product over the nodes. -/
noncomputable def nodeProd (N : ℕ) (x : ℝ) : ℝ := ∏ k ∈ range N, (x - starkNode N k)

lemma nodeProd_add_two (N : ℕ) (x : ℝ) :
    nodeProd (N + 2) x = nodeProd N x * (x ^ 2 - ((N : ℝ) + 1) ^ 2) := by
  unfold nodeProd
  rw [prod_range_succ, prod_range_succ']
  have : ∀ k, starkNode (N + 2) (k + 1) = starkNode N k := fun k => by
    unfold starkNode; push_cast; ring
  simp_rw [this]
  unfold starkNode; push_cast; ring

lemma nodeProd_add (N r : ℕ) (x : ℝ) :
    nodeProd (N + 2 * r) x = nodeProd N x * ∏ j ∈ range r, (x ^ 2 - ((N : ℝ) + 2 * j + 1) ^ 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show N + 2 * (r + 1) = N + 2 * r + 2 by ring, nodeProd_add_two, ih, prod_range_succ]
    push_cast; ring

/-- One step of the node product. -/
lemma nodeProd_shift (N : ℕ) (x : ℝ) :
    nodeProd N (x - 2) * (x + N - 1) = nodeProd N x * (x - N - 1) := by
  have e : ∀ k, x - 2 - starkNode N k = x - starkNode N (k + 1) := fun k => by
    unfold starkNode; push_cast; ring
  have h1 : nodeProd N (x - 2) * (x - starkNode N 0) = ∏ k ∈ range (N + 1), (x - starkNode N k) := by
    unfold nodeProd; simp_rw [e]; rw [prod_range_succ']
  have h2 : nodeProd N x * (x - starkNode N N) = ∏ k ∈ range (N + 1), (x - starkNode N k) := by
    unfold nodeProd; rw [prod_range_succ]
  have := h1.trans h2.symm
  unfold starkNode at this
  push_cast at this
  linear_combination this

/-- A finite difference of order `d` kills the polynomials of degree less than `d`. -/
theorem alternating_sum_eq_zero {d : ℕ} (F : ℝ[X]) (hF : F.natDegree < d) :
    ∑ l ∈ range (d + 1), (-1) ^ l * (1 / ((l.factorial : ℝ) * ((d - l).factorial : ℝ))) *
      F.eval (l : ℝ) = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hF) 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  have h2 : ∑ l ∈ range (d + 1), (-1) ^ l * (1 / ((l.factorial : ℝ) * ((d - l).factorial : ℝ))) *
      F.eval (l : ℝ) = (-1) ^ d / d.factorial *
        ∑ k ∈ range (d + 1), ((-1 : ℤ) ^ (d - k) * d.choose k) • F.eval (0 + k • (1 : ℝ)) := by
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hl : l ≤ d := by have := mem_range.1 hl; omega
    have e1 : (d.choose l : ℝ) = d.factorial / (l.factorial * (d - l).factorial) :=
      Nat.cast_choose ℝ hl
    have e2 : ((-1 : ℝ)) ^ d * (-1) ^ (d - l) = (-1) ^ l := by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    have hd : (d.factorial : ℝ) ≠ 0 := by positivity
    rw [zsmul_eq_mul, nsmul_eq_mul, mul_one, zero_add, ← e2]
    push_cast
    rw [e1]
    field_simp
  rw [h2, h]; simp

/-- `D_t(v) = Γ(t + 1 + v) Γ(t + 1 - v)`. -/
noncomputable def gammaPair (t v : ℝ) : ℝ := Real.Gamma (t + 1 + v) * Real.Gamma (t + 1 - v)

lemma gammaPair_pos {t v : ℝ} (h1 : -(t + 1) < v) (h2 : v < t + 1) : 0 < gammaPair t v :=
  mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

theorem gammaPair_add {t v : ℝ} (h1 : -(t + 1) < v) (h2 : v < t + 1) (s : ℕ) :
    gammaPair (t + s) v = gammaPair t v * ∏ j ∈ range s, ((t + 1 + j) ^ 2 - v ^ 2) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    rw [prod_range_succ, ← mul_assoc, ← ih]
    unfold gammaPair
    rw [show t + (s + 1 : ℕ) + 1 + v = (t + s + 1 + v) + 1 by push_cast; ring,
      show t + (s + 1 : ℕ) + 1 - v = (t + s + 1 - v) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]
    ring

lemma starkDt_eq (N : ℕ) (m : ℝ) (k : ℕ) :
    starkDt N m k = gammaPair (((N : ℝ) - 1) / 2 + m) (starkNode N k / 2) := by
  unfold starkDt gammaPair starkNode; congr 2 <;> ring

lemma starkDq_eq {N k : ℕ} (hk : k < N) :
    starkDq N k = gammaPair (((N : ℝ) - 1) / 2) (starkNode N k / 2) := by
  unfold starkDq gammaPair starkNode
  rw [← Real.Gamma_nat_eq_factorial, ← Real.Gamma_nat_eq_factorial]
  have : ((N - 1 - k : ℕ) : ℝ) = N - 1 - k := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]; congr 2 <;> ring

end UniformGap.FreeRowAux
