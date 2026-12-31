/-
"The Volume Gap at Five-Valent Vertices", Lemma 3.2 (the Stark spectrum), and "A Uniform Volume Gap
at Equal Weights", Lemma 3.1 (the eigenvalues of a single chain and the end components of its
eigenvectors).

The chain of a pair of spins `0 < q ≤ t` in the second paper is the Stark matrix `H(n, m)` with
`m = t - q` and `N = 2q + 1` sites. Its nodes `v = -q, …, q` are `v = k - (N - 1)/2`,
`k = 0, …, N - 1`, and with `D_s(v) = Γ(s + 1 + v) Γ(s + 1 - v)` one has `D_q(v) = k! (N - 1 - k)!`
and `D_t(v) = Γ(m + 1 + k) Γ(m + N - k)`.
-/
import VolumeGap.FourValent
import VolumeGap.StarkSpectrumJacobi
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace VolumeGap

open Matrix Finset Module.End Polynomial

/-! ### FROZEN definitions and statements -/

/-- The eigenvalue `2v = 2k - (N - 1)` of the Stark matrix with `N` sites, `k = 0, …, N - 1`. -/
noncomputable def starkNode (N : ℕ) (k : ℕ) : ℝ := 2 * (k : ℝ) - ((N : ℝ) - 1)

/-- `D_q(v) = Γ(q + 1 + v) Γ(q + 1 - v)` with `2q = N - 1`, `v = k - q`: it is `k! (N - 1 - k)!`. -/
noncomputable def starkDq (N k : ℕ) : ℝ := (k.factorial : ℝ) * ((N - 1 - k).factorial : ℝ)

/-- `D_t(v) = Γ(t + 1 + v) Γ(t + 1 - v)` with `t = q + m`, `v = k - q`. -/
noncomputable def starkDt (N : ℕ) (m : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (m + 1 + k) * Real.Gamma (m + N - k)

/-! ### The Stark matrix as a Jacobi matrix with known node polynomial -/

/-- The links of the Stark matrix. -/
noncomputable def starkLink (N : ℕ) (m : ℝ) (i : ℕ) : ℝ := √(starkSq (m + N) m (m + i))

lemma stark_eq_jacobi (N : ℕ) (m : ℝ) : stark N m = jacobi N (starkLink N m) := rfl

lemma starkLink_ne_zero {N : ℕ} {m : ℝ} (hm : 0 ≤ m) (j : ℕ) (h1 : 1 ≤ j) (hj : j < N) :
    starkLink N m j ≠ 0 := (Real.sqrt_pos.2 (starkSq_pos hm h1 hj)).ne'

/-- The monic polynomials depend only on the links that they use. -/
lemma monoPoly_congr {s s' : ℕ → ℝ} (i : ℕ) (h : ∀ j, 1 ≤ j → j < i → s j = s' j) :
    monoPoly s i = monoPoly s' i := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more i h0 h1 =>
    rw [monoPoly_add_two, monoPoly_add_two, h (i + 1) (by omega) (by omega),
      h0 fun j a b => h j a (by omega), h1 fun j a b => h j a (by omega)]

lemma monoPoly_starkLink {N : ℕ} {m : ℝ} (hm : 0 ≤ m) {i : ℕ} (hi : i ≤ N) :
    monoPoly (fun j => starkLink N m j ^ 2) i = monoPoly (starkS (m + N) m) i :=
  monoPoly_congr i fun _ h1 hj => Real.sq_sqrt (starkSq_pos hm h1 (by omega)).le

lemma starkNode_injective (N : ℕ) : Function.Injective fun k : Fin N => starkNode N k :=
  fun k l h => by
    simp only [starkNode] at h
    exact Fin.ext (by exact_mod_cast (by linarith : (k : ℝ) = l))

/-- An orthonormal and complete family of eigenvectors for the nodes. -/
lemma stark_exists_orthonormal (N : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    ∃ ψ : Fin N → Fin N → ℝ, (∀ k, stark N m *ᵥ ψ k = starkNode N k • ψ k) ∧
      (∀ k l, ψ k ⬝ᵥ ψ l = if k = l then 1 else 0) ∧
      ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0 :=
  exists_orthonormal_of_distinct (jacobi_isHermitian _ _) (starkNode_injective N) fun k =>
    jacobi_exists_eigenvector (by have := k.2; omega) (starkLink_ne_zero hm)
      (by rw [monoPoly_starkLink hm le_rfl]; exact starkPoly_node k.2 hm)

/-! ### The weights -/

lemma starkDq_pos (N k : ℕ) : 0 < starkDq N k := by unfold starkDq; positivity

lemma starkDt_pos {N k : ℕ} (hk : k < N) {m : ℝ} (hm : 0 ≤ m) : 0 < starkDt N m k := by
  have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
  exact mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by linarith))

/-- The squared derivative of the node polynomial at a node is `4 ^ (N - 1) D_q²`. -/
lemma prod_starkNode_sq {N : ℕ} (k : Fin N) :
    (∏ l ∈ univ.erase k, (starkNode N k - starkNode N l)) ^ 2
      = 4 ^ (N - 1) * starkDq N k ^ 2 := by
  obtain ⟨k, hk⟩ := k
  set g : ℕ → ℝ := fun l => if l = k then 1 else 2 * ((k : ℝ) - l) with hg
  have e : ∏ l ∈ univ.erase (⟨k, hk⟩ : Fin N), (starkNode N k - starkNode N l)
      = ∏ l ∈ range N, g l := by
    rw [← Fin.prod_univ_eq_prod_range g N, ← prod_erase univ (a := (⟨k, hk⟩ : Fin N)) (by simp [hg])]
    refine prod_congr rfl fun l hl => ?_
    have : (l : ℕ) ≠ k := fun h => (mem_erase.1 hl).1 (Fin.ext h)
    simp only [hg, this, ite_false, starkNode]
    ring
  have base : ∏ l ∈ range k, g l = 2 ^ k * (k.factorial : ℝ) := by
    rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect]
    push_cast
    rw [← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have h1 : ((k - 1 - j : ℕ) : ℝ) = k - 1 - j := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    simp only [hg]
    rw [ite_eq_right (by omega), h1]
    ring
  have all : ∀ d, (∏ l ∈ range (k + 1 + d), g l) ^ 2
      = 4 ^ (k + d) * ((k.factorial : ℝ) * (d.factorial : ℝ)) ^ 2 := by
    intro d
    induction d with
    | zero =>
      rw [add_zero, prod_range_succ, base, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      simp only [hg, ite_true, Nat.factorial_zero, Nat.cast_one]
      ring
    | succ d ih =>
      rw [← add_assoc, prod_range_succ, mul_pow, ih, Nat.factorial_succ]
      simp only [hg]
      rw [ite_eq_right (by omega)]
      push_cast
      ring
  obtain ⟨d, rfl⟩ : ∃ d, N = k + 1 + d := ⟨N - (k + 1), by omega⟩
  change (∏ l ∈ univ.erase (⟨k, hk⟩ : Fin _), (starkNode _ k - starkNode _ l)) ^ 2 = _
  rw [e, all, starkDq]
  congr 2
  · omega
  · change _ = (k.factorial : ℝ) * ((k + 1 + d - 1 - k).factorial : ℝ)
    rw [show k + 1 + d - 1 - k = d by omega]

/-! ### The polynomials relative to an end -/

/-- For every chain with nonzero links there are polynomials of degree `i` and parity `i` which
give the entries of all eigenvectors relative to the site `0`. -/
lemma jacobi_exists_polynomials {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℝ}
    (hc : ∀ j, 1 ≤ j → j < N → c j ≠ 0) :
    ∃ p : ℕ → ℝ[X], (∀ i, (p i).natDegree = i ∧ (p i).comp (-X) = (-1) ^ i * p i) ∧
      ∀ (x : Fin N → ℝ) (μ : ℝ), jacobi N c *ᵥ x = μ • x →
        ∀ i : Fin N, x i = x ⟨0, hN⟩ * (p i).eval (μ / 2) := by
  set g : ℕ → ℝ := fun i => if i < N then (linkProd c i)⁻¹ else 1 with hg
  have hg0 : ∀ i, g i ≠ 0 := fun i => by
    simp only [hg]
    split_ifs with h
    · exact inv_ne_zero (linkProd_ne_zero hc h)
    · exact one_ne_zero
  refine ⟨fun i => C (g i) * (monoPoly (fun j => c j ^ 2) i).comp (C 2 * X), fun i => ⟨?_, ?_⟩,
    fun x μ hx i => ?_⟩
  · rw [natDegree_C_mul (hg0 i), natDegree_comp, natDegree_C_mul_X _ two_ne_zero, mul_one,
      (monoPoly_monic_natDegree _ i).2]
  · have h := congrArg (fun q => q.comp (C 2 * X)) (monoPoly_comp_neg (fun j => c j ^ 2) i)
    simp only [comp_assoc, mul_comp, neg_comp, X_comp, pow_comp, one_comp] at h
    simp only [mul_comp, C_comp, comp_assoc, X_comp, mul_neg]
    rw [h]
    ring
  · have h := jacobi_eigenvector_entry hN hx i
    have h0 := linkProd_ne_zero hc i.2
    simp only [eval_mul, eval_C, eval_comp, eval_X, hg, i.2, ite_true]
    rw [mul_div_cancel₀ μ two_ne_zero]
    field_simp
    exact h

/-! ### FROZEN statements -/

/-- **Lemma 3.2 (the Stark spectrum), first claim.** For every real `m ≥ 0` the eigenvalues of
`H(m + N, m)` are `N - 1, N - 3, …, -(N - 1)`. -/
theorem stark_hasEigenvalue_iff (N : ℕ) {m : ℝ} (hm : 0 ≤ m) {μ : ℝ} :
    HasEigenvalue (toLin' (stark N m)) μ ↔ ∃ k < N, μ = starkNode N k := by
  constructor
  · intro h
    obtain ⟨ψ, h1, -, h3⟩ := stark_exists_orthonormal N hm
    obtain ⟨k, hk⟩ := eigenvalue_mem_of_complete (jacobi_isHermitian _ _) h1 h3 h
    exact ⟨k, k.2, hk⟩
  · rintro ⟨k, hk, rfl⟩
    exact hasEigenvalue_iff_mulVec.2 (jacobi_exists_eigenvector (by omega) (starkLink_ne_zero hm)
      (by rw [monoPoly_starkLink hm le_rfl]; exact starkPoly_node hk hm))

/-- **Lemma 3.2, second claim.** The smallest nonzero eigenvalue modulus is `1` for even `N ≥ 2`
and `2` for odd `N ≥ 3`. -/
theorem qmin_stark {N : ℕ} (hN : 2 ≤ N) {m : ℝ} (hm : 0 ≤ m) :
    qmin (stark N m) = if Even N then 1 else 2 := by
  have h0 : stark N m ≠ 0 := jacobi_ne_zero hN (starkLink_ne_zero hm 1 le_rfl hN)
  have hH : (stark N m).IsHermitian := jacobi_isHermitian _ _
  have hint : ∀ k : ℕ, starkNode N k = ((2 * (k : ℤ) - (N - 1) : ℤ) : ℝ) := fun k => by
    rw [starkNode]; push_cast; ring
  split_ifs with hE
  · obtain ⟨r, hr⟩ := hE
    refine le_antisymm ?_ ((gapAtLeast_iff_le_qmin h0 hH).1 fun μ hμ hμ0 => ?_)
    · have e : starkNode N r = 1 := by rw [starkNode, hr]; push_cast; ring
      have := qmin_le_abs ((stark_hasEigenvalue_iff N hm).2 ⟨r, by omega, rfl⟩)
        (by rw [e]; exact one_ne_zero)
      rwa [e, abs_one] at this
    · obtain ⟨k, -, rfl⟩ := (stark_hasEigenvalue_iff N hm).1 hμ
      rw [hint] at hμ0 ⊢
      exact_mod_cast Int.one_le_abs (by exact_mod_cast hμ0)
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hE
    refine le_antisymm ?_ ((gapAtLeast_iff_le_qmin h0 hH).1 fun μ hμ hμ0 => ?_)
    · have e : starkNode N (r + 1) = 2 := by rw [starkNode, hr]; push_cast; ring
      have := qmin_le_abs ((stark_hasEigenvalue_iff N hm).2 ⟨r + 1, by omega, rfl⟩)
        (by rw [e]; exact two_ne_zero)
      rwa [e, abs_two] at this
    · obtain ⟨k, -, rfl⟩ := (stark_hasEigenvalue_iff N hm).1 hμ
      have e : starkNode N k = 2 * (((k : ℤ) - r : ℤ) : ℝ) := by
        rw [starkNode, hr]; push_cast; ring
      rw [e] at hμ0 ⊢
      have h1 : (1 : ℝ) ≤ |(((k : ℤ) - r : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (by exact_mod_cast right_ne_zero_of_mul hμ0)
      rw [abs_mul, abs_two]
      linarith

/-- **Lemma 3.1 of the uniform paper.** There is an orthonormal basis `ψ 0, …, ψ (N - 1)` of
eigenvectors with the eigenvalues `2v`; the squared entries at the bottom label are proportional to
`D_t(v) / D_q(v)`, those at the top label to `1 / (D_q(v) D_t(v))`, with factors that do not depend
on `v`; and relative to either end the entry at the distance `i` is a polynomial in `v` of degree
`i` and of the parity of `i`, the same for all `v`. -/
theorem stark_eigenbasis {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 ≤ m) :
    ∃ ψ : Fin N → Fin N → ℝ,
      (∀ k, stark N m *ᵥ ψ k = starkNode N k • ψ k) ∧
      (∀ k l, ψ k ⬝ᵥ ψ l = if k = l then 1 else 0) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ k, ψ k ⟨0, hN⟩ ^ 2 = c * (starkDt N m k / starkDq N k)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ k, ψ k ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ ^ 2 =
        c * (1 / (starkDq N k * starkDt N m k))) ∧
      (∃ p : ℕ → ℝ[X], (∀ i, (p i).natDegree = i ∧ (p i).comp (-X) = (-1) ^ i * p i) ∧
        ∀ k (i : Fin N), ψ k i = ψ k ⟨0, hN⟩ * (p i).eval (starkNode N k / 2)) ∧
      (∃ p : ℕ → ℝ[X], (∀ i, (p i).natDegree = i ∧ (p i).comp (-X) = (-1) ^ i * p i) ∧
        ∀ k (i : Fin N), ψ k i =
          ψ k ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ * (p (N - 1 - i)).eval (starkNode N k / 2)) := by
  obtain ⟨ψ, h1, h2, h3⟩ := stark_exists_orthonormal N hm
  have hc := starkLink_ne_zero (N := N) hm
  have hG : linkProd (starkLink N m) (N - 1) ≠ 0 := linkProd_ne_zero hc (by omega)
  obtain ⟨c₁, hc₁, hend⟩ := starkPoly_end hN hm
  set G := linkProd (starkLink N m) (N - 1) with hGdef
  have hd : 0 < G ^ 4 / (c₁ * 4 ^ (N - 1)) := by positivity
  have hlast : ∀ k, ψ k ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ * G
      = ψ k ⟨0, hN⟩ * (monoPoly (starkS (m + N) m) (N - 1)).eval (starkNode N k) := fun k => by
    rw [← monoPoly_starkLink hm (Nat.sub_le N 1)]
    exact jacobi_eigenvector_entry hN (h1 k) ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩
  have hPsq : ∀ k : Fin N, (monoPoly (starkS (m + N) m) (N - 1)).eval (starkNode N k) ^ 2
      = c₁ / starkDt N m k ^ 2 := fun k => by
    rw [eq_div_iff (pow_ne_zero 2 (starkDt_pos k.2 hm).ne'), ← mul_pow]
    exact hend k k.2
  have hbot : ∀ k, ψ k ⟨0, hN⟩ ^ 2
      = √(G ^ 4 / (c₁ * 4 ^ (N - 1))) * (starkDt N m k / starkDq N k) := fun k => by
    have hDt := starkDt_pos k.2 hm
    have hDq := starkDq_pos N k
    rw [← sq_eq_sq₀ (sq_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hd.le]
    have e1 := jacobi_end_product hN h1 h3 k
    have e2 := prod_starkNode_sq k
    have e3 := hlast k
    have e4 := hPsq k
    change _ = G at e1
    generalize (monoPoly (starkS (m + N) m) (N - 1)).eval (starkNode N k) = P at e3 e4
    generalize ∏ l ∈ univ.erase k, (starkNode N k - starkNode N l) = D at e1 e2
    generalize ψ k ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ = b at e1 e3
    generalize ψ k ⟨0, hN⟩ = a at e1 e3 ⊢
    have e5 : (a ^ 2) ^ 2 * (P ^ 2 * D ^ 2) = G ^ 4 := by
      have : a ^ 2 * P * D = G ^ 2 := by linear_combination G * e1 - a * D * e3
      rw [show G ^ 4 = (G ^ 2) ^ 2 by ring, ← this]; ring
    rw [e4, e2] at e5
    rw [← e5]
    field_simp
  refine ⟨ψ, h1, h2, ⟨_, Real.sqrt_pos.2 hd, hbot⟩,
    ⟨√(G ^ 4 / (c₁ * 4 ^ (N - 1))) * c₁ / G ^ 2, by positivity, fun k => ?_⟩, ?_, ?_⟩
  · have hDt := starkDt_pos k.2 hm
    have hDq := starkDq_pos N k
    have e : ψ k ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ ^ 2 * G ^ 2
        = ψ k ⟨0, hN⟩ ^ 2 * (c₁ / starkDt N m k ^ 2) := by
      rw [← hPsq, ← mul_pow, ← mul_pow, hlast]
    rw [hbot] at e
    rw [eq_div_of_mul_eq (pow_ne_zero 2 hG) e]
    field_simp
  · obtain ⟨p, hp, h⟩ := jacobi_exists_polynomials hN hc
    exact ⟨p, hp, fun k i => h _ _ (h1 k) i⟩
  · obtain ⟨p, hp, h⟩ := jacobi_exists_polynomials hN (c := fun j => starkLink N m (N - j))
      fun j a b => hc (N - j) (by omega) (by omega)
    refine ⟨p, hp, fun k i => ?_⟩
    have := h _ _ (jacobi_reverse (h1 k)) i.rev
    rw [Fin.rev_rev, Fin.val_rev] at this
    rw [this]
    congr 2
    rw [show N - (i + 1) = N - 1 - (i : ℕ) by omega]

end VolumeGap
