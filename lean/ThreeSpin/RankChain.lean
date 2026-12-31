/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 2, "The two spectra": the second
chain `Y`, which is `2 J_x` in the spin `A = a/2`.

Interface:
* `spinLink a j = √(j (a + 1 - j))`, the link between the sites `j - 1` and `j` of the chain with the
  sites `0, …, a` (`g = -A - M + j`);
* `NodeChain a y`: the chain with the links `y` on `a + 1` sites has nonzero links and an orthonormal
  complete eigenbasis with the eigenvalues `starkNode (a + 1) k = 2k - a`;
* `nodeChain_spin`, `nodeChain_stark`: the limit chain and the finite second chain are such chains;
* `spin_hasEigenvalue_iff`: the spectrum is `-a, -a + 2, …, a`;
* `spin_eigenbasis`: the eigenbasis with the squared end entries `binom(a, k) / 2^a` and the entries as
  polynomials of degree `j` in `v`, relative to the end `j = 0`.
-/
import VolumeGap.StarkSpectrum

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap Polynomial Filter Topology

/-- The link `y_g` of the limit chain at `g = -A - M + j`. -/
noncomputable def spinLink (a j : ℕ) : ℝ := √((j : ℝ) * ((a : ℝ) + 1 - j))

/-- A chain with `a + 1` sites, nonzero links and the nodes `-a, -a + 2, …, a`. -/
def NodeChain (a : ℕ) (y : ℕ → ℝ) : Prop :=
  (∀ j, 1 ≤ j → j < a + 1 → y j ≠ 0) ∧ ∃ χ : Fin (a + 1) → Fin (a + 1) → ℝ,
    (∀ k, jacobi (a + 1) y *ᵥ χ k = starkNode (a + 1) k • χ k) ∧
    (∀ k l, χ k ⬝ᵥ χ l = if k = l then 1 else 0) ∧
    ∀ i j, ∑ k, χ k i * χ k j = if i = j then 1 else 0

lemma starkNode_rev {N k : ℕ} (hk : k < N) : starkNode N (N - 1 - k) = -starkNode N k := by
  have : ((N - 1 - k : ℕ) : ℝ) = N - 1 - k := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  unfold starkNode; rw [this]; ring

lemma nodeChain_stark (a : ℕ) {n : ℝ} (hn : 0 ≤ n) : NodeChain a (starkLink (a + 1) n) :=
  ⟨starkLink_ne_zero hn, stark_exists_orthonormal (a + 1) hn⟩

lemma spinLink_sq_pos {a j : ℕ} (h1 : 1 ≤ j) (hj : j < a + 1) : 0 < (j : ℝ) * ((a : ℝ) + 1 - j) := by
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have h2 : (j : ℝ) + 1 ≤ a + 1 := by exact_mod_cast hj
  exact mul_pos (by linarith) (by linarith)

lemma spinLink_pos {a j : ℕ} (h1 : 1 ≤ j) (hj : j < a + 1) : 0 < spinLink a j :=
  Real.sqrt_pos.2 (spinLink_sq_pos h1 hj)

/-- The squared links of the Stark chain converge to those of `2 J_x` for `m → ∞`. -/
lemma tendsto_starkS (N j : ℕ) : Tendsto (fun m : ℕ => starkS ((m : ℝ) + N) m j) atTop
    (𝓝 ((j : ℝ) * ((N : ℝ) - j))) := by
  have h0 : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have h1 : Tendsto (fun t : ℝ => ((N : ℝ) - j) * (2 + (N + j) * t) * (j * (2 + j * t)) /
      (4 * (1 + j * t) ^ 2 - t ^ 2)) (𝓝 0) (𝓝 ((j : ℝ) * ((N : ℝ) - j))) := by
    have hc : ContinuousAt (fun t : ℝ => ((N : ℝ) - j) * (2 + (N + j) * t) * (j * (2 + j * t)) /
        (4 * (1 + j * t) ^ 2 - t ^ 2)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    have := hc.tendsto
    convert this using 2
    norm_num; ring
  refine (h1.comp h0).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  simp only [Function.comp, starkS, starkSq]
  have e1 : 4 * ((m : ℝ) + j) ^ 2 - 1 ≠ 0 := by nlinarith
  have e2 : 4 * (1 + (j : ℝ) * (m : ℝ)⁻¹) ^ 2 - ((m : ℝ)⁻¹) ^ 2 =
      (4 * ((m : ℝ) + j) ^ 2 - 1) / m ^ 2 := by field_simp
  rw [e2]
  field_simp
  ring

lemma tendsto_monoPoly {s : ℕ → ℕ → ℝ} {t : ℕ → ℝ} (h : ∀ j, Tendsto (fun m => s m j) atTop (𝓝 (t j)))
    (x : ℝ) (i : ℕ) :
    Tendsto (fun m => (monoPoly (s m) i).eval x) atTop (𝓝 ((monoPoly t i).eval x)) := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more i h0 h1 =>
    simp_rw [eval_monoPoly_add_two]
    exact (tendsto_const_nhds.mul h1).sub ((h (i + 1)).mul h0)

lemma spinPoly_node {a k : ℕ} (hk : k < a + 1) :
    (monoPoly (fun j => spinLink a j ^ 2) (a + 1)).eval (starkNode (a + 1) k) = 0 := by
  rw [monoPoly_congr (s' := fun j => (j : ℝ) * (((a + 1 : ℕ) : ℝ) - j)) _ fun j h1 hj => by
    rw [spinLink, Real.sq_sqrt (spinLink_sq_pos h1 hj).le]; push_cast; ring]
  refine tendsto_nhds_unique (tendsto_monoPoly (tendsto_starkS (a + 1)) (starkNode (a + 1) k) (a + 1)) ?_
  exact tendsto_const_nhds.congr fun m => (starkPoly_node hk (Nat.cast_nonneg m)).symm

/-- **The chain `Y`** is a chain with the nodes `-a, …, a`. -/
theorem nodeChain_spin (a : ℕ) : NodeChain a (spinLink a) := by
  have hc : ∀ j, 1 ≤ j → j < a + 1 → spinLink a j ≠ 0 := fun j h1 hj => (spinLink_pos h1 hj).ne'
  exact ⟨hc, exists_orthonormal_of_distinct (jacobi_isHermitian _ _) (starkNode_injective _) fun k =>
    jacobi_exists_eigenvector (by omega) hc (spinPoly_node k.2)⟩

/-- The spectrum of `2 J_x` in the spin `a/2`. -/
theorem spin_hasEigenvalue_iff (a : ℕ) {μ : ℝ} :
    HasEigenvalue (toLin' (jacobi (a + 1) (spinLink a))) μ ↔ ∃ k < a + 1, μ = starkNode (a + 1) k := by
  obtain ⟨hc, ψ, h1, -, h3⟩ := nodeChain_spin a
  constructor
  · intro h
    obtain ⟨k, hk⟩ := eigenvalue_mem_of_complete (jacobi_isHermitian _ _) h1 h3 h
    exact ⟨k, k.2, hk⟩
  · rintro ⟨k, hk, rfl⟩
    exact hasEigenvalue_iff_mulVec.2 (jacobi_exists_eigenvector (by omega) hc (spinPoly_node hk))

/-- The orthonormal eigenbasis of `2 J_x`, with the binomial weights at the end `j = 0`. -/
theorem spin_eigenbasis (a : ℕ) : ∃ χ : Fin (a + 1) → Fin (a + 1) → ℝ,
    (∀ k, jacobi (a + 1) (spinLink a) *ᵥ χ k = starkNode (a + 1) k • χ k) ∧
    (∀ k l, χ k ⬝ᵥ χ l = if k = l then 1 else 0) ∧
    (∀ i j, ∑ k, χ k i * χ k j = if i = j then 1 else 0) ∧
    (∀ k, χ k 0 ^ 2 = (Nat.choose a k : ℝ) / 2 ^ a) ∧
    ∃ p : ℕ → ℝ[X], (∀ i, (p i).natDegree = i ∧ (p i).comp (-X) = (-1) ^ i * p i) ∧
      ∀ k (i : Fin (a + 1)), χ k i = χ k 0 * (p i).eval (starkNode (a + 1) k / 2) := by
  obtain ⟨hc, χ, h1, h2, h3⟩ := nodeChain_spin a
  refine ⟨χ, h1, h2, h3, ?_, ?_⟩
  swap
  · obtain ⟨p, hp, h⟩ := jacobi_exists_polynomials (by omega : 1 ≤ a + 1) hc
    exact ⟨p, hp, fun k i => h _ _ (h1 k) i⟩
  set G := linkProd (spinLink a) a with hG
  have hG0 : 0 < G := prod_pos fun j hj => spinLink_pos (by omega) (by have := mem_range.1 hj; omega)
  have hrev : jacobi (a + 1) (fun j => spinLink a (a + 1 - j)) = jacobi (a + 1) (spinLink a) :=
    jacobi_congr fun k hk hk' => by
      unfold spinLink
      rw [Nat.cast_sub (by omega)]; push_cast; ring_nf
  have hend : ∀ k, χ k (Fin.last a) ^ 2 = χ k 0 ^ 2 := fun k => by
    have e1 : χ k (Fin.last a) * G = χ k 0 * _ :=
      jacobi_eigenvector_entry (by omega) (h1 k) (Fin.last a)
    have hr := jacobi_reverse (h1 k)
    rw [hrev] at hr
    have e2 := jacobi_eigenvector_entry (by omega) hr (Fin.last a)
    have e2' : χ k 0 * G = χ k (Fin.last a) *
        (monoPoly (fun j => spinLink a j ^ 2) a).eval (starkNode (a + 1) k) := by
      rw [Fin.rev_last, show (⟨0, by omega⟩ : Fin (a + 1)).rev = Fin.last a from Fin.rev_zero a] at e2
      exact e2
    rw [Fin.val_last] at e1
    refine mul_right_cancel₀ hG0.ne' ?_
    linear_combination χ k (Fin.last a) * e1 - χ k 0 * e2'
  have hw : ∀ k : Fin (a + 1), χ k 0 ^ 2 = G / (2 ^ a * a.factorial) * Nat.choose a k := fun k => by
    have e1 : χ k 0 * χ k (Fin.last a) * _ = G := jacobi_end_product (by omega) h1 h3 k
    have e2 := prod_starkNode_sq k
    have e3 : (Nat.choose a k : ℝ) * starkDq (a + 1) k = a.factorial := by
      unfold starkDq
      rw [Nat.add_sub_cancel, ← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 k.2)
    have e4 := starkDq_pos (a + 1) k
    have hf : (0 : ℝ) < a.factorial := by positivity
    rw [Nat.add_sub_cancel] at e2
    have e5 : (χ k 0 ^ 2 * (2 ^ a * starkDq (a + 1) k)) ^ 2 = G ^ 2 := by
      have h4 : (4 : ℝ) ^ a = (2 ^ a) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4] at e2
      rw [← e1]
      linear_combination (-(χ k 0 ^ 2) ^ 2) * e2 -
        χ k 0 ^ 2 * (∏ l ∈ univ.erase k, (starkNode (a + 1) k - starkNode (a + 1) l)) ^ 2 * hend k
    have e6 := (sq_eq_sq₀ (by positivity) hG0.le).1 e5
    rw [← e3, ← e6]
    have : (Nat.choose a k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 k.2)).ne'
    field_simp
  have hsum : G / (2 ^ a * a.factorial) * 2 ^ a = 1 := by
    have e := h3 0 0
    rw [ite_eq_left rfl] at e
    simp_rw [← sq, hw] at e
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => (Nat.choose a k : ℝ))] at e
    rw [← e]
    congr 1
    exact_mod_cast (Nat.sum_range_choose a).symm
  intro k
  rw [hw, eq_div_of_mul_eq (by positivity) hsum]
  ring

end ThreeSpin
