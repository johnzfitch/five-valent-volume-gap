/-
Helper for `StarkSpectrum`: the monic polynomials of a Jacobi matrix, and those of the Stark matrix.

* `monoPoly s`: `P 0 = 1`, `P 1 = X`, `P (i + 2) = X P (i + 1) - s (i + 1) P i`.
* `contiguity`: the polynomials of `H(n, m)` at `x` are combinations of three neighbouring ones of
  `H(n, m + 1)` at `x ± 1`. In the angular momentum picture this is the action of the two lowering
  operators `J₋⁽¹⁾`, `J₋⁽²⁾`; here it is an identity for real `n`, `m`.
* `starkPoly_node`: the node polynomial of the Stark matrix vanishes at the `N` nodes.
* `starkPoly_end`: at the nodes the last polynomial is `± const / D_t`.
-/
import VolumeGap.FourValent
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace VolumeGap

open Finset Polynomial

/-- The monic polynomials of a zero-diagonal Jacobi matrix with the squared links `s 1, s 2, …`. -/
noncomputable def monoPoly (s : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | i + 2 => X * monoPoly s (i + 1) - C (s (i + 1)) * monoPoly s i

@[simp] lemma monoPoly_zero (s : ℕ → ℝ) : monoPoly s 0 = 1 := by rw [monoPoly]

@[simp] lemma monoPoly_one (s : ℕ → ℝ) : monoPoly s 1 = X := by rw [monoPoly]

lemma monoPoly_add_two (s : ℕ → ℝ) (i : ℕ) :
    monoPoly s (i + 2) = X * monoPoly s (i + 1) - C (s (i + 1)) * monoPoly s i := by rw [monoPoly]

lemma eval_monoPoly_add_two (s : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    (monoPoly s (i + 2)).eval x
      = x * (monoPoly s (i + 1)).eval x - s (i + 1) * (monoPoly s i).eval x := by
  simp [monoPoly_add_two]

lemma monoPoly_monic_natDegree (s : ℕ → ℝ) (i : ℕ) :
    (monoPoly s i).Monic ∧ (monoPoly s i).natDegree = i := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp [monic_X]
  | more i h0 h1 =>
    have hm : (X * monoPoly s (i + 1)).Monic := monic_X.mul h1.1
    have hd : (X * monoPoly s (i + 1)).natDegree = i + 2 := by
      rw [monic_X.natDegree_mul h1.1, h1.2, natDegree_X]; ring
    have hlt : (C (s (i + 1)) * monoPoly s i).natDegree < (X * monoPoly s (i + 1)).natDegree := by
      have := natDegree_C_mul_le (s (i + 1)) (monoPoly s i)
      omega
    rw [monoPoly_add_two]
    exact ⟨hm.sub_of_left (degree_lt_degree hlt),
      by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hd]⟩

lemma monoPoly_comp_neg (s : ℕ → ℝ) (i : ℕ) :
    (monoPoly s i).comp (-X) = (-1) ^ i * monoPoly s i := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more i h0 h1 =>
    rw [monoPoly_add_two, sub_comp, mul_comp, mul_comp, h0, h1, X_comp, C_comp]
    ring

/-- The abstract contiguity relation. -/
lemma contiguity_aux {f s s' : ℕ → ℝ} {m e : ℝ} (he : e ^ 2 = 1)
    (hs : ∀ j, 1 ≤ j → s j = f j * (j * (2 * m + j)))
    (hs' : ∀ j, 1 ≤ j → s' j = f (j + 1) * (j * (2 * m + 2 + j)))
    (hf : ∀ j : ℕ, 1 ≤ j → (2 * (m + j) + 3) * f (j + 1) - (2 * (m + j) - 1) * f j = -1)
    (x : ℝ) (i : ℕ) :
    (monoPoly s (i + 2)).eval x = (monoPoly s' (i + 2)).eval (x + e)
      - e * (i + 2) * (monoPoly s' (i + 1)).eval (x + e)
      - (i + 2) * (i + 1) * f (i + 2) * (monoPoly s' i).eval (x + e) := by
  induction i using Nat.twoStepInduction with
  | zero =>
    have h1 := hf 1 le_rfl
    simp only [eval_monoPoly_add_two, hs 1 le_rfl, hs' 1 le_rfl, monoPoly_zero, monoPoly_one,
      eval_X, eval_one, zero_add, Nat.reduceAdd]
    push_cast at h1 ⊢
    linear_combination h1 + he
  | one =>
    have h1 := hf 1 le_rfl
    have h2 := hf 2 (by norm_num)
    have r2 := eval_monoPoly_add_two s x 0
    have r3 := eval_monoPoly_add_two s x 1
    have r2' := eval_monoPoly_add_two s' (x + e) 0
    have r3' := eval_monoPoly_add_two s' (x + e) 1
    simp only [hs 1 le_rfl, hs' 1 le_rfl, hs 2 (by norm_num), hs' 2 (by norm_num), monoPoly_zero,
      monoPoly_one, eval_X, eval_one, zero_add, Nat.reduceAdd] at r2 r3 r2' r3' ⊢
    rw [r3, r3', r2, r2']
    push_cast at h1 h2 ⊢
    linear_combination x * h1 + 2 * (x + e) * h2 + (3 * x + 2 * e) * he
  | more i h0 h1 =>
    have k := hf (i + 3) (by omega)
    have r := eval_monoPoly_add_two s x (i + 2)
    have r3 := eval_monoPoly_add_two s' (x + e) (i + 2)
    have r2 := eval_monoPoly_add_two s' (x + e) (i + 1)
    have r1 := eval_monoPoly_add_two s' (x + e) i
    rw [hs _ (by omega)] at r
    rw [hs' _ (by omega)] at r3 r2 r1
    simp only [add_assoc, Nat.reduceAdd] at *
    rw [r, h0, h1]
    push_cast at *
    generalize eval (x + e) (monoPoly s' (i + 4)) = q4 at *
    generalize eval (x + e) (monoPoly s' (i + 3)) = q3 at *
    generalize eval (x + e) (monoPoly s' (i + 2)) = q2 at *
    generalize eval (x + e) (monoPoly s' (i + 1)) = q1 at *
    generalize eval (x + e) (monoPoly s' i) = q0 at *
    linear_combination (-1 : ℝ) * r3 + e * (i + 3) * r2 + (i + 3) * (i + 2) * f (i + 3) * r1
      + (i + 3) * q2 * k + (i + 3) * q2 * he

/-- The squared links of `H(n, m)`. -/
noncomputable def starkS (n m : ℝ) (i : ℕ) : ℝ := starkSq n m (m + i)

/-- The factor shared by the squared links of `H(n, m)` and `H(n, m + 1)`. -/
noncomputable def starkF (n m : ℝ) (i : ℕ) : ℝ := (n ^ 2 - (m + i) ^ 2) / (4 * (m + i) ^ 2 - 1)

lemma starkS_eq (n m : ℝ) (j : ℕ) : starkS n m j = starkF n m j * (j * (2 * m + j)) := by
  rw [starkS, starkSq, starkF]; ring

lemma starkS_succ_eq (n m : ℝ) (j : ℕ) :
    starkS n (m + 1) j = starkF n m (j + 1) * (j * (2 * m + 2 + j)) := by
  rw [starkS, starkSq, starkF]; push_cast; ring

lemma starkF_rel (n : ℝ) {m : ℝ} (hm : 0 ≤ m) {j : ℕ} (hj : 1 ≤ j) :
    (2 * (m + j) + 3) * starkF n m (j + 1) - (2 * (m + j) - 1) * starkF n m j = -1 := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have a : 2 * (m + j) - 1 ≠ 0 := by linarith
  have b : 2 * (m + j) + 1 ≠ 0 := by linarith
  have c : 2 * (m + j) + 3 ≠ 0 := by linarith
  have e1 : 4 * (m + (j + 1 : ℕ)) ^ 2 - 1 = (2 * (m + j) + 1) * (2 * (m + j) + 3) := by
    push_cast; ring
  have e2 : 4 * (m + j) ^ 2 - 1 = (2 * (m + j) - 1) * (2 * (m + j) + 1) := by ring
  rw [starkF, starkF, e1, e2]
  field_simp
  push_cast
  ring

/-- **Contiguity in `m` at fixed `n`**, for `e = ±1`. -/
theorem contiguity (n : ℝ) {m e : ℝ} (hm : 0 ≤ m) (he : e ^ 2 = 1) (x : ℝ) (i : ℕ) :
    (monoPoly (starkS n m) (i + 2)).eval x = (monoPoly (starkS n (m + 1)) (i + 2)).eval (x + e)
      - e * (i + 2) * (monoPoly (starkS n (m + 1)) (i + 1)).eval (x + e)
      - (i + 2) * (i + 1) * starkF n m (i + 2) * (monoPoly (starkS n (m + 1)) i).eval (x + e) :=
  contiguity_aux he (fun j _ => starkS_eq n m j) (fun j _ => starkS_succ_eq n m j)
    (fun _ hj => starkF_rel n hm hj) x i

/-- One step of the node polynomial. -/
lemma starkPoly_step {N : ℕ} {m e y : ℝ} (hm : 0 ≤ m) (he : e ^ 2 = 1) (hN : 1 ≤ N)
    (hy : (monoPoly (starkS (m + 1 + N) (m + 1)) N).eval (y + e) = 0) :
    (monoPoly (starkS (m + (N + 1 : ℕ)) m) (N + 1)).eval y = 0 ∧
    (2 * m + N + 1) * (monoPoly (starkS (m + (N + 1 : ℕ)) m) N).eval y =
      -N * (e * (2 * m + N + 1) + (y + e)) *
        (monoPoly (starkS (m + 1 + N) (m + 1)) (N - 1)).eval (y + e) := by
  have hn : m + (N + 1 : ℕ) = m + 1 + N := by push_cast; ring
  rw [hn]
  obtain ⟨i, rfl⟩ : ∃ i, N = i + 1 := ⟨N - 1, by omega⟩
  constructor
  · have hz : starkF (m + 1 + (i + 1 : ℕ)) m (i + 2) = 0 := by
      rw [starkF]; push_cast; ring
    rw [contiguity _ hm he, eval_monoPoly_add_two, starkS_succ_eq, hz, hy]
    ring
  · rcases i with _ | i
    · simp only [zero_add, monoPoly_one, eval_X, Nat.sub_self, monoPoly_zero, eval_one] at hy ⊢
      push_cast
      linear_combination (2 * m + 3) * hy
    · have r := eval_monoPoly_add_two (starkS (m + 1 + (i + 1 + 1 : ℕ)) (m + 1)) (y + e) i
      rw [starkS_succ_eq] at r
      have h := contiguity (m + 1 + (i + 1 + 1 : ℕ)) hm he y i
      simp only [add_assoc, Nat.reduceAdd] at *
      rw [hy] at r h
      rw [h]
      have h3 : i + 2 - 1 = i + 1 := by omega
      rw [h3]
      push_cast at *
      linear_combination -(i + 2 : ℝ) * r

/-- The eigenvalue `2v = 2k - (N - 1)`; it is `starkNode` of `StarkSpectrum`. -/
noncomputable def nodeAux (N k : ℕ) : ℝ := 2 * (k : ℝ) - ((N : ℝ) - 1)

/-- Each node of `H(n, m)` comes from a node of `H(n, m + 1)` by a shift by `±1`. -/
lemma nodeAux_step {N k : ℕ} (hN : 1 ≤ N) (hk : k < N + 1) :
    (k < N ∧ nodeAux (N + 1) k + 1 = nodeAux N k) ∨
      (k = N ∧ nodeAux (N + 1) k + -1 = nodeAux N (N - 1)) := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
  · exact Or.inl ⟨h, by simp only [nodeAux]; push_cast; ring⟩
  · refine Or.inr ⟨h, ?_⟩
    simp only [nodeAux, h]
    push_cast [Nat.cast_sub hN]
    ring

/-- The node polynomial of the Stark matrix vanishes at the nodes. -/
theorem starkPoly_node {N k : ℕ} (hk : k < N) {m : ℝ} (hm : 0 ≤ m) :
    (monoPoly (starkS (m + N) m) N).eval (nodeAux N k) = 0 := by
  induction N generalizing k m with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · obtain rfl : k = 0 := by omega
      simp [nodeAux]
    · rcases nodeAux_step hN hk with ⟨h, e⟩ | ⟨-, e⟩
      · exact (starkPoly_step (e := 1) hm (by norm_num) hN
          (by rw [e]; exact ih h (by linarith))).1
      · exact (starkPoly_step (e := -1) hm (by norm_num) hN
          (by rw [e]; exact ih (by omega) (by linarith))).1

/-- `D_t`; it is `starkDt` of `StarkSpectrum`. -/
noncomputable def dtAux (N : ℕ) (m : ℝ) (k : ℕ) : ℝ :=
  Real.Gamma (m + 1 + k) * Real.Gamma (m + N - k)

/-- At the nodes the last polynomial is `± const / D_t`. -/
theorem starkPoly_end {N : ℕ} (hN : 1 ≤ N) {m : ℝ} (hm : 0 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ k < N,
      ((monoPoly (starkS (m + N) m) (N - 1)).eval (nodeAux N k) * dtAux N m k) ^ 2 = c := by
  induction N, hN using Nat.le_induction generalizing m with
  | base =>
    refine ⟨(Real.Gamma (m + 1) * Real.Gamma (m + 1)) ^ 2,
      by have := Real.Gamma_pos_of_pos (by linarith : 0 < m + 1); positivity, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simp [dtAux]
  | succ N hN ih =>
    obtain ⟨c, hc, h⟩ := ih (m := m + 1) (by linarith)
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hp : 0 < 2 * m + N + 1 := by linarith
    refine ⟨(2 * N / (2 * m + N + 1)) ^ 2 * c, by positivity, fun k hk => ?_⟩
    rw [Nat.add_sub_cancel]
    rcases nodeAux_step hN hk with ⟨hk', e⟩ | ⟨rfl, e⟩
    · have st := (starkPoly_step (e := 1) hm (by norm_num) hN
        (by rw [e]; exact starkPoly_node hk' (by linarith))).2
      have hd : dtAux N (m + 1) k = (m + 1 + k) * dtAux (N + 1) m k := by
        rw [dtAux, dtAux, show m + 1 + 1 + (k : ℝ) = m + 1 + k + 1 by ring,
          Real.Gamma_add_one (by positivity)]
        push_cast
        rw [show m + 1 + (N : ℝ) - k = m + (N + 1) - k by ring]
        ring
      rw [← h k hk', ← mul_pow, hd, ← neg_sq]
      congr 1
      rw [e] at st
      field_simp
      have e2 : nodeAux N k = 2 * k - (N - 1) := rfl
      rw [e2] at st ⊢
      linear_combination -dtAux (N + 1) m k * st
    · have st := (starkPoly_step (e := -1) hm (by norm_num) hN
        (by rw [e]; exact starkPoly_node (by omega : k - 1 < k) (by linarith))).2
      have hd : dtAux k (m + 1) (k - 1) = (m + 1) * dtAux (k + 1) m k := by
        rw [dtAux, dtAux]
        push_cast [Nat.cast_sub hN]
        rw [show m + 1 + (k : ℝ) - (k - 1) = m + 1 + 1 by ring,
          show m + ((k : ℝ) + 1) - k = m + 1 by ring,
          show m + 1 + 1 + ((k : ℝ) - 1) = m + 1 + k by ring,
          Real.Gamma_add_one (by positivity)]
        ring
      rw [← h (k - 1) (by omega), ← mul_pow, hd]
      congr 1
      rw [e] at st
      field_simp
      have e2 : nodeAux k (k - 1) = 2 * (k - 1) - (k - 1) := by
        rw [nodeAux]; push_cast [Nat.cast_sub hN]; ring
      rw [e2] at st ⊢
      linear_combination dtAux (k + 1) m k * st

end VolumeGap
