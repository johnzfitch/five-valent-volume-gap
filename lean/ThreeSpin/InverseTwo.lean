/-
Helper for Proposition 5.1 of "The Three-Spin Limit of the Five-Valent Volume Operator" (`m = 2`).

* `extV`: the span of the restrictions of the exterior sites of the first row;
* `pair_split`: the pairing of such a vector with the solution, split at `√W(x) = Q(y) - E(x) - (x² - y²)`;
* `chain_hat`, `vec_parseval`: `Y f` and Parseval in the node basis.
-/
import ThreeSpin.InverseDual
import ThreeSpin.InverseEnergy
import ThreeSpin.InverseHardy

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

section Two

variable {a b m : ℕ} {M : ℤ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ} {c : ℝ}

/-- The span of the restrictions of the exterior sites. -/
noncomputable def extV (hab : a < b) (m : ℕ) (M : ℤ) (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) : Submodule ℝ (Fin (a + 1) → ℝ) where
  carrier := {h | ∃ f : Fin (a + 1) → ℝ, (∀ j : Fin (a + 1),
    ¬(odd' m a M 0 j ∧ ¬Src m a M 0 j) → f j = 0) ∧
    ∀ l, h l = ξ (matchIx hab l) 0 * ∑ j, f j * χ l j}
  add_mem' := by
    rintro h h' ⟨f, h1, h2⟩ ⟨f', h1', h2'⟩
    refine ⟨f + f', fun j hj => by rw [Pi.add_apply, h1 j hj, h1' j hj, add_zero], fun l => ?_⟩
    simp only [Pi.add_apply, add_mul, sum_add_distrib, h2, h2']; ring
  zero_mem' := ⟨0, fun _ _ => rfl, fun l => by simp⟩
  smul_mem' := by
    rintro t h ⟨f, h1, h2⟩
    refine ⟨t • f, fun j hj => by rw [Pi.smul_apply, h1 j hj, smul_zero], fun l => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h2]; ring

lemma row_mem_extV (hab : a < b) (j : Fin (a + 1)) (j1 : odd' m a M 0 j) (j2 : ¬Src m a M 0 j) :
    (fun l => ξ (matchIx hab l) 0 * χ l j) ∈ extV hab m M ξ χ := by
  refine ⟨Pi.single j 1, fun k hk => Pi.single_eq_of_ne (fun h => hk (by rw [h]; exact ⟨j1, j2⟩)) _,
    fun l => ?_⟩
  simp [Pi.single_apply]

lemma cs_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (u v : ι → κ → ℝ) :
    (∑ i, ∑ j, u i j * v i j) ^ 2 ≤ (∑ i, ∑ j, u i j ^ 2) * ∑ i, ∑ j, v i j ^ 2 := by
  have := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × κ)) (fun q => u q.1 q.2) fun q => v q.1 q.2
  simpa only [Fintype.sum_prod_type] using this

lemma hat_apply (r : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (k : Fin (b + 1)) (l : Fin (a + 1)) :
    invHat ξ χ r k l = ∑ i, ∑ j, ξ k i * r i j * χ l j := by
  unfold invHat
  rw [Matrix.mul_apply, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, sum_mul]; rfl

/-- `Y f` in the node basis. -/
lemma chain_hat (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (f : Fin (a + 1) → ℝ) (l : Fin (a + 1)) :
    ∑ j, (jacobi (a + 1) (spinLink a) *ᵥ f) j * χ l j = nd a l * ∑ j, f j * χ l j := by
  have h1 : ∀ k, ∑ j, χ l j * jacobi (a + 1) (spinLink a) j k = nd a l * χ l k := fun k => by
    have := congrFun (congrFun hχ.eig l) k
    rwa [Matrix.mul_apply, diagonal_mul] at this
  calc _ = ∑ j, ∑ k, f k * (χ l j * jacobi (a + 1) (spinLink a) j k) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mulVec, dotProduct, sum_mul]
        exact sum_congr rfl fun k _ => by ring
    _ = ∑ k, f k * (nd a l * χ l k) := by
        rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [← mul_sum, h1]
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring

lemma vec_parseval (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (f : Fin (a + 1) → ℝ) : ∑ l, (∑ j, f j * χ l j) ^ 2 = ∑ j, f j ^ 2 := by
  have h : ∀ i j, ∑ l, χ l i * χ l j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun hχ.right i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  calc _ = ∑ l, ∑ i, ∑ j, f i * f j * (χ l i * χ l j) := by
        refine sum_congr rfl fun l _ => ?_
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    _ = ∑ i, ∑ j, f i * f j * ∑ l, χ l i * χ l j := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [mul_sum]
    _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        simp only [h, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]; ring

/-- **The pairing with the solution**, split in two parts. -/
theorem pair_split (hab : a < b) (hpar : a % 2 = b % 2) (hc : 0 < c)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b 2 (nd b k)) (f : Fin (a + 1) → ℝ)
    (r : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ)
    (hr : ∀ l, invHat ξ χ r (matchIx hab l) l = 0) :
    ∑ j, raySolve hab ξ χ r (fun _ => 0) 0 j * f j =
      ∑ l, (∑ j, f j * χ l j) * ∑ k ∈ univ.erase (matchIx hab l),
        √c * (qq b (nd a l) - (qq b (nd b k) - √(wR b 2 (nd b k)))) / (nd b k + nd a l) *
          invHat ξ χ r k l -
      √c * ∑ l, (∑ j, f j * χ l j) *
        ∑ k : Fin (b + 1), (nd b k - nd a l) * invHat ξ χ r k l := by
  have e1 : ∑ j, raySolve hab ξ χ r (fun _ => 0) 0 j * f j = ∑ l, (∑ j, f j * χ l j) *
      ∑ k ∈ univ.erase (matchIx hab l), ξ k 0 * (invHat ξ χ r k l / (nd b k + nd a l)) := by
    unfold raySolve
    simp_rw [solve_apply, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun j _ => by ring
  rw [e1, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_left_comm, ← mul_sub]
  congr 1
  rw [← sum_erase_add _ (fun k : Fin (b + 1) => (nd b k - nd a l) * invHat ξ χ r k l) (mem_univ (matchIx hab l)),
    hr l, mul_zero, add_zero, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hd : nd b k + nd a l ≠ 0 := fun h => by
    have h4 := nd_sub_sq_ge (b := b) fun h' : (k : ℕ) = matchIx hab l =>
      (mem_erase.1 hk).1 (Fin.ext h')
    rw [nd_matchIx hab hpar, sub_neg_eq_add, h] at h4; norm_num at h4
  have hx : ξ k 0 = √c * √(wR b 2 (nd b k)) := by
    rw [← Real.sqrt_mul hc.le, ← (h0 k).2, Real.sqrt_sq (h0 k).1.le]
  rw [hx]
  have : qq b (nd a l) - (qq b (nd b k) - √(wR b 2 (nd b k))) =
      √(wR b 2 (nd b k)) + (nd b k - nd a l) * (nd b k + nd a l) := by unfold qq; ring
  rw [this]
  field_simp
  ring

end Two

end ThreeSpin
