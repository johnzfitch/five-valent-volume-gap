/-
"Square-root growth for four outer spins of bounded diameter", Section 3: the eigenbasis of one chain, indexed by
natural numbers, and the energy in this basis.
-/
import SquareRootGrowth.DiamMixedUpper
import UniformGap.FreeRowChain

namespace SquareRootGrowth.Diam

open Finset VolumeGap Matrix UniformGap UniformGap.FreeRowAux

/-- `e r` for `r < N` is an orthonormal basis of eigenvectors of the chain, extended by zero. -/
structure Bas (N m : ℕ) (e : ℕ → ℕ → ℝ) : Prop where
  zero : ∀ r i, N ≤ i → e r i = 0
  eig : ∀ r < N, ∀ i < N, chainOp (starkLink N m) (e r) i = starkNode N r * e r i
  orth : ∀ r < N, ∀ s < N, ∑ i ∈ range N, e r i * e s i = if r = s then 1 else 0
  comp : ∀ i < N, ∀ j < N, ∑ r ∈ range N, e r i * e r j = if i = j then 1 else 0

lemma bas_exists (N m : ℕ) : ∃ e, Bas N m e := by
  obtain ⟨ψ, h1, h2, h3⟩ := stark_exists_orthonormal N (m := (m : ℝ)) (Nat.cast_nonneg m)
  let e : ℕ → ℕ → ℝ := fun r i => if h : r < N ∧ i < N then ψ ⟨r, h.1⟩ ⟨i, h.2⟩ else 0
  have he : ∀ r i : Fin N, e r i = ψ r i := fun r i => by simp [e]
  have h0 : ∀ r i, N ≤ i → e r i = 0 := fun r i h => dite_eq_right (by omega)
  refine ⟨e, h0, fun r hr i hi => ?_, fun r hr s hs => ?_, fun i hi j hj => ?_⟩
  · have := stark_mulVec (N := N) (m := m) (X := e r) (h0 r) ⟨i, hi⟩
    rw [← this]
    have e1 : (fun j : Fin N => e r j) = ψ ⟨r, hr⟩ := funext fun j => he ⟨r, hr⟩ j
    rw [e1, h1, Pi.smul_apply, smul_eq_mul, ← he]
  · rw [← Fin.sum_univ_eq_sum_range (fun i => e r i * e s i)]
    have := h2 ⟨r, hr⟩ ⟨s, hs⟩
    simp only [Fin.mk.injEq] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [← he, ← he]
  · rw [← Fin.sum_univ_eq_sum_range (fun r => e r i * e r j)]
    have := h3 ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Fin.mk.injEq] at this
    rw [← this]
    exact sum_congr rfl fun r _ => by rw [← he, ← he]

/-- The combination of the basis with the coefficients `β`. -/
def mrc (N : ℕ) (e : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (i : ℕ) : ℝ := ∑ r ∈ range N, β r * e r i

lemma chainOp_sum (c : ℕ → ℝ) (N : ℕ) (e : ℕ → ℕ → ℝ) (β : ℕ → ℝ) (i : ℕ) :
    chainOp c (mrc N e β) i = ∑ r ∈ range N, β r * chainOp c (e r) i := by
  unfold chainOp mrc
  split_ifs
  · rw [mul_sum, zero_add]; exact sum_congr rfl fun _ _ => by ring
  · rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring

/-- The energy as the form of the chain. -/
lemma enX_form (N m : ℕ) {f : ℕ → ℝ} (hf : ∀ i, N ≤ i → f i = 0) :
    enX N m f = ((N : ℝ) - 1) * ∑ i ∈ range N, f i ^ 2 - ∑ i ∈ range N, f i * chainOp (starkLink N m) f i := by
  unfold enX
  congr 1
  rcases N with _ | n
  · simp
  unfold chainOp
  simp only [Nat.add_sub_cancel, mul_add, sum_add_distrib]
  rw [sum_range_succ' (fun i => f i * if i = 0 then 0 else _), sum_range_succ (fun i => f i * (_ * f (i + 1))), hf (n + 1) le_rfl]
  simp only [Nat.succ_ne_zero, ite_false, ite_true, mul_zero, add_zero, Nat.add_sub_cancel]
  rw [← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma enX_congr {N m : ℕ} {f g : ℕ → ℝ} (h : ∀ i < N, f i = g i) : enX N m f = enX N m g := by
  unfold enX
  congr 1
  · congr 1; exact sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]
  · congr 1
    exact sum_congr rfl fun i hi => by
      have := mem_range.1 hi
      rw [h i (by omega), h (i + 1) (by omega)]

section
variable {N m : ℕ} {e : ℕ → ℕ → ℝ} (h : Bas N m e)
include h

lemma Bas.rc_zero (β : ℕ → ℝ) (i : ℕ) (hi : N ≤ i) : mrc N e β i = 0 :=
  sum_eq_zero fun r _ => by rw [h.zero r i hi, mul_zero]

lemma Bas.inn (β γ : ℕ → ℝ) : ∑ i ∈ range N, mrc N e β i * mrc N e γ i = ∑ r ∈ range N, β r * γ r := by
  unfold mrc
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm]
  have : ∀ s ∈ range N, ∑ i ∈ range N, β r * e r i * (γ s * e s i) = if r = s then β r * γ s else 0 := fun s hs => by
    rw [← mul_boole, ← h.orth r (mem_range.1 hr) s (mem_range.1 hs), mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_congr rfl this, sum_ite_eq, ite_eq_left hr]

lemma Bas.sq (β : ℕ → ℝ) : ∑ i ∈ range N, mrc N e β i ^ 2 = ∑ r ∈ range N, β r ^ 2 := by
  simp_rw [pow_two]; exact h.inn β β

lemma Bas.op (β : ℕ → ℝ) (i : ℕ) (hi : i < N) :
    chainOp (starkLink N m) (mrc N e β) i = mrc N e (fun r => starkNode N r * β r) i := by
  rw [chainOp_sum]
  exact sum_congr rfl fun r hr => by rw [h.eig r (mem_range.1 hr) i hi]; ring

lemma Bas.energy (β : ℕ → ℝ) :
    enX N m (mrc N e β) = ∑ r ∈ range N, ((N : ℝ) - 1 - starkNode N r) * β r ^ 2 := by
  rw [enX_form N m (h.rc_zero β), h.sq]
  have : ∑ i ∈ range N, mrc N e β i * chainOp (starkLink N m) (mrc N e β) i =
      ∑ r ∈ range N, β r * (starkNode N r * β r) := by
    rw [← h.inn β fun r => starkNode N r * β r]; exact sum_congr rfl fun i hi => by rw [h.op β i (mem_range.1 hi)]
  rw [this, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun r _ => by ring

lemma Bas.expand (f : ℕ → ℝ) (i : ℕ) (hi : i < N) : mrc N e (fun r => ∑ j ∈ range N, f j * e r j) i = f i := by
  unfold mrc
  simp_rw [sum_mul]
  rw [sum_comm]
  have : ∀ j ∈ range N, ∑ r ∈ range N, f j * e r j * e r i = if j = i then f j else 0 := fun j hj => by
    rw [← mul_boole, ← h.comp j (mem_range.1 hj) i hi, mul_sum]
    exact sum_congr rfl fun r _ => by ring
  rw [sum_congr rfl this, sum_ite_eq', ite_eq_left (mem_range.2 hi)]
end

lemma node_nonneg {N r : ℕ} (hr : r < N) : 0 ≤ (N : ℝ) - 1 - starkNode N r := by
  have : (r : ℝ) + 1 ≤ N := by exact_mod_cast hr
  unfold starkNode; linarith

end SquareRootGrowth.Diam
