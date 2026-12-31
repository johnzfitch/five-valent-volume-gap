/-
"Square-root growth for four outer spins of bounded diameter", Section 3: the difference of two chains of different
parity is invertible, and an array of small energy is, up to a small error, the image of an array in the span of the
eigenvectors near the top. This replaces the polynomials and the density argument of the paper.
-/
import SquareRootGrowth.DiamMixedBasis

namespace SquareRootGrowth.Diam

open Finset VolumeGap Matrix UniformGap UniformGap.FreeRowAux

/-- The array with the coefficients `a` in the product basis. -/
def rc2 (N N' : ℕ) (e d : ℕ → ℕ → ℝ) (a : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  mrc N e (fun r => mrc N' d (a r) i) j

lemma rc2_swap (N N' : ℕ) (e d a : ℕ → ℕ → ℝ) (j i : ℕ) :
    rc2 N N' e d a j i = mrc N' d (fun s => mrc N e (fun r => a r s) j) i := by
  unfold rc2 mrc
  simp_rw [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma rc2_sub (N N' : ℕ) (e d a b : ℕ → ℕ → ℝ) (j i : ℕ) :
    rc2 N N' e d (fun r s => a r s - b r s) j i = rc2 N N' e d a j i - rc2 N N' e d b j i := by
  unfold rc2 mrc
  simp_rw [sub_mul, sum_sub_distrib, sub_mul, sum_sub_distrib]

section
variable {N m N' m' : ℕ} {e d : ℕ → ℕ → ℝ} (h : Bas N m e) (h' : Bas N' m' d)
include h h'

lemma rc2_sq (a : ℕ → ℕ → ℝ) : ∑ j ∈ range N, ∑ i ∈ range N', rc2 N N' e d a j i ^ 2 =
    ∑ r ∈ range N, ∑ s ∈ range N', a r s ^ 2 := by
  rw [sum_comm]
  unfold rc2
  simp_rw [h.sq]
  rw [sum_comm]
  simp_rw [h'.sq]

lemma rc2_en (a : ℕ → ℕ → ℝ) : ∑ i ∈ range N', enX N m (fun j => rc2 N N' e d a j i) =
    ∑ r ∈ range N, ∑ s ∈ range N', ((N : ℝ) - 1 - starkNode N r) * a r s ^ 2 := by
  rw [sum_congr rfl fun i _ => show enX N m (fun j => rc2 N N' e d a j i) = _ from
    h.energy (fun r => mrc N' d (a r) i), sum_comm]
  exact sum_congr rfl fun r _ => by rw [← mul_sum, ← mul_sum, h'.sq]

lemma rc2_en' (a : ℕ → ℕ → ℝ) : ∑ j ∈ range N, enX N' m' (rc2 N N' e d a j) =
    ∑ r ∈ range N, ∑ s ∈ range N', ((N' : ℝ) - 1 - starkNode N' s) * a r s ^ 2 := by
  have key : ∀ j, enX N' m' (rc2 N N' e d a j) =
      ∑ s ∈ range N', ((N' : ℝ) - 1 - starkNode N' s) * mrc N e (fun r => a r s) j ^ 2 := fun j => by
    rw [show rc2 N N' e d a j = mrc N' d (fun s => mrc N e (fun r => a r s) j) from funext fun i => rc2_swap N N' e d a j i]
    exact h'.energy (fun s => mrc N e (fun r => a r s) j)
  rw [sum_congr rfl fun j _ => key j, sum_comm,
    sum_comm (s := range N) (t := range N') (f := fun r s => ((N' : ℝ) - 1 - starkNode N' s) * a r s ^ 2)]
  exact sum_congr rfl fun s _ => by rw [← mul_sum, ← mul_sum, h.sq]

lemma rc2_op (a : ℕ → ℕ → ℝ) (j i : ℕ) (hj : j < N) (hi : i < N') :
    chainOp (starkLink N m) (fun j => rc2 N N' e d a j i) j - chainOp (starkLink N' m') (rc2 N N' e d a j) i =
      rc2 N N' e d (fun r s => (starkNode N r - starkNode N' s) * a r s) j i := by
  have e1 : chainOp (starkLink N m) (fun j => rc2 N N' e d a j i) j =
      rc2 N N' e d (fun r s => starkNode N r * a r s) j i := by
    refine (h.op (fun r => mrc N' d (a r) i) j hj).trans ?_
    unfold rc2 mrc
    exact sum_congr rfl fun r _ => by
      dsimp only; rw [mul_sum]; congr 1; exact sum_congr rfl fun s _ => by ring
  have e2 : chainOp (starkLink N' m') (rc2 N N' e d a j) i =
      rc2 N N' e d (fun r s => starkNode N' s * a r s) j i := by
    rw [show rc2 N N' e d a j = _ from funext fun i => rc2_swap N N' e d a j i]
    refine (h'.op (fun s => mrc N e (fun r => a r s) j) i hi).trans ?_
    rw [rc2_swap]
    unfold mrc
    exact sum_congr rfl fun r _ => by
      dsimp only; rw [mul_sum]; congr 1; exact sum_congr rfl fun s _ => by ring
  rw [e1, e2, ← rc2_sub]
  simp_rw [← sub_mul]

lemma rc2_expand (F : ℕ → ℕ → ℝ) (j i : ℕ) (hj : j < N) (hi : i < N') :
    rc2 N N' e d (fun r s => ∑ i' ∈ range N', (∑ j' ∈ range N, F j' i' * e r j') * d s i') j i = F j i := by
  unfold rc2
  have : ∀ r, mrc N' d (fun s => ∑ i' ∈ range N', (∑ j' ∈ range N, F j' i' * e r j') * d s i') i =
      ∑ j' ∈ range N, F j' i * e r j' := fun r => h'.expand (fun i' => ∑ j' ∈ range N, F j' i' * e r j') i hi
  simp_rw [this]
  exact h.expand (fun j' => F j' i) j hj
end

lemma node_gap {N N' : ℕ} (hp : (N + N') % 2 = 1) (r s : ℕ) : 1 ≤ (starkNode N r - starkNode N' s) ^ 2 := by
  have h1 : (2 * (r : ℤ) - (N - 1) - (2 * s - (N' - 1))) ≠ 0 := by omega
  have h2 : (1 : ℤ) ≤ (2 * (r : ℤ) - (N - 1) - (2 * s - (N' - 1))) ^ 2 := by
    have := Int.one_le_abs h1
    rw [← sq_abs]; nlinarith
  unfold starkNode
  exact_mod_cast h2

/-- **The approximate solution.** `f` is the error. -/
theorem approx_solve {N m N' m' : ℕ} (hp : (N + N') % 2 = 1) (F : ℕ → ℕ → ℝ) (R : ℝ) :
    ∃ φ f : ℕ → ℕ → ℝ, (∀ j i, N ≤ j ∨ N' ≤ i → φ j i = 0) ∧
      (∀ j < N, ∀ i < N', F j i = f j i +
        (chainOp (starkLink N m) (fun j => φ j i) j - chainOp (starkLink N' m') (φ j) i)) ∧
      ∑ j ∈ range N, ∑ i ∈ range N', φ j i ^ 2 ≤ ∑ j ∈ range N, ∑ i ∈ range N', F j i ^ 2 ∧
      (∀ i, enX N m (fun j => φ j i) ≤ R * ∑ j ∈ range N, φ j i ^ 2) ∧
      (∀ j, enX N' m' (φ j) ≤ R * ∑ i ∈ range N', φ j i ^ 2) ∧
      ∑ j ∈ range N, ∑ i ∈ range N', f j i ^ 2 ≤ ∑ j ∈ range N, ∑ i ∈ range N', F j i ^ 2 ∧
      R * ∑ j ∈ range N, ∑ i ∈ range N', f j i ^ 2 ≤
        ∑ i ∈ range N', enX N m (fun j => F j i) + ∑ j ∈ range N, enX N' m' (F j) ∧
      ∑ i ∈ range N', enX N m (fun j => f j i) ≤ ∑ i ∈ range N', enX N m (fun j => F j i) := by
  classical
  obtain ⟨e, h⟩ := bas_exists N m
  obtain ⟨d, h'⟩ := bas_exists N' m'
  set c : ℕ → ℕ → ℝ := fun r s => ∑ i' ∈ range N', (∑ j' ∈ range N, F j' i' * e r j') * d s i' with hc
  have hF : ∀ j < N, ∀ i < N', rc2 N N' e d c j i = F j i := fun j hj i hi => rc2_expand h h' F j i hj hi
  let low : ℕ → ℕ → Prop := fun r s => (N : ℝ) - 1 - starkNode N r ≤ R ∧ (N' : ℝ) - 1 - starkNode N' s ≤ R
  let a : ℕ → ℕ → ℝ := fun r s => if low r s then c r s / (starkNode N r - starkNode N' s) else 0
  let b : ℕ → ℕ → ℝ := fun r s => if low r s then 0 else c r s
  have hne : ∀ r s, starkNode N r - starkNode N' s ≠ 0 := fun r s h0 => by
    have := node_gap hp r s; rw [h0] at this; norm_num at this
  have hb2 : ∀ r s, b r s ^ 2 ≤ c r s ^ 2 := fun r s => by
    simp only [b]; split_ifs
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    · exact le_rfl
  have ha2 : ∀ r s, a r s ^ 2 ≤ c r s ^ 2 := fun r s => by
    simp only [a]; split_ifs
    · rw [div_pow]; exact div_le_self (sq_nonneg _) (node_gap hp r s)
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  have eF : ∑ j ∈ range N, ∑ i ∈ range N', F j i ^ 2 = ∑ r ∈ range N, ∑ s ∈ range N', c r s ^ 2 := by
    rw [← rc2_sq h h' c]
    exact sum_congr rfl fun j hj => sum_congr rfl fun i hi => by rw [hF j (mem_range.1 hj) i (mem_range.1 hi)]
  have eE : ∑ i ∈ range N', enX N m (fun j => F j i) =
      ∑ r ∈ range N, ∑ s ∈ range N', ((N : ℝ) - 1 - starkNode N r) * c r s ^ 2 := by
    rw [← rc2_en h h' c]
    exact sum_congr rfl fun i hi => enX_congr fun j hj => (hF j hj i (mem_range.1 hi)).symm
  have eE' : ∑ j ∈ range N, enX N' m' (F j) =
      ∑ r ∈ range N, ∑ s ∈ range N', ((N' : ℝ) - 1 - starkNode N' s) * c r s ^ 2 := by
    rw [← rc2_en' h h' c]
    exact sum_congr rfl fun j hj => enX_congr fun i hi => (hF j (mem_range.1 hj) i hi).symm
  refine ⟨rc2 N N' e d a, rc2 N N' e d b, fun j i hji => ?_, fun j hj i hi => ?_, ?_, fun i => ?_, fun j => ?_, ?_, ?_, ?_⟩
  · rcases hji with hj | hi
    · exact h.rc_zero _ j hj
    · rw [rc2_swap]; exact h'.rc_zero _ i hi
  · rw [rc2_op h h' a j i hj hi, ← hF j hj i hi]
    have : c = fun r s => b r s - (-((starkNode N r - starkNode N' s) * a r s)) := by
      funext r s
      simp only [a, b]; split_ifs
      · have := hne r s; field_simp; ring
      · ring
    conv_lhs => rw [this]
    rw [rc2_sub]
    have e3 : rc2 N N' e d (fun r s => -((starkNode N r - starkNode N' s) * a r s)) j i =
        -rc2 N N' e d (fun r s => (starkNode N r - starkNode N' s) * a r s) j i := by
      unfold rc2 mrc
      simp_rw [neg_mul, sum_neg_distrib, neg_mul, sum_neg_distrib]
    rw [e3]; ring
  · rw [rc2_sq h h', eF]; exact sum_le_sum fun r _ => sum_le_sum fun s _ => ha2 r s
  · have e1 : enX N m (fun j => rc2 N N' e d a j i) = _ := h.energy (fun r => mrc N' d (a r) i)
    have e2 : ∑ j ∈ range N, rc2 N N' e d a j i ^ 2 = _ := h.sq (fun r => mrc N' d (a r) i)
    rw [e1, e2, mul_sum]
    refine sum_le_sum fun r _ => ?_
    by_cases hr : (N : ℝ) - 1 - starkNode N r ≤ R
    · exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
    · have : mrc N' d (a r) i = 0 := sum_eq_zero fun s _ => by
        simp only [a, low, hr, false_and, ite_false, zero_mul]
      simp only [this]; simp
  · have e0 : rc2 N N' e d a j = mrc N' d (fun s => mrc N e (fun r => a r s) j) := funext fun i => rc2_swap N N' e d a j i
    rw [e0, h'.energy, h'.sq, mul_sum]
    refine sum_le_sum fun s _ => ?_
    by_cases hr : (N' : ℝ) - 1 - starkNode N' s ≤ R
    · exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)
    · have : mrc N e (fun r => a r s) j = 0 := sum_eq_zero fun r _ => by
        simp only [a, low, hr, and_false, ite_false, zero_mul]
      simp only [this]; simp
  · rw [rc2_sq h h', eF]; exact sum_le_sum fun r _ => sum_le_sum fun s _ => hb2 r s
  · rw [rc2_sq h h', eE, eE', ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun s hs => ?_
    have n1 := node_nonneg (mem_range.1 hr)
    have n2 := node_nonneg (mem_range.1 hs)
    rw [← add_mul]
    simp only [b]; split_ifs with hl
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; positivity
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      by_contra hcon
      exact hl ⟨by linarith, by linarith⟩
  · rw [rc2_en h h', eE]
    exact sum_le_sum fun r hr => sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hb2 r s) (node_nonneg (mem_range.1 hr))

end SquareRootGrowth.Diam
