/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): the linear lift
(7.7) of the exterior functions of the first row, from Theorem 1.3 for the two endpoint weights.

* `spin_end_lift`: the lift of a polynomial of one end;
* `spin_cross`: two sites of the second chain at a distance above `2m` are orthogonal for the weight `w`;
* `spin_lift`: the lift of the span of the rows of two sets of sites.
-/
import LowerDegrees.SpinWeight
import LowerDegrees.SpinForm

namespace LowerDegrees

open Matrix Finset Module.End UniformGap ThreeSpin SharpSlope UniformGap.FreeRowAux Polynomial
open VolumeGap hiding ext0 cas

variable {a b m : ℕ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ} {η : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}
  {f : Fin (a + 1) → ℝ} {ν : ℤ → ℚ} {C₀ C₁ K : ℝ}

theorem spin_ortho_neg (N : Finset ℤ) (W : ℤ → ℚ) (r : ℕ) (y : ℤ) :
    orthoOP N W r (-y) = (-1) ^ r * orthoOP N W r y := by
  have := congrArg (Polynomial.eval (y : ℝ)) (simOP_neg N W r)
  rw [eval_comp, eval_neg, eval_X, eval_mul, eval_C, simOP_eval] at this
  rw [← simOP_eval, ← this]; push_cast; rfl

/-- The coefficient of a polynomial at the site `j` of the second chain. -/
theorem SpinEnd.coef (h : SpinEnd a η f ν C₁) (g : ℝ[X]) (j : Fin (a + 1)) :
    ∑ l, η l j * (f l * g.eval (nd a l)) = 1 / √C₁ * simCo (nodes a) ν j g := by
  have hC := Real.sqrt_pos.2 h.pos
  rw [simCo_apply, spin_sum_nodes a fun y => ((ν y : ℚ) : ℝ) * (g.eval (y : ℝ) * orthoOP (nodes a) ν j y),
    mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [h.wt, h.entry, spin_nd]
  have := Real.sq_sqrt h.pos.le
  field_simp
  linear_combination (f l * f l * eval (nd a l) g * orthoOP (nodes a) ν j (2 * (l : ℕ) - a)) * this

/-- The entry of the first chain at the matched node. -/
theorem spin_entry_x (hab : a < b) (hpar : a % 2 = b % 2)
    (hx : SpinEnd b ξ (fun k => ξ k 0) (rayW b m) C₀) (l : Fin (a + 1)) (i : Fin (b + 1)) :
    ξ (matchIx hab l) i = √C₀ * ξ (matchIx hab l) 0 *
      ((-1) ^ (i : ℕ) * orthoOP (nodes b) (rayW b m) i (2 * (l : ℕ) - a)) := by
  rw [hx.entry, ← spin_ortho_neg]
  congr 2
  unfold matchIx
  have := l.2
  dsimp only
  omega

theorem spin_wt_x (hab : a < b) (hpar : a % 2 = b % 2)
    (hx : SpinEnd b ξ (fun k => ξ k 0) (rayW b m) C₀) (l : Fin (a + 1)) :
    ((rayW b m (2 * (l : ℕ) - a) : ℚ) : ℝ) = C₀ * ξ (matchIx hab l) 0 ^ 2 := by
  rw [← hx.wt]
  have : (2 * ((matchIx hab l : ℕ) : ℤ) - b) = -(2 * (l : ℕ) - a) := by
    unfold matchIx
    have := l.2
    dsimp only
    omega
  rw [this]
  unfold rayW
  exact congrArg _ (prod_congr rfl fun _ _ => by push_cast; ring)

/-- **The lift from one end.** -/
theorem spin_end_lift (hab : a < b) (hpar : a % 2 = b % 2)
    (hx : SpinEnd b ξ (fun k => ξ k 0) (rayW b m) C₀) (hy : SpinEnd a η f ν C₁) (hS : SimExtends m a b ν K)
    {r : ℕ} (hr : r ≤ a) {F : ℝ[X]} (hF : F.degree ≤ r) (hFp : F.comp (-X) = C ((-1) ^ r) * F) :
    ∃ e : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ,
      (∀ (i : Fin (b + 1)) (j : Fin (a + 1)), ¬((i : ℕ) + j ≤ r ∧ ((i : ℕ) + j) % 2 = r % 2) → e i j = 0) ∧
      (∀ l, ∑ i, ∑ j, e i j * (ξ (matchIx hab l) i * η l j) =
        ξ (matchIx hab l) 0 * f l * F.eval (nd a l)) ∧
      ∑ i : Fin (b + 1), ∑ j, ThreeSpin.cas m i * e i j ^ 2 ≤
        K * (b + 1) * ∑ l, (ξ (matchIx hab l) 0 * f l * F.eval (nd a l)) ^ 2 := by
  obtain ⟨g, hg⟩ := hS
  have hFa : F.degree ≤ a := hF.trans (by exact_mod_cast hr)
  obtain ⟨g1, g2, g3, g4⟩ := hg F hFa
  have c0 := Real.sqrt_pos.2 hx.pos
  have c1 := Real.sqrt_pos.2 hy.pos
  have s0 := Real.sq_sqrt hx.pos.le
  have g0 : ∀ i, a < i → g i F = 0 := fun i hi => (g3 a i hFa).2 hi
  set e : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ := Matrix.of fun i j =>
    (-1) ^ (i : ℕ) / √C₀ * ∑ l, η l j * (f l * (g i F).eval (nd a l)) with he
  have hrow : ∀ (i : Fin (b + 1)) l, ∑ j, e i j * η l j =
      (-1) ^ (i : ℕ) / √C₀ * (f l * (g i F).eval (nd a l)) := fun i l => by
    simp only [he, of_apply, mul_assoc, ← mul_sum]
    congr 1
    simp_rw [sum_mul]
    rw [sum_comm]
    calc _ = ∑ l', f l' * (g i F).eval (nd a l') * (if l' = l then 1 else 0) := by
          refine sum_congr rfl fun l' _ => ?_
          rw [← hy.row l' l, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by simp
  have sg : ∀ i : ℕ, ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := fun i => by rw [← mul_pow]; norm_num
  refine ⟨e, fun i j hij => ?_, fun l => ?_, ?_⟩
  · simp only [he, of_apply]
    rw [hy.coef]
    have hj := j.2
    have hz : simCo (nodes a) ν j (g i F) = 0 := by
      by_cases hi : (i : ℕ) ≤ r
      · by_cases hd : (j : ℕ) ≤ r - i
        · have hp := simCo_parity hy.even j (g4 ((-1) ^ r) (by rw [← pow_mul, mul_comm, pow_mul]; simp) hFp i)
          have hodd : (-1 : ℝ) ^ (j : ℕ) * ((-1) ^ (i : ℕ) * (-1) ^ r) = -1 := by
            rw [← pow_add, ← pow_add]
            exact Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
          rw [hodd] at hp
          linarith
        · refine simCo_zero hy.even (d := r - i + 1) (by omega) (by rw [card_nodes]; omega)
            (lt_of_le_of_lt ((g3 r i hF).1 hi) (by exact_mod_cast Nat.lt_succ_self _))
      · rw [(g3 r i hF).2 (by omega), map_zero]
    rw [hz]; ring
  · have h1 : ∀ i : Fin (b + 1), ∑ j, e i j * (ξ (matchIx hab l) i * η l j) =
        (fun i : ℕ => ξ (matchIx hab l) 0 * f l * (orthoOP (nodes b) (rayW b m) i (2 * (l : ℕ) - a) *
          (g i F).eval (nd a l))) i := fun i => by
      calc _ = ξ (matchIx hab l) i * ∑ j, e i j * η l j := by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by
            rw [hrow, spin_entry_x hab hpar hx]
            field_simp
            linear_combination (ξ (matchIx hab l) 0 * f l * orthoOP (nodes b) (rayW b m) i (2 * (l : ℕ) - a) *
              (g i F).eval (nd a l)) * sg i
    rw [sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range (fun i : ℕ => ξ (matchIx hab l) 0 * f l *
      (orthoOP (nodes b) (rayW b m) i (2 * (l : ℕ) - a) * (g i F).eval (nd a l))) (b + 1), ← mul_sum]
    congr 1
    have h2 := g1 (2 * (l : ℕ) - a) (by rw [SharpSlope.mem_nodes]; have := l.2; omega)
    rw [spin_nd] at h2
    rw [h2]
    symm
    refine sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
    rw [g0 i (by rw [mem_range] at hi; omega)]; simp
  · have h1 : ∀ i : Fin (b + 1), ∑ j, ThreeSpin.cas m i * e i j ^ 2 =
        (fun i : ℕ => 1 / (C₀ * C₁) * (omega m i * ∑ y ∈ nodes a, (ν y : ℝ) * (g i F).eval (y : ℝ) ^ 2)) i :=
      fun i => by
      have h2 : ∑ j, e i j ^ 2 = 1 / C₀ * ∑ l, (f l * (g i F).eval (nd a l)) ^ 2 := by
        have h3 : ∀ j, e i j ^ 2 = ∑ l, (-1) ^ (i : ℕ) / √C₀ * (f l * (g i F).eval (nd a l)) * (e i j * η l j) :=
          fun j => by
          rw [sq]
          nth_rw 1 [he]
          rw [of_apply, mul_sum, sum_mul]
          exact sum_congr rfl fun l _ => by ring
        simp_rw [h3]
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [← mul_sum, hrow]
        have := hx.pos.ne'
        field_simp
        rw [s0, show ((-1 : ℝ) ^ (i : ℕ)) ^ 2 = 1 by rw [sq]; exact sg i]
        ring
      dsimp only
      rw [← mul_sum, h2, spin_sum_nodes a fun y => (ν y : ℝ) * (g i F).eval (y : ℝ) ^ 2]
      have h4 : ∑ l : Fin (a + 1), (ν (2 * (l : ℕ) - a) : ℝ) *
          (g i F).eval (((2 * (l : ℕ) - a : ℤ)) : ℝ) ^ 2 = C₁ * ∑ l, (f l * (g i F).eval (nd a l)) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by rw [hy.wt, spin_nd]; ring
      rw [h4]
      have := hx.pos.ne'
      have := hy.pos.ne'
      unfold ThreeSpin.cas omega
      field_simp
    rw [sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range (fun i : ℕ => 1 / (C₀ * C₁) *
      (omega m i * ∑ y ∈ nodes a, (ν y : ℝ) * (g i F).eval (y : ℝ) ^ 2)) (b + 1), ← mul_sum]
    have h5 : ∑ i ∈ range (b + 1), omega m i * ∑ y ∈ nodes a, (ν y : ℝ) * (g i F).eval (y : ℝ) ^ 2 =
        ∑ i ∈ range (a + 1), omega m i * ∑ y ∈ nodes a, (ν y : ℝ) * (g i F).eval (y : ℝ) ^ 2 := by
      symm
      refine sum_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
      rw [g0 i (by rw [mem_range] at hi; omega)]; simp
    have h6 : ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * F.eval (y : ℝ) ^ 2 =
        C₀ * C₁ * ∑ l, (ξ (matchIx hab l) 0 * f l * F.eval (nd a l)) ^ 2 := by
      rw [spin_sum_nodes a fun y => (rayW b m y * ν y : ℝ) * F.eval (y : ℝ) ^ 2, mul_sum]
      exact sum_congr rfl fun l _ => by rw [spin_wt_x hab hpar hx, hy.wt, spin_nd]; ring
    rw [h6] at g2
    rw [h5]
    have p := mul_pos hx.pos hy.pos
    refine (mul_le_mul_of_nonneg_left g2 (one_div_nonneg.2 p.le)).trans (le_of_eq ?_)
    calc _ = (1 / (C₀ * C₁) * (C₀ * C₁)) * (K * (b + 1) *
          ∑ l, (ξ (matchIx hab l) 0 * f l * F.eval (nd a l)) ^ 2) := by ring
      _ = _ := by rw [one_div_mul_cancel p.ne', one_mul]

/-! ### The two ends are orthogonal -/

/-- The first chain weight joins only sites at a distance of at most `2m`. -/
theorem spin_cross {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ} {y : ℕ → ℝ}
    (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ) (A : ℕ → ℝ) : ∀ k : ℕ, ∀ j j' : ℕ, j + 2 * k < j' →
      ∑ l : Fin (a + 1), (∏ t ∈ range k, (A t - nd a l ^ 2)) *
        ((if h : j < a + 1 then χ l ⟨j, h⟩ else 0) * (if h : j' < a + 1 then χ l ⟨j', h⟩ else 0)) = 0 := by
  set X : Fin (a + 1) → ℕ → ℝ := fun l j => if h : j < a + 1 then χ l ⟨j, h⟩ else 0 with hX
  have hrec : ∀ l : Fin (a + 1), ∀ j < a + 1, nd a l * X l j = chainOp y (X l) j := fun l j hj => by
    have h1 := congrFun (eig_vec hχ l) ⟨j, hj⟩
    have h2 := jacobi_mulVec_apply (n := a + 1) y (X := X l) (fun k hk => dite_eq_right (by omega)) ⟨j, hj⟩
    have h3 : (fun j : Fin (a + 1) => X l j) = χ l := funext fun j => dite_eq_left j.2
    rw [h3, h1, Pi.smul_apply, smul_eq_mul] at h2
    rw [show X l j = χ l ⟨j, hj⟩ from dite_eq_left hj, h2]; rfl
  intro k
  induction k with
  | zero =>
    intro j j' hjj
    simp only [range_zero, prod_empty, one_mul]
    by_cases h1 : j' < a + 1
    · have := eig_col_orth hχ ⟨j, by omega⟩ ⟨j', h1⟩
      rw [ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)] at this
      rw [← this]
      exact sum_congr rfl fun l _ => by rw [dite_eq_left (by omega), dite_eq_left h1]
    · exact sum_eq_zero fun l _ => by rw [dite_eq_right h1, mul_zero]
  | succ k ih =>
    intro j j' hjj
    by_cases h1 : j' < a + 1
    swap
    · exact sum_eq_zero fun l _ => by rw [dite_eq_right h1]; ring
    have ih' : ∀ j j', j + 2 * k < j' →
      ∑ l : Fin (a + 1), (∏ t ∈ range k, (A t - nd a l ^ 2)) * (X l j * X l j') = 0 := ih
    have e : ∀ l : Fin (a + 1), (∏ t ∈ range (k + 1), (A t - nd a l ^ 2)) * (X l j * X l j') =
        A k * ((∏ t ∈ range k, (A t - nd a l ^ 2)) * (X l j * X l j')) -
        (if j = 0 then 0 else y j * y j' * ((∏ t ∈ range k, (A t - nd a l ^ 2)) * (X l (j - 1) * X l (j' - 1))) +
          y j * y (j' + 1) * ((∏ t ∈ range k, (A t - nd a l ^ 2)) * (X l (j - 1) * X l (j' + 1)))) -
        y (j + 1) * y j' * ((∏ t ∈ range k, (A t - nd a l ^ 2)) * (X l (j + 1) * X l (j' - 1))) -
        y (j + 1) * y (j' + 1) * ((∏ t ∈ range k, (A t - nd a l ^ 2)) * (X l (j + 1) * X l (j' + 1))) := fun l => by
      have r1 := hrec l j (by omega)
      have r2 := hrec l j' h1
      unfold chainOp at r1 r2
      rw [ite_eq_right (by omega)] at r2
      rw [prod_range_succ]
      have : nd a l ^ 2 * (X l j * X l j') = (nd a l * X l j) * (nd a l * X l j') := by ring
      rw [show (∏ t ∈ range k, (A t - nd a l ^ 2)) * (A k - nd a l ^ 2) * (X l j * X l j') =
        A k * ((∏ t ∈ range k, (A t - nd a l ^ 2)) * (X l j * X l j')) -
          (∏ t ∈ range k, (A t - nd a l ^ 2)) * (nd a l ^ 2 * (X l j * X l j')) by ring, this, r1, r2]
      split_ifs <;> ring
    change ∑ l : Fin (a + 1), (∏ t ∈ range (k + 1), (A t - nd a l ^ 2)) * (X l j * X l j') = 0
    rw [sum_congr rfl fun l _ => e l, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, ih' _ _ (by omega), ih' _ _ (by omega), ih' _ _ (by omega)]
    split_ifs with h0
    · simp
    · rw [sum_add_distrib, ← mul_sum, ← mul_sum, ih' _ _ (by omega), ih' _ _ (by omega)]; simp

end LowerDegrees
