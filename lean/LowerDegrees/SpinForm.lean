/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): the quadratic
forms of the two Casimir operators in the node bases.

* `spin_tri`: the form of an operator that is tridiagonal in an orthonormal basis;
* `spin_form_x`: for the first chain it is `spinE b Δ`, `Δ = m (b + m + 1)`;
* `spin_form_y`: for the second chain, with a real `n ≥ 1`, it is at least `Δ g_l²`, `Δ = n (a + n + 1)`;
* `spin_inv_y`: `∑_j χ_{lj}² / ((n + j)(n + j + 1)) ≤ 1/Δ`.
-/
import LowerDegrees.SpinHardy
import SharpSlope.FiniteDual
import SharpSlope.FiniteEnds

namespace LowerDegrees

open Matrix Finset Module.End UniformGap ThreeSpin SharpSlope UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

theorem spin_tri {c : ℕ} {ζ : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (o : ∀ k l, ∑ i, ζ k i * ζ l i = if k = l then 1 else 0) {w : Fin (c + 1) → ℝ} {D u v : ℕ → ℝ}
    (row : ∀ k i : Fin (c + 1), w i * ζ k i = D k * ζ k i +
      ((if h : (k : ℕ) + 1 < c + 1 then u k * ζ ⟨k + 1, h⟩ i else 0) +
        (if h : 1 ≤ (k : ℕ) then v k * ζ ⟨k - 1, by omega⟩ i else 0))) :
    (∀ k, k + 1 < c + 1 → u k = v (k + 1)) ∧ ∀ G : ℕ → ℝ,
      ∑ i, w i * (∑ k : Fin (c + 1), G k * ζ k i) ^ 2 =
        ∑ k ∈ range (c + 1), D k * G k ^ 2 + 2 * ∑ k ∈ range c, u k * (G k * G (k + 1)) := by
  set Z : ℕ → Fin (c + 1) → ℝ := fun k i => if h : k < c + 1 then ζ ⟨k, h⟩ i else 0 with hZ
  have hZe : ∀ k : Fin (c + 1), ∀ i, Z k i = ζ k i := fun k i => dite_eq_left k.2
  have hZ0 : ∀ k, c + 1 ≤ k → ∀ i, Z k i = 0 := fun k hk i => dite_eq_right (by omega)
  have o' : ∀ k l, k < c + 1 → ∑ i, Z k i * Z l i = if k = l then 1 else 0 := fun k l hk => by
    by_cases hl : l < c + 1
    · have := o ⟨k, hk⟩ ⟨l, hl⟩
      simp only [Fin.mk.injEq] at this
      rw [← this]
      exact sum_congr rfl fun i _ => by rw [← hZe, ← hZe]
    · rw [ite_eq_right (by omega)]
      exact sum_eq_zero fun i _ => by rw [hZ0 l (by omega), mul_zero]
  have row' : ∀ k, k < c + 1 → ∀ i, w i * Z k i = D k * Z k i + (u k * Z (k + 1) i +
      if k = 0 then 0 else v k * Z (k - 1) i) := fun k hk i => by
    have := row ⟨k, hk⟩ i
    dsimp only at this
    rw [show Z k i = ζ ⟨k, hk⟩ i from hZe ⟨k, hk⟩ i, this]
    congr 2
    · split_ifs with h
      · rw [show Z (k + 1) i = _ from hZe ⟨k + 1, h⟩ i]
      · rw [hZ0 _ (by omega), mul_zero]
    · by_cases h : k = 0
      · rw [dite_eq_right (by omega), ite_eq_left h]
      · rw [dite_eq_left (by omega), ite_eq_right h, show Z (k - 1) i = _ from hZe ⟨k - 1, by omega⟩ i]
  have huv : ∀ k, k + 1 < c + 1 → u k = v (k + 1) := fun k hk => by
    have e1 : ∑ i, (w i * Z k i) * Z (k + 1) i = u k := by
      calc _ = ∑ i, (D k * (Z k i * Z (k + 1) i) + (u k * (Z (k + 1) i * Z (k + 1) i) +
            if k = 0 then 0 else v k * (Z (k - 1) i * Z (k + 1) i))) :=
            sum_congr rfl fun i _ => by rw [row' k (by omega)]; split_ifs <;> ring
        _ = _ := by
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, o' k _ (by omega), o' _ _ hk]
            have : ∑ i, (if k = 0 then 0 else v k * (Z (k - 1) i * Z (k + 1) i)) = 0 := by
              split_ifs
              · simp
              · rw [← mul_sum, o' _ _ (by omega), ite_eq_right (by omega), mul_zero]
            rw [this, ite_eq_right (by omega), ite_eq_left rfl]; ring
    have e2 : ∑ i, (w i * Z (k + 1) i) * Z k i = v (k + 1) := by
      calc _ = ∑ i, (D (k + 1) * (Z (k + 1) i * Z k i) + (u (k + 1) * (Z k i * Z (k + 1 + 1) i) +
            v (k + 1) * (Z k i * Z k i))) :=
            sum_congr rfl fun i _ => by
              rw [row' _ hk, ite_eq_right (by omega), Nat.add_sub_cancel]; ring
        _ = _ := by
            rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, o' _ _ hk,
              o' _ _ (by omega), o' _ _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left rfl]; ring
    rw [← e1, ← e2]
    exact sum_congr rfl fun i _ => by ring
  refine ⟨huv, fun G => ?_⟩
  set S : Fin (c + 1) → ℝ := fun i => ∑ k ∈ range (c + 1), G k * Z k i with hS
  have hSe : ∀ i, ∑ k : Fin (c + 1), G k * ζ k i = S i := fun i => by
    rw [hS]; dsimp only
    rw [← Fin.sum_univ_eq_sum_range (fun k => G k * Z k i)]
    exact sum_congr rfl fun k _ => by rw [hZe]
  have hp : ∀ k, k < c + 1 → ∑ i, Z k i * S i = G k := fun k hk => by
    simp only [hS, mul_sum]
    rw [sum_comm, sum_eq_single k]
    · calc _ = G k * ∑ i, Z k i * Z k i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [o' _ _ hk, ite_eq_left rfl, mul_one]
    · intro l _ hl
      calc _ = G l * ∑ i, Z k i * Z l i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ = _ := by rw [o' _ _ hk, ite_eq_right hl.symm, mul_zero]
    · exact fun h => absurd (mem_range.2 hk) h
  have hp0 : ∑ i, Z (c + 1) i * S i = 0 := sum_eq_zero fun i _ => by rw [hZ0 _ le_rfl, zero_mul]
  simp_rw [hSe]
  have e1 : ∑ i, w i * S i ^ 2 = ∑ k ∈ range (c + 1), G k * ∑ i, (w i * Z k i) * S i := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    calc w i * S i ^ 2 = w i * S i * ∑ k ∈ range (c + 1), G k * Z k i := by rw [hS]; ring
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  have e2 : ∀ k ∈ range (c + 1), G k * ∑ i, (w i * Z k i) * S i = D k * G k ^ 2 +
      (u k * (G k * ∑ i, Z (k + 1) i * S i) + if k = 0 then 0 else v k * (G k * G (k - 1))) := fun k hk => by
    have hk' := mem_range.1 hk
    have : ∑ i, (w i * Z k i) * S i = D k * ∑ i, Z k i * S i + (u k * ∑ i, Z (k + 1) i * S i +
        if k = 0 then 0 else v k * ∑ i, Z (k - 1) i * S i) := by
      split_ifs with h
      · rw [mul_sum, mul_sum, add_zero, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [row' k hk', ite_eq_left h]; ring
      · rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [row' k hk', ite_eq_right h]; ring
    rw [this, hp k hk']
    split_ifs with h
    · ring
    · rw [hp (k - 1) (by omega)]; ring
  rw [e1, sum_congr rfl e2, sum_add_distrib, sum_add_distrib]
  have e3 : ∑ k ∈ range (c + 1), u k * (G k * ∑ i, Z (k + 1) i * S i) =
      ∑ k ∈ range c, u k * (G k * G (k + 1)) := by
    rw [sum_range_succ, hp0, mul_zero, mul_zero, add_zero]
    exact sum_congr rfl fun k hk => by rw [hp _ (by have := mem_range.1 hk; omega)]
  have e4 : ∑ k ∈ range (c + 1), (if k = 0 then 0 else v k * (G k * G (k - 1))) =
      ∑ k ∈ range c, u k * (G k * G (k + 1)) := by
    rw [sum_range_succ', ite_eq_left rfl, add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, huv k (by have := mem_range.1 hk; omega)]; ring
  rw [e3, e4]; ring

/-! ### The first chain -/

theorem spin_form_x {b m : ℕ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ} (hm : 1 ≤ m)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ) (h0 : ∀ k, 0 < ξ k 0) (G : ℕ → ℝ) :
    ∑ i : Fin (b + 1), cas m i * (∑ k : Fin (b + 1), G k * ξ k i) ^ 2 = spinE b (Dlt b m) G := by
  have hD : 0 ≤ Dlt b m := by unfold Dlt; positivity
  choose u v hu hv hr using fun k => casimir_row hm hξ (fun k => (h0 k).ne') k
  set u' : ℕ → ℝ := fun k => if h : k < b + 1 then -u ⟨k, h⟩ else 0 with hu'
  set v' : ℕ → ℝ := fun k => if h : k < b + 1 then -v ⟨k, h⟩ else 0 with hv'
  have ue : ∀ k : Fin (b + 1), u' k = -u k := fun k => dite_eq_left k.2
  have ve : ∀ k : Fin (b + 1), v' k = -v k := fun k => dite_eq_left k.2
  obtain ⟨huv, hform⟩ := spin_tri (eig_orth hξ) (w := fun i => cas m i)
    (D := fun k => casG b m - nd b k ^ 2 / 2) (u := u') (v := v') fun k i => by
      unfold cas
      rw [hr k i, ue, ve]
      split_ifs <;> ring
  have key : ∀ k, k < b → u' k = -√(spinA b k * (spinA b k + Dlt b m)) := fun k hk => by
    have hkr : (k : ℝ) + 1 ≤ b := by exact_mod_cast hk
    have h1 : u' k = -(alph b m (nd b k) * (ξ ⟨k, by omega⟩ 0 / ξ ⟨k + 1, by omega⟩ 0)) := by
      rw [show u' k = -u ⟨k, by omega⟩ from ue ⟨k, by omega⟩, hu ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl]
    have h2 : v' (k + 1) = -(bet b m (nd b (k + 1)) * (ξ ⟨k + 1, by omega⟩ 0 / ξ ⟨k, by omega⟩ 0)) := by
      rw [show v' (k + 1) = -v ⟨k + 1, by omega⟩ from ve ⟨k + 1, by omega⟩,
        hv ⟨k + 1, by omega⟩ ⟨k, by omega⟩ rfl]
    have p1 := h0 ⟨k, by omega⟩
    have p2 := h0 ⟨k + 1, by omega⟩
    have h3 : u' k * u' k = spinA b k * (spinA b k + Dlt b m) := by
      nth_rw 2 [huv k (by omega)]
      rw [h1, h2]
      have : alph b m (nd b k) * bet b m (nd b (k + 1)) = spinA b k * (spinA b k + Dlt b m) := by
        unfold alph bet nd spinA Dlt; push_cast; ring
      rw [← this]; field_simp
    have h4 : u' k ≤ 0 := by
      rw [h1, neg_nonpos]
      refine mul_nonneg ?_ (by positivity)
      unfold alph nd
      refine mul_nonneg (by linarith) (by ring_nf; positivity)
    rw [← h3, ← sq, Real.sqrt_sq_eq_abs, abs_of_nonpos h4, neg_neg]
  rw [hform]
  unfold spinE
  rw [sub_eq_add_neg, ← mul_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun k _ => ?_
    congr 1
    unfold casG nd spinA spinA' Dlt; ring
  · congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [key k (mem_range.1 hk)]; ring

/-! ### The second chain -/

/-- `Δ = n (a + n + 1)`. -/
noncomputable def spinDy (a : ℕ) (n : ℝ) : ℝ := n * (a + n + 1)
/-- The Casimir `(n + j)(n + j + 1)` of the second chain. -/
noncomputable def spinLam (n : ℝ) (j : ℕ) : ℝ := (n + j) * (n + j + 1)

theorem spinLam_pos {n : ℝ} (hn : 1 ≤ n) (j : ℕ) : 0 < spinLam n j := by
  unfold spinLam; positivity

variable {a : ℕ} {n : ℝ} {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

theorem spin_form_y (hn : 1 ≤ n)
    (hχ : EigBasis (jacobi (a + 1) (starkLink (a + 1) n)) (fun k => nd a k) χ)
    {C : ℝ} (hC : 0 < C) (h0 : ∀ k, χ k 0 ^ 2 = C * (starkDt (a + 1) n k / starkDq (a + 1) k))
    (G : ℕ → ℝ) {l : ℕ} (hl : l ≤ a) :
    spinDy a n * G l ^ 2 ≤ ∑ j : Fin (a + 1), spinLam n j * (∑ k : Fin (a + 1), G k * χ k j) ^ 2 := by
  have hD : 0 < spinDy a n := by unfold spinDy; positivity
  choose u v hu hv hr using fun k => fin_row hn hχ hC h0 k
  set u' : ℕ → ℝ := fun k => if h : k < a + 1 then u ⟨k, h⟩ else 0 with hu'
  set v' : ℕ → ℝ := fun k => if h : k < a + 1 then v ⟨k, h⟩ else 0 with hv'
  have ue : ∀ k : Fin (a + 1), u' k = u k := fun k => dite_eq_left k.2
  have ve : ∀ k : Fin (a + 1), v' k = v k := fun k => dite_eq_left k.2
  obtain ⟨-, hform⟩ := spin_tri (eig_orth hχ) (w := fun i => spinLam n i)
    (D := fun k => finE a n k) (u := u') (v := v') fun k i => by
      unfold spinLam
      rw [hr k i, ue, ve]
  have key : ∀ k, k < a → |u' k| = √(spinA a k * (spinA a k + spinDy a n)) := fun k hk => by
    rw [show u' k = u ⟨k, by omega⟩ from ue ⟨k, by omega⟩, ← Real.sqrt_sq_eq_abs, hu]
    congr 1
    unfold spinA spinDy; ring
  have h1 := spinE_sup (b := a) (g := fun k => |G k|) hD hl
  rw [sq_abs] at h1
  refine h1.trans ?_
  rw [hform]
  unfold spinE
  rw [sub_eq_add_neg, ← mul_neg, ← sum_neg_distrib]
  refine add_le_add (le_of_eq (sum_congr rfl fun k _ => ?_)) (mul_le_mul_of_nonneg_left
    (sum_le_sum fun k hk => ?_) zero_le_two)
  · rw [sq_abs]
    congr 1
    unfold finE nd spinA spinA' spinDy; ring
  · rw [← key k (mem_range.1 hk), ← abs_mul, ← abs_mul]
    exact neg_abs_le _

theorem spin_inv_y (hn : 1 ≤ n)
    (hχ : EigBasis (jacobi (a + 1) (starkLink (a + 1) n)) (fun k => nd a k) χ)
    {C : ℝ} (hC : 0 < C) (h0 : ∀ k, χ k 0 ^ 2 = C * (starkDt (a + 1) n k / starkDq (a + 1) k))
    (l : Fin (a + 1)) : ∑ j : Fin (a + 1), χ l j ^ 2 / spinLam n j ≤ 1 / spinDy a n := by
  have hD : 0 < spinDy a n := by unfold spinDy; positivity
  have hL := fun j : Fin (a + 1) => spinLam_pos hn j
  set g : Fin (a + 1) → ℝ := fun k => ∑ j, χ l j * χ k j / spinLam n j with hg
  set G : ℕ → ℝ := fun k => if h : k < a + 1 then g ⟨k, h⟩ else 0 with hG
  have hGe : ∀ k : Fin (a + 1), G k = g k := fun k => dite_eq_left k.2
  have e : ∀ j, ∑ k : Fin (a + 1), G k * χ k j = χ l j / spinLam n j := fun j => by
    simp only [hGe, hg, sum_mul]
    rw [sum_comm, sum_eq_single j]
    · calc _ = χ l j / spinLam n j * ∑ k, χ k j * χ k j := by
            rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
        _ = _ := by rw [eig_col_orth hχ, ite_eq_left rfl, mul_one]
    · intro i _ hi
      calc _ = χ l i / spinLam n i * ∑ k, χ k i * χ k j := by
            rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
        _ = _ := by rw [eig_col_orth hχ, ite_eq_right hi, mul_zero]
    · exact fun h => absurd (mem_univ j) h
  have h1 := spin_form_y hn hχ hC h0 G (Nat.lt_succ_iff.1 l.2)
  simp only [e] at h1
  rw [hGe] at h1
  have h2 : ∑ j : Fin (a + 1), spinLam n j * (χ l j / spinLam n j) ^ 2 = g l := by
    rw [hg]; refine sum_congr rfl fun j _ => ?_
    have := (hL j).ne'
    field_simp
  rw [h2] at h1
  have h3 : ∑ j : Fin (a + 1), χ l j ^ 2 / spinLam n j = g l := by
    rw [hg]; exact sum_congr rfl fun j _ => by rw [sq]
  rw [h3, le_div_iff₀ hD]
  have h4 : 0 ≤ g l := by rw [← h3]; exact sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hL j).le
  rcases h4.eq_or_lt with h5 | h5
  · rw [← h5]; norm_num
  · refine le_of_mul_le_mul_right ?_ h5
    nlinarith

end LowerDegrees
