/-
Helper for Sections 4.2 and 6.1 of "The Three-Spin Limit of the Five-Valent Volume Operator": the
Casimir of a chain in the basis of its nodes.

* `dual_rec`: the monic polynomials `p_i` of a chain satisfy a difference equation in `x`, with the
  step two in the doubled node, for the Stark chain (`stark_dual`) and for `2 J_x` (`spin_dual`);
* `casimir_diag`: `∑_i (m + i)(m + i + 1) ξ_u(i)² = B(B+1) + C(C+1) - 2u²`;
* `casimir_inv`: **the identity (14)**, `∑_i ξ_u(i)² / ((m + i)(m + i + 1)) = 1/Δ`,
  `Δ = m (B + C + 1)`.
-/
import ThreeSpin.InverseBasis

namespace ThreeSpin

open Matrix Finset VolumeGap UniformGap UniformGap.FreeRowAux Polynomial

/-- The value of the monic polynomial. -/
noncomputable def pv (s : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ := (monoPoly s i).eval x

lemma pv_zero (s : ℕ → ℝ) (x : ℝ) : pv s 0 x = 1 := by simp [pv]
lemma pv_one (s : ℕ → ℝ) (x : ℝ) : pv s 1 x = x := by simp [pv]

lemma pv_succ {s : ℕ → ℝ} (h0 : s 0 = 0) (i : ℕ) (x : ℝ) :
    pv s (i + 1) x = x * pv s i x - s i * pv s (i - 1) x := by
  rcases i with _ | i
  · rw [pv_one, pv_zero, h0]; ring
  · exact eval_monoPoly_add_two s x i

/-- **The dual recurrence.** -/
theorem dual_rec {s lam δ : ℕ → ℝ} {α β : ℝ → ℝ} {e G : ℝ} (h0 : s 0 = 0)
    (hl : ∀ i, lam (i + 1) = lam i + δ i) (hδ : ∀ i, δ (i + 1) = δ i + e)
    (h1 : ∀ x, α x + β x = G - e * x ^ 2 / 4 - lam 0) (h2 : ∀ x, 2 * (β x - α x) = δ 0 * x)
    (hs : ∀ i, s (i + 1) * (2 * δ i + e) - s i * (2 * δ i - 3 * e) = 4 * (G - lam i)) (i : ℕ) :
    ∀ x, (G - e * x ^ 2 / 4) * pv s i x - α x * pv s i (x + 2) - β x * pv s i (x - 2) =
        lam i * pv s i x ∧
      2 * (β x * pv s i (x - 2) - α x * pv s i (x + 2)) =
        δ i * pv s (i + 1) x - (δ i - e) * s i * pv s (i - 1) x := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro x
    rcases i with _ | i
    · simp only [pv_zero, zero_add, pv_one, h0]
      constructor
      · linear_combination -(h1 x)
      · linear_combination h2 x
    · obtain ⟨L, D⟩ := ih i (by omega) x
      have r := pv_succ h0 i
      have r1 := pv_succ h0 (i + 1) x
      rw [Nat.add_sub_cancel] at r1 ⊢
      have hr : ∀ y, pv s (i + 1) y = y * pv s i y - s i * pv s (i - 1) y := r
      rcases i with _ | i
      · rw [r1, hr (x + 2), hr (x - 2), hr x]
        simp only [pv_zero, h0, zero_add, pv_one] at L D r1 ⊢
        have e1 := h1 x
        have e2 := h2 x
        have e3 := hs 0
        have e4 := hl 0
        have e5 := hδ 0
        rw [h0] at e3
        simp only [zero_add] at e3 e4 e5
        constructor
        · rw [e4]; linear_combination x * L + D
        · rw [e5]; linear_combination x * D + 4 * L + 1 * e3
      · obtain ⟨L', D'⟩ := ih i (by omega) x
        simp only [Nat.add_sub_cancel] at *
        have r0 := pv_succ h0 i x
        have e3 := hs (i + 1)
        have e4 := hl (i + 1)
        have e5 := hδ (i + 1)
        have e6 := hl i
        have e7 := hδ i
        rw [r1, hr (x + 2), hr (x - 2), hr x]
        rw [hr x] at D
        constructor
        · rw [e4]
          linear_combination x * L + D - s (i + 1) * L' + s (i + 1) * pv s i x * e6 -
            s (i + 1) * pv s i x * e7
        · rw [e5]
          rw [show δ i = δ (i + 1) - e by linarith] at D'
          linear_combination x * D + 4 * L - s (i + 1) * D' + pv s (i + 1) x * e3 +
            s (i + 1) * (δ (i + 1) - 2 * e) * r0

/-! ### The two chains -/

/-- `α = (B - u)(C + u + 1)` at `x = 2u`. -/
noncomputable def alph (b m : ℕ) (x : ℝ) : ℝ := (b - x) / 2 * ((b + x) / 2 + m + 1)

/-- `β = (B + u)(C - u + 1)`. -/
noncomputable def bet (b m : ℕ) (x : ℝ) : ℝ := (b + x) / 2 * ((b - x) / 2 + m + 1)

/-- `B(B+1) + C(C+1)`. -/
noncomputable def casG (b m : ℕ) : ℝ := (b : ℝ) / 2 * (b / 2 + 1) + (b / 2 + m) * (b / 2 + m + 1)

lemma starkS_dual {n m l : ℝ} (hl : 1 ≤ l) : (2 * l + 3) * starkSq n m (l + 1) -
    (2 * l - 1) * starkSq n m l = n ^ 2 + m ^ 2 - 2 * l ^ 2 - 2 * l - 1 := by
  have h1 : 2 * l + 1 ≠ 0 := by linarith
  have h2 : 2 * l + 3 ≠ 0 := by linarith
  have h3 : 2 * l - 1 ≠ 0 := by linarith
  have e1 : (2 * l + 3) * starkSq n m (l + 1) =
      (n ^ 2 - (l + 1) ^ 2) * ((l + 1) ^ 2 - m ^ 2) / (2 * l + 1) := by
    rw [starkSq, show 4 * (l + 1) ^ 2 - 1 = (2 * l + 1) * (2 * l + 3) by ring]; field_simp
  have e2 : (2 * l - 1) * starkSq n m l = (n ^ 2 - l ^ 2) * (l ^ 2 - m ^ 2) / (2 * l + 1) := by
    rw [starkSq, show 4 * l ^ 2 - 1 = (2 * l + 1) * (2 * l - 1) by ring]; field_simp
  rw [e1, e2]; field_simp; ring

theorem stark_dual {b m : ℕ} (hm : 1 ≤ m) (i : ℕ) (x : ℝ) :
    (casG b m - x ^ 2 / 2) * pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i x -
      alph b m x * pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (x + 2) -
      bet b m x * pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (x - 2) =
        ((m : ℝ) + i) * (m + i + 1) * pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i x := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have := (dual_rec (s := starkS ((m : ℝ) + (b + 1 : ℕ)) m) (lam := fun i => ((m : ℝ) + i) * (m + i + 1))
    (δ := fun i => 2 * ((m : ℝ) + i + 1)) (α := alph b m) (β := bet b m) (e := 2) (G := casG b m)
    (by unfold starkS; push_cast; rw [add_zero]; exact starkSq_self _ _) (fun i => by push_cast; ring)
    (fun i => by push_cast; ring) (fun x => by unfold alph bet casG; push_cast; ring)
    (fun x => by unfold alph bet; push_cast; ring) (fun i => by
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have := starkS_dual (n := (m : ℝ) + (b + 1 : ℕ)) (m := m) (l := m + i) (by linarith)
      unfold starkS casG
      push_cast at *
      simp only [← add_assoc] at *
      linear_combination 2 * this) i x).1
  rw [← this]; ring

theorem spin_dual (a i : ℕ) (x : ℝ) :
    (a : ℝ) * pv (fun j => (j : ℝ) * (a + 1 - j)) i x -
      (a - x) / 2 * pv (fun j => (j : ℝ) * (a + 1 - j)) i (x + 2) -
      (a + x) / 2 * pv (fun j => (j : ℝ) * (a + 1 - j)) i (x - 2) =
        2 * i * pv (fun j => (j : ℝ) * (a + 1 - j)) i x := by
  have := (dual_rec (s := fun j => (j : ℝ) * (a + 1 - j)) (lam := fun i => 2 * (i : ℝ))
    (δ := fun _ => 2) (α := fun x => (a - x) / 2) (β := fun x => (a + x) / 2) (e := 0) (G := a)
    (by simp) (fun i => by push_cast; ring) (fun i => by ring) (fun x => by push_cast; ring)
    (fun x => by ring) (fun i => by push_cast; ring) i x).1
  rw [← this]; ring

/-! ### The rows of the eigenvector matrix -/

/-- The entries of the eigenvectors of the first chain. -/
lemma stark_entry {b m : ℕ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ) (k i : Fin (b + 1)) :
    ξ k i * linkProd (starkLink (b + 1) m) i =
      ξ k 0 * pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (nd b k) := by
  have h : jacobi (b + 1) (starkLink (b + 1) m) *ᵥ ξ k = nd b k • ξ k := by
    funext j
    have h1 := congrFun (congrFun hξ.eig k) j
    rw [diagonal_mul, Matrix.mul_apply] at h1
    rw [Pi.smul_apply, smul_eq_mul, ← h1]
    change ∑ l, stark (b + 1) m j l * ξ k l = _
    refine sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    congr 1
    exact congrFun (congrFun hξ.symm l) j
  have := jacobi_eigenvector_entry (by omega) h i
  rw [monoPoly_starkLink (Nat.cast_nonneg m) (by omega)] at this
  exact this

lemma link_ne {b m : ℕ} (i : Fin (b + 1)) : linkProd (starkLink (b + 1) m) i ≠ 0 :=
  linkProd_ne_zero (starkLink_ne_zero (Nat.cast_nonneg m)) i.2

lemma nd_add_two (b k : ℕ) : nd b k + 2 = nd b (k + 1) := by unfold nd; push_cast; ring

lemma eig_orth {N : ℕ} {X : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ} {ξ : Matrix (Fin N) (Fin N) ℝ}
    (hξ : EigBasis X x ξ) (k l : Fin N) : ∑ i, ξ k i * ξ l i = if k = l then 1 else 0 := by
  have := congrFun (congrFun hξ.left k) l
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

section Casimir

variable {b m : ℕ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}

/-- **The Casimir in the node basis**: the diagonal and the two neighbours. -/
theorem casimir_row (hm : 1 ≤ m) (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (h0 : ∀ k, ξ k 0 ≠ 0) (k : Fin (b + 1)) : ∃ u v : ℝ,
      (∀ k' : Fin (b + 1), (k' : ℕ) = k + 1 → u = alph b m (nd b k) * (ξ k 0 / ξ k' 0)) ∧
      (∀ k' : Fin (b + 1), (k : ℕ) = k' + 1 → v = bet b m (nd b k) * (ξ k 0 / ξ k' 0)) ∧
      ∀ i : Fin (b + 1), ((m : ℝ) + i) * (m + i + 1) * ξ k i = (casG b m - nd b k ^ 2 / 2) * ξ k i -
        (if h : (k : ℕ) + 1 < b + 1 then u * ξ ⟨k + 1, h⟩ i else 0) -
        (if h : 1 ≤ (k : ℕ) then v * ξ ⟨k - 1, by omega⟩ i else 0) := by
  refine ⟨if h : (k : ℕ) + 1 < b + 1 then alph b m (nd b k) * (ξ k 0 / ξ ⟨k + 1, h⟩ 0) else 0,
    if h : 1 ≤ (k : ℕ) then bet b m (nd b k) * (ξ k 0 / ξ ⟨k - 1, by omega⟩ 0) else 0,
    fun k' hk' => ?_, fun k' hk' => ?_, fun i => ?_⟩
  · rw [dite_eq_left (by omega)]; congr 3; exact Fin.ext hk'.symm
  · rw [dite_eq_left (by omega)]; congr 3; exact Fin.ext (by dsimp only; omega)
  have hL := link_ne (b := b) (m := m) i
  refine mul_right_cancel₀ hL ?_
  have hd := stark_dual (b := b) hm i (nd b k)
  have e := stark_entry hξ k i
  have e1 : (if h : (k : ℕ) + 1 < b + 1 then (if h : (k : ℕ) + 1 < b + 1 then
      alph b m (nd b k) * (ξ k 0 / ξ ⟨k + 1, h⟩ 0) else 0) * ξ ⟨k + 1, h⟩ i else 0) *
      linkProd (starkLink (b + 1) m) i =
      ξ k 0 * (alph b m (nd b k) * pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (nd b k + 2)) := by
    split_ifs with h
    · have e' := stark_entry hξ ⟨k + 1, h⟩ i
      have := h0 ⟨k + 1, h⟩
      rw [mul_assoc, e', nd_add_two]; field_simp
    · have : nd b k = b := by
        have : (k : ℕ) = b := by omega
        unfold nd; rw [this]; ring
      rw [this]; unfold alph; ring
  have e2 : (if h : 1 ≤ (k : ℕ) then (if h : 1 ≤ (k : ℕ) then
      bet b m (nd b k) * (ξ k 0 / ξ ⟨k - 1, by omega⟩ 0) else 0) * ξ ⟨k - 1, by omega⟩ i else 0) *
      linkProd (starkLink (b + 1) m) i =
      ξ k 0 * (bet b m (nd b k) * pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (nd b k - 2)) := by
    split_ifs with h
    · have e' := stark_entry hξ ⟨k - 1, by omega⟩ i
      have := h0 ⟨k - 1, by omega⟩
      have e3 : nd b k - 2 = nd b ((k : ℕ) - 1) := by
        have := nd_add_two b ((k : ℕ) - 1)
        rw [Nat.sub_add_cancel h] at this; linarith
      rw [mul_assoc, e', e3]; field_simp
    · have : nd b k = -b := by
        have : (k : ℕ) = 0 := by omega
        unfold nd; rw [this]; push_cast; ring
      rw [this]; unfold bet; ring
  rw [sub_mul, sub_mul, e1, e2]
  linear_combination (((m : ℝ) + i) * (m + i + 1) - (casG b m - nd b k ^ 2 / 2)) * e - ξ k 0 * hd

/-- The mean of `ℓ(ℓ + 1)` at a node. -/
theorem casimir_diag (hm : 1 ≤ m) (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (h0 : ∀ k, ξ k 0 ≠ 0) (k : Fin (b + 1)) :
    ∑ i : Fin (b + 1), ((m : ℝ) + i) * (m + i + 1) * ξ k i ^ 2 = casG b m - nd b k ^ 2 / 2 := by
  obtain ⟨u, v, -, -, h⟩ := casimir_row hm hξ h0 k
  have o := eig_orth hξ
  calc _ = ∑ i, ((casG b m - nd b k ^ 2 / 2) * (ξ k i * ξ k i) -
        (if h : (k : ℕ) + 1 < b + 1 then u * (ξ k i * ξ ⟨k + 1, h⟩ i) else 0) -
        (if h : 1 ≤ (k : ℕ) then v * (ξ k i * ξ ⟨k - 1, by omega⟩ i) else 0)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sq, ← mul_assoc, h i]
        split_ifs <;> ring
    _ = _ := by
        rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, o, ite_eq_left rfl, mul_one]
        have e1 : ∑ i, (if h : (k : ℕ) + 1 < b + 1 then u * (ξ k i * ξ ⟨k + 1, h⟩ i) else 0) = 0 := by
          split_ifs with h
          · rw [← mul_sum, o, ite_eq_right (fun h' => by
              have := congrArg Fin.val h'; dsimp only at this; omega), mul_zero]
          · exact sum_const_zero
        have e2 : ∑ i, (if h : 1 ≤ (k : ℕ) then v * (ξ k i * ξ ⟨k - 1, by omega⟩ i) else 0) = 0 := by
          split_ifs with h
          · rw [← mul_sum, o, ite_eq_right (fun h' => by
              have := congrArg Fin.val h'; dsimp only at this; omega), mul_zero]
          · exact sum_const_zero
        rw [e1, e2]; ring

/-! ### The inverse of the Casimir -/

/-- `φ(u) = ∏_{j=1}^m (B + j + u)` at `x = 2u`. -/
noncomputable def phi (b m : ℕ) (x : ℝ) : ℝ := ∏ j ∈ range m, ((b + x) / 2 + (j + 1))

lemma phi_step (b m : ℕ) (x : ℝ) :
    phi b m (x + 2) * ((b + x) / 2 + 1) = phi b m x * ((b + x) / 2 + m + 1) := by
  unfold phi
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ]
    push_cast
    linear_combination ((b + (x + 2)) / 2 + ((m : ℝ) + 1)) * ih

lemma phi_step' (b m : ℕ) (x : ℝ) :
    phi b m x * ((b + x) / 2) = phi b m (x - 2) * ((b + x) / 2 + m) := by
  have := phi_step b m (x - 2)
  rw [sub_add_cancel] at this
  linear_combination this

lemma phi_pos {b m : ℕ} {x : ℝ} (hx : |x| ≤ b) : 0 < phi b m x := by
  have := (abs_le.1 hx).1
  exact prod_pos fun j _ => by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith

/-- `Δ = m (B + C + 1)`. -/
noncomputable def Dlt (b m : ℕ) : ℝ := (m : ℝ) * (b + m + 1)

lemma phi_left (b m : ℕ) (x : ℝ) : (casG b m - x ^ 2 / 2) * phi b m x =
    alph b m (x - 2) * phi b m (x - 2) + bet b m (x + 2) * phi b m (x + 2) := by
  have h1 := phi_step b m x
  have h2 := phi_step' b m x
  unfold casG alph bet
  linear_combination -((b - x) / 2 + m) * h1 + ((b - x) / 2 + 1) * h2

lemma phi_mid (b m : ℕ) (x : ℝ) : (casG b m - x ^ 2 / 2) * (phi b m x * phi b m (-x)) =
    alph b m (x - 2) * (phi b m (x - 2) * phi b m (-x)) +
      bet b m (x + 2) * (phi b m x * phi b m (-(x + 2))) + Dlt b m * (phi b m x * phi b m (-x)) := by
  have h1 := phi_step' b m (-x)
  have h2 := phi_step' b m x
  rw [show -x - 2 = -(x + 2) by ring] at h1
  unfold casG alph bet Dlt
  linear_combination ((b + x) / 2 + 1) * phi b m x * h1 + ((b - x) / 2 + 1) * phi b m (-x) * h2

/-- The elimination vector from both ends down to the node `k`. -/
noncomputable def elim (b m k k' : ℕ) : ℝ := phi b m (nd b (min k k')) * phi b m (-nd b (max k k'))

lemma elim_eq (b m : ℕ) (k k' : ℕ) (hk' : 1 ≤ k' ∨ 1 ≤ m) :
    (casG b m - nd b k' ^ 2 / 2) * elim b m k k' =
      (if k' = 0 then 0 else alph b m (nd b (k' - 1)) * elim b m k (k' - 1)) +
        bet b m (nd b (k' + 1)) * elim b m k (k' + 1) +
        if k' = k then Dlt b m * elim b m k k else 0 := by
  have e1 : nd b (k' + 1) = nd b k' + 2 := (nd_add_two b k').symm
  have e2 : (if k' = 0 then 0 else alph b m (nd b (k' - 1)) * elim b m k (k' - 1)) =
      alph b m (nd b k' - 2) * (if k' ≤ k then phi b m (nd b k' - 2) * phi b m (-nd b k) else
        phi b m (nd b k) * phi b m (-(nd b k' - 2))) := by
    rcases Nat.eq_zero_or_pos k' with rfl | h
    · rw [ite_eq_left rfl, ite_eq_left (Nat.zero_le _)]
      have hm : 1 ≤ m := by omega
      have : phi b m (nd b 0 - 2) = 0 := by
        unfold phi nd
        exact prod_eq_zero (mem_range.2 hm) (by push_cast; ring)
      rw [this]; ring
    · have e3 : nd b (k' - 1) = nd b k' - 2 := by
        have := nd_add_two b (k' - 1); rw [Nat.sub_add_cancel h] at this; linarith
      rw [ite_eq_right (by omega), e3]
      unfold elim
      split_ifs with hkk
      · rw [min_eq_right (by omega), max_eq_left (by omega), e3]
      · rw [min_eq_left (by omega), max_eq_right (by omega), e3]
  rw [e2, e1]
  unfold elim
  rcases lt_trichotomy k' k with h | h | h
  · rw [ite_eq_left h.le, ite_eq_right h.ne, min_eq_right h.le, max_eq_left h.le,
      min_eq_right (by omega), max_eq_left (by omega), e1]
    linear_combination phi b m (-nd b k) * phi_left b m (nd b k')
  · subst h
    rw [ite_eq_left le_rfl, ite_eq_left rfl, min_self, max_self, min_eq_left (by omega),
      max_eq_right (by omega), e1]
    exact phi_mid b m (nd b k')
  · rw [ite_eq_right (by omega), ite_eq_right h.ne', min_eq_left h.le, max_eq_right h.le,
      min_eq_left (by omega), max_eq_right (by omega), e1]
    have := phi_left b m (-nd b k')
    have a1 : ∀ x, alph b m (-x) = bet b m x := fun x => by unfold alph bet; ring
    have a2 : ∀ x, bet b m (-x) = alph b m x := fun x => by unfold alph bet; ring
    rw [show -nd b k' - 2 = -(nd b k' + 2) by ring, show -nd b k' + 2 = -(nd b k' - 2) by ring, a1,
      a2] at this
    linear_combination phi b m (nd b k) * this

/-- Summation by parts against the elimination vector. -/
lemma elim_sum (hm : 1 ≤ m) (k : Fin (b + 1)) (i : ℕ) :
    ((m : ℝ) + i) * (m + i + 1) * ∑ k' ∈ range (b + 1), elim b m k k' *
        pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (nd b k') =
      Dlt b m * elim b m k k * pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (nd b k) := by
  set P : ℕ → ℝ := fun k' => pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (nd b k') with hP
  have ha : alph b m (nd b b) = 0 := by unfold alph nd; ring
  have hb : bet b m (nd b 0) = 0 := by unfold bet nd; push_cast; ring
  have h1 : ∀ k', ((m : ℝ) + i) * (m + i + 1) * (elim b m k k' * P k') =
      (casG b m - nd b k' ^ 2 / 2) * elim b m k k' * P k' -
        elim b m k k' * alph b m (nd b k') * P (k' + 1) -
        if k' = 0 then 0 else elim b m k k' * bet b m (nd b k') * P (k' - 1) := fun k' => by
    have hd := stark_dual (b := b) hm i (nd b k')
    rw [nd_add_two] at hd
    have : bet b m (nd b k') * pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (nd b k' - 2) =
        if k' = 0 then 0 else bet b m (nd b k') * P (k' - 1) := by
      split_ifs with h
      · rw [h, hb, zero_mul]
      · have := nd_add_two b (k' - 1)
        rw [Nat.sub_add_cancel (by omega)] at this
        rw [hP]; dsimp only; rw [← this, add_sub_cancel_right]
    rw [this] at hd
    split_ifs at hd ⊢ <;> simp only [hP] at hd ⊢ <;> linear_combination -elim b m k k' * hd
  have s1 : ∑ k' ∈ range (b + 1), elim b m k k' * alph b m (nd b k') * P (k' + 1) =
      ∑ k' ∈ range (b + 1), (if k' = 0 then 0 else
        elim b m k (k' - 1) * alph b m (nd b (k' - 1))) * P k' := by
    rw [sum_range_succ, ha, sum_range_succ']
    simp
  have s2 : ∑ k' ∈ range (b + 1), (if k' = 0 then 0 else
      elim b m k k' * bet b m (nd b k') * P (k' - 1)) =
      ∑ k' ∈ range (b + 1), elim b m k (k' + 1) * bet b m (nd b (k' + 1)) * P k' := by
    rw [sum_range_succ' (fun k' => if k' = 0 then 0 else
      elim b m k k' * bet b m (nd b k') * P (k' - 1)), sum_range_succ (fun k' =>
        elim b m k (k' + 1) * bet b m (nd b (k' + 1)) * P k')]
    have : elim b m k (b + 1) = 0 := by
      unfold elim
      rw [max_eq_right (by omega)]
      have : phi b m (-nd b (b + 1)) = 0 := by
        unfold phi nd
        exact prod_eq_zero (mem_range.2 hm) (by push_cast; ring)
      rw [this, mul_zero]
    rw [this]; simp
  rw [mul_sum, sum_congr rfl fun k' _ => h1 k', sum_sub_distrib, sum_sub_distrib, s1, s2,
    ← sum_sub_distrib, ← sum_sub_distrib]
  have : ∀ k' ∈ range (b + 1), (casG b m - nd b k' ^ 2 / 2) * elim b m k k' * P k' -
      (if k' = 0 then 0 else elim b m k (k' - 1) * alph b m (nd b (k' - 1))) * P k' -
      elim b m k (k' + 1) * bet b m (nd b (k' + 1)) * P k' =
      if k' = k then Dlt b m * elim b m k k * P k else 0 := fun k' _ => by
    rw [elim_eq b m k k' (Or.inr hm)]
    split_ifs with h1 h2 h2
    · rw [h2]; ring
    · ring
    · rw [h2]; ring
    · ring
  rw [sum_congr rfl this, sum_ite_eq' , ite_eq_left (mem_range.2 k.2)]

/-- **The identity (14)**: `(Q⁻¹)_{uu} = 1/Δ`. -/
theorem casimir_inv (hm : 1 ≤ m) (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (h0 : ∀ k, ξ k 0 ≠ 0) (k : Fin (b + 1)) :
    ∑ i : Fin (b + 1), ξ k i ^ 2 / (((m : ℝ) + i) * (m + i + 1)) = 1 / Dlt b m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : 0 < Dlt b m := by unfold Dlt; positivity
  have hg : 0 < elim b m k k := by
    unfold elim; rw [min_self, max_self]
    exact mul_pos (phi_pos (nd_abs_le k.2)) (phi_pos (by rw [abs_neg]; exact nd_abs_le k.2))
  have key : ∀ i : Fin (b + 1), ∑ k' : Fin (b + 1), elim b m k k' / ξ k' 0 * (ξ k' i * ξ k i) =
      Dlt b m * (elim b m k k / ξ k 0) * (ξ k i ^ 2 / (((m : ℝ) + i) * (m + i + 1))) := fun i => by
    have hs := elim_sum hm k i
    rw [← Fin.sum_univ_eq_sum_range (fun k' => elim b m k k' *
      pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (nd b k'))] at hs
    have hL := link_ne (b := b) (m := m) i
    have e : ∀ k' : Fin (b + 1), pv (starkS ((m : ℝ) + (b + 1 : ℕ)) m) i (nd b k') =
        ξ k' i * linkProd (starkLink (b + 1) m) i / ξ k' 0 := fun k' => by
      rw [stark_entry hξ k' i, mul_div_cancel_left₀ _ (h0 k')]
    have hl : (0 : ℝ) < ((m : ℝ) + i) * (m + i + 1) := by positivity
    simp_rw [e] at hs
    refine mul_right_cancel₀ hL (mul_left_cancel₀ hl.ne' ?_)
    calc _ = ξ k i * (((m : ℝ) + i) * (m + i + 1) * ∑ k' : Fin (b + 1), elim b m k k' *
          (ξ k' i * linkProd (starkLink (b + 1) m) i / ξ k' 0)) := by
          rw [mul_left_comm (ξ k i), mul_sum, sum_mul]
          congr 1
          exact sum_congr rfl fun k' _ => by ring
      _ = _ := by rw [hs]; field_simp
  have := sum_congr (rfl : (univ : Finset (Fin (b + 1))) = univ) fun i _ => key i
  rw [sum_comm, ← mul_sum] at this
  simp_rw [← mul_sum, eig_orth hξ] at this
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at this
  have hq : elim b m k k / ξ k 0 ≠ 0 := div_ne_zero hg.ne' (h0 k)
  rw [eq_div_iff hD.ne']
  refine mul_left_cancel₀ hq ?_
  linear_combination -this

end Casimir

end ThreeSpin
