/-
Helper for Section 7 of "The Sharp Slope on Every Fixed-Difference Ray" (Theorem 1.2): the eigenbasis of
a chain `starkLink (c + 1) n` with a real label `n ≥ 1`.

* `fin_basis`: the basis with the squares of its first and last entries;
* `fin_row`: the Casimir `(n + j)(n + j + 1)` in this basis (three terms);
* `fin_moments`: for `n ≥ 498 c` the first two moments of `2j - c` are near those of the spin `c/2`.
-/
import SharpSlope.FiniteDual
import ThreeSpin.WideSpin

namespace SharpSlope

open Matrix Finset Module.End UniformGap ThreeSpin UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

lemma dt_pos {c : ℕ} {n : ℝ} (hn : 1 ≤ n) {l : ℕ} (hl : l ≤ c) : 0 < starkDt (c + 1) n l := by
  have : (l : ℝ) ≤ c := by exact_mod_cast hl
  have hn0 : 0 < n := by linarith
  unfold starkDt
  exact mul_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by push_cast; linarith))

lemma dq_pos (N l : ℕ) : 0 < starkDq N l := by unfold starkDq; positivity

lemma dt_succ {c : ℕ} {n : ℝ} (hn : 1 ≤ n) {l : ℕ} (hl : l < c) :
    starkDt (c + 1) n (l + 1) * (n + c - l) = starkDt (c + 1) n l * (n + 1 + l) := by
  have h : (l : ℝ) + 1 ≤ c := by exact_mod_cast hl
  have hn0 : 0 < n := by linarith
  unfold starkDt
  have e1 := Real.Gamma_add_one (s := n + 1 + l) (by positivity)
  have e2 := Real.Gamma_add_one (s := n + c - l) (by linarith)
  rw [show n + 1 + ((l + 1 : ℕ) : ℝ) = n + 1 + l + 1 by push_cast; ring,
    show n + ((c + 1 : ℕ) : ℝ) - ((l + 1 : ℕ) : ℝ) = n + c - l by push_cast; ring,
    show n + ((c + 1 : ℕ) : ℝ) - (l : ℝ) = n + c - l + 1 by push_cast; ring, e1, e2]
  ring

lemma dq_succ {c l : ℕ} (hl : l < c) :
    starkDq (c + 1) (l + 1) * ((c : ℝ) - l) = starkDq (c + 1) l * (l + 1) := by
  unfold starkDq
  obtain ⟨r, rfl⟩ : ∃ r, c = l + 1 + r := ⟨c - (l + 1), by omega⟩
  rw [show l + 1 + r + 1 - 1 - (l + 1) = r by omega, show l + 1 + r + 1 - 1 - l = r + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ]
  push_cast; ring

theorem fin_basis (c : ℕ) {n : ℝ} (hn : 1 ≤ n) : ∃ χ : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ,
    EigBasis (jacobi (c + 1) (starkLink (c + 1) n)) (fun k => nd c k) χ ∧
      (∃ C : ℝ, 0 < C ∧ ∀ k, χ k 0 ^ 2 = C * (starkDt (c + 1) n k / starkDq (c + 1) k)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ k, χ k (Fin.last c) ^ 2 =
        C * (1 / (starkDq (c + 1) k * starkDt (c + 1) n k)) := by
  obtain ⟨ψ, h1, h2, h3, h4, -⟩ := stark_eigenbasis (N := c + 1) (by omega) (zero_le_one.trans hn)
  have e : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0 := fun i j => by
    have e : (Matrix.of ψ) * (Matrix.of ψ)ᵀ = 1 := by
      ext k l; rw [Matrix.mul_apply, Matrix.one_apply]; exact h2 k l
    have e' := mul_eq_one_comm.1 e
    have := congrFun (congrFun e' i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  exact ⟨Matrix.of ψ, EigBasis.of_family (jacobi_isHermitian _ _)
    (fun k => by have := h1 k; rw [starkNode_eq_nd] at this; exact this) h2 e, h3, h4⟩

variable {c : ℕ} {n : ℝ} {χ : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}

lemma fin_ne (hn : 1 ≤ n) {C : ℝ} (hC : 0 < C)
    (h0 : ∀ k, χ k 0 ^ 2 = C * (starkDt (c + 1) n k / starkDq (c + 1) k)) (k : Fin (c + 1)) :
    χ k 0 ≠ 0 := fun h => by
  have h1 := h0 k
  have := mul_pos hC (div_pos (dt_pos hn (Nat.lt_succ_iff.1 k.2)) (dq_pos (c + 1) k))
  rw [h, zero_pow two_ne_zero] at h1; linarith

lemma fin_entry (hn : 1 ≤ n)
    (hχ : EigBasis (jacobi (c + 1) (starkLink (c + 1) n)) (fun k => nd c k) χ) (l j : Fin (c + 1)) :
    χ l j * linkProd (starkLink (c + 1) n) j = χ l 0 * pv (starkS (n + (c + 1 : ℕ)) n) j (nd c l) := by
  have h : jacobi (c + 1) (starkLink (c + 1) n) *ᵥ χ l = nd c l • χ l := by
    funext i
    have h1 := congrFun (congrFun hχ.eig l) i
    rw [diagonal_mul, Matrix.mul_apply] at h1
    rw [Pi.smul_apply, smul_eq_mul, ← h1]
    change ∑ k, jacobi (c + 1) (starkLink (c + 1) n) i k * χ l k = _
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    congr 1
    exact congrFun (congrFun hχ.symm k) i
  have := jacobi_eigenvector_entry (by omega) h j
  rw [monoPoly_starkLink (zero_le_one.trans hn) (by omega)] at this
  exact this

lemma fin_link_ne (hn : 1 ≤ n) (j : Fin (c + 1)) : linkProd (starkLink (c + 1) n) j ≠ 0 :=
  linkProd_ne_zero (starkLink_ne_zero (zero_le_one.trans hn)) j.2

/-- `B(B+1) + (B+n)(B+n+1) - 2u²` at the node `2u = 2l - c`, `B = c/2`. -/
noncomputable def finE (c : ℕ) (n : ℝ) (l : ℕ) : ℝ :=
  (c : ℝ) / 2 * (c / 2 + 1) + (c / 2 + n) * (c / 2 + n + 1) - nd c l ^ 2 / 2

lemma fin_dual (hn : 1 ≤ n) (i l : ℕ) :
    finE c n l * pv (starkS (n + (c + 1 : ℕ)) n) i (nd c l) -
      ((c : ℝ) - l) * (l + n + 1) * pv (starkS (n + (c + 1 : ℕ)) n) i (nd c l + 2) -
      (l : ℝ) * (c - l + n + 1) * pv (starkS (n + (c + 1 : ℕ)) n) i (nd c l - 2) =
        (n + i) * (n + i + 1) * pv (starkS (n + (c + 1 : ℕ)) n) i (nd c l) := by
  have := (dual_rec (s := starkS (n + (c + 1 : ℕ)) n) (lam := fun i => (n + i) * (n + i + 1))
    (δ := fun i => 2 * (n + i + 1)) (α := fun x => ((c : ℝ) - x) / 2 * ((c + x) / 2 + n + 1))
    (β := fun x => ((c : ℝ) + x) / 2 * ((c - x) / 2 + n + 1)) (e := 2)
    (G := (c : ℝ) / 2 * (c / 2 + 1) + (c / 2 + n) * (c / 2 + n + 1))
    (by unfold starkS; push_cast; rw [add_zero]; exact starkSq_self _ _) (fun i => by push_cast; ring)
    (fun i => by push_cast; ring) (fun x => by push_cast; ring)
    (fun x => by push_cast; ring) (fun i => by
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h := starkS_dual (n := n + (c + 1 : ℕ)) (m := n) (l := n + i) (by linarith)
      unfold starkS
      push_cast at *
      simp only [← add_assoc] at *
      linear_combination 2 * h) i (nd c l)).1
  rw [← this]
  unfold finE nd
  push_cast
  ring

/-- **The Casimir in the node basis.** -/
theorem fin_row (hn : 1 ≤ n) (hχ : EigBasis (jacobi (c + 1) (starkLink (c + 1) n)) (fun k => nd c k) χ)
    {C : ℝ} (hC : 0 < C) (h0 : ∀ k, χ k 0 ^ 2 = C * (starkDt (c + 1) n k / starkDq (c + 1) k))
    (l : Fin (c + 1)) :
    ∃ u v : ℝ, u ^ 2 = ((c : ℝ) - l) * (l + 1) * ((l + n + 1) * (n + c - l)) ∧
      v ^ 2 = (l : ℝ) * (c - l + 1) * ((c - l + n + 1) * (l + n)) ∧
      ∀ j : Fin (c + 1), (n + j) * (n + j + 1) * χ l j = finE c n l * χ l j +
        ((if h : (l : ℕ) + 1 < c + 1 then u * χ ⟨l + 1, h⟩ j else 0) +
        (if h : 1 ≤ (l : ℕ) then v * χ ⟨l - 1, by omega⟩ j else 0)) := by
  have hne := fin_ne hn hC h0
  have hlc : (l : ℝ) ≤ c := by exact_mod_cast Nat.lt_succ_iff.1 l.2
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  refine ⟨if h : (l : ℕ) + 1 < c + 1 then -((c - l) * (l + n + 1) * (χ l 0 / χ ⟨l + 1, h⟩ 0)) else 0,
    if h : 1 ≤ (l : ℕ) then -(l * (c - l + n + 1) * (χ l 0 / χ ⟨l - 1, by omega⟩ 0)) else 0,
    ?_, ?_, fun j => ?_⟩
  · split_ifs with h
    · have h1 := dt_succ hn (c := c) (l := l) (by omega)
      have h2 := dq_succ (c := c) (l := l) (by omega)
      have p1 := dt_pos hn (c := c) (l := l + 1) (by omega)
      have p2 := dq_pos (c + 1) l
      have p3 := dq_pos (c + 1) (l + 1)
      have p4 := dt_pos hn (c := c) (l := l) (by omega)
      rw [neg_sq, mul_pow, div_pow, h0 l, h0 ⟨l + 1, h⟩]
      dsimp only
      generalize starkDt (c + 1) n (l + 1) = T' at *
      generalize starkDt (c + 1) n l = T at *
      generalize starkDq (c + 1) (l + 1) = Q' at *
      generalize starkDq (c + 1) l = Q at *
      have e : T * Q' * ((c - l) * (l + n + 1)) = (l + 1) * (n + c - l) * (T' * Q) := by
        linear_combination T * (l + n + 1) * h2 - Q * (l + 1) * h1
      have e5 : C * (T / Q) / (C * (T' / Q')) = T * Q' / (T' * Q) := by field_simp
      rw [e5, ← mul_div_assoc, div_eq_iff (by positivity)]
      linear_combination ((c : ℝ) - l) * (l + n + 1) * e
    · have : (l : ℝ) = c := by exact_mod_cast (by omega : (l : ℕ) = c)
      rw [this]; ring
  · split_ifs with h
    · obtain ⟨r, hr⟩ : ∃ r, (l : ℕ) = r + 1 := ⟨l - 1, by omega⟩
      have h1 := dt_succ hn (c := c) (l := r) (by omega)
      have h2 := dq_succ (c := c) (l := r) (by omega)
      have p1 := dt_pos hn (c := c) (l := r + 1) (by omega)
      have p2 := dq_pos (c + 1) r
      have p3 := dq_pos (c + 1) (r + 1)
      have p4 := dt_pos hn (c := c) (l := r) (by omega)
      rw [neg_sq, mul_pow, div_pow, h0 l, h0 ⟨l - 1, by omega⟩]
      dsimp only
      rw [show (l : ℕ) - 1 = r by omega, hr]
      push_cast
      generalize starkDt (c + 1) n (r + 1) = T' at *
      generalize starkDt (c + 1) n r = T at *
      generalize starkDq (c + 1) (r + 1) = Q' at *
      generalize starkDq (c + 1) r = Q at *
      have e : T' * Q * (((r : ℝ) + 1) * (n + c - r)) = (c - r) * (n + 1 + r) * (T * Q') := by
        linear_combination Q * ((r : ℝ) + 1) * h1 - T * (n + 1 + r) * h2
      have e5 : C * (T' / Q') / (C * (T / Q)) = T' * Q / (T * Q') := by field_simp
      rw [e5, ← mul_div_assoc, div_eq_iff (by positivity)]
      linear_combination ((r : ℝ) + 1) * (c - r + n) * e
    · have : (l : ℝ) = 0 := by exact_mod_cast (by omega : (l : ℕ) = 0)
      rw [this]; ring
  · refine mul_right_cancel₀ (fin_link_ne hn j) ?_
    have hd := fin_dual (c := c) hn j l
    have e := fin_entry hn hχ l j
    set w := linkProd (starkLink (c + 1) n) j
    have e1 : (if h : (l : ℕ) + 1 < c + 1 then (if h : (l : ℕ) + 1 < c + 1 then
        -((c - l) * (l + n + 1) * (χ l 0 / χ ⟨l + 1, h⟩ 0)) else 0) * χ ⟨l + 1, h⟩ j else 0) * w =
        -(χ l 0 * ((c - l) * (l + n + 1) * pv (starkS (n + (c + 1 : ℕ)) n) j (nd c l + 2))) := by
      split_ifs with h
      · have e' := fin_entry hn hχ ⟨l + 1, h⟩ j
        have := hne ⟨l + 1, h⟩
        rw [mul_assoc, e', nd_add_two]; field_simp
      · have : (l : ℝ) = c := by exact_mod_cast (by omega : (l : ℕ) = c)
        rw [this]; ring
    have e2 : (if h : 1 ≤ (l : ℕ) then (if h : 1 ≤ (l : ℕ) then
        -(l * (c - l + n + 1) * (χ l 0 / χ ⟨l - 1, by omega⟩ 0)) else 0) *
        χ ⟨l - 1, by omega⟩ j else 0) * w =
        -(χ l 0 * (l * (c - l + n + 1) * pv (starkS (n + (c + 1 : ℕ)) n) j (nd c l - 2))) := by
      split_ifs with h
      · have e' := fin_entry hn hχ ⟨l - 1, by omega⟩ j
        have := hne ⟨l - 1, by omega⟩
        have e3 : nd c l - 2 = nd c ((l : ℕ) - 1) := by
          have := nd_add_two c ((l : ℕ) - 1)
          rw [Nat.sub_add_cancel h] at this; linarith
        rw [mul_assoc, e', e3]; field_simp
      · have : (l : ℝ) = 0 := by exact_mod_cast (by omega : (l : ℕ) = 0)
        rw [this]; ring
    rw [add_mul (finE c n l * χ l j), add_mul (dite _ _ _), e1, e2]
    linear_combination ((n + j) * (n + j + 1) - finE c n l) * e - χ l 0 * hd

/-- Mean and variance of the Casimir at a node. -/
theorem fin_casimir (hn : 1 ≤ n)
    (hχ : EigBasis (jacobi (c + 1) (starkLink (c + 1) n)) (fun k => nd c k) χ)
    {C : ℝ} (hC : 0 < C) (h0 : ∀ k, χ k 0 ^ 2 = C * (starkDt (c + 1) n k / starkDq (c + 1) k))
    (l : Fin (c + 1)) :
    ∑ j : Fin (c + 1), ((n + j) * (n + j + 1) - finE c n l) * χ l j ^ 2 = 0 ∧
      ∑ j : Fin (c + 1), ((n + j) * (n + j + 1) - finE c n l) ^ 2 * χ l j ^ 2 =
        ((c : ℝ) - l) * (l + 1) * ((l + n + 1) * (n + c - l)) +
          (l : ℝ) * (c - l + 1) * ((c - l + n + 1) * (l + n)) := by
  obtain ⟨u, v, hu, hv, h⟩ := fin_row hn hχ hC h0 l
  have o := eig_orth hχ
  set A : Fin (c + 1) → ℝ := fun j => if h : (l : ℕ) + 1 < c + 1 then u * χ ⟨l + 1, h⟩ j else 0
  set B : Fin (c + 1) → ℝ := fun j => if h : 1 ≤ (l : ℕ) then v * χ ⟨l - 1, by omega⟩ j else 0
  have h' : ∀ j : Fin (c + 1), ((n + j) * (n + j + 1) - finE c n l) * χ l j = A j + B j := fun j => by
    have := h j
    change _ = _ + (A j + B j) at this
    linarith
  have a1 : ∑ j, A j * χ l j = 0 := by
    simp only [A]
    split_ifs with hh
    · simp_rw [mul_assoc]
      rw [← mul_sum, o, ite_eq_right (fun e => by
        have := congrArg Fin.val e; dsimp only at this; omega), mul_zero]
    · simp
  have a2 : ∑ j, B j * χ l j = 0 := by
    simp only [B]
    split_ifs with hh
    · simp_rw [mul_assoc]
      rw [← mul_sum, o, ite_eq_right (fun e => by
        have := congrArg Fin.val e; dsimp only at this; omega), mul_zero]
    · simp
  have a3 : ∑ j, A j * A j = u ^ 2 := by
    simp only [A]
    split_ifs with hh
    · calc _ = ∑ j, u ^ 2 * (χ ⟨l + 1, hh⟩ j * χ ⟨l + 1, hh⟩ j) :=
            sum_congr rfl fun j _ => by ring
        _ = _ := by rw [← mul_sum, o, ite_eq_left rfl, mul_one]
    · have : (l : ℝ) = c := by exact_mod_cast (by omega : (l : ℕ) = c)
      rw [hu, this]; simp
  have a4 : ∑ j, B j * B j = v ^ 2 := by
    simp only [B]
    split_ifs with hh
    · calc _ = ∑ j, v ^ 2 * (χ ⟨l - 1, by omega⟩ j * χ ⟨l - 1, by omega⟩ j) :=
            sum_congr rfl fun j _ => by ring
        _ = _ := by rw [← mul_sum, o, ite_eq_left rfl, mul_one]
    · have : (l : ℝ) = 0 := by exact_mod_cast (by omega : (l : ℕ) = 0)
      rw [hv, this]; simp
  have a5 : ∑ j, A j * B j = 0 := by
    simp only [A, B]
    split_ifs with h1 h2
    · calc _ = ∑ j, u * v * (χ ⟨l + 1, h1⟩ j * χ ⟨l - 1, by omega⟩ j) :=
            sum_congr rfl fun j _ => by ring
        _ = _ := by
          rw [← mul_sum, o, ite_eq_right (fun e => by
            have := congrArg Fin.val e; dsimp only at this; omega), mul_zero]
    all_goals simp
  constructor
  · calc _ = ∑ j, (A j * χ l j + B j * χ l j) := sum_congr rfl fun j _ => by
          rw [← add_mul, ← h' j]; ring
      _ = 0 := by rw [sum_add_distrib, a1, a2, add_zero]
  · calc _ = ∑ j, (A j * A j + 2 * (A j * B j) + B j * B j) := sum_congr rfl fun j _ => by
          rw [show A j * A j + 2 * (A j * B j) + B j * B j = (A j + B j) ^ 2 by ring, ← h' j]; ring
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, a3, a4, a5, hu, hv]; ring

/-- **The first two moments** of `2j - c` for `n ≥ 498 c`. -/
theorem fin_moments (hc : 1 ≤ c) (hn : 498 * (c : ℝ) ≤ n)
    (hχ : EigBasis (jacobi (c + 1) (starkLink (c + 1) n)) (fun k => nd c k) χ)
    {C : ℝ} (hC : 0 < C) (h0 : ∀ k, χ k 0 ^ 2 = C * (starkDt (c + 1) n k / starkDq (c + 1) k))
    (l : Fin (c + 1)) :
    |∑ j : Fin (c + 1), (2 * (j : ℝ) - c) * χ l j ^ 2| ≤ (c : ℝ) / 400 ∧
      994 / 1000 * ((c : ℝ) + 2 * (l : ℝ) * (c - l)) ≤
        ∑ j : Fin (c + 1), (2 * (j : ℝ) - c) ^ 2 * χ l j ^ 2 := by
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hn1 : 1 ≤ n := by linarith
  have hlc : (l : ℝ) ≤ c := by exact_mod_cast Nat.lt_succ_iff.1 l.2
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  obtain ⟨m1, m2⟩ := fin_casimir hn1 hχ hC h0 l
  have m0 : ∑ j, χ l j ^ 2 = 1 := by
    simp_rw [sq]; rw [eig_orth hχ, ite_eq_left rfl]
  set F := ∑ j : Fin (c + 1), (2 * (j : ℝ) - c) * χ l j ^ 2 with hF
  set G := ∑ j : Fin (c + 1), (2 * (j : ℝ) - c) ^ 2 * χ l j ^ 2 with hG
  have hw : ∀ j : Fin (c + 1), (2 * (j : ℝ) - c) ^ 2 ≤ c ^ 2 := fun j => by
    have h1 : (j : ℝ) ≤ c := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  have hG0 : 0 ≤ G := sum_nonneg fun j _ => by positivity
  have hG1 : G ≤ c ^ 2 := by
    calc G ≤ ∑ j, (c : ℝ) ^ 2 * χ l j ^ 2 :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j) (sq_nonneg _)
      _ = _ := by rw [← mul_sum, m0, mul_one]
  -- the deviation of the Casimir
  set e : ℝ := (c : ℝ) / 2 * (c / 2 + 1) - nd c l ^ 2 / 2 with he
  have hx2 : nd c l ^ 2 ≤ c ^ 2 := by unfold nd; nlinarith
  have hdev : ∀ j : Fin (c + 1), (n + j) * (n + j + 1) - finE c n l =
      (2 * (j : ℝ) - c) / 2 * (c + 2 * n + 1) + (2 * (j : ℝ) - c) ^ 2 / 4 - e := fun j => by
    rw [he]; unfold finE; ring
  have f1 : F * (c + 2 * n + 1) = 2 * e - G / 2 := by
    have : F / 2 * (c + 2 * n + 1) + G / 4 - e * ∑ j, χ l j ^ 2 = 0 := by
      rw [← m1, hF, hG, mul_sum, sum_div, sum_mul, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [hdev]; ring
    rw [m0] at this; linarith
  constructor
  · have hs : 0 < (c : ℝ) + 2 * n + 1 := by linarith
    have f2 : |F| * (c + 2 * n + 1) ≤ 2 * (c : ℝ) ^ 2 := by
      rw [← abs_of_pos hs, ← abs_mul, f1, abs_le]
      constructor <;> nlinarith [sq_nonneg (nd c l)]
    have f3 : |F| * (996 * c) ≤ 2 * (c : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans f2
    have f4 : |F| * 996 ≤ 2 * c := by
      refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < c)
      linarith
    linarith
  · -- the variance
    have v1 : n ^ 2 * ((c : ℝ) + 2 * (l : ℝ) * (c - l)) ≤
        ∑ j : Fin (c + 1), ((n + j) * (n + j + 1) - finE c n l) ^ 2 * χ l j ^ 2 := by
      rw [m2]
      have q1 : n ^ 2 ≤ (l + n + 1) * (n + c - l) := by nlinarith
      have q2 : n ^ 2 ≤ (c - l + n + 1) * (l + n) := by nlinarith
      have q3 := mul_le_mul_of_nonneg_left q1 (mul_nonneg (sub_nonneg.2 hlc) (by positivity : (0 : ℝ) ≤ l + 1))
      have q4 := mul_le_mul_of_nonneg_left q2 (mul_nonneg hl0 (by linarith : (0 : ℝ) ≤ c - l + 1))
      linarith
    have v2 : ∑ j : Fin (c + 1), ((n + j) * (n + j + 1) - finE c n l) ^ 2 * χ l j ^ 2 ≤
        ∑ j : Fin (c + 1), ((2 * (j : ℝ) - c) / 2 * (c + 2 * n + 1) + (2 * (j : ℝ) - c) ^ 2 / 4) ^ 2 *
          χ l j ^ 2 := by
      have : ∑ j : Fin (c + 1), ((2 * (j : ℝ) - c) / 2 * (c + 2 * n + 1) + (2 * (j : ℝ) - c) ^ 2 / 4) ^ 2 *
          χ l j ^ 2 = ∑ j : Fin (c + 1), ((n + j) * (n + j + 1) - finE c n l) ^ 2 * χ l j ^ 2 +
            2 * e * ∑ j : Fin (c + 1), ((n + j) * (n + j + 1) - finE c n l) * χ l j ^ 2 +
              e ^ 2 * ∑ j, χ l j ^ 2 := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [hdev]; ring
      rw [this, m1, m0]; nlinarith [sq_nonneg e]
    have v3 : ∑ j : Fin (c + 1), ((2 * (j : ℝ) - c) / 2 * (c + 2 * n + 1) + (2 * (j : ℝ) - c) ^ 2 / 4) ^ 2 *
          χ l j ^ 2 ≤ (n * (1 + 252 / 100000)) ^ 2 * G := by
      rw [hG, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : (j : ℝ) ≤ c := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have k1 : 0 ≤ (c + 2 * n + 1) / 2 + (2 * (j : ℝ) - c) / 4 := by linarith
      have k2 : (c + 2 * n + 1) / 2 + (2 * (j : ℝ) - c) / 4 ≤ n * (1 + 252 / 100000) := by linarith
      calc _ = ((c + 2 * n + 1) / 2 + (2 * (j : ℝ) - c) / 4) ^ 2 * (2 * (j : ℝ) - c) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ k1 k2 2) (sq_nonneg _)
    have v4 : (c : ℝ) + 2 * (l : ℝ) * (c - l) ≤ (1 + 252 / 100000) ^ 2 * G := by
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < n ^ 2)
      calc _ ≤ _ := v1
        _ ≤ _ := v2.trans v3
        _ = _ := by ring
    nlinarith

end SharpSlope
