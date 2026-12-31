/-
Helper for Lemma 6.2 of "The Three-Spin Limit of the Five-Valent Volume Operator": from the test on
the polynomials `monicOP` to the bound for every magnetic weight.

* `chain_first`, `chain_second`: `monicOP` and `normOP` for the weights of the two chains;
* `lift_of_test`: `ShellTestFull` gives `LiftData`;
* `ray_lift_sq`: `25/16 < μ²`.
-/
import ThreeSpin.WideLift

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

section Full

variable {a b m : ℕ} {M : ℤ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ} {c : ℝ}

lemma sX_zero (b m : ℕ) : sX b m 0 = 0 := by
  unfold sX starkS; push_cast; rw [add_zero]; exact starkSq_self _ _

lemma eig_col {N : ℕ} {X : Matrix (Fin N) (Fin N) ℝ} {x : Fin N → ℝ} {ξ : Matrix (Fin N) (Fin N) ℝ}
    (hξ : EigBasis X x ξ) (i : Fin N) : ∑ k, ξ k i ^ 2 = 1 := by
  have := congrFun (congrFun hξ.right i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  rw [← this]; exact sum_congr rfl fun k _ => by rw [transpose_apply, sq]

lemma chain_first (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ) (hc : 0 < c)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b m (nd b k)) (i : ℕ) (hi : i ≤ b) :
    (∀ y : ℤ, ((monicOP (nodes b) (rayW b m) i y : ℚ) : ℝ) = pv (sX b m) i y) ∧
      ((normOP (nodes b) (rayW b m) i : ℚ) : ℝ) = 1 / c * LX b m i ^ 2 := by
  refine monicOP_chain (n := b) (L := LX b m) (by positivity) (sX_zero b m) (fun i hi => ?_)
    (fun i hi => link_ne (b := b) (m := m) ⟨i, by omega⟩) (fun i hi => ?_) i hi
  · have hL : 1 / c * LX b m i ^ 2 = ∑ k, (ξ k ⟨i, by omega⟩ * LX b m i) ^ 2 / c := by
      simp_rw [mul_pow]
      rw [← sum_div, ← sum_mul, eig_col hξ]; ring
    rw [inv_sum_nodes, hL]
    refine sum_congr rfl fun k _ => ?_
    have e := stark_entry hξ k ⟨i, by omega⟩
    rw [nd_cast, rayW_cast, nd_cast]
    have h2 := (h0 k).2
    dsimp only at e
    have : (ξ k ⟨i, by omega⟩ * LX b m i) ^ 2 = c * wR b m (nd b k) * pv (sX b m) i (nd b k) ^ 2 := by
      rw [e, mul_pow, h2]
    rw [this]
    field_simp
  · unfold LX
    rw [linkProd_succ, mul_pow, mul_comm]
    congr 1
    unfold sX starkS starkLink
    rw [Real.sq_sqrt (starkSq_pos (Nat.cast_nonneg m) (by omega) (by omega)).le]

lemma chain_second (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (h0 : ∀ k, 0 < χ k 0 ∧ χ k 0 ^ 2 = (Nat.choose a k : ℝ) / 2 ^ a) (i : ℕ) (hi : i ≤ a) :
    (∀ y : ℤ, ((monicOP (nodes a) (rayZ a) i y : ℚ) : ℝ) = pv (spinS a) i y) ∧
      ((normOP (nodes a) (rayZ a) i : ℚ) : ℝ) = 2 ^ a * LY a i ^ 2 := by
  refine monicOP_chain (n := a) (L := LY a) (by positivity) spinS_zero (fun i hi => ?_)
    (fun i hi => spin_link_ne (a := a) ⟨i, by omega⟩) (fun i hi => ?_) i hi
  · rw [inv_sum_nodes, ← mul_one (LY a i ^ 2), ← eig_col hχ ⟨i, by omega⟩, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have e := spin_entry hχ k ⟨i, by omega⟩
    have hz : ((rayZ a (2 * (k : ℕ) - a) : ℚ) : ℝ) = Nat.choose a k := by
      unfold rayZ
      rw [show (((a : ℤ) + (2 * (k : ℕ) - a)) / 2).toNat = k by omega]; push_cast; rfl
    rw [hz, nd_cast]
    have h2 := (h0 k).2
    dsimp only at e
    have : (χ k ⟨i, by omega⟩ * LY a i) ^ 2 =
        (Nat.choose a k : ℝ) / 2 ^ a * pv (spinS a) i (nd a k) ^ 2 := by rw [e, mul_pow, h2]
    calc _ = 2 ^ a * ((Nat.choose a k : ℝ) / 2 ^ a * pv (spinS a) i (nd a k) ^ 2) := by field_simp
      _ = _ := by rw [← this]; ring
  · unfold LY
    rw [linkProd_succ, mul_pow, mul_comm]
    congr 1
    unfold spinS spinLink
    rw [Real.sq_sqrt (spinLink_sq_pos (by omega) (by omega)).le]

/-- The recurrence coefficients of the product weight. -/
noncomputable abbrev sF (a b m : ℕ) : ℕ → ℝ := opS (nodes a) fun x => rayW b m x * rayZ a x

lemma sg_sq (hab : a < b) (hpar : a % 2 = b % 2)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b m (nd b k))
    (h1 : ∀ k, 0 < χ k 0 ∧ χ k 0 ^ 2 = (Nat.choose a k : ℝ) / 2 ^ a) (l : Fin (a + 1)) :
    sg hab ξ χ l ^ 2 = c / 2 ^ a * (wR b m (nd a l) * Nat.choose a l) := by
  unfold sg
  rw [mul_pow, (h0 _).2, (h1 l).2, nd_matchIx hab hpar, wR_neg]; ring

lemma norm_product (hab : a < b) (hpar : a % 2 = b % 2) (hc : 0 < c)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b m (nd b k))
    (h1 : ∀ k, 0 < χ k 0 ∧ χ k 0 ^ 2 = (Nat.choose a k : ℝ) / 2 ^ a) (r : ℕ) :
    ((normOP (nodes a) (fun x => rayW b m x * rayZ a x) r : ℚ) : ℝ) =
      2 ^ a / c * opB (fun l => sg hab ξ χ l ^ 2) (sF a b m) r r := by
  unfold normOP opB
  push_cast
  rw [inv_sum_nodes, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hz : ((rayZ a (2 * (l : ℕ) - a) : ℚ) : ℝ) = Nat.choose a l := by
    unfold rayZ
    rw [show (((a : ℤ) + (2 * (l : ℕ) - a)) / 2).toNat = l by omega]; push_cast; rfl
  rw [monicOP_pv, rayW_cast, hz, nd_cast, sg_sq hab hpar h0 h1]
  field_simp

/-- The test in the normalisation of the chains; `w⁴ = Δ m²`. -/
theorem lift_of_test (hab : a < b) (hpar : a % 2 = b % 2)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ) (hc : 0 < c)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b m (nd b k))
    (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (h1 : ∀ k, 0 < χ k 0 ∧ χ k 0 ^ 2 = (Nat.choose a k : ℝ) / 2 ^ a) {w : ℝ} (hw : 0 ≤ w)
    (hD : 0 ≤ Dlt b m) (hw4 : w ^ 4 = Dlt b m * m ^ 2) {r : ℕ} (hr : r ≤ a) {t : ℕ → ℝ}
    (h : ShellTestFull b m a r t) : LiftData hab m ξ χ (sF a b m) (Dlt b m * w) r t := by
  obtain ⟨t1, t2⟩ := h
  constructor
  · intro l
    have hl := l.2
    have := t1 (2 * (l : ℕ) - a) (by rw [mem_nodes]; omega)
    rw [monicOP_pv, nd_cast] at this
    rw [this]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    push_cast
    rw [(chain_first hξ hc h0 i (by omega)).1, (chain_second hχ h1 (r - i) (by omega)).1, nd_cast]
  · have e : ∑ i ∈ range (r + 1), ((m : ℝ) + i) * (m + i + 1) * t i ^ 2 *
        ((normOP (nodes b) (rayW b m) i * normOP (nodes a) (rayZ a) (r - i) : ℚ) : ℝ) =
        2 ^ a / c * ∑ i ∈ range (r + 1), cas m i * t i ^ 2 * (LX b m i ^ 2 * LY a (r - i) ^ 2) := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      push_cast
      rw [(chain_first hξ hc h0 i (by omega)).2, (chain_second hχ h1 (r - i) (by omega)).2]
      unfold cas; ring
    rw [e, norm_product hab hpar hc h0 h1] at t2
    set S := ∑ i ∈ range (r + 1), cas m i * t i ^ 2 * (LX b m i ^ 2 * LY a (r - i) ^ 2)
    set d := opB (fun l => sg hab ξ χ l ^ 2) (sF a b m) r r
    have hd : 0 ≤ d := sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
    have hq : (0 : ℝ) < 2 ^ a / c := by positivity
    have : (2 ^ a / c * S) ^ 4 ≤ (2 ^ a / c * (Dlt b m * w * d)) ^ 4 := by
      refine t2.trans (le_of_eq ?_)
      change _ * Dlt b m ^ 5 * _ = _
      linear_combination (-(2 ^ a / c * (Dlt b m * d)) ^ 4) * hw4
    exact le_of_mul_le_mul_left (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this) hq

/-- **Lemma 6.2.** -/
theorem ray_lift_sq (hab : a < b) (hpar : a % 2 = b % 2) (ha : 1 ≤ a) (hm : 3 ≤ m)
    (h : ∀ r ≤ a, ∃ t : ℕ → ℝ, ShellTestFull b m a r t) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) (hμ0 : μ ≠ 0) :
    25 / 16 < μ ^ 2 := by
  have hM := ray_parity hμ
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast (by omega : 3 ≤ b)
  have hD : 21 ≤ Dlt b m := by unfold Dlt; nlinarith
  have hD0 : 0 < Dlt b m := by linarith
  obtain ⟨ξ, hξ, c, hc, hξ0⟩ := inv_ray_basis b m
  obtain ⟨χ, hχ, hχ0⟩ := inv_spin_basis a
  obtain ⟨ρ, r1, r2, r3⟩ := spin_rev hχ (fun k => (hχ0 k).1) ha
  -- `v⁸ = Δ m²`
  set v : ℝ := √√√(Dlt b m * m ^ 2) with hv
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv8 : v ^ 8 = Dlt b m * m ^ 2 := by
    rw [show v ^ 8 = ((v ^ 2) ^ 2) ^ 2 by ring, hv, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hv1 : 1.92 ≤ v := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) hv0 ?_
    rw [hv8]
    have : (9 : ℝ) ≤ m ^ 2 := by nlinarith
    calc (1.92 : ℝ) ^ 8 ≤ 21 * 9 := by norm_num
      _ ≤ _ := by gcongr
  choose! t ht using h
  set w : Fin (a + 1) → ℝ := fun l => sg hab ξ χ l ^ 2 with hw
  have hwp : ∀ l, 0 < w l := fun l => pow_pos (mul_pos (hξ0 _).1 (hχ0 l).1) 2
  have hwr : ∀ l : Fin (a + 1), w l.rev = w l := fun l => by
    simp only [hw]
    rw [sg_sq hab hpar hξ0 hχ0, sg_sq hab hpar hξ0 hχ0, nd_rev, wR_neg, Fin.val_rev,
      show a + 1 - ((l : ℕ) + 1) = a - l by omega, Nat.choose_symm (by omega)]
  have hs0 : sF a b m 0 = 0 := by simp [sF, opS]
  have hnorm := norm_product (m := m) hab hpar hc hξ0 hχ0
  have hs : ∀ i, i < a → sF a b m (i + 1) * opB w (sF a b m) i i =
      opB w (sF a b m) (i + 1) (i + 1) := fun i hi => by
    have hp := op_pos (s := sF a b m) hwp (n := i) (by omega)
    have e : sF a b m (i + 1) = opB w (sF a b m) (i + 1) (i + 1) / opB w (sF a b m) i i := by
      conv_lhs => rw [sF, opS]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, hnorm, hnorm]
      exact mul_div_mul_left _ _ (by positivity)
    rw [e]; field_simp
  have horth : ∀ r ≤ a, ∀ r' ≤ a, r ≠ r' → opB w (sF a b m) r r' = 0 := fun r hr r' hr' hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact op_orth hwr hs0 hs r' hr' r hlt
    · rw [opB_comm]; exact op_orth hwr hs0 hs r hr r' hlt
  have hcr : ∀ r r', 2 * m + r + r' < a → ∑ l, w l * ρ l *
      (pv (sF a b m) r (nd a l) * pv (sF a b m) r' (nd a l)) = 0 := fun r r' hrr => by
    have := op_cross (b := b) (sF a b m) (sF a b m) hrr
    rw [← mul_zero (c / 2 ^ a * ρ 0), ← this, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [hw]
    rw [sg_sq hab hpar hξ0 hχ0, r3 l]; ring
  have hcp := cp_pos
  have hcp1 := cp_lt
  have hlift : ∀ r ≤ a, LiftData hab m ξ χ (sF a b m) (Dlt b m * v ^ 2) r (t r) := fun r hr =>
    lift_of_test hab hpar hξ hc hξ0 hχ hχ0 (by positivity) hD0.le
      (by rw [← hv8]; ring) hr (ht r hr)
  have key := ray_interp (M := M) hab hpar (by omega) hξ (fun k => (hξ0 k).1.ne') hχ (L := cp * v)
    (by positivity) (fun ψ₀ hψ₀ => by
      obtain ⟨h, h1, h2⟩ := lift_data hab hpar (by omega) hξ (fun k => (hξ0 k).1.ne') hχ
        (endV hab m M ξ χ ρ (sF a b m)) (row_mem_endV hab hM hs0 hχ r2)
        (W := Dlt b m * v ^ 2) (by positivity)
        (lift_exists hab hpar hM hξ hχ r1 r2 horth hcr hlift) ψ₀ hψ₀
      refine ⟨h, h1, h2.trans (le_of_eq ?_)⟩
      field_simp) hμ hμ0
  have hpi := Real.pi_lt_d4
  have hpi0 := Real.pi_pos
  have hP : 1.62 * (m : ℝ) ^ 2 ≤ sizeP m ^ 4 := by
    have h1 : 4 / Real.pi * (m : ℝ) ≤ sizeP m ^ 2 := by
      have h2 := le_gam_sq (t := (m : ℝ)) (by positivity)
      have h3 := gam_zero_sq
      unfold sizeP
      rw [mul_pow, mul_pow, h3]
      calc 4 / Real.pi * (m : ℝ) ≤ 4 / Real.pi * gam m ^ 2 := by gcongr; linarith
        _ = _ := by ring
    have h4 : 1.2732 ≤ 4 / Real.pi := by rw [le_div_iff₀ hpi0]; linarith
    calc 1.62 * (m : ℝ) ^ 2 ≤ (1.2732 * m) ^ 2 := by nlinarith
      _ ≤ (sizeP m ^ 2) ^ 2 := by
        gcongr; exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans h1
      _ = _ := by ring
  have hB : 5.67 ≤ bSq m := by
    unfold bSq
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have lo : 9.18 * v ^ 8 ≤ sizeP m ^ 4 * bSq m * Dlt b m := by
    rw [hv8]
    calc 9.18 * (Dlt b m * (m : ℝ) ^ 2) ≤ 1.62 * (m : ℝ) ^ 2 * 5.67 * Dlt b m := by
          nlinarith [mul_pos hD0 (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]
      _ ≤ _ := by gcongr
  have hcps : cp ^ 2 ≤ 0.8225 := by rw [cp_sq]; have h1 := Real.pi_lt_d6; have h2 := Real.pi_pos; nlinarith
  have up : ((cp * v) ^ 2 + 1 / 4) ^ 3 * (cp * v + cp) ^ 2 ≤ 1.36 * v ^ 8 := by
    have u0 : 3.68 ≤ v ^ 2 := by nlinarith
    have u1 : (cp * v) ^ 2 + 1 / 4 ≤ 0.8905 * v ^ 2 := by
      rw [mul_pow]; nlinarith
    have u2 : (cp * v + cp) ^ 2 ≤ 1.905 * v ^ 2 := by
      have : (cp * v + cp) ^ 2 = cp ^ 2 * (v + 1) ^ 2 := by ring
      have h3 : v + 1 ≤ 1.521 * v := by linarith
      rw [this]
      calc _ ≤ 0.8225 * (1.521 * v) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith
    calc _ ≤ (0.8905 * v ^ 2) ^ 3 * (1.905 * v ^ 2) := by gcongr
      _ = (0.8905 ^ 3 * 1.905) * v ^ 8 := by ring
      _ ≤ _ := by gcongr; norm_num
  by_contra hcon
  have h8 : μ ^ 8 ≤ (25 / 16) ^ 4 := by
    rw [show μ ^ 8 = (μ ^ 2) ^ 4 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (not_lt.1 hcon) 4
  have : 9.18 * v ^ 8 ≤ 1.36 * v ^ 8 * (25 / 16) ^ 4 :=
    lo.trans (key.trans (mul_le_mul up h8 (by positivity) (by positivity)))
  nlinarith [pow_pos (by linarith : 0 < v) 8]

end Full

end ThreeSpin
