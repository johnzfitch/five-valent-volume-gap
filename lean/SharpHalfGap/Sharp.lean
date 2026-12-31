/-
"The Sharp Five-Valent Gap at Common Spin One Half": Theorem 1.1 (the least gap at each largest
spin), for the matrix of the recoupling grid with the pairing `(a, M | b, c)`, `a ≤ b ≤ c ≤ M`.

The paper uses that the spectrum does not depend on the order of the four outer spins. For the
matrices this is a statement about the operator, so it is not assumed here: the theorem is about the
pairing in which the paper proves it.

The frozen definitions `sharpF`, `opNorm`, `sharpQ` are in `SharpHalfGap/Defs.lean`.
-/
import SharpHalfGap.Mono
import SharpHalfGap.Even
import SharpHalfGap.Odd

namespace SharpHalfGap

open Matrix Finset Module.End VolumeGap

/-- From `4 ≤ ‖F_M‖² q²` to `Q_M ≤ q`. -/
lemma sharpQ_le_of {M : ℕ} (hM : 0 < M) {q : ℝ} (hq : 0 ≤ q) (h : 4 ≤ nF M ^ 2 * q ^ 2) :
    sharpQ M ≤ q := by
  have hN := nF_pos hM
  refine (div_le_iff₀ hN).2 (le_of_sq_le_sq ?_ (mul_nonneg hq hN.le))
  change (2 : ℝ) ^ 2 ≤ (q * nF M) ^ 2
  rw [mul_pow]; linarith

/-- From `4 < ‖F_M‖² q²` to `Q_M < q`. -/
lemma sharpQ_lt_of {M : ℕ} (hM : 0 < M) {q : ℝ} (hq : 0 ≤ q) (h : 4 < nF M ^ 2 * q ^ 2) :
    sharpQ M < q := by
  have hN := nF_pos hM
  refine (div_lt_iff₀ hN).2 (lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hq hN.le) ?_)
  change (2 : ℝ) ^ 2 < (q * nF M) ^ 2
  rw [mul_pow]; linarith

/-- From `‖F_M‖² q² ≤ 4` to `q ≤ Q_M`. -/
lemma le_sharpQ_of {M : ℕ} (hM : 0 < M) {q : ℝ} (h : nF M ^ 2 * q ^ 2 ≤ 4) : q ≤ sharpQ M := by
  have hN := nF_pos hM
  refine (le_div_iff₀ hN).2 (le_of_sq_le_sq ?_ (by norm_num))
  change (q * nF M) ^ 2 ≤ (2 : ℝ) ^ 2
  rw [mul_pow]; linarith

/-! ### FROZEN statements -/

/-- **Theorem 1.1, the bound and its equality case.** Let `1 ≤ a ≤ b ≤ c ≤ M` be doubled spins with
`2 ≤ M` and `a + b + c + M` odd, and let `8T` be the grid matrix at `j₁ = 1/2` for the pairing
`(a, M | b, c)`. If `8T ≠ 0` then `q_min ≥ Q_M`, with equality exactly for `a = M - 1`,
`b = c = M`. -/
theorem sharp_gap {a b c M : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcM : c ≤ M)
    (hM : 2 ≤ M) (hpar : (1 + a + M + b + c) % 2 = 0) (hne : gridMatrix 2 2 1 a M b c ≠ 0) :
    sharpQ M ≤ qmin (gridMatrix 2 2 1 a M b c) ∧
      (qmin (gridMatrix 2 2 1 a M b c) = sharpQ M ↔ a = M - 1 ∧ b = M ∧ c = M) := by
  have hq := (qmin_pos hne gridMatrix_isHermitian).le
  have hM0 : 0 < M := by omega
  rcases Nat.lt_or_ge (a + M) (b + c) with h | h
  · -- even dimension
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ M by omega)
    have hd : 1 ≤ d := by omega
    obtain ⟨hqe, hne'⟩ := grid_chain (n := 2 * (a + 1)) (d := d) hpar
      (by simp only [halfLow, pairLow]; omega)
      (by simp only [halfLow, halfHigh, pairLow, pairHigh]; omega)
    obtain ⟨h1, h2⟩ := even_bound (a := a) (b := b) (c := c) hd hbc (by omega) (by omega) (hne' hne)
    rw [← hqe] at h1 h2
    refine ⟨sharpQ_le_of hM0 hq h1, fun heq => ?_, fun heq => ?_⟩
    · by_contra hcon
      exact (sharpQ_lt_of hM0 hq (h2 (by omega))).ne' heq
    · obtain ⟨e1, rfl, rfl⟩ := heq
      obtain rfl : d = 1 := by omega
      refine le_antisymm (le_sharpQ_of hM0 ?_) (sharpQ_le_of hM0 hq h1)
      rw [hqe]
      exact even_equality a
  · -- odd dimension
    have hn2 : M ≤ a + b + c := by
      by_contra hcon
      refine hne ?_
      have hzero := halfGrid_eq_jacobi (a₂ := a) (a₃ := M) (a₄ := b) (a₅ := c) 2 2 hpar
      have hsmall : halfHigh a M b c - halfLow a M b c ≤ 1 := by
        simp only [halfLow, halfHigh, pairLow, pairHigh]; omega
      ext i j
      have hi := ((halfEquiv hpar).symm i).2
      have hj := ((halfEquiv hpar).symm j).2
      have := congrFun (congrFun hzero ((halfEquiv hpar).symm i)) ((halfEquiv hpar).symm j)
      rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, jacobi,
        ite_eq_right (by omega), ite_eq_right (by omega)] at this
      simpa using this
    obtain ⟨K, x, y, e, rfl, rfl, rfl, rfl⟩ : ∃ K x y e, a = K + x ∧ b = K + y ∧ c = K + e ∧
        M = K + x + (1 + y + e) := by
      have hx : (a + b + c + 1 - M) / 2 ≤ a := by omega
      refine ⟨(a + b + c + 1 - M) / 2, a - (a + b + c + 1 - M) / 2, b - (a + b + c + 1 - M) / 2,
        c - (a + b + c + 1 - M) / 2, ?_, ?_, ?_, ?_⟩ <;> omega
    obtain ⟨hqe, hne'⟩ := grid_chain (n := 2 * K + 1) (d := 1 + y + e) hpar
      (by simp only [halfLow, pairLow]; omega)
      (by simp only [halfLow, halfHigh, pairLow, pairHigh]; omega)
    have h1 := odd_bound (K := K) (x := x) (y := y) (e := e) (M := K + x + (1 + y + e))
      (by omega) (by omega) (by omega) (hne' hne)
    rw [← hqe] at h1
    have hlt := sharpQ_lt_of hM0 hq h1
    refine ⟨hlt.le, fun heq => absurd heq hlt.ne', fun heq => ?_⟩
    omega

/-- **Theorem 1.1, monotonicity.** `Q_M` is strictly increasing on `M ≥ 2`. -/
theorem sharpQ_strictMonoOn : StrictMonoOn sharpQ (Set.Ici 2) := by
  have step : ∀ P : ℕ, 0 < P → sharpQ P < sharpQ (P + 1) := fun P hP =>
    div_lt_div_of_pos_left (by norm_num) (nF_pos P.succ_pos) (nF_succ_lt hP)
  intro m hm n _ hmn
  have hm : 2 ≤ m := hm
  induction n, (show m + 1 ≤ n from hmn) using Nat.le_induction with
  | base => exact step m (by omega)
  | succ n hn ih => exact (ih (show 2 ≤ n by omega) (by omega)).trans (step n (by omega))

/-- **Theorem 1.1, the first value.** `Q_2 = 2 √(18 - 2 √41)`. -/
theorem sharpQ_two : sharpQ 2 = 2 * √(18 - 2 * √41) := by
  change 2 / nF 2 = _
  have h41 : √41 ^ 2 = (41 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [nF_two, div_eq_mul_inv, ← Real.sqrt_inv]
  congr 2
  have : (9 : ℝ) + √41 ≠ 0 := by positivity
  field_simp
  linear_combination 2 * h41

/-- `4.5579607 < Q_2 < 4.5579608`. -/
theorem sharpQ_two_bounds : (4.5579607 : ℝ) < sharpQ 2 ∧ sharpQ 2 < 4.5579608 := by
  rw [sharpQ_two]
  have h1 : (6.40312423 : ℝ) < √41 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √41 < (6.40312425 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h3 : (4.5579607 / 2 : ℝ) < √(18 - 2 * √41) :=
    Real.lt_sqrt_of_sq_lt (lt_trans (by norm_num) (show (18 - 2 * 6.40312425 : ℝ) < _ by linarith))
  have h4 : √(18 - 2 * √41) < (4.5579608 / 2 : ℝ) := (Real.sqrt_lt' (by norm_num)).2
    (lt_trans (show _ < (18 - 2 * 6.40312423 : ℝ) by linarith) (by norm_num))
  constructor <;> linarith

/-- **Theorem 1.1, consequence.** On the slice `j₁ = 1/2`, in the pairing `(a, M | b, c)`, every
nonzero eigenvalue of `8T` has modulus at least `2 √(18 - 2 √41)`, with equality only at
`(1/2; 1/2, 1, 1, 1)`. -/
theorem sharp_gap_all {a b c M : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcM : c ≤ M)
    (hpar : (1 + a + M + b + c) % 2 = 0) (hne : gridMatrix 2 2 1 a M b c ≠ 0) :
    2 * √(18 - 2 * √41) ≤ qmin (gridMatrix 2 2 1 a M b c) ∧
      (qmin (gridMatrix 2 2 1 a M b c) = 2 * √(18 - 2 * √41) ↔ a = 1 ∧ b = 2 ∧ c = 2 ∧ M = 2) := by
  have hM : 2 ≤ M := by omega
  obtain ⟨h1, h2⟩ := sharp_gap ha hab hbc hcM hM hpar hne
  rw [← sharpQ_two]
  rcases hM.eq_or_lt with rfl | hM3
  · refine ⟨h1, h2.trans ?_⟩
    omega
  · have h3 := (sharpQ_strictMonoOn (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 hM) hM3).trans_le h1
    exact ⟨h3.le, fun h => absurd h h3.ne', fun h => by omega⟩

end SharpHalfGap
