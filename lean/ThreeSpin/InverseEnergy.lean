/-
Helper for Proposition 5.1 of "The Three-Spin Limit of the Five-Valent Volume Operator" (`m = 2`): the
weight, the row bound for `b ≤ 56`, and the energies of the two horizontal vectors.

* `wR_two`: `W(x) = Q(x)² - (2b + 6)²`, `Q(x) = b² + 6b + 10 - x²`;
* `rayR_two_le`: `R ≤ (9/8) (π²/12 + hSum b / 5 + (b + 1)/75)`;
* `casimir_form`: the quadratic form of the Casimir in the node basis;
* `energy_one`, `energy_node`: `∑ ℓ(ℓ+1) c_ℓ²` for the vectors `1` and `x`.
-/
import ThreeSpin.InverseOne

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

/-- `Q(x)`. -/
noncomputable def qq (b : ℕ) (x : ℝ) : ℝ := (b : ℝ) ^ 2 + 6 * b + 10 - x ^ 2

lemma wR_two (b : ℕ) (x : ℝ) : wR b 2 x = qq b x ^ 2 - (2 * b + 6) ^ 2 := by
  have : wR b 2 x = (((b : ℝ) + 2) ^ 2 - x ^ 2) * (((b : ℝ) + 4) ^ 2 - x ^ 2) := by
    unfold wR
    rw [prod_Icc_succ_top (by norm_num), Icc_self, prod_singleton]
    push_cast; ring
  rw [this]; unfold qq; ring

lemma qq_ge {b : ℕ} {v : ℝ} (hv : |v| ≤ b - 2) : 10 * (b : ℝ) + 6 ≤ qq b v := by
  have h1 := abs_nonneg v
  have h2 : v ^ 2 ≤ ((b : ℝ) - 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ h1 hv 2
  unfold qq; nlinarith

lemma sum_nd (b : ℕ) : ∑ k : Fin (b + 1), nd b k = 0 := by
  have h : ∀ n : ℕ, ∑ k ∈ range n, nd b k = n * ((n : ℝ) - 1 - b) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; unfold nd; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun k => nd b k), h]; push_cast; ring

lemma sum_nd_sq (b : ℕ) : ∑ k : Fin (b + 1), nd b k ^ 2 = (b : ℝ) * (b + 1) * (b + 2) / 3 := by
  have h : ∀ n : ℕ, ∑ k ∈ range n, nd b k ^ 2 =
      n * (b : ℝ) ^ 2 - 2 * b * n * (n - 1) + 2 / 3 * n * (n - 1) * (2 * n - 1) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; unfold nd; push_cast; ring
  rw [Fin.sum_univ_eq_sum_range (fun k => nd b k ^ 2), h]; push_cast; ring

theorem rayR_two_le {a b : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (ha : 1 ≤ a) {y : ℤ}
    (hy : y ∈ nodes a) :
    (rayR b 2 y : ℝ) ≤ 9 / 8 * (Real.pi ^ 2 / 12 + hSum b / 5 + (b + 1) / 75) := by
  obtain ⟨k₀, rfl, hk⟩ := node_index hab hpar hy
  rw [rayR_eq]
  set v := nd b k₀ with hv
  have hb : (3 : ℝ) ≤ b := by exact_mod_cast (by omega : 3 ≤ b)
  have hq := qq_ge hk
  have hv0 := abs_nonneg v
  set q := qq b v with hqd
  have hW : q ^ 2 ≤ 9 / 8 * wR b 2 v := by
    rw [wR_two, ← hqd]
    have : (2 * (b : ℝ) + 6) * 3 ≤ q := by linarith
    nlinarith
  have hWp : 0 < wR b 2 v := wR_pos (nd_abs_le k₀.2)
  have hH := hSum_nonneg b
  have h1 : ∑ k ∈ univ.erase k₀, wR b 2 (nd b k) / ((nd b k - v) ^ 2 * wR b 2 v) ≤
      ∑ k ∈ univ.erase k₀, (q ^ 2 * (1 / (nd b k - v) ^ 2) + -(4 * q * v) * (1 / (nd b k - v)) +
        (nd b k + v) ^ 2) / wR b 2 v := by
    refine sum_le_sum fun k hk => ?_
    have h4 := nd_sub_sq_ge (b := b) fun h' : (k : ℕ) = k₀ => (mem_erase.1 hk).1 (Fin.ext h')
    rw [← hv] at h4
    have hd : nd b k - v ≠ 0 := fun h => by rw [h] at h4; norm_num at h4
    rw [div_mul_eq_div_div]
    refine div_le_div_of_nonneg_right ?_ hWp.le
    rw [div_le_iff₀ (by positivity), wR_two]
    have e : qq b (nd b k) = q - (nd b k - v) * (nd b k + v) := by rw [hqd]; unfold qq; ring
    rw [e]
    have : (q ^ 2 * (1 / (nd b k - v) ^ 2) + -(4 * q * v) * (1 / (nd b k - v)) +
        (nd b k + v) ^ 2) * (nd b k - v) ^ 2 =
        q ^ 2 - 4 * q * v * (nd b k - v) + (nd b k + v) ^ 2 * (nd b k - v) ^ 2 := by
      field_simp; ring
    rw [this]
    have hq0 : 0 < q := by linarith
    nlinarith [mul_nonneg hq0.le (sq_nonneg (nd b k - v)), sq_nonneg (2 * (b : ℝ) + 6)]
  refine h1.trans ?_
  rw [← sum_div, div_le_iff₀ hWp, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have s1 := sum_inv_sq_le k₀
  have s2 := odd_sum_le k₀
  rw [← hv] at s1 s2
  have hq0 : 0 < q := by linarith
  have t2 : -(4 * q * v) * ∑ k ∈ univ.erase k₀, 1 / (nd b k - v) ≤ q ^ 2 * (hSum b / 5) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_pos hq0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    calc _ ≤ 4 * q * |v| * (hSum b / 2) := by gcongr
      _ = q * hSum b * (2 * |v|) := by ring
      _ ≤ q * hSum b * (q / 5) := by gcongr; linarith
      _ = _ := by ring
  have t3 : ∑ k ∈ univ.erase k₀, (nd b k + v) ^ 2 ≤ q ^ 2 * (((b : ℝ) + 1) / 75) := by
    have : ∑ k ∈ univ.erase k₀, (nd b k + v) ^ 2 ≤ ∑ k : Fin (b + 1), (nd b k + v) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _
    refine this.trans ?_
    have e : ∑ k : Fin (b + 1), (nd b k + v) ^ 2 =
        (b : ℝ) * (b + 1) * (b + 2) / 3 + (b + 1) * v ^ 2 := by
      rw [← sum_nd_sq]
      calc _ = ∑ k : Fin (b + 1), (nd b k ^ 2 + 2 * v * nd b k + v ^ 2) :=
            sum_congr rfl fun k _ => by ring
        _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_nd, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
    have hv2 : v ^ 2 ≤ ((b : ℝ) - 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ hv0 hk 2
    have hq2 : 100 * (b : ℝ) ^ 2 ≤ q ^ 2 := by nlinarith
    rw [e]
    calc _ = ((b : ℝ) + 1) * (b * (b + 2) / 3 + v ^ 2) := by ring
      _ ≤ ((b : ℝ) + 1) * (100 * (b : ℝ) ^ 2 / 75) := by gcongr; nlinarith
      _ ≤ ((b : ℝ) + 1) * (q ^ 2 / 75) := by gcongr
      _ = _ := by ring
  have t1 : q ^ 2 * ∑ k ∈ univ.erase k₀, 1 / (nd b k - v) ^ 2 ≤ q ^ 2 * (Real.pi ^ 2 / 12) := by
    gcongr
  calc _ ≤ q ^ 2 * (Real.pi ^ 2 / 12 + hSum b / 5 + (b + 1) / 75) := by linarith
    _ ≤ 9 / 8 * wR b 2 v * (Real.pi ^ 2 / 12 + hSum b / 5 + (b + 1) / 75) := by gcongr
    _ = _ := by ring

/-! ### The Casimir form -/

/-- `a_u`. -/
noncomputable def aL (b k : ℕ) : ℝ := ((b : ℝ) - k) * (k + 1)

/-- The link `√(a_u c_u)`. -/
noncomputable def uL (b k : ℕ) : ℝ := √(aL b k * (aL b k + (2 * b + 6)))

variable {b : ℕ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ} {c : ℝ}

lemma aL_pos {k : ℕ} (hk : k < b) : 0 < aL b k := by
  have : (k : ℝ) + 1 ≤ b := by exact_mod_cast hk
  unfold aL; exact mul_pos (by linarith) (by positivity)

lemma wR_two_nd (b k : ℕ) : wR b 2 (nd b k) =
    16 * ((b : ℝ) - k + 1) * (k + 1) * (b - k + 2) * (k + 2) := by
  rw [wR_two]; unfold qq nd; ring

theorem casimir_two (hξ : EigBasis (stark (b + 1) (2 : ℕ)) (fun k => nd b k) ξ) (hc : 0 < c)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b 2 (nd b k)) (k i : Fin (b + 1)) :
    cas 2 i * ξ k i = (casG b 2 - nd b k ^ 2 / 2) * ξ k i -
      (if h : (k : ℕ) + 1 < b + 1 then uL b k * ξ ⟨k + 1, h⟩ i else 0) -
      (if h : 1 ≤ (k : ℕ) then uL b (k - 1) * ξ ⟨k - 1, by omega⟩ i else 0) := by
  obtain ⟨u, v, hu, hv, h⟩ := casimir_row (by norm_num) hξ (fun k => (h0 k).1.ne') k
  have := h i
  unfold cas
  rw [this]
  have hkb : (k : ℝ) ≤ b := by exact_mod_cast Nat.lt_succ_iff.1 k.2
  congr 1
  · congr 1
    split_ifs with hh
    · congr 1
      rw [hu ⟨k + 1, hh⟩ rfl, uL]
      have hk1 : (k : ℝ) + 1 ≤ b := by exact_mod_cast (by omega : (k : ℕ) + 1 ≤ b)
      have hp := (h0 k).1; have hp' := (h0 ⟨k + 1, hh⟩).1
      have ha : alph b 2 (nd b k) = ((b : ℝ) - k) * (k + 3) := by unfold alph nd; push_cast; ring
      have h1 : 0 < (b : ℝ) - k := by linarith
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (mul_nonneg (aL_pos (by omega)).le
        (add_nonneg (aL_pos (by omega)).le (by positivity))) (by rw [ha]; positivity), ← sq, mul_pow,
        div_pow, (h0 k).2, (h0 _).2, ha, wR_two_nd, wR_two_nd]
      unfold aL
      push_cast
      have h2 : (b : ℝ) - (k + 1) + 1 ≠ 0 := by linarith
      have h3 : (b : ℝ) - (k + 1) + 2 ≠ 0 := by linarith
      field_simp
      ring
    · rfl
  · split_ifs with hh
    · congr 1
      rw [hv ⟨k - 1, by omega⟩ (by dsimp only; omega), uL]
      obtain ⟨j, hj⟩ : ∃ j, (k : ℕ) = j + 1 := ⟨k - 1, by omega⟩
      have hj' : ((k : ℕ) : ℝ) = j + 1 := by exact_mod_cast hj
      have hp := (h0 k).1; have hp' := (h0 ⟨k - 1, by omega⟩).1
      have hjk : (k : ℕ) - 1 = j := by omega
      have ha : bet b 2 (nd b k) = ((j : ℝ) + 1) * (b - j + 2) := by
        unfold bet nd; rw [hj']; push_cast; ring
      have h1 : 0 < (b : ℝ) - j := by linarith
      symm
      rw [Real.sqrt_eq_iff_mul_self_eq (mul_nonneg (aL_pos (by omega)).le
        (add_nonneg (aL_pos (by omega)).le (by positivity))) (by rw [ha]; positivity), ← sq, mul_pow,
        div_pow, (h0 k).2, (h0 _).2, ha, wR_two_nd, wR_two_nd]
      dsimp only
      rw [hjk, hj']
      unfold aL
      have h2 : (b : ℝ) - (j + 1) + 1 ≠ 0 := by linarith
      have h3 : (b : ℝ) - (j + 1) + 2 ≠ 0 := by linarith
      field_simp
      ring
    · rfl

/-- **The quadratic form of the Casimir** in the node basis. -/
theorem casimir_form (hξ : EigBasis (stark (b + 1) (2 : ℕ)) (fun k => nd b k) ξ) (hc : 0 < c)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b 2 (nd b k)) (g : ℕ → ℝ) :
    ∑ i : Fin (b + 1), cas 2 i * (∑ k : Fin (b + 1), ξ k i * g k) ^ 2 =
      ((b : ℝ) + 3) * (g 0 ^ 2 + g b ^ 2) + ∑ k ∈ range b,
        ((aL b k + (b + 3)) * (g k ^ 2 + g (k + 1) ^ 2) - 2 * uL b k * g k * g (k + 1)) := by
  set G : Fin (b + 1) → ℝ := fun i => ∑ k : Fin (b + 1), ξ k i * g k with hG
  have o : ∀ k : Fin (b + 1), ∑ i, ξ k i * G i = g k := fun k => by
    simp only [hG, mul_sum]
    rw [sum_comm]
    calc _ = ∑ k' : Fin (b + 1), (∑ i, ξ k i * ξ k' i) * g k' :=
          sum_congr rfl fun k' _ => by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
      _ = _ := by simp [eig_orth hξ]
  have e1 : ∑ i : Fin (b + 1), cas 2 i * G i ^ 2 = ∑ k : Fin (b + 1),
      (fun k : ℕ => (casG b 2 - nd b k ^ 2 / 2) * g k ^ 2 -
        (if k < b then uL b k * g k * g (k + 1) else 0) -
        (if 1 ≤ k then uL b (k - 1) * g k * g (k - 1) else 0)) k := by
    calc _ = ∑ k : Fin (b + 1), g k * ∑ i : Fin (b + 1), cas 2 i * ξ k i * G i := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [sq]; nth_rw 1 [hG]; dsimp only
          rw [sum_mul, mul_sum]
          exact sum_congr rfl fun k _ => by ring
      _ = _ := by
          refine sum_congr rfl fun k _ => ?_
          have : ∑ i : Fin (b + 1), cas 2 i * ξ k i * G i = (casG b 2 - nd b k ^ 2 / 2) * g k -
              (if (k : ℕ) < b then uL b k * g (k + 1) else 0) -
              (if 1 ≤ (k : ℕ) then uL b (k - 1) * g (k - 1) else 0) := by
            simp_rw [casimir_two hξ hc h0 k, sub_mul]
            rw [sum_sub_distrib, sum_sub_distrib]
            congr 1
            · congr 1
              · rw [← sub_mul, ← o k, mul_sum]
                exact sum_congr rfl fun i _ => by ring
              · split_ifs with h1 h2 h2
                · rw [← o ⟨k + 1, h1⟩, mul_sum]; exact sum_congr rfl fun i _ => by ring
                · omega
                · omega
                · simp
            · split_ifs with h1
              · rw [← o ⟨k - 1, by omega⟩, mul_sum]; exact sum_congr rfl fun i _ => by ring
              · simp
          rw [this]; dsimp only
          split_ifs <;> ring
  rw [e1, Fin.sum_univ_eq_sum_range (fun k : ℕ => (casG b 2 - nd b k ^ 2 / 2) * g k ^ 2 -
        (if k < b then uL b k * g k * g (k + 1) else 0) -
        (if 1 ≤ k then uL b (k - 1) * g k * g (k - 1) else 0)), sum_sub_distrib, sum_sub_distrib]
  have s1 : ∑ k ∈ range (b + 1), (if k < b then uL b k * g k * g (k + 1) else 0) =
      ∑ k ∈ range b, uL b k * g k * g (k + 1) := by
    rw [sum_range_succ, ite_eq_right (by omega), add_zero]
    exact sum_congr rfl fun k hk => ite_eq_left (mem_range.1 hk)
  have s2 : ∑ k ∈ range (b + 1), (if 1 ≤ k then uL b (k - 1) * g k * g (k - 1) else 0) =
      ∑ k ∈ range b, uL b k * g (k + 1) * g k := by
    rw [sum_range_succ', ite_eq_right (by omega), add_zero]
    exact sum_congr rfl fun k _ => by rw [ite_eq_left (by omega), Nat.add_sub_cancel]
  have s3 : ∑ k ∈ range (b + 1), (casG b 2 - nd b k ^ 2 / 2) * g k ^ 2 =
      ((b : ℝ) + 3) * (g 0 ^ 2 + g b ^ 2) + (∑ k ∈ range b, (aL b k + (b + 3)) * g k ^ 2 +
        ∑ k ∈ range b, (aL b k + (b + 3)) * g (k + 1) ^ 2) := by
    calc _ = ∑ k ∈ range (b + 1), ((aL b k + (b + 3)) * g k ^ 2 +
          ((k : ℝ) * (b - k + 1) + (b + 3)) * g k ^ 2) := sum_congr rfl fun k _ => by
            unfold casG nd aL; push_cast; ring
      _ = _ := by
          rw [sum_add_distrib, sum_range_succ, sum_range_succ' (fun k : ℕ =>
            ((k : ℝ) * (b - k + 1) + (b + 3)) * g k ^ 2)]
          have : ∑ k ∈ range b, (((k + 1 : ℕ) : ℝ) * (b - (k + 1 : ℕ) + 1) + (b + 3)) *
              g (k + 1) ^ 2 = ∑ k ∈ range b, (aL b k + (b + 3)) * g (k + 1) ^ 2 :=
            sum_congr rfl fun k _ => by unfold aL; push_cast; ring
          rw [this]; unfold aL; push_cast; ring
  rw [s1, s2, s3, ← sum_add_distrib, sub_sub, ← sum_add_distrib, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun k _ => by ring

lemma uL_bounds {k : ℕ} (hk : k < b) : 0 ≤ uL b k ∧ uL b k ≤ aL b k + (b + 3) ∧
    aL b k + (b + 3) - uL b k ≤ (b + 3) ^ 2 / 2 * (1 / aL b k) := by
  have ha := aL_pos hk
  have h0 : 0 ≤ uL b k := Real.sqrt_nonneg _
  have hs : uL b k ^ 2 = aL b k * (aL b k + (2 * b + 6)) := Real.sq_sqrt (by positivity)
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h1 : uL b k ≤ aL b k + (b + 3) := by nlinarith
  have h2 : aL b k ≤ uL b k := by nlinarith
  refine ⟨h0, h1, ?_⟩
  rw [mul_one_div, le_div_iff₀ ha]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

lemma sum_inv_aL (b : ℕ) : ∑ k ∈ range b, 1 / aL b k = 2 * hSum b / (b + 1) := by
  have h1 : ∀ k ∈ range b, 1 / aL b k = 1 / ((b : ℝ) + 1) * (1 / (((b - 1 - k : ℕ) : ℝ) + 1)) +
      1 / ((b : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := fun k hk => by
    have hk := mem_range.1 hk
    have e : ((b - 1 - k : ℕ) : ℝ) + 1 = b - k := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    have : (k : ℝ) + 1 ≤ b := by exact_mod_cast hk
    have h2 : (b : ℝ) - k ≠ 0 := by linarith
    rw [e]; unfold aL; field_simp; ring
  rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_range_reflect (fun k => 1 / ((k : ℝ) + 1))]
  unfold hSum; ring

/-- The bound `E` of the first energy. -/
noncomputable def eBd (b : ℕ) : ℝ := 2 * (b + 3) + 2 * (b + 3) ^ 2 * hSum b / (b + 1)

theorem energy_one (hξ : EigBasis (stark (b + 1) (2 : ℕ)) (fun k => nd b k) ξ) (hc : 0 < c)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b 2 (nd b k)) :
    ∑ i : Fin (b + 1), cas 2 i * (∑ k : Fin (b + 1), ξ k i) ^ 2 ≤ eBd b := by
  have h := casimir_form hξ hc h0 fun _ => 1
  simp only [mul_one, one_pow] at h
  rw [h]
  have : ∑ k ∈ range b, ((aL b k + (b + 3)) * (1 + 1) - 2 * uL b k) ≤
      ∑ k ∈ range b, (b + 3) ^ 2 * (1 / aL b k) := sum_le_sum fun k hk => by
    have := (uL_bounds (mem_range.1 hk)).2.2
    linarith
  rw [← mul_sum, sum_inv_aL] at this
  unfold eBd
  refine (add_le_add_right this _).trans (le_of_eq (by ring))

theorem energy_node (hξ : EigBasis (stark (b + 1) (2 : ℕ)) (fun k => nd b k) ξ) (hc : 0 < c)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b 2 (nd b k)) :
    ∑ i : Fin (b + 1), cas 2 i * (∑ k : Fin (b + 1), ξ k i * nd b k) ^ 2 ≤
      b ^ 2 * eBd b + b * (b ^ 2 + 6 * b + 13) := by
  rw [casimir_form hξ hc h0 fun k => nd b k]
  have hn : ∀ k < b + 1, nd b k ^ 2 ≤ (b : ℝ) ^ 2 := fun k hk => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (nd_abs_le hk) 2
  have : ∑ k ∈ range b, ((aL b k + (b + 3)) * (nd b k ^ 2 + nd b (k + 1) ^ 2) -
      2 * uL b k * nd b k * nd b (k + 1)) ≤
      ∑ k ∈ range b, (b ^ 2 * ((b + 3) ^ 2 * (1 / aL b k)) + (b ^ 2 + 6 * b + 13)) :=
    sum_le_sum fun k hk => by
      have hk := mem_range.1 hk
      obtain ⟨u1, u2, u3⟩ := uL_bounds hk
      have n1 := hn k (by omega)
      have n2 := hn (k + 1) (by omega)
      have ha := aL_pos hk
      have e : nd b (k + 1) = nd b k + 2 := (nd_add_two b k).symm
      have ha2 : aL b k ≤ (b + 1) ^ 2 / 4 := by
        unfold aL; nlinarith [sq_nonneg ((b : ℝ) - k - (k + 1))]
      calc _ = (aL b k + (b + 3) - uL b k) * (nd b k ^ 2 + nd b (k + 1) ^ 2) + 4 * uL b k := by
            rw [e]; ring
        _ ≤ ((b + 3) ^ 2 / 2 * (1 / aL b k)) * (b ^ 2 + b ^ 2) + 4 * (aL b k + (b + 3)) := by
            gcongr
        _ ≤ _ := by linarith
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_inv_aL, sum_const, card_range, nsmul_eq_mul] at this
  have n1 := hn 0 (by omega)
  have n2 := hn b (by omega)
  have : ((b : ℝ) + 3) * (nd b 0 ^ 2 + nd b b ^ 2) ≤ (b + 3) * (b ^ 2 + b ^ 2) := by gcongr
  unfold eBd
  refine (add_le_add this ‹_›).trans (le_of_eq (by ring))

end ThreeSpin
