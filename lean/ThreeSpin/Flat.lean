/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 2 (mixed parities) and Section 3
(two equal spins).
-/
import ThreeSpin.FlatSharp

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

/-- A nonzero eigenvalue exceeds a strict bound for the class of the sources. -/
lemma lt_sq_of_sources {b c a : ℕ} {M : ℤ} {G μ : ℝ}
    (h : ∀ x : raySite b c a M → ℝ, (∀ p, rayCol p = true → x p = 0) → x ≠ 0 →
      G * ∑ p, x p ^ 2 < ∑ p, (rayMatrix b c a M *ᵥ x) p ^ 2)
    (hμ : HasEigenvalue (toLin' (rayMatrix b c a M)) μ) (h0 : μ ≠ 0) : G < μ ^ 2 := by
  obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector (col := rayCol) rayMatrix_eq_zero_of_col hμ h0
  have h1 := h x hx hx0
  rw [sum_sq_eq_dotProduct (rayMatrix b c a M *ᵥ x),
    ← dotProduct_mulVec_symm (rayMatrix_isHermitian b c a M), hxx, dotProduct_smul, smul_eq_mul,
    ← sum_sq_eq_dotProduct] at h1
  exact lt_of_mul_lt_mul_right h1 (sum_nonneg fun _ _ => sq_nonneg _)

/-- The nodes in increasing order. -/
lemma sum_nodes {n : ℕ} (hn : 1 ≤ n) (F : ℤ → ℝ) :
    ∑ q ∈ nodes (n - 1), F q = ∑ k ∈ range n, F (-((n : ℤ) - 1) + 2 * k) := by
  symm
  refine sum_bij (fun k _ => -((n : ℤ) - 1) + 2 * k) (fun k hk => ?_) (fun k _ k' _ e => by omega)
    (fun q hq => ?_) fun _ _ => rfl
  · rw [mem_range] at hk
    rw [nodes, mem_filter, mem_Icc]
    omega
  · rw [nodes, mem_filter, mem_Icc] at hq
    exact ⟨((q + n - 1) / 2).toNat, by rw [mem_range]; omega, by omega⟩

/-! ### FROZEN statements -/

/-- Section 2, last sentence: for mixed parities and `m ≥ 1` the squares of the nonzero eigenvalues of
`2U_z` are at least `2`. -/
theorem ray_gap_mixed {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hab : (a + b) % 2 = 1)
    (hne : b ≠ c) : GapAtLeast (rayMatrix b c a M) √2 := by
  refine gap_of_class (rayMatrix_isHermitian b c a M) (col := rayCol) rayMatrix_eq_zero_of_col
    (fun x hx => ?_) (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num)]
  by_cases hx0 : x = 0
  · subst hx0; simp
  · exact mixed_bound hbc (parity_of_ne_zero hbc hx0) hab hne hx

/-- **Lemma 3.1.** The numbers `q` run over `n ≥ 4` consecutive integers of one parity, in steps of
two, symmetric about `0`; `t = 51/100`. -/
theorem column_bound {n : ℕ} (hn : 4 ≤ n) {x : ℤ → ℝ} (h0 : ∑ q ∈ nodes (n - 1), x q = 0)
    (hx : ∃ q ∈ nodes (n - 1), x q ≠ 0) :
    0 < ∑ q ∈ nodes (n - 1), ((q : ℝ) ^ 2 - 51 / 100) * x q ^ 2 ∧
      1 / (n : ℝ) * (∑ q ∈ nodes (n - 1), (q : ℝ) * x q) ^ 2 ≤
        17 / 10 * ∑ q ∈ nodes (n - 1), ((q : ℝ) ^ 2 - 51 / 100) * x q ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [sum_nodes (by omega)] at h0
  rw [sum_nodes (by omega), sum_nodes (by omega)]
  obtain ⟨h1, h2⟩ := column_general hn (-((n : ℤ) - 1)) (a := fun k => x (-((n : ℤ) - 1) + 2 * k)) h0 (by
    by_contra hcon
    push Not at hcon
    obtain ⟨q, hq, hq0⟩ := hx
    rw [nodes, mem_filter, mem_Icc] at hq
    refine hq0 ?_
    have := hcon ((q + n - 1) / 2).toNat (by rw [mem_range]; omega)
    rwa [show -((n : ℤ) - 1) + 2 * (((q + n - 1) / 2).toNat : ℤ) = q by omega] at this)
  refine ⟨h1, ?_⟩
  rw [one_div, inv_mul_le_iff₀ hn']
  exact h2.trans (le_of_eq (by ring))

/-- **Proposition 3.2 (two equal spins).** For `B = C` every nonzero eigenvalue of `2U_z` has modulus
`2ν_*`, at `B = C = 1`, `A = 1/2`, `|M| = 1/2` only, or its modulus exceeds `√1.53`. -/
theorem ray_equal {b a : ℕ} (hb : 1 ≤ b) (ha : 1 ≤ a) {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b b a M)) μ) (h0 : μ ≠ 0) :
    (b = 2 ∧ a = 1 ∧ |M| = 1 ∧ |μ| = 2 * slopeNu) ∨ √1.53 < |μ| := by
  have hsq : 153 / 100 < μ ^ 2 → √1.53 < |μ| := fun h => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num; linarith)
  by_cases hex : b = 2 ∧ a = 1 ∧ |M| = 1
  · obtain ⟨rfl, rfl, hM⟩ := hex
    have h1 := sharp_sq hM hμ h0
    have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have h2 : (10 - μ ^ 2 - 6 * √2) * (10 - μ ^ 2 + 6 * √2) = 0 := by linear_combination h1 - 36 * s2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · refine Or.inl ⟨rfl, rfl, hM, ?_⟩
      obtain ⟨hν0, hν⟩ := slopeNu_facts
      rw [← abs_of_pos (show 0 < 2 * slopeNu by linarith), ← sq_eq_sq_iff_abs_eq_abs]
      linear_combination -h3 - 4 * hν
    · exact Or.inr (hsq (by linarith [Real.sqrt_nonneg 2]))
  · refine Or.inr (hsq (lt_sq_of_sources (fun x hx hx0 => ?_) hμ h0))
    have hM := parity_of_ne_zero (by omega) hx0
    rcases (show b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with rfl | rfl | h3
    · have hpos : 0 < ∑ p, x p ^ 2 := by
        rw [sum_sq_eq_dotProduct]; exact dotProduct_self_pos hx0
      linarith [small_one ha hx]
    · exact small_two ha (fun h => hex ⟨rfl, h⟩) hx hx0
    · exact flat_bound h3 hM hx hx0

/-- **Proposition 3.2**, the equality case. -/
theorem ray_equal_sharp {M : ℤ} (hM : |M| = 1) :
    HasEigenvalue (toLin' (rayMatrix 2 2 1 M)) (2 * slopeNu) := by
  exact sharp_eigen hM

end ThreeSpin
