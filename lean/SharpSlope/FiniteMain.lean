/-
Helper for Section 7 of "The Sharp Slope on Every Fixed-Difference Ray" (Theorem 1.2): the cases of the
finite region.

* `gen_equal`, `gen_mixed`, `gen_moment`, `gen_core`: `1.53 < μ²` for `genMatrix` with the finite chain;
* `finite_of_gen`: this gives `4.93 J < |μ|` for `8T`;
* `finite_triple`: the four cases for `A ≤ B ≤ C`;
* `exceptional_plus`, `exceptional_minus`: the spins `(1/2, 1, 1, J ∓ 1/2)`.
-/
import SharpSlope.Extension
import SharpSlope.FiniteSmall
import SharpSlope.FiniteMoment
import SharpSlope.FiniteLift
import VolumeGap.OperatorGrid

namespace SharpSlope

open Matrix Finset Module.End UniformGap ThreeSpin UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-! ### From the class of the sources to the eigenvalues -/

section Source

variable {b c a : ℕ} {M : ℤ} {y : ℕ → ℝ}

lemma gen_source {μ : ℝ} (hμ : HasEigenvalue (toLin' (genMatrix y b c a M)) μ) (h0 : μ ≠ 0) :
    ∃ x : raySite b c a M → ℝ, x ≠ 0 ∧ (∀ p, rayCol p = true → x p = 0) ∧ 0 < ∑ p, x p ^ 2 ∧
      ∑ p, (genMatrix y b c a M *ᵥ x) p ^ 2 = μ ^ 2 * ∑ p, x p ^ 2 := by
  obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector (col := rayCol) genMatrix_eq_zero_of_col hμ h0
  refine ⟨x, hx0, hx, ?_, ?_⟩
  · rw [sum_sq_eq_dotProduct]; exact dotProduct_self_pos hx0
  · rw [sum_sq_eq_dotProduct (genMatrix y b c a M *ᵥ x),
      ← dotProduct_mulVec_symm (genMatrix_isHermitian y b c a M), hxx, dotProduct_smul, smul_eq_mul,
      ← sum_sq_eq_dotProduct]

lemma gen_site {μ : ℝ} (hμ : HasEigenvalue (toLin' (genMatrix y b c a M)) μ) :
    ((b : ℤ) + c) % 2 = 0 ∧ ((a : ℤ) + M) % 2 = 0 := by
  obtain ⟨x, hx, -⟩ := hasEigenvalue_iff_mulVec.1 hμ
  obtain ⟨p, -⟩ := Function.ne_iff.1 hx
  have := mem_raySite.1 p.2
  omega

theorem gen_mixed (hy : NodeChain a y) (hab : (a + b) % 2 = 1) (hne : b ≠ c) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (genMatrix y b c a M)) μ) (h0 : μ ≠ 0) : 153 / 100 < μ ^ 2 := by
  obtain ⟨x, -, hx, hp, e⟩ := gen_source hμ h0
  obtain ⟨p1, p2⟩ := gen_site hμ
  have h := gen_mixed_bound hy (by omega) (by omega) hab hne hx
  rw [e] at h
  have := le_of_mul_le_mul_right h hp
  linarith

end Source

/-- The squared links of the finite chain are at least `0.99` of those of the spin. -/
lemma link_ge {x : ℕ} {n : ℝ} (hx : 1 ≤ x) (hn : 498 * (x : ℝ) ≤ n) (j : ℕ) (hj : j ≤ x) :
    99 / 100 * ((j : ℝ) * (x + 1 - j)) ≤ starkLink (x + 1) n j ^ 2 := by
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hj' : (j : ℝ) ≤ x := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hd : 0 < 4 * (n + j) ^ 2 - 1 := by nlinarith
  have e : starkSq (n + (x + 1 : ℕ)) n (n + j) =
      (j : ℝ) * (x + 1 - j) * (((2 * n + x + 1 + j) * (2 * n + j)) / (4 * (n + j) ^ 2 - 1)) := by
    unfold starkSq; push_cast; ring
  have h1 : 99 / 100 ≤ ((2 * n + x + 1 + j) * (2 * n + j)) / (4 * (n + j) ^ 2 - 1) := by
    rw [le_div_iff₀ hd]; nlinarith
  have hp : 0 ≤ (j : ℝ) * (x + 1 - j) := mul_nonneg hj0 (by linarith)
  have h2 : 99 / 100 * ((j : ℝ) * (x + 1 - j)) ≤ starkSq (n + (x + 1 : ℕ)) n (n + j) := by
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left h1 hp]
  unfold starkLink
  rwa [Real.sq_sqrt (le_trans (by positivity) h2)]

lemma link_end (x : ℕ) (n : ℝ) : starkLink (x + 1) n (x + 1) = 0 := by
  unfold starkLink starkSq
  rw [sub_self, zero_mul, zero_div, Real.sqrt_zero]

/-- Two equal spins. -/
theorem gen_equal {p x : ℕ} {M : ℤ} {n : ℝ} (hp : 1 ≤ p) (hx : 1 ≤ x) (hn : 498 * (x : ℝ) ≤ n)
    (hex : ¬(p = 2 ∧ x = 1 ∧ |M| = 1)) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (genMatrix (starkLink (x + 1) n) p p x M)) μ) (h0 : μ ≠ 0) :
    153 / 100 < μ ^ 2 := by
  obtain ⟨v, hv0, hv, hpos, e⟩ := gen_source hμ h0
  obtain ⟨p1, p2⟩ := gen_site hμ
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  refine lt_of_mul_lt_mul_right ?_ hpos.le
  rw [← e]
  rcases (show p = 1 ∨ p = 2 ∨ 3 ≤ p by omega) with rfl | rfl | h3
  · have := gen_small_one (link_end x n) (link_ge hx hn) hx hv
    linarith
  · exact gen_small_two (link_end x n) (link_ge hx hn) hx (fun h => hex ⟨rfl, h⟩) hv hv0
  · exact gen_flat_bound (nodeChain_stark x (by linarith)) h3 (by omega) hv hv0

/-- The longest spin is at least three times the middle one: the pair `(a, b)`, spectator `c`. -/
theorem gen_moment {a b c : ℕ} {M : ℤ} {n : ℝ} (hab : a < b) (hbc : 3 * b ≤ c)
    (h1 : a % 2 = b % 2) (h2 : a % 2 = c % 2) (hn : 498 * (c : ℝ) ≤ n) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (genMatrix (starkLink (c + 1) n) a b c M)) μ) (h0 : μ ≠ 0) :
    153 / 100 < μ ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 2 * k := ⟨(b - a) / 2, by omega⟩
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hc : 3 * ((a : ℝ) + 2 * k) ≤ c := by exact_mod_cast hbc
  have := fin_moment_sq hn (by omega) h2 hk (by
    have f : 26 / 100 * ((c : ℝ) / 2) ^ 2 ≤ 98 / 100 * ((c : ℝ) / 2 * (c / 2 + 1) / 2) - casG a k := by
      unfold casG
      have g1 : (3 * ((a : ℝ) / 2 + k)) ^ 2 ≤ ((c : ℝ) / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ k - 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ k) (by linarith : (0 : ℝ) ≤ k - 1)]
    have g : (398 / 100 : ℝ) ≤ 5 * k - 102 / 100 := by linarith
    calc ((c : ℝ) / 2) ^ 2 ≤ 398 / 100 * (26 / 100 * ((c : ℝ) / 2) ^ 2) := by
          nlinarith [sq_nonneg ((c : ℝ) / 2)]
      _ ≤ _ := mul_le_mul g f (by positivity) (by linarith)) hμ h0
  linarith

/-- The core: `a < b < c < 3b` of one class, the pair `(b, c)`, spectator `a`. -/
theorem gen_core (h1 : FirstStepCheck) (h2 : LaterStepsCheck) (h3 : SmallTriples) {a b m : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m) (hmb : m < b) {M : ℤ} {n : ℝ}
    (hna : 24 * (a : ℝ) ^ 2 ≤ n) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (genMatrix (starkLink (a + 1) n) b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) :
    153 / 100 < μ ^ 2 := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hy : NodeChain a (starkLink (a + 1) n) := nodeChain_stark a (by nlinarith)
  rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | hm2
  · have := gen_one_sq hy hab hpar hμ h0
    linarith
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  rcases Nat.lt_or_ge b 43 with hb | hb
  · rcases h3 a b m ha hab (by omega) hpar.symm hm2 hmb with t | ⟨hm3, t⟩
    · have key := gen_row (R := 16 / 25 * (2 * (m : ℝ) + 1) - 1 / 4) hy hab hpar
        (fun y hy => by
          have h2 := t y hy
          have h3 : (0 : ℚ) < 2 * m + 1 := by positivity
          rw [div_lt_iff₀ h3] at h2
          have h4 : ((rayR b m y + 1 / 4 : ℚ) : ℝ) < ((16 / 25 * (2 * (m : ℚ) + 1) : ℚ) : ℝ) := by
            exact_mod_cast h2
          push_cast at h4
          linarith) hμ h0
      have h5 : (0 : ℝ) < 2 * m + 1 := by positivity
      by_contra hlt
      push Not at hlt
      nlinarith
    · have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      have hb' : (4 : ℝ) ≤ b := by exact_mod_cast (by omega : 4 ≤ b)
      refine fin_lift_sq hab hpar ha hm2 ?_ hna (fun r hr => ?_) hμ h0
      · have k1 : 24 ≤ Dlt b m := by unfold Dlt; nlinarith
        have k2 : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
        calc (189 : ℝ) ≤ 24 * 9 := by norm_num
          _ ≤ _ := mul_le_mul k1 k2 (by norm_num) (by linarith)
      · obtain ⟨c, hc⟩ := t r hr
        exact ⟨_, hc.full⟩
  · have hb' : (43 : ℝ) ≤ b := by exact_mod_cast hb
    refine fin_lift_sq hab hpar ha hm2 ?_ hna (fun r hr => ?_) hμ h0
    · have k1 : 90 ≤ Dlt b m := by unfold Dlt; nlinarith
      have k2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      calc (189 : ℝ) ≤ 90 * 4 := by norm_num
        _ ≤ _ := mul_le_mul k1 k2 (by norm_num) (by linarith)
    · obtain ⟨x, hx, hc⟩ := weighted_extension h1 h2 ha hab hpar hb hm hmb hr
      exact shellTestFull_of_represents hab hpar hm hr hx hc

/-! ### The finite operator -/

lemma eig_half {S p q x d : ℕ} {μ : ℝ} (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S p q x d)) μ) :
    HasEigenvalue (toLin' (gridMatrix 1 1 S p q x d)) (μ / 2) := by
  obtain ⟨v, hv0, hv⟩ := hasEigenvalue_iff_mulVec.1 hμ
  refine hasEigenvalue_iff_mulVec.2 ⟨v, hv0, ?_⟩
  rw [gridMatrix_two, smul_mulVec] at hv
  funext i
  have := congrFun hv i
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  linarith

lemma grid_site {S p q x d : ℕ} {μ : ℝ} (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S p q x d)) μ) :
    ((p : ℤ) + q + x + d + S) % 2 = 0 ∧ (S : ℤ) - d ≤ p + q + x ∧ (d : ℤ) - S ≤ p + q + x := by
  obtain ⟨v, hv0, -⟩ := hasEigenvalue_iff_mulVec.1 hμ
  obtain ⟨i, -⟩ := Function.ne_iff.1 hv0
  have := mem_gridSite.1 i.2
  omega

/-- From the matrix with the diagonal factors of the limit to `8T`. -/
theorem finite_of_gen {S p q x d : ℕ} (hpq : (p + q) % 2 = 0) (hS : 500 * (p + q) ≤ S) (hx : x ≤ d)
    (hS1 : 1 ≤ S)
    (G : ∀ l : ℝ, HasEigenvalue (toLin' (genMatrix (starkLink (x + 1) (((d : ℝ) - x) / 2)) p q x
      ((S : ℤ) - d))) l → l ≠ 0 → 153 / 100 < l ^ 2) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S p q x d)) μ) (h0 : μ ≠ 0) :
    4.93 * ((S : ℝ) / 2) < |μ| := by
  obtain ⟨p1, p2, p3⟩ := grid_site hμ
  have hS0 : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hg : GapAtLeast (genMatrix (starkLink (x + 1) (((d : ℝ) - x) / 2)) p q x ((S : ℤ) - d))
      (12369 / 10000) := fun l hl hl0 => by
    have h := G l hl hl0
    have h2 : (12369 / 10000 : ℝ) ^ 2 ≤ l ^ 2 := by norm_num; linarith
    have := sq_le_sq.1 h2
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 12369 / 10000)] at this
  have key := finite_scale (K := 998 / 1000 * (S : ℝ)) hpq (by omega) (by ring) (by omega) hx
    (by positivity) (fun p hp => siteRatio_ge hp hS) hg _ (eig_half hμ) (by simpa using h0)
  rw [abs_div, abs_two] at key
  linarith

theorem finite_triple (h1 : FirstStepCheck) (h2 : LaterStepsCheck) (h3 : SmallTriples)
    {S a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hS : 1000 * c ≤ S)
    (hd : 50 * a ^ 2 ≤ d) (hex : ¬(a = 1 ∧ b = 2 ∧ c = 2 ∧ (S = d + 1 ∨ d = S + 1))) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S a b c d)) μ) (h0 : μ ≠ 0) :
    4.93 * ((S : ℝ) / 2) < |μ| := by
  obtain ⟨p1, p2, p3⟩ := grid_site hμ
  have hdc : 997 * c ≤ d := by omega
  have hlong : ∀ x : ℕ, x ≤ c → 498 * (x : ℝ) ≤ ((d : ℝ) - x) / 2 := fun x hx => by
    have : 997 * (x : ℝ) ≤ d := by exact_mod_cast (by omega : 997 * x ≤ d)
    linarith
  have hlong' : 24 * (a : ℝ) ^ 2 ≤ ((d : ℝ) - a) / 2 := by
    have h1 : 50 * (a : ℝ) ^ 2 ≤ d := by exact_mod_cast hd
    have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  -- the other orders of the first three legs
  have hA : HasEigenvalue (toLin' (gridMatrix 2 2 S b a c d)) μ :=
    (gridMatrix_perm 2 S ![a, b, c, d] (Equiv.swap 0 1) μ).2 hμ
  have hB : HasEigenvalue (toLin' (gridMatrix 2 2 S b c a d)) μ :=
    (gridMatrix_perm 2 S ![b, a, c, d] (Equiv.swap 1 2) μ).2 hA
  have hC : HasEigenvalue (toLin' (gridMatrix 2 2 S a c b d)) μ :=
    (gridMatrix_perm 2 S ![a, b, c, d] (Equiv.swap 1 2) μ).2 hμ
  have chain : ∀ x : ℕ, x ≤ c → NodeChain x (starkLink (x + 1) (((d : ℝ) - x) / 2)) := fun x hx =>
    nodeChain_stark x (le_trans (by positivity) (hlong x hx))
  by_cases e1 : b = c
  · subst e1
    refine finite_of_gen (by omega) (by omega) (by omega) (by omega) (fun l hl hl0 => ?_) hB h0
    refine gen_equal (by omega) ha (hlong a hab) (fun ⟨q1, q2, q3⟩ => hex ⟨q2, q1, q1, ?_⟩) hl hl0
    rcases abs_cases ((S : ℤ) - d) with ⟨r, _⟩ | ⟨r, _⟩ <;> omega
  by_cases e2 : a = b
  · subst e2
    refine finite_of_gen (by omega) (by omega) (by omega) (by omega) (fun l hl hl0 => ?_) hμ h0
    exact gen_equal ha (by omega) (hlong c le_rfl) (fun ⟨q1, q2, q3⟩ => by omega) hl hl0
  by_cases e3 : (b + c) % 2 = 0
  · by_cases e4 : (a + b) % 2 = 1
    · exact finite_of_gen e3 (by omega) (by omega) (by omega)
        (fun l hl hl0 => gen_mixed (chain a (by omega)) e4 e1 hl hl0) hB h0
    by_cases e5 : 3 * b ≤ c
    · exact finite_of_gen (by omega) (by omega) (by omega) (by omega)
        (fun l hl hl0 => gen_moment (by omega) e5 (by omega) (by omega) (hlong c le_rfl) hl hl0) hμ h0
    · obtain ⟨m, rfl⟩ : ∃ m, c = b + 2 * m := ⟨(c - b) / 2, by omega⟩
      exact finite_of_gen e3 (by omega) (by omega) (by omega)
        (fun l hl hl0 => gen_core h1 h2 h3 ha (by omega) (by omega) (by omega) (by omega) hlong' hl hl0)
        hB h0
  · by_cases e4 : (a + b) % 2 = 0
    · exact finite_of_gen e4 (by omega) (by omega) (by omega)
        (fun l hl hl0 => gen_mixed (chain c le_rfl) (by omega) e2 hl hl0) hμ h0
    · exact finite_of_gen (by omega) (by omega) (by omega) (by omega)
        (fun l hl hl0 => gen_mixed (chain b hbc) (by omega) (by omega) hl hl0) hC h0

/-! ### The exceptional spins -/

lemma slopeRoot_gt {s : ℝ} (hs : 5 ≤ s) : (slopeNu * s) ^ 2 < slopeRoot (-1) s := by
  obtain ⟨-, hν⟩ := slopeNu_facts
  have h2 : √2 < 1.41422 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : √(8 * s ^ 2 - 12 * s + 5) ≤ 2 * √2 * s - 21 / 10 := by
    have h3 : 1 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    refine Real.sqrt_le_iff.2 ⟨by nlinarith, ?_⟩
    have : (2 * √2 * s - 21 / 10) ^ 2 = 8 * s ^ 2 - 84 / 10 * √2 * s + 441 / 100 := by
      linear_combination 4 * s ^ 2 * h22
    rw [this]; nlinarith
  have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 / 4 * (3 * s + 4))
  unfold slopeRoot
  rw [mul_pow, hν]
  nlinarith

/-- `A = 1/2`, `B = C = 1`, long leg `J - 1/2`. -/
theorem exceptional_plus {S : ℕ} (hS : 10 ≤ S) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S 1 2 2 (S - 1))) μ) (h0 : μ ≠ 0) :
    8 * slopeNu * ((S : ℝ) / 2) < |μ| := by
  have hs : (5 : ℝ) ≤ (S : ℝ) / 2 := by
    have : (10 : ℝ) ≤ S := by exact_mod_cast hS
    linarith
  have h1 := slopeRoot_gt hs
  have h2 : slopeRoot (-1) ((S : ℝ) / 2) ≤ slopeRoot 1 (S / 2) := by
    unfold slopeRoot
    have := mul_nonneg (by linarith : 0 ≤ 1 / 4 * (3 * ((S : ℝ) / 2) + 4))
      (Real.sqrt_nonneg (8 * ((S : ℝ) / 2) ^ 2 - 12 * (S / 2) + 5))
    linarith
  have h3 : (slopeNu * ((S : ℝ) / 2)) ^ 2 < (μ / 8) ^ 2 := by
    rcases (slope_family (by omega)).1 hμ with h | h | h
    · exact absurd h h0
    · rw [h]; linarith
    · rw [h]; exact h1
  have h4 := sq_lt_sq.1 h3
  have hν := slopeNu_facts.1
  rw [abs_of_pos (by positivity), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h4
  linarith

/-- `A = 1/2`, `B = C = 1`, long leg `J + 1/2`. -/
theorem exceptional_minus {S : ℕ} (hS : 10 ≤ S) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S 1 2 2 (S + 1))) μ) (h0 : μ ≠ 0) :
    8 * slopeNu * ((S : ℝ) / 2) < |μ| := by
  have hS' : (10 : ℝ) ≤ S := by exact_mod_cast hS
  have hB : HasEigenvalue (toLin' (gridMatrix 2 2 S 2 2 1 (S + 1))) μ :=
    (gridMatrix_perm 2 S ![1, 2, 2, S + 1] (Equiv.swap 0 2) μ).2 hμ
  have hν := slopeNu_facts.1
  have e : genMatrix (starkLink (1 + 1) ((((S + 1 : ℕ) : ℝ) - (1 : ℕ)) / 2)) 2 2 1 (-1) =
      rayMatrix 2 2 1 (-1) := by
    rw [← genMatrix_spin]
    refine genMatrix_congr fun j h1 h2 => ?_
    obtain rfl : j = 1 := by omega
    unfold starkLink spinLink starkSq
    push_cast
    rw [show ((S : ℝ) + 1 - 1) / 2 = S / 2 by ring]
    congr 1
    have : 4 * ((S : ℝ) / 2 + 1) ^ 2 - 1 ≠ 0 := by nlinarith
    rw [div_eq_iff this]; ring
  have hg : GapAtLeast (genMatrix (starkLink (1 + 1) ((((S + 1 : ℕ) : ℝ) - (1 : ℕ)) / 2)) 2 2 1 (-1))
      (2 * slopeNu) := fun l hl hl0 => by
    rw [e] at hl
    rcases ray_equal (by norm_num) le_rfl hl hl0 with h | h
    · exact h.2.2.2.symm.le
    · have := slopeNu_lt; linarith
  have key := finite_scale (S := S) (d := S + 1) (K := (S : ℝ) + 1 / 2) (by norm_num) (by norm_num)
    (by push_cast; ring) (by push_cast; omega) (by omega) (by positivity) (fun p hp => ?_) hg _
    (eig_half hB) (by simpa using h0)
  · rw [abs_div, abs_two] at key
    nlinarith
  · obtain ⟨q1, q2⟩ := siteRatio_sq_ge (S := S) (d := S + 1) hp (by omega)
    refine le_of_sq_le_sq (le_trans ?_ q1) q2
    have hm := mem_raySite.1 hp
    obtain ⟨p1, p2⟩ := p
    dsimp only at hm ⊢
    have h : (p1 = 0 ∧ p2 = 0) ∨ (p1 = 2 ∧ p2 = 0) ∨ (p1 = 2 ∧ p2 = 2) ∨ (p1 = 4 ∧ p2 = 0) ∨
        (p1 = 4 ∧ p2 = 2) := by push_cast at hm; omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;>
      nlinarith

lemma slopeNu_lt_493 : 8 * slopeNu < 4.93 := by
  obtain ⟨h0, h1⟩ := slopeNu_facts
  have h2 : 1.4142 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  by_contra h
  push Not at h
  have : (0.61625 : ℝ) ≤ slopeNu := by linarith
  nlinarith

end SharpSlope
