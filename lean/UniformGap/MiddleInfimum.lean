/-
"A Uniform Volume Gap at Equal Weights", Section 7.5: the lower infimum (32) for `h ≤ A/100`.
-/
import UniformGap.MiddleFacts
import UniformGap.MiddleWeight

namespace UniformGap

open VolumeGap Finset

/-- `|U² - a j(m)| ≤ 1` for the larger root `U` of `U⁴ - U² = (a² - 1/4)(m² - 1/4)`, `j(m)² = m² - 1/4`, `m ≤ a`. -/
lemma root_approx {U a m j : ℝ} (hU : 1 ≤ U) (h : U ^ 4 - U ^ 2 = (a ^ 2 - 1 / 4) * (m ^ 2 - 1 / 4)) (hj : 0 ≤ j)
    (hj2 : j ^ 2 = m ^ 2 - 1 / 4) (ha : 1 / 2 ≤ a) (hm : 0 ≤ m) (hma : m ≤ a) : |U ^ 2 - a * j| ≤ 1 := by
  have hja : j ≤ a := by
    by_contra h1; push Not at h1
    nlinarith only [h1, hj2, hma, hm, hj]
  have h1 : 0 ≤ a * j := by positivity
  have h2 : (U ^ 2 - 1 / 2) ^ 2 = (a * j) ^ 2 - j ^ 2 / 4 + 1 / 4 := by rw [← hj2] at h; linear_combination h
  have hU2 : 1 ≤ U ^ 2 := by nlinarith only [hU]
  have h3 : j ^ 2 ≤ a * j := by rw [sq]; gcongr
  rw [abs_le]
  constructor
  · by_contra h4; push Not at h4
    have h5 : (U ^ 2 - 1 / 2) ^ 2 < (a * j - 3 / 2) ^ 2 := by
      apply pow_lt_pow_left₀ _ (by linarith) (by norm_num)
      linarith
    linarith
  · by_contra h4; push Not at h4
    have h5 : (a * j + 1 / 2) ^ 2 < (U ^ 2 - 1 / 2) ^ 2 := by
      apply pow_lt_pow_left₀ _ (by positivity) (by norm_num)
      linarith
    linarith [sq_nonneg j]

/-- If `m h < A/100` and `h ≤ A/100`, then `P - Q ≥ A/(5m)`. -/
lemma gap_PQ {A P Q a b m n h : ℝ} (hP : P = A - 1 / 2) (hA : 100 ≤ A) (h1 : 1 ≤ h) (hmh : m * h < A / 100)
    (hP4 : P ^ 4 - P ^ 2 = (a ^ 2 - 1 / 4) * (m ^ 2 - 1 / 4))
    (hQ4 : Q ^ 4 - Q ^ 2 = (b ^ 2 - 1 / 4) * (n ^ 2 - 1 / 4)) (hQ1 : 1 ≤ Q) (hQA : Q ≤ 101 / 100 * A)
    (hQP : Q - P ≤ 3 / 2 * h) (hPam : P ^ 2 ≤ a * m + 1 / 2) (hab : |a - b| ≤ 24 * h) (hm : 1 ≤ m) (hn : 1 / 2 ≤ n)
    (hmn : 1 / 2 ≤ |m - n|) (hma : m ≤ a) (hnb : n ≤ b) : A ≤ 5 * m * (P - Q) := by
  obtain ⟨jm, hjm0, hjm⟩ : ∃ j : ℝ, 0 ≤ j ∧ j ^ 2 = m ^ 2 - 1 / 4 :=
    ⟨√(m ^ 2 - 1 / 4), Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith only [hm])⟩
  obtain ⟨jn, hjn0, hjn⟩ : ∃ j : ℝ, 0 ≤ j ∧ j ^ 2 = n ^ 2 - 1 / 4 :=
    ⟨√(n ^ 2 - 1 / 4), Real.sqrt_nonneg _, Real.sq_sqrt (by nlinarith only [hn])⟩
  have hA0 : 0 < A := by linarith
  have hm0 : 0 < m := by linarith
  have k1 := abs_le.1 (root_approx (by linarith) hP4 hjm0 hjm (by linarith) (by linarith) hma)
  have k2 := abs_le.1 (root_approx hQ1 hQ4 hjn0 hjn (by linarith) (by linarith) hnb)
  -- the size of `a`
  have hA2 : 100 * A ≤ A ^ 2 := by nlinarith only [hA]
  have ham : 98 / 100 * A ^ 2 ≤ a * m := by
    have : P ^ 2 = A ^ 2 - A + 1 / 4 := by rw [hP]; ring
    linarith
  have haA : 98 * (A * h) ≤ a := by
    have h2 : 98 * (A * h) * m ≤ a * m := by
      have : A * (m * h) ≤ A * (A / 100) := by gcongr
      linarith
    exact le_of_mul_le_mul_right h2 hm0
  have hAh : 100 * h ≤ A * h := by gcongr
  have hAh' : A * 1 ≤ A * h := by gcongr
  have hab' := abs_le.1 hab
  have hb : 99 / 100 * a ≤ b := by linarith
  have ha0 : 0 < a := by linarith
  -- the size of `j(n)`
  have hjn12 : jn ≤ 12 / 10 * m := by
    have h2 : Q ^ 2 ≤ (101 / 100 * A) ^ 2 := by gcongr
    have h3 : 99 / 100 * a * jn ≤ b * jn := by gcongr
    have h4 : jn * (99 / 100 * a) ≤ 12 / 10 * m * (99 / 100 * a) := by linarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  have hhj : h * jn ≤ 12 / 1000 * A := by
    have : h * jn ≤ h * (12 / 10 * m) := by gcongr
    linarith
  -- `|j(m) - j(n)| ≥ |m - n|`
  have hdiff : (1 / 2 ≤ jm - jn) ∨ (1 / 2 ≤ jn - jm) := by
    have hjmm : jm ≤ m := by nlinarith only [hjm, hjm0, hm]
    have hjnn : jn ≤ n := by nlinarith only [hjn, hjn0, hn]
    have h2 : (jm - jn) * (jm + jn) = (m - n) * (m + n) := by linear_combination hjm - hjn
    rcases le_total 0 (m - n) with h3 | h3
    · rw [abs_of_nonneg h3] at hmn
      left; by_contra h4; push Not at h4
      have h5 : 1 / 2 * (m + n) ≤ (m - n) * (m + n) := by gcongr
      have h6 : (jm - jn) * (jm + jn) ≤ 1 / 2 * (jm + jn) := by gcongr
      have h7 : jm + jn = m + n := by linarith
      have h8 : jm = m := by linarith
      rw [h8] at hjm; linarith
    · rw [abs_of_nonpos h3] at hmn
      right; by_contra h4; push Not at h4
      have h5 : 1 / 2 * (m + n) ≤ -(m - n) * (m + n) := by gcongr
      have h6 : (jn - jm) * (jm + jn) ≤ 1 / 2 * (jm + jn) := by gcongr
      have h7 : jm + jn = m + n := by linarith
      have h8 : jm = m := by linarith
      rw [h8] at hjm; linarith
  have hcross : |(a - b) * jn| ≤ 288 / 1000 * A := by
    rw [abs_mul, abs_of_nonneg hjn0]
    calc |a - b| * jn ≤ 24 * h * jn := by gcongr
      _ ≤ _ := by linarith
  have hcross := abs_le.1 hcross
  have hid : P ^ 2 - Q ^ 2 = (P ^ 2 - a * jm) - (Q ^ 2 - b * jn) + a * (jm - jn) + (a - b) * jn := by ring
  rcases hdiff with h2 | h2
  · have h3 : a * (1 / 2) ≤ a * (jm - jn) := by gcongr
    have h4 : 45 / 100 * a ≤ P ^ 2 - Q ^ 2 := by linarith
    have h5 : 0 ≤ P - Q := by
      by_contra h6; push Not at h6
      nlinarith only [h4, h6, ha0, hQ1, hP, hA]
    have h6 : P ^ 2 - Q ^ 2 ≤ (P - Q) * (201 / 100 * A) := by
      have : (P - Q) * (P + Q) ≤ (P - Q) * (201 / 100 * A) := by gcongr; linarith
      linarith
    have h7 : 45 / 100 * (98 / 100 * A ^ 2) ≤ m * ((P - Q) * (201 / 100 * A)) := by
      have : m * (45 / 100 * a) ≤ m * ((P - Q) * (201 / 100 * A)) :=
        mul_le_mul_of_nonneg_left (by linarith) hm0.le
      linarith
    have h8 : A * A ≤ 5 * m * (P - Q) * A := by linarith
    exact le_of_mul_le_mul_right h8 hA0
  · exfalso
    have h3 : a * (1 / 2) ≤ a * (jn - jm) := by gcongr
    have h4 : 45 / 100 * a ≤ Q ^ 2 - P ^ 2 := by linarith
    have h5 : Q ^ 2 - P ^ 2 ≤ 3 / 2 * h * (201 / 100 * A) := by
      have h6 : (Q - P) * (Q + P) ≤ 3 / 2 * h * (201 / 100 * A) := by
        have : 0 ≤ Q + P := by linarith
        gcongr; linarith
      linarith
    linarith

variable {c : Spins}
variable {i : ℤ × ℤ} {σ C e R et r s a ds Cy X₂ Y₂ E T z P p q c₁ c₂ W : ℝ}

set_option maxHeartbeats 800000 in
/-- **Equation (32).** -/
theorem mid_infimum (hc : c.Pairing) (hi : i ∈ c.low) (hh : c.h ≤ c.A / 100)
    (H : MidSite c.A c.h c.Q (ex i) (ew i) σ C c.M (c.X i) (c.Y i) (c.DD i) e R (c.del i) et r s a ds Cy X₂ Y₂ (c.V i)
      E T z P p q c₁ c₂)
    (hW : E / 20 + 3 / 10 ^ 7 * c.M ≤ W)
    (hW' : 10 * c.h < ex i → ex i + ew i - c.h ≤ c.A / 2 - 1 →
      2 / 10 ^ 7 * (ex i * (max (P - c.Q) 0 / c.A * c.X i) / c.h) ≤ W) :
    c.B * c.K / 10 ^ 9 * max (c.h / c.A) (1 / √c.h) ≤ c.rho i * W := by
  obtain ⟨hK, -, hP2, hA2', -, -, -, -, hM1, hM2⟩ := scales hc
  obtain ⟨hB, hm1, hn1, ha5, hmn, hJ, haB, -, -, hab⟩ := pairing_basic hc
  obtain ⟨his, -, -, -, hmx, -⟩ := low_facts hc hi
  obtain ⟨hA, hQ, hQP, hwx, -, hQP', -⟩ := H.small_h hh
  have hwx := abs_le.1 hwx
  have h1 := H.h1; have hx2 := H.x2; have hE := H.E0; have hw1 := H.w1; have hP := H.hP
  have hA0 : 0 < c.A := by linarith
  have hB0 : 0 < c.B := by linarith
  have hx0 : 0 < ex i := by linarith
  have hK3 : c.K ≤ 3 * c.A := by linarith
  have hBA : 3 / 4 * (c.B * c.m) ≤ c.A ^ 2 := by
    rw [haB] at hA2'
    have : 0 ≤ c.m * c.m := by positivity
    linarith
  -- `q = √h`
  obtain ⟨g, hg⟩ : ∃ g, √c.h = g := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by rw [← hg]; exact Real.one_le_sqrt.2 h1
  have hg2 : g ^ 2 = c.h := by rw [← hg]; exact Real.sq_sqrt (by linarith)
  have hg0 : 0 < g := by linarith
  rw [hg]
  have hρ0 : 0 ≤ c.rho i := Real.sqrt_nonneg _
  have hWB : 6 / 10 ^ 7 * c.B ≤ W := by linarith
  have hW0 : 0 ≤ W := by linarith
  -- it suffices to bound `3 A B/10⁹` times each of the two numbers
  suffices h2 : 3 / 10 ^ 9 * (c.B * c.h) ≤ c.rho i * W ∧ 3 / 10 ^ 9 * (c.A * c.B / g) ≤ c.rho i * W by
    have h3 : c.B * c.K / 10 ^ 9 ≤ 3 / 10 ^ 9 * (c.A * c.B) := by
      have : c.B * c.K ≤ c.B * (3 * c.A) := by gcongr
      linarith
    have h4 : 0 ≤ max (c.h / c.A) (1 / g) := le_max_of_le_right (by positivity)
    refine (mul_le_mul_of_nonneg_right h3 h4).trans ?_
    rw [mul_max_of_nonneg _ _ (by positivity)]
    refine max_le (le_trans (le_of_eq ?_) h2.1) (le_trans (le_of_eq ?_) h2.2)
    · field_simp
    · ring
  have hX := H.X_small
  rcases le_or_gt (ex i) (10 * c.h) with hx | hx
  · -- `x ≤ 10 h`
    obtain ⟨i1, i2, i3, i4⟩ := hX (by linarith)
    obtain ⟨j1, -⟩ := H.small_E (by linarith)
    have hρ : c.h / 2 ≤ c.rho i := by
      have := low_rho_ge hc hi (t := 1) (by linarith) hw1 h1
      rw [Real.sqrt_one] at this; linarith
    have hhV : 0 ≤ c.h * c.V i := mul_nonneg (by linarith) H.V0
    have heA : 0 ≤ e * c.A := mul_nonneg H.e0 hA0.le
    have hX0 : 0 ≤ c.X i := by linarith
    have hW2 : (2 * c.B + c.X i) / 20 ≤ W := by linarith
    have hρW : c.h / 2 * ((2 * c.B + c.X i) / 20) ≤ c.rho i * W := by gcongr
    have hhB : 0 ≤ c.h * c.B := by positivity
    have hhX : 0 ≤ c.h * c.X i := by positivity
    refine ⟨by linarith, ?_⟩
    rw [← hg2] at hρW hhX hhB hx
    rcases le_total c.A (g ^ 3) with h3 | h3
    · have h4 : c.A * c.B / g ≤ g ^ 2 * c.B := by
        rw [div_le_iff₀ hg0]
        have : c.A * c.B ≤ g ^ 3 * c.B := by gcongr
        linarith
      linarith
    · have h4 : c.A * c.B / g ≤ 4000 * (g ^ 2 * c.X i) := by
        rw [div_le_iff₀ hg0]
        have h5 : ex i ^ 3 ≤ (10 * g ^ 2) ^ 3 := by gcongr
        have h6 : c.A ^ 4 ≤ 2 * (10 * g ^ 2) ^ 3 * c.X i := i1.trans (by gcongr)
        have h7 : c.B ≤ 4 / 3 * c.A ^ 2 := by
          have : c.B * 1 ≤ c.B * c.m := by gcongr
          linarith
        have h8 : c.A * c.B * c.A ≤ 4000 * (g ^ 2 * c.X i) * g * c.A := by
          have h9 : c.A * c.B * c.A ≤ c.A * (4 / 3 * c.A ^ 2) * c.A := by gcongr
          have h10 : g ^ 2 * c.X i * g * g ^ 3 ≤ g ^ 2 * c.X i * g * c.A := by gcongr
          linarith
        exact le_of_mul_le_mul_right h8 hA0
      linarith
  · -- `x > 10 h`
    have hρ : ex i * g / 2 ≤ c.rho i := by
      have := low_rho_ge hc hi (t := c.h) (by linarith) (by linarith) le_rfl
      rw [hg] at this
      have h3 : 0 ≤ c.h * g := by positivity
      linarith
    have hρW : ex i * g / 2 * (6 / 10 ^ 7 * c.B) ≤ c.rho i * W := by gcongr
    constructor
    · have : c.h * 1 * c.B ≤ ex i * g * c.B := by gcongr; linarith
      have : 0 ≤ ex i * g * c.B := by positivity
      linarith
    rcases le_total (c.A / 100) (ex i * c.h) with h3 | h3
    · have h4 : c.A * c.B / g ≤ 100 * (ex i * g * c.B) := by
        rw [div_le_iff₀ hg0]
        have : c.A / 100 * c.B ≤ ex i * g ^ 2 * c.B := by rw [hg2]; gcongr
        linarith
      linarith
    · -- `x h ≤ A/100`: the additional gain
      have hxA : ex i ≤ c.A / 100 := by
        have : ex i * 1 ≤ ex i * c.h := by gcongr
        linarith
      obtain ⟨i1, i2, i3, i4⟩ := hX (by linarith)
      have hX0 : 0 ≤ c.X i := by linarith
      have hmh : c.m * c.h < c.A / 100 := by
        have : c.m * c.h < ex i * c.h := by gcongr; linarith
        linarith
      have hm0 : 0 < c.m := by linarith
      have hn_b : c.n ≤ c.b := by
        unfold Spins.n Spins.b
        have h4 : (0 : ℝ) ≤ c.a₄ := by positivity
        have h5 : (0 : ℝ) ≤ c.a₅ := by positivity
        have : |(c.a₄ : ℝ) - c.a₅| ≤ c.a₄ + c.a₅ := abs_le.2 ⟨by linarith, by linarith⟩
        linarith
      have hroot : ∀ u v : ℝ, 1 / 2 ≤ u → 1 / 2 ≤ v → 0 ≤ (u ^ 2 - 1 / 4) * (v ^ 2 - 1 / 4) := by
        intro u v hu hv
        exact mul_nonneg (by nlinarith only [hu]) (by nlinarith only [hv])
      have hgap : c.A ≤ 5 * c.m * (P - c.Q) := by
        have hPP : P = c.P := by rw [hP]; unfold Spins.A; ring
        refine gap_PQ (a := c.a) (b := c.b) (n := c.n) hP hA h1 hmh ?_ ?_ H.Q1 hQ hQP' ?_ ?_ hm1 hn1 hmn
          (by linarith) hn_b
        · rw [hPP]; exact (root_spec (hroot _ _ (by linarith) (by linarith))).2
        · exact (root_spec (hroot _ _ (by linarith) hn1)).2
        · rw [hPP]; exact hP2
        · refine hab.trans ?_
          unfold Spins.H; unfold Spins.h at h1 ⊢; linarith
      have hPQ0 : 0 ≤ P - c.Q := by
        by_contra h4; push Not at h4
        have : 5 * c.m * (P - c.Q) < 0 := mul_neg_of_pos_of_neg (by positivity) h4
        linarith
      have h5 := hW' hx (by linarith)
      rw [max_eq_left hPQ0] at h5
      have h6 : 1 / (5 * c.m) ≤ (P - c.Q) / c.A := by
        rw [div_le_div_iff₀ (by positivity) hA0]; linarith
      have h7 : 2 / 10 ^ 7 * (ex i * (1 / (5 * c.m) * c.X i) / c.h) ≤ W := by
        refine le_trans ?_ h5
        gcongr
      have h8 : ex i * g / 2 * (2 / 10 ^ 7 * (ex i * (1 / (5 * c.m) * c.X i) / c.h)) ≤ c.rho i * W := by gcongr
      refine le_trans ?_ h8
      have h9 : ex i * g / 2 * (2 / 10 ^ 7 * (ex i * (1 / (5 * c.m) * c.X i) / c.h)) =
          2 / 10 ^ 8 * (ex i ^ 2 * c.X i / (c.m * g)) := by
        rw [← hg2]; field_simp; norm_num
      rw [h9]
      have h10 : c.A * c.B / g ≤ 8 / 3 * (ex i ^ 2 * c.X i / (c.m * g)) := by
        have h11 : c.A * c.B * c.m ≤ 8 / 3 * (ex i ^ 2 * c.X i) := by
          have h12 : c.A * c.B * c.m * c.A ≤ 8 / 3 * (ex i ^ 2 * c.X i) * c.A := by
            have h13 : c.A ^ 2 * (c.B * c.m) ≤ c.A ^ 2 * (4 / 3 * c.A ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
            have h14 : ex i ^ 2 * c.X i * ex i ≤ ex i ^ 2 * c.X i * c.A := by gcongr; linarith
            linarith
          exact le_of_mul_le_mul_right h12 hA0
        have h12 : 8 / 3 * (ex i ^ 2 * c.X i / (c.m * g)) = 8 / 3 * (ex i ^ 2 * c.X i) / c.m / g := by field_simp
        rw [h12]
        gcongr
        rw [le_div_iff₀ hm0]; exact h11
      have : 0 ≤ ex i ^ 2 * c.X i / (c.m * g) := by positivity
      linarith

end UniformGap
