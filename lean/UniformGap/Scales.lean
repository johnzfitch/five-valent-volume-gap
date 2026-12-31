/-
"A Uniform Volume Gap at Equal Weights", Section 4.1 (the scales, equation (17)) and Section 4.3 (the profiles,
equations (21) to (24)), with the link differences (9) and (10) of Section 3.
-/
import UniformGap.Defs

namespace UniformGap

open VolumeGap Finset

variable (c : Spins)

/-! ### FROZEN statements -/

/-- `V_U(t) = U²(U² - 1)/(t(t² - 1)) - t`, equation (21). -/
noncomputable def profile (U t : ℝ) : ℝ := U ^ 2 * (U ^ 2 - 1) / (t * (t ^ 2 - 1)) - t

/-- The defining equation of `P` and `Q`. -/
theorem root_spec {a m : ℝ} (h : 0 ≤ (a ^ 2 - 1 / 4) * (m ^ 2 - 1 / 4)) :
    1 ≤ Spins.root a m ∧ Spins.root a m ^ 4 - Spins.root a m ^ 2 = (a ^ 2 - 1 / 4) * (m ^ 2 - 1 / 4) := by
  set E := (a ^ 2 - 1 / 4) * (m ^ 2 - 1 / 4) with hE
  have h1 : (1 : ℝ) ≤ √(1 + 4 * E) := Real.one_le_sqrt.2 (by linarith)
  have h2 : √(1 + 4 * E) ^ 2 = 1 + 4 * E := Real.sq_sqrt (by linarith)
  have h3 : Spins.root a m ^ 2 = (1 + √(1 + 4 * E)) / 2 := Real.sq_sqrt (by linarith)
  refine ⟨Real.one_le_sqrt.2 (by linarith), ?_⟩
  have h4 : Spins.root a m ^ 4 = (Spins.root a m ^ 2) ^ 2 := by ring
  rw [h4, h3]
  nlinarith

variable {c}

/-- The numerical facts of the pairing. -/
theorem pairing_facts (hc : c.Pairing) :
    c.B = c.a₂ + 1 ∧ c.m = ((c.a₃ : ℝ) - c.a₂) / 2 ∧ c.b - c.n ≤ c.B - 2 ∧
    4 ≤ c.B ∧ 1 ≤ c.m ∧ 1 / 2 ≤ c.n ∧ 1 / 2 ≤ |c.m - c.n| ∧ 1 / 2 ≤ c.J ∧
      c.a = c.B + c.m ∧ c.m < 8 * c.H ∧ c.n < 8 * c.H ∧ |c.a - c.b| ≤ 16 * c.H ∧ 2 ≤ c.b := by
  obtain ⟨S, a₂, a₃, a₄, a₅⟩ := c
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hc
  simp only at *
  have hodd : (S % 2 = 1 ∧ a₅ % 2 ≠ a₂ % 2) ∨ (a₅ % 2 = a₂ % 2 ∧ a₃ < a₅) := by
    rcases Nat.even_or_odd S with h | h
    · exact Or.inr (h9 h)
    · exact Or.inl ⟨Nat.odd_iff.1 h, h8 h⟩
  have e1 : (1 : ℝ) ≤ S := by exact_mod_cast h1
  have e2 : (1 : ℝ) ≤ a₄ := by exact_mod_cast h2
  have e3 : (1 : ℝ) ≤ a₅ := by exact_mod_cast h3
  have e4 : (a₄ : ℝ) + 2 ≤ a₂ := by exact_mod_cast (show a₄ + 2 ≤ a₂ by omega)
  have e5 : (a₂ : ℝ) + 2 ≤ a₃ := by exact_mod_cast (show a₂ + 2 ≤ a₃ by omega)
  have e10 : (a₃ : ℝ) < a₄ + 8 * (S + 2) := by exact_mod_cast h10
  have e11 : (a₅ : ℝ) < a₄ + 8 * (S + 2) := by exact_mod_cast h11
  have e12 : (a₃ : ℝ) < a₅ + 8 * (S + 2) := by exact_mod_cast h12
  have hm : |(a₂ : ℝ) - a₃| = a₃ - a₂ := by rw [abs_sub_comm, abs_of_nonneg]; linarith
  have key : (|(a₄ : ℝ) - a₅| = a₄ - a₅ ∧ (a₅ : ℝ) + 1 ≤ a₄ ∧
        ((a₄ : ℝ) - a₅ + 1 ≤ a₃ - a₂ ∨ (a₃ : ℝ) - a₂ + 1 ≤ a₄ - a₅)) ∨
      (|(a₄ : ℝ) - a₅| = a₅ - a₄ ∧ (a₄ : ℝ) + 1 ≤ a₅ ∧
        ((a₅ : ℝ) - a₄ + 1 ≤ a₃ - a₂ ∨ (a₃ : ℝ) - a₂ + 1 ≤ a₅ - a₄)) := by
    rcases lt_or_ge a₅ a₄ with h | h
    · left
      have h' : (a₅ : ℝ) + 1 ≤ a₄ := by exact_mod_cast h
      refine ⟨abs_of_nonneg (by linarith), h', ?_⟩
      rcases (show a₄ + 1 + a₂ ≤ a₃ + a₅ ∨ a₃ + 1 + a₅ ≤ a₄ + a₂ by omega) with g | g
      · left; have : (a₄ : ℝ) + 1 + a₂ ≤ a₃ + a₅ := by exact_mod_cast g
        linarith
      · right; have : (a₃ : ℝ) + 1 + a₅ ≤ a₄ + a₂ := by exact_mod_cast g
        linarith
    · right
      have h' : (a₄ : ℝ) + 1 ≤ a₅ := by exact_mod_cast (show a₄ + 1 ≤ a₅ by omega)
      refine ⟨by rw [abs_sub_comm]; exact abs_of_nonneg (by linarith), h', ?_⟩
      rcases (show a₅ + 1 + a₂ ≤ a₃ + a₄ ∨ a₃ + 1 + a₄ ≤ a₅ + a₂ by omega) with g | g
      · left; have : (a₅ : ℝ) + 1 + a₂ ≤ a₃ + a₄ := by exact_mod_cast g
        linarith
      · right; have : (a₃ : ℝ) + 1 + a₄ ≤ a₅ + a₂ := by exact_mod_cast g
        linarith
  simp only [Spins.B, Spins.a, Spins.m, Spins.b, Spins.n, Spins.H, Spins.J, hm]
  rcases key with ⟨hn, g1, g2⟩ | ⟨hn, g1, g2⟩ <;> rw [hn] <;>
  · refine ⟨by ring, trivial, by linarith, by linarith, by linarith, by linarith, ?_, by linarith,
      by ring, by linarith, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    rcases g2 with g2 | g2
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)

/-- What the pairing gives at once. -/
theorem pairing_basic (hc : c.Pairing) :
    4 ≤ c.B ∧ 1 ≤ c.m ∧ 1 / 2 ≤ c.n ∧ 5 ≤ c.a ∧ 1 / 2 ≤ |c.m - c.n| ∧ 1 / 2 ≤ c.J ∧
      c.a = c.B + c.m ∧ c.m < 8 * c.H ∧ c.n < 8 * c.H ∧ |c.a - c.b| ≤ 16 * c.H := by
  obtain ⟨hB, hm, hn, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := pairing_facts hc
  exact ⟨h1, h2, h3, by linarith, h4, h5, h6, h7, h8, h9⟩

theorem P_spec (hc : c.Pairing) :
    1 ≤ c.P ∧ c.P ^ 4 - c.P ^ 2 = (c.a ^ 2 - 1 / 4) * (c.m ^ 2 - 1 / 4) := by
  obtain ⟨-, -, -, hB, hm, hn, -, -, ha, -, -, -, hb⟩ := pairing_facts hc
  exact root_spec (mul_nonneg (by nlinarith) (by nlinarith))

theorem Q_spec (hc : c.Pairing) :
    1 ≤ c.Q ∧ c.Q ^ 4 - c.Q ^ 2 = (c.b ^ 2 - 1 / 4) * (c.n ^ 2 - 1 / 4) := by
  obtain ⟨-, -, -, hB, hm, hn, -, -, ha, -, -, -, hb⟩ := pairing_facts hc
  exact root_spec (mul_nonneg (by nlinarith) (by nlinarith))

/-- `U² ≤ am + 1/2`. -/
theorem root_upper {a m U : ℝ} (hU : 1 ≤ U)
    (h : U ^ 4 - U ^ 2 = (a ^ 2 - 1 / 4) * (m ^ 2 - 1 / 4)) (h0 : 0 ≤ a * m)
    (h1 : 5 / 4 ≤ a ^ 2 + m ^ 2) : U ^ 2 ≤ a * m + 1 / 2 := by
  by_contra hh
  push Not at hh
  have hU2 : 1 ≤ U ^ 2 := by nlinarith
  nlinarith [mul_pos (sub_pos.2 hh) (show 0 < U ^ 2 + a * m - 1 / 2 by linarith)]

theorem n_le_b (c : Spins) : c.n ≤ c.b := by
  have h4 : (0 : ℝ) ≤ c.a₄ := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ c.a₅ := Nat.cast_nonneg _
  have : |(c.a₄ : ℝ) - c.a₅| ≤ c.a₄ + c.a₅ := abs_le.2 ⟨by linarith, by linarith⟩
  unfold Spins.n Spins.b
  linarith

/-- The second half of the margin: `b² + n² - 2Q² ≤ (B - 3/2)² + 1/2`. -/
theorem margin_lower {b n Q B : ℝ} (hQ1 : 1 ≤ Q)
    (hQ : Q ^ 4 - Q ^ 2 = (b ^ 2 - 1 / 4) * (n ^ 2 - 1 / 4)) (hb : 2 ≤ b) (hn : 1 / 2 ≤ n)
    (hnb : n ≤ b) (hbn : b - n ≤ B - 2) : b ^ 2 + n ^ 2 - 2 * Q ^ 2 ≤ (B - 3 / 2) ^ 2 + 1 / 2 := by
  have hb0 : 0 ≤ b ^ 2 - 1 / 4 := by nlinarith
  have hn0 : 0 ≤ n ^ 2 - 1 / 4 := by nlinarith
  obtain ⟨s, hs⟩ : ∃ s, s = √(b ^ 2 - 1 / 4) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = √(n ^ 2 - 1 / 4) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := ht ▸ Real.sqrt_nonneg _
  have hs2 : s ^ 2 = b ^ 2 - 1 / 4 := by rw [hs, Real.sq_sqrt hb0]
  have ht2 : t ^ 2 = n ^ 2 - 1 / 4 := by rw [ht, Real.sq_sqrt hn0]
  have h1 : s ≤ b := (abs_le_of_sq_le_sq' (by nlinarith) (by linarith)).2
  have h2 : n - 1 / 2 ≤ t := (abs_le_of_sq_le_sq' (by nlinarith) ht0).2
  have h3 : s * t ≤ Q ^ 2 := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    rw [mul_pow, hs2, ht2, ← hQ]
    nlinarith [sq_nonneg Q]
  have h : 0 ≤ s - t := sub_nonneg.2 (abs_le_of_sq_le_sq' (by nlinarith) hs0).2
  nlinarith [mul_self_le_mul_self h (show s - t ≤ B - 3 / 2 by linarith)]

/-- **Equation (17).** -/
theorem scales (hc : c.Pairing) :
    c.K = c.A + c.h + c.Q ∧ 3 * c.a * c.m / 4 ≤ c.P ^ 2 ∧ c.P ^ 2 ≤ c.a * c.m + 1 / 2 ∧
      3 * c.a * c.m / 4 ≤ c.A ^ 2 ∧ c.A ^ 2 ≤ 2 * c.a * c.m ∧ c.Q ^ 2 ≤ c.b * c.n + 1 / 2 ∧
      c.P ≤ c.B + c.m ∧ c.Q ≤ c.B + c.n ∧ 3 * c.B - 15 / 4 ≤ c.M ∧ 2 * c.B ≤ 3 * c.B - 15 / 4 := by
  obtain ⟨-, -, hbn, hB, hm, hn, -, hJ, ha, -, -, -, hb⟩ := pairing_facts hc
  obtain ⟨hP1, hP⟩ := P_spec hc
  obtain ⟨hQ1, hQ⟩ := Q_spec hc
  have ha5 : 5 ≤ c.a := by linarith
  have ham : 5 ≤ c.a * c.m := by nlinarith
  have hnb : c.n ≤ c.B - 2 + c.n := by linarith
  have p1 := root_upper hP1 hP (by positivity) (by nlinarith)
  have q1 := root_upper hQ1 hQ (by positivity) (by nlinarith)
  have p2 : 3 * c.a * c.m / 4 ≤ c.P ^ 2 := by
    have ha2 : 25 ≤ c.a ^ 2 := by nlinarith
    have hm2 : 1 ≤ c.m ^ 2 := by nlinarith
    have h : (3 * c.a * c.m / 4) ^ 2 ≤ (c.P ^ 2) ^ 2 := by
      nlinarith [mul_le_mul ha2 hm2 (by norm_num) (by positivity), sq_nonneg c.P,
        mul_nonneg (sub_nonneg.2 ha2) (sub_nonneg.2 hm2)]
    exact (abs_le_of_sq_le_sq' h (by positivity)).2
  have hA : c.A = c.P + 1 / 2 := rfl
  have hPa : c.P ≤ c.a := by
    apply (abs_le_of_sq_le_sq' _ (by linarith)).2
    nlinarith
  have hPam : c.P ≤ c.a * c.m - 3 / 4 := by
    apply (abs_le_of_sq_le_sq' _ (by linarith)).2
    nlinarith
  have hM : 3 * c.B - 15 / 4 ≤ c.M := by
    have h := margin_lower hQ1 hQ hb hn (n_le_b c) hbn
    have hB' : c.B = c.a - c.m := rfl
    unfold Spins.M Spins.Del
    nlinarith
  refine ⟨?_, p2, p1, ?_, ?_, q1, by linarith, ?_, hM, by linarith⟩
  · unfold Spins.K Spins.A Spins.h Spins.H; ring
  · rw [hA]; nlinarith
  · rw [hA]; nlinarith
  · apply (abs_le_of_sq_le_sq' _ (by linarith)).2
    nlinarith [mul_le_mul_of_nonneg_right hbn (show 0 ≤ c.n by linarith)]

/-- The position of the cut: `m + 1/2 < P < a - 1/2`. -/
theorem cut_position (hc : c.Pairing) : c.m + 1 / 2 < c.P ∧ c.P < c.a - 1 / 2 := by
  obtain ⟨-, -, -, hB, hm, hn, -, -, ha, -, -, -, hb⟩ := pairing_facts hc
  obtain ⟨hP1, hP⟩ := P_spec hc
  constructor
  · by_contra hh
    push Not at hh
    have h2 : c.P ^ 2 ≤ (c.m + 1 / 2) ^ 2 := by nlinarith
    have h3 : c.P ^ 4 - c.P ^ 2 ≤ (c.m + 1 / 2) ^ 2 * ((c.m + 1 / 2) ^ 2 - 1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ (c.m + 1 / 2) ^ 2 + c.P ^ 2 - 1 by nlinarith)]
    have h4 : 0 < (c.m - 1 / 2) * (c.m + 1 / 2) *
        ((c.a ^ 2 - 1 / 4) - (c.m + 1 / 2) * (c.m + 3 / 2)) := by
      apply mul_pos (mul_pos (by linarith) (by linarith))
      rw [ha]; nlinarith
    nlinarith
  · by_contra hh
    push Not at hh
    have h2 : (c.a - 1 / 2) ^ 2 ≤ c.P ^ 2 := by nlinarith
    have h3 : (c.a - 1 / 2) ^ 2 * ((c.a - 1 / 2) ^ 2 - 1) ≤ c.P ^ 4 - c.P ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ (c.a - 1 / 2) ^ 2 + c.P ^ 2 - 1 by nlinarith)]
    have h4 : 0 < (c.a - 1 / 2) * (c.a + 1 / 2) *
        ((c.a - 1 / 2) * (c.a - 3 / 2) - (c.m ^ 2 - 1 / 4)) := by
      apply mul_pos (mul_pos (by linarith) (by linarith))
      rw [ha]; nlinarith
    nlinarith

/-- The numerical facts of a retained site. -/
structure SiteFacts (c : Spins) (p : ℤ × ℤ) : Prop where
  m_le : c.m ≤ el p
  el_le : el p ≤ c.a - 1
  n_le : c.n ≤ ek p
  ek_le : ek p ≤ c.b - 1
  ed_le : ed p ≤ c.J
  neg_ed_le : -ed p ≤ c.J
  J_le : c.J ≤ eu p
  one_le_el : 1 ≤ el p
  ek_cases : ek p = 1 / 2 ∨ 1 ≤ ek p

theorem site_facts (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) : SiteFacts c p := by
  obtain ⟨-, hm', -, hB, hm, hn, -, -, ha, -, -, -, hb⟩ := pairing_facts hc
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, h9, h10, h11, h12⟩ := mem_gridSite.1 hp
  have g2 : (c.a₃ : ℝ) - c.a₂ ≤ p.1 := by exact_mod_cast h2
  have g3 : (p.1 : ℝ) ≤ c.a₂ + c.a₃ := by exact_mod_cast h3
  have g5 : (c.a₄ : ℝ) - c.a₅ ≤ p.2 := by exact_mod_cast h5
  have g6 : (c.a₅ : ℝ) - c.a₄ ≤ p.2 := by exact_mod_cast h6
  have g7 : (p.2 : ℝ) ≤ c.a₄ + c.a₅ := by exact_mod_cast h7
  have g9 : (p.1 : ℝ) - p.2 ≤ c.S := by exact_mod_cast h9
  have g10 : (p.2 : ℝ) - p.1 ≤ c.S := by exact_mod_cast h10
  have g11 : (c.S : ℝ) ≤ p.1 + p.2 := by exact_mod_cast h11
  have hmel : c.m ≤ el p := by rw [hm']; unfold el; linarith
  have hnek : c.n ≤ ek p := by
    unfold Spins.n ek
    have : |(c.a₄ : ℝ) - c.a₅| ≤ p.2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  refine ⟨hmel, ?_, hnek, ?_, ?_, ?_, ?_, by linarith, ?_⟩
  · unfold el Spins.a; linarith
  · unfold ek Spins.b; linarith
  · unfold ed el ek Spins.J; linarith
  · unfold ed el ek Spins.J; linarith
  · unfold eu el ek Spins.J; linarith
  · have : (1 : ℝ) ≤ p.2 := by unfold ek at hnek; linarith
    have h' : (1 : ℤ) ≤ p.2 := by exact_mod_cast this
    rcases (show p.2 = 1 ∨ 2 ≤ p.2 by omega) with h | h
    · left; unfold ek; rw [h]; norm_num
    · right; have : (2 : ℝ) ≤ p.2 := by exact_mod_cast h
      unfold ek; linarith

/-- At a source `u = J + 1 + 2j` with an integer `j ≥ 0`. -/
theorem src_facts {p : ℤ × ℤ} (hp : p ∈ c.src) :
    p ∈ c.sites ∧ ∃ j : ℤ, eu p = c.J + 1 + 2 * j ∧ 0 ≤ j := by
  obtain ⟨hs, hcol⟩ := Finset.mem_filter.1 hp
  refine ⟨hs, ?_⟩
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, h9, h10, h11, h12⟩ := mem_gridSite.1 hs
  simp only [gridColour, decide_eq_false_iff_not] at hcol
  refine ⟨((p.1 + p.2 - c.S) / 2 - 1) / 2, ?_, by omega⟩
  have : p.1 + p.2 = c.S + 2 + 4 * (((p.1 + p.2 - c.S) / 2 - 1) / 2) := by omega
  have h : (p.1 : ℝ) + p.2 = c.S + 2 + 4 * ((((p.1 + p.2 - c.S) / 2 - 1) / 2 : ℤ) : ℝ) := by
    exact_mod_cast this
  unfold eu el ek Spins.J
  linarith

/-- The link difference (9): `2(x_{ℓ+1}² - x_ℓ²) = V_U(ℓ + 1/2)`. -/
theorem link_diff {a m l U : ℝ} (hl : 1 / 2 < l)
    (hU : U ^ 4 - U ^ 2 = (a ^ 2 - 1 / 4) * (m ^ 2 - 1 / 4)) :
    2 * (linkSq a m (l + 1) - linkSq a m l) = profile U (l + 1 / 2) := by
  have e : U ^ 2 * (U ^ 2 - 1) = (a ^ 2 - 1 / 4) * (m ^ 2 - 1 / 4) := by rw [← hU]; ring
  have h1 : 2 * l - 1 ≠ 0 := by linarith
  have h2 : 2 * l + 1 ≠ 0 := by linarith
  have h3 : 2 * l + 3 ≠ 0 := by linarith
  unfold linkSq profile
  rw [e, show 4 * (l + 1) ^ 2 - 1 = (2 * l + 1) * (2 * l + 3) by ring,
    show 4 * l ^ 2 - 1 = (2 * l - 1) * (2 * l + 1) by ring,
    show (l + 1 / 2) * ((l + 1 / 2) ^ 2 - 1) = (2 * l + 1) * ((2 * l - 1) * (2 * l + 3)) / 8 by ring]
  field_simp
  ring

/-- The moment identity (10). -/
theorem link_moment {a m l : ℝ} (hl : 1 / 2 < l) :
    (2 * l - 1) * linkSq a m l - (2 * l + 3) * linkSq a m (l + 1) =
      2 * l * (l + 1) + 1 - a ^ 2 - m ^ 2 := by
  have h1 : 2 * l - 1 ≠ 0 := by linarith
  have h2 : 2 * l + 1 ≠ 0 := by linarith
  have h3 : 2 * l + 3 ≠ 0 := by linarith
  unfold linkSq
  rw [show 4 * (l + 1) ^ 2 - 1 = (2 * l + 1) * (2 * l + 3) by ring,
    show 4 * l ^ 2 - 1 = (2 * l - 1) * (2 * l + 1) by ring]
  field_simp
  ring

/-- **Equation (21)**, first coordinate: `X = V_P(z)` at every site. -/
theorem X_eq_profile (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) :
    c.X p = profile c.P (ez p) := by
  have h := site_facts hc hp
  exact link_diff (by linarith [h.one_le_el]) (P_spec hc).2

/-- **Equation (21)**, second coordinate: `Y = V_Q(w)` for `w ≥ 2` (or `w = 3/2`), and at the only
other value `w = 1` one has `n = 1/2`, `Q = 1`, `Y ≥ 0`. -/
theorem Y_eq_profile (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) :
    (1 < ew p ∧ c.Y p = profile c.Q (ew p)) ∨ (ew p = 1 ∧ c.n = 1 / 2 ∧ c.Q = 1 ∧ 0 ≤ c.Y p) := by
  have h := site_facts hc hp
  obtain ⟨-, -, -, hB, hm, hn, -, -, ha, -, -, -, hb⟩ := pairing_facts hc
  rcases h.ek_cases with hk | hk
  · right
    have hn' : c.n = 1 / 2 := le_antisymm (hk ▸ h.n_le) hn
    have hQ : c.Q = 1 := by
      obtain ⟨hQ1, hQ⟩ := Q_spec hc
      rw [hn'] at hQ
      nlinarith [mul_nonneg (sub_nonneg.2 hQ1) (sub_nonneg.2 hQ1), sq_nonneg c.Q]
    refine ⟨by unfold ew; rw [hk]; norm_num, hn', hQ, ?_⟩
    unfold Spins.Y linkSq
    rw [hk, hn']
    norm_num
    nlinarith
  · left
    exact ⟨by unfold ew; linarith, link_diff (by linarith) (Q_spec hc).2⟩

/-- **Equation (22)**, the tangent identity. -/
theorem tangent_identity {U t : ℝ} (ht : 1 < t) :
    U ^ 4 / t ^ 3 - t - 4 * (U - t) = (U - t) ^ 2 * ((U / t) ^ 2 + 2 * (U / t) + 3) / t := by
  have : t ≠ 0 := by linarith
  field_simp
  ring

/-- **Equation (23)**, the square identity. -/
theorem square_identity {U t : ℝ} (ht : 1 < t) :
    2 * (t ^ 2 - U ^ 2) + t * profile U t =
      (t - U ^ 2 / t) ^ 2 + U ^ 2 * (U ^ 2 - t ^ 2) / (t ^ 2 * (t ^ 2 - 1)) := by
  have h : t ≠ 0 := by linarith
  have h1 : t ^ 2 - 1 ≠ 0 := by nlinarith
  unfold profile
  field_simp
  ring

/-- **Equation (24).** -/
theorem DD_profile (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) :
    c.DD p = c.M + 2 * (c.P ^ 2 - ez p ^ 2 + ew p ^ 2 - c.Q ^ 2) - ez p * c.X p + ew p * c.Y p ∧
      c.DD p = c.M + 2 * (c.A ^ 2 - ex p ^ 2 + ew p ^ 2 - c.Q ^ 2) - ex p * c.X p +
        ew p * c.Y p + c.X₂ p / 2 := by
  have h := site_facts hc hp
  obtain ⟨-, -, -, hB, hm, hn, -, -, ha, -, -, -, hb⟩ := pairing_facts hc
  have hx := link_moment (a := c.a) (m := c.m) (l := el p) (by linarith [h.one_le_el])
  have hy : (2 * ek p - 1) * linkSq c.b c.n (ek p) - (2 * ek p + 3) * linkSq c.b c.n (ek p + 1) =
      2 * ek p * (ek p + 1) + 1 - c.b ^ 2 - c.n ^ 2 := by
    rcases h.ek_cases with hk | hk
    · have hn' : c.n = 1 / 2 := le_antisymm (hk ▸ h.n_le) hn
      unfold linkSq
      rw [hk, hn']
      ring
    · exact link_moment (by linarith)
  have h1 : c.DD p = c.M + 2 * (c.P ^ 2 - ez p ^ 2 + ew p ^ 2 - c.Q ^ 2) - ez p * c.X p +
      ew p * c.Y p := by
    unfold Spins.DD Spins.M Spins.Del Spins.X Spins.Y ez ew
    linarith
  refine ⟨h1, ?_⟩
  rw [h1]
  unfold Spins.X₂ Spins.del Spins.A ex ez
  ring

end UniformGap
