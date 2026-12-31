/-
"A Uniform Volume Gap at Equal Weights", Section 5: the facts at one source above the cut that connect the
definitions with the real-variable inequalities of `UpperReal`, `UpperLine`, `UpperBend`.
-/
import UniformGap.Scales

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- `-V_U(s) = s(1 - r⁴) + e` with `r = U/s`, `e = s(1 - r²)r²/(s² - 1)`. -/
theorem neg_profile {U s : ℝ} (hs : 1 < s) :
    ∃ e, -profile U s = s * (1 - (U / s) ^ 4) + e ∧
      e * (s ^ 2 - 1) = s * (1 - (U / s) ^ 2) * (U / s) ^ 2 := by
  have h0 : s ≠ 0 := by linarith
  have h1 : s ^ 2 - 1 ≠ 0 := by nlinarith
  refine ⟨s * (1 - (U / s) ^ 2) * (U / s) ^ 2 / (s ^ 2 - 1), ?_, by field_simp⟩
  unfold profile
  field_simp
  ring

/-- For `w ≥ Q` one has `w = 1` or `w ≥ 2`: the value `w = 3/2` needs `n = 1`, and then `Q > 3/2`. -/
theorem ew_cases (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) (hQw : c.Q ≤ ew p) :
    ew p = 1 ∨ 2 ≤ ew p := by
  obtain ⟨-, -, -, hB, hm, hn, -, -, ha, -, -, -, hb⟩ := pairing_facts hc
  have hs := site_facts hc hp
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, h9, h10, h11, h12⟩ := mem_gridSite.1 hp
  have hk2 : 1 ≤ p.2 := by
    have : (1 : ℝ) ≤ p.2 := by have := hs.n_le; unfold ek at this; linarith
    exact_mod_cast this
  rcases (show p.2 = 1 ∨ p.2 = 2 ∨ 3 ≤ p.2 by omega) with h | h | h
  · left; unfold ew ek; rw [h]; norm_num
  · exfalso
    have hk : ek p = 1 := by unfold ek; rw [h]; norm_num
    have hw : ew p = 3 / 2 := by unfold ew; rw [hk]; norm_num
    have hdiff : (c.a₄ : ℤ) - c.a₅ ≤ -2 ∨ 2 ≤ (c.a₄ : ℤ) - c.a₅ := by
      have : (c.a₄ : ℤ) ≠ c.a₅ := by
        intro h
        have : c.n = 0 := by unfold Spins.n; rw [show (c.a₄ : ℝ) = c.a₅ by exact_mod_cast h]; simp
        linarith
      omega
    have hn1 : 1 ≤ c.n := by
      have : (2 : ℝ) ≤ |(c.a₄ : ℝ) - c.a₅| := by
        rw [le_abs']
        rcases hdiff with h | h
        · left; exact_mod_cast h
        · right; exact_mod_cast h
      unfold Spins.n; linarith
    have hb3 : 3 ≤ c.b := by
      have : 4 ≤ c.a₄ + c.a₅ := by
        have := hc.p₁_pos; have := hc.p₀_pos; omega
      have : (4 : ℝ) ≤ c.a₄ + c.a₅ := by exact_mod_cast this
      unfold Spins.b; linarith
    obtain ⟨hQ1, hQ⟩ := Q_spec hc
    rw [hw] at hQw
    have h1 : c.Q ^ 2 ≤ 9 / 4 := by nlinarith
    have h2 : 1 ≤ c.Q ^ 2 := by nlinarith
    have h3 : (35 / 4 : ℝ) * (3 / 4) ≤ (c.b ^ 2 - 1 / 4) * (c.n ^ 2 - 1 / 4) :=
      mul_le_mul (by nlinarith) (by nlinarith) (by norm_num) (by nlinarith)
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ c.Q ^ 2 + 5 / 4 by linarith)]
  · right
    have : (3 : ℝ) ≤ p.2 := by exact_mod_cast h
    unfold ew ek; linarith

/-- The facts of a source above the cut: `t = P/z`, `v = Q/w`, `V_z = -X`, `V_w = -Y`. -/
structure AboveFacts (c : Spins) (p : ℤ × ℤ) (t v e f : ℝ) : Prop where
  z_ge : 3 / 2 ≤ ez p
  z_sq : 15 / 4 ≤ ez p ^ 2
  w_ge : 1 ≤ ew p
  hP : c.P = t * ez p
  hQ : c.Q = v * ew p
  t0 : 0 ≤ t
  t1 : t ≤ 1
  v0 : 0 ≤ v
  hVz : -c.X p = ez p * (1 - t ^ 4) + e
  he : e * (ez p ^ 2 - 1) = ez p * (1 - t ^ 2) * t ^ 2
  hVw : -c.Y p = ew p * (1 - v ^ 4) + f
  hf : ew p = 1 ∧ v = 1 ∧ f ≤ 0 ∨ 3 / 2 ≤ ew p ∧ f * (ew p ^ 2 - 1) = ew p * (1 - v ^ 2) * v ^ 2
  d_le : ez p - ew p ≤ c.H - 1
  neg_d_le : -(ez p - ew p) ≤ c.H - 1
  s_ge : c.H + 1 ≤ ez p + ew p

theorem above_facts (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.src) (hz : c.P ≤ ez p) :
    ∃ t v e f, AboveFacts c p t v e f := by
  obtain ⟨hs, j, hj, hj0⟩ := src_facts hp
  have h := site_facts hc hs
  obtain ⟨hP1, -⟩ := P_spec hc
  obtain ⟨hQ1, -⟩ := Q_spec hc
  obtain ⟨-, hPl, -⟩ := scales hc
  obtain ⟨hB, hm, hn, ha, -⟩ := pairing_basic hc
  have hz1 : 3 / 2 ≤ ez p := by unfold ez; linarith [h.one_le_el]
  have hw1 : 1 ≤ ew p := by unfold ew; linarith [h.n_le]
  obtain ⟨e, he1, he2⟩ := neg_profile (U := c.P) (s := ez p) (by linarith)
  rw [← X_eq_profile hc hs] at he1
  have base : ∃ f, -c.Y p = ew p * (1 - (c.Q / ew p) ^ 4) + f ∧
      (ew p = 1 ∧ c.Q / ew p = 1 ∧ f ≤ 0 ∨ 3 / 2 ≤ ew p ∧
        f * (ew p ^ 2 - 1) = ew p * (1 - (c.Q / ew p) ^ 2) * (c.Q / ew p) ^ 2) := by
    rcases Y_eq_profile hc hs with ⟨g1, g2⟩ | ⟨g1, -, g3, g4⟩
    · obtain ⟨f, hf1, hf2⟩ := neg_profile (U := c.Q) (s := ew p) g1
      refine ⟨f, by rw [g2]; exact hf1, Or.inr ⟨?_, hf2⟩⟩
      rcases h.ek_cases with hk | hk
      · unfold ew at g1; rw [hk] at g1; norm_num at g1
      · unfold ew; linarith
    · refine ⟨-c.Y p, by rw [g1, g3]; norm_num, Or.inl ⟨g1, by rw [g1, g3]; norm_num, by linarith⟩⟩
  obtain ⟨f, hf1, hf2⟩ := base
  have hj' : (0 : ℝ) ≤ j := by exact_mod_cast hj0
  refine ⟨c.P / ez p, c.Q / ew p, e, f, hz1, ?_, hw1, ?_, ?_, by positivity, ?_, by positivity,
    he1, he2, hf1, hf2, ?_, ?_, ?_⟩
  · have : 5 ≤ c.a * c.m := by nlinarith
    nlinarith
  · field_simp
  · field_simp
  · exact (div_le_one (by linarith)).2 hz
  · have := h.ed_le; unfold ed at this; unfold ez ew Spins.H; linarith
  · have := h.neg_ed_le; unfold ed at this; unfold ez ew Spins.H; linarith
  · unfold eu at hj; unfold ez ew Spins.H; linarith

/-! ### The pieces of the multiplier -/

theorem shift_nonneg (hc : c.Pairing) : 0 ≤ c.shift := by
  unfold Spins.shift
  split_ifs
  · exact div_nonneg (by linarith [(pairing_basic hc).1]) (by linarith [(Q_spec hc).1])
  · exact le_rfl

theorem shift_eq_zero (h : ¬ c.ShiftCond) : c.shift = 0 := by
  unfold Spins.shift; split_ifs; rfl

theorem shift_eq (h : c.ShiftCond) : c.shift = c.B / c.Q := by
  unfold Spins.shift; split_ifs; rfl

theorem bendR_cases (c : Spins) : (0 < c.Del ∧ c.bendR = 1 / 16) ∨ (c.Del = 0 ∧ c.bendR = 0) ∨
    (c.Del < 0 ∧ c.bendR = -(1 / 16)) := by
  unfold Spins.bendR
  rcases lt_trichotomy c.Del 0 with h | h | h
  · right; right; exact ⟨h, by rw [sign_neg h]; norm_num⟩
  · right; left; exact ⟨h, by rw [h]; norm_num⟩
  · left; exact ⟨h, by rw [sign_pos h]; norm_num⟩

theorem bendR_cases' (c : Spins) :
    c.bendR = 1 / 16 ∨ c.bendR = 0 ∨ c.bendR = -(1 / 16) := by
  rcases bendR_cases c with h | h | h
  · exact Or.inl h.2
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h.2)

theorem bendR_mul_Del (c : Spins) : c.bendR * c.Del = |c.Del| / 16 := by
  rcases bendR_cases c with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h', abs_of_pos h]; ring
  · rw [h', h]; norm_num
  · rw [h', abs_of_neg h]; ring

/-- `|s₀ - 2Σ| ≤ 1`. -/
theorem bend_near (c : Spins) : 2 * c.Sig - 1 ≤ c.bend ∧ c.bend ≤ 2 * c.Sig + 1 := by
  have h := abs_le.1 (abs_sub_round ((2 * c.Sig - c.J - 1) / 2))
  unfold Spins.bend
  constructor <;> linarith [h.1, h.2]

theorem bentLine_of_not {s : ℝ} (h : ¬ c.P + 2 * c.H < c.Q) : c.bentLine s = c.line s := by
  unfold Spins.bentLine; split_ifs with h'
  · exact absurd h'.1 h
  · rfl

theorem bentLine_of_le {s : ℝ} (h : s ≤ c.bend) : c.bentLine s = c.line s := by
  unfold Spins.bentLine; split_ifs with h'
  · rw [le_antisymm h h'.2]; ring
  · rfl

theorem bentLine_of_ge {s : ℝ} (h : c.P + 2 * c.H < c.Q) (h' : c.bend ≤ s) :
    c.bentLine s = c.line c.bend + (1 - c.bendR) * (s - c.bend) := by
  unfold Spins.bentLine; split_ifs with g
  · rfl
  · exact absurd ⟨h, h'⟩ g

theorem tau_neg (h : c.D₀ < 0) : c.tau = 1 / 2 := by unfold Spins.tau; split_ifs; rfl

theorem tau_nonneg (h : 0 ≤ c.D₀) : c.tau = 15 / 16 := by
  unfold Spins.tau; split_ifs with g
  · linarith
  · rfl

/-- A source is at distance at least one from the bend. -/
theorem src_bend {p : ℤ × ℤ} (hp : p ∈ c.src) :
    ez p + ew p ≤ c.bend - 1 ∨ c.bend + 1 ≤ ez p + ew p := by
  obtain ⟨-, j, hj, -⟩ := src_facts hp
  have e : ez p + ew p = c.J + 2 + 2 * j := by unfold eu at hj; unfold ez ew; linarith
  rw [e]
  unfold Spins.bend
  generalize round ((2 * c.Sig - c.J - 1) / 2) = r
  rcases (show j + 1 ≤ r ∨ r ≤ j by omega) with h | h
  · left; have : (j : ℝ) + 1 ≤ r := by exact_mod_cast h
    linarith
  · right; have : (r : ℝ) ≤ j := by exact_mod_cast h
    linarith

/-- The identity behind `eq:affine` of the TeX: twice the weight of the source multiplier. -/
theorem two_WP (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.sites) {ap am D : ℝ}
    (hap : ap = max 0 (c.bentLine (ez p + ew p + 1)))
    (ham : am = max 0 (c.bentLine (ez p + ew p - 1)))
    (hD : D = c.M + (2 * (ew p ^ 2 - c.Q ^ 2) - ew p * -c.Y p) -
      (2 * (ez p ^ 2 - c.P ^ 2) - ez p * -c.X p)) :
    2 * c.WP p = ((ap + am) / 2 + (c.H - (ez p - ew p))) * -c.X p -
      ((ap + am) / 2 - (c.H - (ez p - ew p))) * -c.Y p + (1 - (ap - am) / 2) * D +
      2 * c.shift * -c.X p := by
  have hD' : D = c.DD p := by rw [(DD_profile hc hp).1, hD]; ring
  have e1 : c.alphaP (eu p + 1) = ap + c.shift := by
    unfold Spins.alphaP Spins.alpha₀
    rw [hap, show eu p + 1 + 1 = ez p + ew p + 1 by unfold eu ez ew; ring]
  have e2 : c.alphaP (eu p - 1) = am + c.shift := by
    unfold Spins.alphaP Spins.alpha₀
    rw [ham, show eu p - 1 + 1 = ez p + ew p - 1 by unfold eu ez ew; ring]
  unfold Spins.WP Spins.W
  rw [e1, e2, hD']
  unfold Spins.DD Spins.X Spins.Y Spins.betaP Spins.beta₀ ed ez ew
  ring

end UniformGap
