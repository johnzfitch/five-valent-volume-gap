/-
"A Uniform Volume Gap at Equal Weights", Section 8: every lower site of a pairing in the outer range satisfies the facts
`OutSite`, its scales satisfy `OutScales`, and the stopping points exist.
-/
import UniformGap.OuterInf
import UniformGap.CornerSite

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- The sign `σ` of `Q - h`. -/
noncomputable def oSig (c : Spins) : ℝ := open Classical in if c.h ≤ c.Q then 1 else -1

lemma oSig_cases (c : Spins) : oSig c = 1 ∧ c.h ≤ c.Q ∨ oSig c = -1 ∧ c.Q < c.h := by
  unfold oSig; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, not_le.1 h⟩

lemma oSig_abs (c : Spins) : |c.Q - c.h| = oSig c * (c.Q - c.h) := by
  rcases oSig_cases c with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

/-- `t = r/2`. -/
noncomputable def oT (c : Spins) (i : ℤ × ℤ) : ℝ := (ex i + oSig c * (ew i - c.h)) / 2
/-- `v = s/2`. -/
noncomputable def oV (c : Spins) (i : ℤ × ℤ) : ℝ := (ex i - oSig c * (ew i - c.h)) / 2

/-- `t` is a half-odd integer. -/
lemma oT_half (hc : c.Pairing) {i : ℤ × ℤ} (hi : i ∈ c.low) : ∃ n : ℤ, oT c i = n + 1 / 2 := by
  classical
  simp only [Spins.low, mem_filter] at hi
  obtain ⟨hs, hcol⟩ := mem_filter.1 hi.1
  obtain ⟨⟨-, -, -, h1⟩, -, -, -, -, h2⟩ := mem_gridSite.1 hs
  simp only [gridColour, decide_eq_true_eq] at hcol
  have h3 := hc.mod₂
  rcases oSig_cases c with ⟨h, -⟩ | ⟨h, -⟩
  · refine ⟨(i.1 + i.2 - c.S) / 4, ?_⟩
    have e : i.1 + i.2 - c.S = 4 * ((i.1 + i.2 - c.S) / 4) := by omega
    have e' : (i.1 : ℝ) + i.2 - c.S = 4 * (((i.1 + i.2 - c.S) / 4 : ℤ) : ℝ) := by exact_mod_cast e
    unfold oT; rw [h]; unfold ex ew el ek Spins.h Spins.J; linarith
  · refine ⟨(i.1 - i.2 + c.S) / 4, ?_⟩
    have e : i.1 - i.2 + c.S = 4 * ((i.1 - i.2 + c.S) / 4) := by omega
    have e' : (i.1 : ℝ) - i.2 + c.S = 4 * (((i.1 - i.2 + c.S) / 4 : ℤ) : ℝ) := by exact_mod_cast e
    unfold oT; rw [h]; unfold ex ew el ek Spins.h Spins.J; linarith

/-- `w = 1` or `w ≥ 2`: for half-odd `J` the number `w` is an integer, and for integral `J` one has `n ≥ 3`. -/
lemma two_le_ew (hc : c.Pairing) {i : ℤ × ℤ} (hs : i ∈ c.sites) (hw : 1 < ew i) : 2 ≤ ew i := by
  obtain ⟨-, ⟨h1, h2, h3, h4⟩, -⟩ := mem_gridSite.1 hs
  have e1 := hc.lt₁; have e2 := hc.lt₂; have e3 := hc.mod₁; have e4 := hc.mod₂
  have h5 : (1 : ℤ) < i.2 := by
    have : (1 : ℝ) < i.2 := by unfold ew ek at hw; linarith
    exact_mod_cast this
  have h6 : (3 : ℤ) ≤ i.2 := by
    rcases Nat.even_or_odd c.S with h | h
    · have := hc.integral h; omega
    · have := hc.half_odd h; omega
  have : (3 : ℝ) ≤ i.2 := by exact_mod_cast h6
  unfold ew ek; linarith

/-- The facts of a lower site. -/
theorem outSite (hc : c.Pairing) (hout : c.A < |c.Q - c.h|) {i : ℤ × ℤ} (hi : i ∈ c.low) :
    ∃ p q c₁ e₂ et fz b R : ℝ, OutSite c.A c.h c.Q c.M (oSig c) (oT c i) (oV c i) (ex i) (ew i) (ez i) c.P
      (oSig c * (c.Q - c.h)) p q c₁ e₂ (c.X i) (oSig c * c.Y i) (c.DD i) (c.del i) et fz b (c.X₂ i) R := by
  classical
  obtain ⟨hs, hxA, hδ, hδx, hxm, hwn, hw1, htri, hd, hdx, hdJ⟩ := low_facts hc hi
  obtain ⟨hB, hm, -⟩ := pairing_basic hc
  obtain ⟨-, -, -, -, -, -, -, -, hM1, hM2⟩ := scales hc
  have hh := one_le_h hc; have hQ := one_le_Q hc
  have hhJ : c.h = c.J + 1 / 2 := rfl
  have hA : c.A = c.P + 1 / 2 := rfl
  have hz := ez_eq i
  have hσ : oSig c = 1 ∨ oSig c = -1 := by rcases oSig_cases c with h | h <;> simp [h.1]
  rw [oSig_abs] at hout
  have hw2 : 2 ≤ ew i ∧ c.Y i = profile c.Q (ew i) := by
    have hw : 1 < ew i := by
      rcases hw1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hQ1 : c.Q = 1 := by
          rcases Y_eq_profile hc hs with ⟨h1, -⟩ | ⟨-, -, h1, -⟩
          · linarith
          · exact h1
        rcases hσ with h' | h' <;> rw [h', hQ1] at hout <;> linarith
    refine ⟨?_, ?_⟩
    · exact two_le_ew hc hs hw
    · rcases Y_eq_profile hc hs with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1
      · linarith
  obtain ⟨hw2, hY⟩ := hw2
  have hX := X_eq_profile hc hs
  have hD := (DD_profile hc hs).1
  have hz32 : 3 / 2 ≤ ez i := by linarith
  have hz0 : ez i ≠ 0 := by linarith
  have hw0 : ew i ≠ 0 := by linarith
  have hz1 : ez i ^ 2 - 1 ≠ 0 := by nlinarith
  have hw1' : ew i ^ 2 - 1 ≠ 0 := by nlinarith
  have hσσ : oSig c * oSig c = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  refine ⟨c.P / ez i, c.Q / ew i, (c.P / ez i) ^ 2 * ((c.P / ez i) ^ 2 - 1) * ez i ^ 2 / (ez i ^ 2 - 1),
    oSig c * ((c.Q / ew i) ^ 2 * ((c.Q / ew i) ^ 2 - 1) * ew i ^ 2) / (ew i ^ 2 - 1),
    oSig c * (c.Q - ew i), c.del i * (1 + c.P / ez i), oSig c * (c.Q - ew i) * (1 + c.Q / ew i),
    if oSig c = 1 then (oSig c * (c.Q - ew i)) ^ 2 * ((c.Q / ew i) ^ 2 + 2 * (c.Q / ew i) + 3) / ew i else 0, ?_⟩
  refine
    { hσ := hσ, hc := rfl, cA := hout, h1 := hh, Q1 := hQ, M8 := by linarith, t1 := ?_, v1 := ?_, hx := ?_,
      x2 := by linarith, xA := hxA, hw := ?_, hxw := by linarith, hz := hz, hP := by linarith,
      hp := by field_simp, hq := by field_simp, w2 := hw2, hc₁ := by field_simp, he₂ := by field_simp,
      hdel := hδx, het := rfl, hfz := rfl, hb := rfl, hX := ?_, hY := ?_, hD := ?_, hX₂ := rfl, hR := ?_ }
  · unfold oT; rcases hσ with h | h <;> rw [h] <;> linarith
  · unfold oV; rcases hσ with h | h <;> rw [h] <;> linarith
  · unfold oT oV; ring
  · unfold oT oV; linear_combination -(ew i - c.h) * hσσ
  · rw [hX]; unfold Spins.del profile; field_simp; ring
  · rw [hY]; unfold profile; field_simp; ring
  · rw [hD, hX, hY]
    have e1 := square_identity (U := c.P) (by linarith : 1 < ez i)
    have e2 := square_identity (U := c.Q) (by linarith : 1 < ew i)
    have e3 : (c.del i * (1 + c.P / ez i)) ^ 2 = (ez i - c.P ^ 2 / ez i) ^ 2 := by
      unfold Spins.del; field_simp; ring
    have e4 : (oSig c * (c.Q - ew i) * (1 + c.Q / ew i)) ^ 2 = (ew i - c.Q ^ 2 / ew i) ^ 2 := by
      have : (oSig c * (c.Q - ew i) * (1 + c.Q / ew i)) ^ 2 =
        oSig c * oSig c * ((c.Q - ew i) * (1 + c.Q / ew i)) ^ 2 := by ring
      rw [this, hσσ]; field_simp; ring
    have e5 : (c.P / ez i) ^ 2 * ((c.P / ez i) ^ 2 - 1) * ez i ^ 2 / (ez i ^ 2 - 1) =
        c.P ^ 2 * (c.P ^ 2 - ez i ^ 2) / (ez i ^ 2 * (ez i ^ 2 - 1)) := by field_simp
    have e6 : oSig c * (oSig c * ((c.Q / ew i) ^ 2 * ((c.Q / ew i) ^ 2 - 1) * ew i ^ 2) / (ew i ^ 2 - 1)) =
        c.Q ^ 2 * (c.Q ^ 2 - ew i ^ 2) / (ew i ^ 2 * (ew i ^ 2 - 1)) := by
      have : oSig c * (oSig c * ((c.Q / ew i) ^ 2 * ((c.Q / ew i) ^ 2 - 1) * ew i ^ 2) / (ew i ^ 2 - 1)) =
        oSig c * oSig c * (((c.Q / ew i) ^ 2 * ((c.Q / ew i) ^ 2 - 1) * ew i ^ 2) / (ew i ^ 2 - 1)) := by ring
      rw [this, hσσ]; field_simp
    rw [e3, e4, e5, e6]
    linarith
  · rcases hσ with h | h
    · left; exact ⟨h, by rw [ite_eq_left h]⟩
    · right; exact ⟨h, by rw [ite_eq_right (by rw [h]; norm_num)]⟩

/-- `Q² - P² ≥ B/8`, equation (out-gap). -/
lemma out_gap (hc : c.Pairing) (hQP : c.P < c.Q) (hhm : c.h * c.m ≤ c.B / 400) :
    c.B / 8 ≤ c.Q ^ 2 - c.P ^ 2 := by
  obtain ⟨-, -, hbn, hB, hm, hn, hmn, -, ha, -, -, hab, hb⟩ := pairing_facts hc
  obtain ⟨hP1, hP⟩ := P_spec hc
  obtain ⟨hQ1, hQ⟩ := Q_spec hc
  obtain ⟨-, -, hPu, -⟩ := scales hc
  have hh := one_le_h hc
  have hnm : c.m + 1 / 2 ≤ c.n := by
    rcases le_abs'.1 hmn with h | h
    · linarith
    · exfalso
      have h1 : (c.b ^ 2 - 1 / 4) * (c.n ^ 2 - 1 / 4) ≤ (c.a ^ 2 - 1 / 4) * (c.m ^ 2 - 1 / 4) := by
        have h2 : c.b ^ 2 ≤ c.a ^ 2 := by gcongr; linarith
        have h3 : c.n ^ 2 ≤ c.m ^ 2 := by gcongr; linarith
        exact mul_le_mul (by linarith) (by linarith) (by nlinarith) (by nlinarith)
      have h4 : c.P ^ 2 < c.Q ^ 2 := by gcongr
      nlinarith [mul_pos (sub_pos.2 h4) (by nlinarith : 0 < c.Q ^ 2 + c.P ^ 2 - 1)]
  have hH : c.H = c.h + 1 / 2 := by unfold Spins.H Spins.h; ring
  have hba : c.a - 24 * c.h ≤ c.b := by linarith [(abs_le.1 hab).2]
  have h1 : (c.b - 1 / 10) * (c.n - 1 / 10) ≤ c.Q ^ 2 := by
    have h2 : ((c.b - 1 / 10) * (c.n - 1 / 10)) ^ 2 ≤ (c.Q ^ 2) ^ 2 := by
      have h3 : ((c.b - 1 / 10) * (c.n - 1 / 10)) ^ 2 ≤ (c.b ^ 2 - 1 / 4) * (c.n ^ 2 - 1 / 4) := by
        rw [mul_pow]; exact mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by nlinarith)
      have : c.Q ^ 4 = (c.Q ^ 2) ^ 2 := by ring
      linarith [sq_nonneg c.Q]
    exact (abs_le_of_sq_le_sq' h2 (sq_nonneg _)).2
  have h2 : (c.a - 24 * c.h - 1 / 10) * (c.m + 4 / 10) ≤ (c.b - 1 / 10) * (c.n - 1 / 10) := by
    calc (c.a - 24 * c.h - 1 / 10) * (c.m + 4 / 10) ≤ (c.b - 1 / 10) * (c.m + 4 / 10) := by gcongr
      _ ≤ _ := by gcongr <;> linarith
  have h3 : c.h * 1 ≤ c.h * c.m := by gcongr
  nlinarith

/-- The scales at a lower site. -/
theorem outScales (hc : c.Pairing) {i : ℤ × ℤ} (hi : i ∈ c.low) :
    OutScales c.A c.h c.Q c.M c.P (ex i) c.B c.m c.K := by
  obtain ⟨hs, hxA, hδ, hδx, hxm, -⟩ := low_facts hc hi
  obtain ⟨hB, hm, -, -, -, -, ha, -⟩ := pairing_basic hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := scales hc
  rw [ha] at h4 h5
  refine ⟨hB, by linarith, hm, by linarith, h5, by linarith, h1, fun h11 h12 => out_gap hc ?_ h12⟩
  have hA : c.A = c.P + 1 / 2 := rfl
  linarith [one_le_h hc]

/-- For equal pair sums the simultaneous addition only occurs for a small stopping point, equation (out-Q). -/
lemma out_shift (hc : c.Pairing) (hsc : c.ShiftCond) {T S : ℝ} (hT0 : 0 < T) (hTS : T ≤ S)
    (hP : T * S = c.P ^ 2) (hQ2 : c.Q ^ 2 = (c.h + T) * (c.h + S)) :
    c.B ≤ c.h * S ∧ T ≤ c.P / 100 := by
  obtain ⟨hab, hPQ, hhQ⟩ := hsc
  obtain ⟨-, hm', -, hB, hm, hn, -, -, ha, -⟩ := pairing_facts hc
  obtain ⟨hP1, hP4⟩ := P_spec hc
  obtain ⟨hQ1, hQ4⟩ := Q_spec hc
  obtain ⟨-, -, hPu, -, -, hQu, -⟩ := scales hc
  have hh := one_le_h hc
  have hH : c.H = c.h + 1 / 2 := by unfold Spins.H Spins.h; ring
  have hnm : c.m + 2 ≤ c.n := by
    have e1 : (c.a₂ : ℝ) + c.a₃ = c.a₄ + c.a₅ := by unfold Spins.a Spins.b at hab; linarith
    have e2 : c.a₄ + 2 ≤ c.a₂ := by have := hc.lt₁; have := hc.mod₁; omega
    have e3 : (c.a₄ : ℝ) + 2 ≤ c.a₂ := by exact_mod_cast e2
    rw [hm']; unfold Spins.n
    have := neg_abs_le ((c.a₄ : ℝ) - c.a₅)
    linarith
  have h1 : 19 / 10 * c.B ≤ c.Q ^ 2 - c.P ^ 2 := by
    have e1 : (c.Q ^ 2 - c.P ^ 2) * (c.Q ^ 2 + c.P ^ 2 - 1) = (c.a ^ 2 - 1 / 4) * (c.n ^ 2 - c.m ^ 2) := by
      rw [← hab] at hQ4; linear_combination hQ4 - hP4
    have e2 : c.Q ^ 2 + c.P ^ 2 - 1 ≤ c.a * (c.n + c.m) := by rw [← hab] at hQu; linarith
    have e3 : 0 < c.Q ^ 2 - c.P ^ 2 := by
      have : c.P ^ 2 < c.Q ^ 2 := by gcongr; linarith
      linarith
    have e4 : (c.Q ^ 2 - c.P ^ 2) * (c.Q ^ 2 + c.P ^ 2 - 1) ≤ (c.Q ^ 2 - c.P ^ 2) * (c.a * (c.n + c.m)) := by
      gcongr
    have ha5 : 5 ≤ c.a := by linarith
    have e5 : 19 / 10 * c.a * (c.a * (c.n + c.m)) ≤ (c.a ^ 2 - 1 / 4) * (c.n ^ 2 - c.m ^ 2) := by
      have : c.n ^ 2 - c.m ^ 2 = (c.n - c.m) * (c.n + c.m) := by ring
      rw [this]
      have a1 : 19 / 10 * c.a ^ 2 ≤ (c.a ^ 2 - 1 / 4) * (c.n - c.m) := by
        have : (c.a ^ 2 - 1 / 4) * 2 ≤ (c.a ^ 2 - 1 / 4) * (c.n - c.m) := by
          have : 0 ≤ c.a ^ 2 - 1 / 4 := by nlinarith
          gcongr; linarith
        nlinarith
      have := mul_le_mul_of_nonneg_right a1 (by linarith : 0 ≤ c.n + c.m)
      linarith
    have e6 : 19 / 10 * c.a * (c.a * (c.n + c.m)) ≤ (c.Q ^ 2 - c.P ^ 2) * (c.a * (c.n + c.m)) := by linarith
    have := le_of_mul_le_mul_right e6 (mul_pos (by linarith) (by linarith))
    linarith
  have h2 : c.h + T ≤ c.Q := by
    have : (c.h + T) ^ 2 ≤ c.Q ^ 2 := by
      rw [hQ2, sq]; gcongr
    exact (abs_le_of_sq_le_sq' this (by linarith)).2
  have h3 : c.h * (c.h + T) ≤ c.h * c.Q := by gcongr
  have h4 : c.B * (3 / 2) ≤ c.h * S := by linarith
  refine ⟨by linarith, ?_⟩
  have h5 : 100 * c.P ≤ S := by
    have : c.h * (100 * c.P) ≤ c.h * S := by
      have : c.h * c.P ≤ c.h * c.Q := by gcongr; linarith
      have : 0 ≤ c.h * c.Q := by positivity
      linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have h6 : T * (100 * c.P) ≤ c.P * c.P := by
    calc T * (100 * c.P) ≤ T * S := by gcongr
      _ = c.P * c.P := by rw [hP]; ring
  have := le_of_mul_le_mul_right (by linarith : 100 * T * c.P ≤ c.P * c.P) (by linarith)
  linarith

end UniformGap
