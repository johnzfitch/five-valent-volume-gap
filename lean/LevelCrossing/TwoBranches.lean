/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Theorem 1.1, the first half: two branches of levels cross at a length `L*`, which is known to fourteen
decimal places, with the bounds for the common level and for the two slopes.
-/
import LevelCrossing.Inverse
import LevelCrossing.Branches

namespace LevelCrossing.Loc

open Complex Bi Filter Topology Set Copy

set_option exponentiation.threshold 400

theorem abs_c (c : ℂ) {t : ℝ} (h : t < |c.im|) : t < ‖c‖ := h.trans_le (abs_im_le_norm c)
theorem nrm_le {a b : ℂ} {η t : ℝ} (h : (|a.re| + |a.im| + (|b.re| + |b.im|) + 2 * η) / 2 ^ 55 ≤ t) : (‖a‖ + ‖b‖ + 2 * η) / 2 ^ 55 ≤ t :=
  (div_le_div_of_nonneg_right (by linarith [norm_le_abs_re_add_abs_im a, norm_le_abs_re_add_abs_im b]) (by positivity)).trans h

/-- **The first half of the theorem.** -/
theorem two_branches : ∃ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368, ∃ (f g : ℝ → ℝ) (f' g' : ℝ), HasDerivAt f f' L ∧ HasDerivAt g g' L ∧
    f' ∈ Ioo (-0.036 : ℝ) (-0.029) ∧ g' ∈ Ioo (-0.026 : ℝ) (-0.019) ∧ f L = g L ∧ f L ∈ Ioo (0.32192678339705 : ℝ) 0.32192678339706 ∧
      (∀ᶠ x in 𝓝 L, ∃ i, lev i x = f x) ∧ ∀ᶠ x in 𝓝 L, ∃ i, lev i x = g x := by
  obtain ⟨x₁, x₂, y, n1, n2, n3, him, z1, z2, z3, z4⟩ := four k11 k12 k21 k22 (by positivity) (by positivity) (by positivity) (by positivity) Am
    (by rw [jm_eq, jm_am]) (by rw [jm_eq, mul_eq_one_comm.1 jm_am]) am_1 am_2
  obtain ⟨ψ₁, v₁, d1, p1, ev1, s1⟩ := branch_slope (κ := 1 / 1000) (V := 1) k11 k12 n1 n3 z1 z2 (by norm_num [a11, a12]) (by norm_num [a11, a12, abs_div])
    (by norm_num) (by norm_num) (by norm_num [a11, a12, b11, b12, abs_div])
  obtain ⟨ψ₂, v₂, d2, p2, ev2, s2⟩ := branch_slope (κ := 1 / 1000) (V := 1) k21 k22 n2 n3 z3 z4 (by norm_num [a21, a22]) (by norm_num [a21, a22, abs_div])
    (by norm_num) (by norm_num) (by norm_num [a21, a22, b21, b22, abs_div])
  have hy := abs_le.1 n3
  -- the length
  set R := rc.1 + y / 2 ^ 20 with hR
  have hR1 : (1 / 85181.1461298644 : ℝ) < R := by rw [hR]; norm_num [rc] at hy ⊢; linarith
  have hR2 : R < 1 / 85181.14612986375 := by rw [hR]; norm_num [rc] at hy ⊢; linarith
  have hR0 : 0 < R := lt_trans (by norm_num) hR1
  set L := -Real.log R with hL
  have hexp : Real.exp (-L) = R := by rw [hL, neg_neg, Real.exp_log hR0]
  have hexp' : Real.exp L = 1 / R := by rw [hL, Real.exp_neg, Real.exp_log hR0, one_div]
  have hL1 : 11.35253539877367 < L := Real.exp_lt_exp.1 (exp_up.trans_lt (by rw [hexp', lt_div_iff₀ hR0]; rwa [lt_div_iff₀ (by norm_num), mul_comm] at hR2))
  have hL2 : L < 11.35253539877368 := Real.exp_lt_exp.1 (lt_of_lt_of_le (by rw [hexp', div_lt_iff₀ hR0]; rwa [div_lt_iff₀ (by norm_num), mul_comm] at hR1) exp_low)
  have hL0 : 0 < L := lt_trans (by norm_num) hL1
  have hyl : yl rc L = y := by rw [yl, hexp, hR]; ring
  obtain ⟨f1, f2⟩ := branch_lev (by norm_num [e1]) w1.1 k11 (lt_of_le_of_lt (add_le_add (nrm_le (t := 1) (by norm_num [a11, b11, abs_div])) le_rfl)
    (abs_c _ (by norm_num [c11, abs_div]))) hyl d1 (by rw [p1]; exact n1) n3 (by positivity) hL0 ev1
  obtain ⟨g1, g2⟩ := branch_lev (by norm_num [e2]) w2.1 k21 (lt_of_le_of_lt (add_le_add (nrm_le (t := 1) (by norm_num [a21, b21, abs_div])) le_rfl)
    (abs_c _ (by norm_num [c21, abs_div]))) hyl d2 (by rw [p2]; exact n2) n3 (by positivity) hL0 ev2
  have ei := abs_le.1 ((abs_im_le_norm x₁).trans n1)
  have val : fl e1 rc ψ₁ L = 4 * (e1.2 + x₁.im / 2 ^ 7) := by rw [fl, hyl, p1]
  refine ⟨L, ⟨hL1, hL2⟩, fl e1 rc ψ₁, fl e2 rc ψ₂, _, _, f1, g1, ?_, ?_, ?_, ?_, f2, g2⟩
  · rw [hexp]
    have s := abs_le.1 s1
    norm_num [a11, a12, b11, b12] at s
    norm_num at hR1 hR2 ⊢
    constructor <;> nlinarith
  · rw [hexp]
    have s := abs_le.1 s2
    norm_num [a21, a22, b21, b22] at s
    norm_num at hR1 hR2 ⊢
    constructor <;> nlinarith
  · rw [val, fl, hyl, p2, him]; rfl
  · rw [val]
    norm_num [e1] at ei ⊢
    constructor <;> linarith

end LevelCrossing.Loc
