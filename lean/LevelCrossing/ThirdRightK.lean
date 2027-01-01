/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the exact system of the right end and its traces.
-/
import LevelCrossing.ThirdRight

namespace LevelCrossing.ThirdRightK

open Complex Filter Topology Set ComplexConjugate PhaseRule PhaseRule.Connection PhaseRule.LinearTest ThirdBasis ThirdSer ThirdFin ThirdKey ThirdTrace ThirdEnd ThirdMode ThirdPot
  ThirdIdent ThirdRight

/-- The angle of the rotation. -/
noncomputable def th (σ : ℝ) (j : ℕ) : ℝ := arg (gz (-1 / 2) (-kap σ j) / gz (-1 / 2) (kap σ j))

/-- The first solution. -/
noncomputable def fR (L σ : ℝ) (j : ℕ) (w : ℂ) : ℂ := exp ((th σ j : ℝ) * I) * ks (-1 / 2) (kap σ j) (w - L)

/-- The second solution. -/
noncomputable def gR (L σ : ℝ) (j : ℕ) (w : ℂ) : ℂ := 1 * ks (-1 / 2) (-kap σ j) (w - L)

/-- The coefficient. -/
noncomputable def cfR (L σ : ℝ) (j : ℕ) (w : ℂ) : ℂ := ThirdInf.cR (-1) 1 (w - L) + kap σ j ^ 2 / 4

variable {L σ : ℝ}

theorem base (hσ : 0 < σ) (j : ℕ) : Sol univ (fun w => ThirdInf.cR (-1) 1 w + kap σ j ^ 2 / 4) (ks (-1 / 2) (kap σ j)) ∧
    Sol univ (fun w => ThirdInf.cR (-1) 1 w + kap σ j ^ 2 / 4) (ks (-1 / 2) (-kap σ j)) :=
  ⟨ks_sol (im_ne hσ j).1 _ isOpen_univ, (ks_sol (im_ne hσ j).2 _ isOpen_univ).congr_coeff fun w _ => by rw [neg_sq]⟩

theorem im_cfR (p : ℝ × ℝ) (j : ℕ) : (cfR L σ j (up p)).im = potR L p / 4 + σ / 4 ∧ (cfR L σ j (dn p)).im = -potR L p / 4 + σ / 4 := by
  have h1 : (up p - L : ℂ).re = p.1 - L ∧ (up p - L : ℂ).im = p.2 := by constructor <;> simp [up]
  have h2 : (dn p - L : ℂ).re = p.1 - L ∧ (dn p - L : ℂ).im = -p.2 := by constructor <;> simp [dn]
  unfold cfR potR
  constructor
  · rw [add_im, sq_kap, im_R, h1.1, h1.2]; ring
  · rw [add_im, sq_kap, im_R, h2.1, h2.2, Real.sin_neg, Real.cos_neg]; ring

theorem free (j : ℕ) (s : ℝ) : kk (fR L σ j) (gR L σ j) (up (s, Real.pi)) = -kk (fR L σ j) (gR L σ j) (dn (s, Real.pi)) := by
  have e : (up (s, Real.pi) - L : ℂ) = (dn (s, Real.pi) - L) + 2 * Real.pi * I := by simp only [up, dn]; ring
  unfold kk fR gR
  rw [e, ks_period, ks_period]
  generalize ks (-1 / 2) (kap σ j) (dn (s, Real.pi) - L) = a
  generalize ks (-1 / 2) (-kap σ j) (dn (s, Real.pi) - L) = b
  have h := mult_conj σ j
  rw [← neg_im]
  congr 1
  simp only [map_mul, map_one]
  linear_combination (exp ((th σ j : ℝ) * I) * a * conj b) * h

theorem decay (hσ : 0 < σ) (j : ℕ) : ∃ C X, ∀ w : ℂ, X ≤ w.re → |w.im| ≤ Real.pi → |kk (fR L σ j) (gR L σ j) w| ≤ C * Real.exp (-w.re) := by
  obtain ⟨b1, b2⟩ := base hσ j
  obtain ⟨i1, i2⟩ := im_ne hσ j
  have hp := kap_im_pos hσ j
  have hpi := Real.pi_pos
  set C₀ := exp ((th σ j : ℝ) * I) with hC₀
  have P : ThirdInfK.PairR (-1) 1 (kap σ j ^ 2 / 4) (exp (Real.pi * I * kap σ j)) (exp (Real.pi * I * -kap σ j)) (fun w => C₀ * ks (-1 / 2) (kap σ j) w) (ks (-1 / 2) (-kap σ j)) := by
    obtain ⟨s1, s2⟩ := shift_sol b1 C₀ 0 Rp isOpen_Rp
    simp only [sub_zero] at s1 s2
    refine ⟨s1, b2.mono (subset_univ _), fun w _ => ?_, fun w _ => ks_period _ w, fun w _ => ?_⟩
    · rw [ks_period]; ring
    · have : wr (fun w => C₀ * ks (-1 / 2) (kap σ j) w) (ks (-1 / 2) (-kap σ j)) w = C₀ * wr (ks (-1 / 2) (kap σ j)) (ks (-1 / 2) (-kap σ j)) w := by
        unfold wr; rw [s2]; ring
      rw [this]; exact mul_ne_zero (exp_ne_zero _) (wr_ne hσ j w)
  have hκ : kap σ j = fr j + ((kap σ j).im : ℝ) * I := by rw [kap_im]; rfl
  set p := (kap σ j).im with hpdef
  have g1 := ks_grows (-1) i1
  have g2 := ks_grows (-1) i2
  have g1' : GrowsLike (-1) 1 (fun w => C₀ * ks (-1 / 2) (kap σ j) w) (C₀ * gz (-1 / 2) (kap σ j)) := by
    unfold GrowsLike at g1 ⊢
    exact (g1.const_mul C₀).congr fun x => by ring
  obtain ⟨C, X, h⟩ := ThirdInfK.at_infinity P one_pos (ω := exp (Real.pi * I * fr j)) (s := Real.exp (-(Real.pi * p))) (e := -1) (r := (-1) ^ (j + 1)) (exp_ne_zero _)
    (by
      rw [ofReal_exp, ← exp_add]; congr 1
      rw [hκ]; push_cast
      linear_combination (Real.pi * p : ℂ) * I_sq)
    (by
      rw [eq_div_iff (by exact_mod_cast (Real.exp_pos _).ne'), ofReal_exp, ← exp_add]
      have h1 : (Real.pi * I * -kap σ j + ((-(Real.pi * p) : ℝ) : ℂ) : ℂ) = Real.pi * I * fr j + (Real.pi * I) + ((-(j : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
        rw [hκ]; unfold fr; push_cast
        linear_combination -(Real.pi * p : ℂ) * I_sq
      rw [h1, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_add, exp_pi_mul_I]; push_cast; ring)
    (Real.exp_pos _).ne'
    (by
      rw [← Real.exp_nat_mul]
      intro h1
      have h2 := (Real.exp_eq_one_iff _).1 h1
      have h3 : Real.pi * p = 0 := by push_cast at h2; linarith
      exact (mul_pos hpi hp).ne' h3)
    (by norm_num) (by rw [← pow_mul, mul_comm, pow_mul]; norm_num)
    (by
      rw [← exp_add]
      have h1 : (Real.pi * I * (((-1 : ℝ) : ℂ) / 2 + 1) + Real.pi * I * fr j : ℂ) = ((j + 1 : ℕ) : ℂ) * (Real.pi * I) := by unfold fr; push_cast; ring
      rw [h1, exp_nat_mul, exp_pi_mul_I]; push_cast; rfl)
    (rot (gz_ne i1) (gz_ne i2)) g1' g2
  refine ⟨C * Real.exp L, X + L, fun w hw hw2 => ?_⟩
  have h1 := h (w - L) (by rw [sub_re, ofReal_re]; linarith) (by rw [sub_im, ofReal_im, sub_zero]; exact hw2)
  rw [sub_re, ofReal_re, show -(w.re - L) = L + -w.re by ring, Real.exp_add, ← mul_assoc] at h1
  unfold kk fR gR
  rw [one_mul]
  exact h1

/-- The value of the derivative by the double series. -/
theorem ky_sum (hσ : 0 < σ) (j : ℕ) {s : ℝ} (hs : s < L) (τ : ℝ) :
    HasSum (fun p : ℕ × ℕ => mm j p * Real.exp (s - L) ^ (p.1 + p.2) * (cc vR (kap σ j) p * exp ((angle σ (thR L σ) j s + mm j p * τ : ℝ) * I)).re)
      (ky (fR L σ j) (gR L σ j) (s + τ * I)) := by
  obtain ⟨i1, i2⟩ := im_ne hσ j
  obtain ⟨f1, f2⟩ := far_kap σ j
  obtain ⟨b1, b2⟩ := base hσ j
  have hw : (((s - L : ℝ) : ℂ) + τ * I) ∈ Low 1 := by
    rw [low_iff one_pos]; simp; exact hs
  have e : (s + τ * I - L : ℂ) = ((s - L : ℝ) : ℂ) + τ * I := by push_cast; ring
  have h := turn_sum (θ := th σ j) (double sized_R σ j hw)
  have d1 := deriv_eqOn isOpen_Low (ks_eq f1 i1) hw
  have d2 := deriv_eqOn isOpen_Low (ks_eq f2 i2) hw
  rw [(hasDerivAt_sol sized_R f1 hw).deriv] at d1
  rw [(hasDerivAt_sol sized_R f2 hw).deriv] at d2
  have a1 := (shift_sol b1 (exp ((th σ j : ℝ) * I)) L univ isOpen_univ).2 (s + τ * I)
  have a2 := (shift_sol b2 1 L univ isOpen_univ).2 (s + τ * I)
  have hE : ky (fR L σ j) (gR L σ j) (s + τ * I) = (exp ((th σ j : ℝ) * I) *
      (sol' vR (kap σ j) (((s - L : ℝ) : ℂ) + τ * I) * conj (sol vR (-kap σ j) (((s - L : ℝ) : ℂ) + τ * I)) -
        sol vR (kap σ j) (((s - L : ℝ) : ℂ) + τ * I) * conj (sol' vR (-kap σ j) (((s - L : ℝ) : ℂ) + τ * I)))).re := by
    show (deriv (fun w => exp ((th σ j : ℝ) * I) * ks (-1 / 2) (kap σ j) (w - L)) (s + τ * I) * conj (gR L σ j (s + τ * I)) -
      fR L σ j (s + τ * I) * conj (deriv (fun w => 1 * ks (-1 / 2) (-kap σ j) (w - L)) (s + τ * I))).re = _
    rw [a1, a2]
    unfold fR gR
    rw [e, d1, d2, ks_eq f1 i1 hw, ks_eq f2 i2 hw, one_mul, one_mul]
    congr 1; ring
  rw [hE]
  have ha : angle σ (thR L σ) j s = σ / (2 * fr j) * (s - L) + th σ j := by unfold angle thR th; ring
  rw [ha]
  exact h

theorem right_piece : RightPiece := by
  intro L σ ⟨hL, h1, _⟩
  have hσ : 0 < σ := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (show 0 ≤ L by linarith)
    linarith
  have sf := fun j => (shift_sol (base hσ j).1 (exp ((th σ j : ℝ) * I)) L Om isOpen_Om).1
  have sg := fun j => (shift_sol (base hσ j).2 1 L Om isOpen_Om).1
  refine ⟨_, _, _, _, _, _, fun j => mode_of_kk (U := potR L) (σ := σ) (sf j) (sg j) (fun p _ => (im_cfR p j).1) (fun p _ => (im_cfR p j).2) (fun s _ => free j s) (-1),
    fun j => right_of_kk (decay hσ j) (-1), fun s hs => ?_⟩
  have hs2 : s < jun L + 1 / 100 := hs.2
  unfold jun at hs2
  have hX : Real.exp (s - L) ≤ 0.09 := by
    have h3 : Real.exp (s - L) ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-3) = (Real.exp 1 ^ 3)⁻¹ := by rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num
    have h5 : (12 : ℝ) ≤ Real.exp 1 ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3)
    have h6 := inv_anti₀ (by norm_num) h5
    rw [h4] at h3
    linarith [show (12 : ℝ)⁻¹ ≤ 0.09 by norm_num]
  obtain ⟨r1, r2⟩ := syn_pair (K := 1) (X := Real.exp (s - L)) (by norm_num) (Real.exp_pos _).le (by linarith) (Θ := fun j => angle σ (thR L σ) j s)
    (c := fun j => cc vR (kap σ j)) (fun j => cc_zero _ _) (fun j p hp => cc_bound sized_R σ j hp)
    (Z := fun j τ => ky (fR L σ j) (gR L σ j) (s + τ * I)) fun j τ => ky_sum hσ j (by linarith) τ
  have e : ∀ t : ℝ, dn (s, t) = s + (-t : ℝ) * I := fun t => by simp only [dn]; push_cast; ring
  constructor
  · convert r1 using 3 with j t
    show -1 * ((-ky (fR L σ j) (gR L σ j) (dn (s, t)) - ky (fR L σ j) (gR L σ j) (up (s, t))) / 2) - _ = _
    rw [e]; simp only [up]; ring
  · convert r2 using 3 with j t
    show -1 * ((ky (fR L σ j) (gR L σ j) (up (s, t)) - ky (fR L σ j) (gR L σ j) (dn (s, t))) / 2) - _ = _
    rw [e]; simp only [up]; ring

end LevelCrossing.ThirdRightK
