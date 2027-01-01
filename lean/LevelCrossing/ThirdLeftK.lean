/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the exact system of the left end and its traces.
-/
import LevelCrossing.ThirdLeft
import LevelCrossing.ThirdRight

namespace LevelCrossing.ThirdLeftK

open Complex Filter Topology Set ComplexConjugate HalfStrip PhaseRule PhaseRule.Connection PhaseRule.LinearTest ThirdBasis ThirdSer ThirdFin ThirdKey ThirdTrace ThirdEnd ThirdMode ThirdPot
  ThirdIdent ThirdLeft ThirdRight

/-- The normal solution at the corner. -/
noncomputable def nl (z w : ℂ) : ℂ := (cL 0 * Tz 0 (3 / 2) z)⁻¹ * fl 0 (3 / 2) (-1) z w

/-- The product of the two constants. -/
noncomputable def ze (σ : ℝ) (j : ℕ) : ℂ := (cL 0 * Tz 0 (3 / 2) (-kap σ j))⁻¹ * conj (cL 0 * Tz 0 (3 / 2) (kap σ j))⁻¹

variable {σ : ℝ}

theorem Tz_ne {z : ℂ} (hz : z.im ≠ 0) : Tz 0 (3 / 2) z ≠ 0 := by
  unfold Tz
  refine mul_ne_zero (exp_ne_zero _) (div_ne_zero (Gamma_ne_zero fun n h => hz ?_) (mul_ne_zero (Gamma_ne_zero fun n h => hz ?_) (Gamma_ne_zero fun n h => hz ?_)))
  · have := congrArg im h; simpa using this
  · have h1 : z = -(2 * n) - 1 - ((3 / 2 : ℝ) : ℂ) := by push_cast at h ⊢; linear_combination 2 * h
    rw [h1]; simp
  · have h1 : z = -(2 * n) - 1 + ((3 / 2 : ℝ) : ℂ) := by push_cast at h ⊢; linear_combination 2 * h
    rw [h1]; simp

theorem ze_ne (hσ : 0 < σ) (j : ℕ) : ze σ j ≠ 0 := by
  obtain ⟨i1, i2⟩ := im_ne hσ j
  unfold ze
  refine mul_ne_zero (inv_ne_zero (mul_ne_zero (cL_ne_zero 0) (Tz_ne i2))) ?_
  rw [Ne, map_eq_zero]
  exact inv_ne_zero (mul_ne_zero (cL_ne_zero 0) (Tz_ne i1))

/-- The direction of the constant. -/
theorem ze_dir (hσ : 0 < σ) (j : ℕ) : ze σ j = (‖ze σ j‖ : ℝ) * exp ((thL σ j : ℝ) * I) := by
  obtain ⟨i1, i2⟩ := im_ne hσ j
  have a1 := Tz_ne i1
  have a2 := Tz_ne i2
  have a0 := cL_ne_zero 0
  have h : ze σ j = ((normSq (cL 0 * Tz 0 (3 / 2) (kap σ j)))⁻¹ : ℝ) * (Tz 0 (3 / 2) (kap σ j) / Tz 0 (3 / 2) (-kap σ j)) := by
    have hc : conj (cL 0 * Tz 0 (3 / 2) (kap σ j)) ≠ 0 := by rw [Ne, map_eq_zero]; exact mul_ne_zero a0 a1
    unfold ze
    rw [map_inv₀, ofReal_inv, ← mul_conj]
    field_simp
  have hp : 0 < (normSq (cL 0 * Tz 0 (3 / 2) (kap σ j)))⁻¹ := inv_pos.2 (normSq_pos.2 (mul_ne_zero a0 a1))
  have h2 : arg (ze σ j) = thL σ j := by rw [h, arg_real_mul _ hp]; rfl
  rw [← h2]; exact (norm_mul_exp_arg_mul_I _).symm

theorem nl_sol {z : ℂ} (hz : z.im ≠ 0) : IsSol ((0 : ℕ) : ℝ) ((3 : ℕ) / 2) ((-1 : ℤ) : ℝ) (0 ^ 2) (z ^ 2 / 4) (nl z) := by
  have s := sol_RH hz
  have h : LinearTest.Sol Rp (qL (0 : ℕ) (3 / 2) (-1) 0 (z ^ 2 / 4)) (nl z) := LinearTest.Sol.of_hasDerivAt isOpen_Rp
    (fun w hw => (s.hasDerivAt isOpen_Rp hw).const_mul _) fun w hw => ((s.hasDerivAt' isOpen_Rp hw).const_mul (cL 0 * Tz 0 (3 / 2) z)⁻¹).congr_deriv (by unfold nl; ring)
  refine ⟨h.1, fun w hw => (h.2 w hw).trans ?_⟩
  unfold qL; norm_num

theorem nl_sing {z : ℂ} (hz : z.im ≠ 0) : SingularAt 0 (nl z) 1 := by
  have h := (fl_sing 0 (3 / 2) (-1) hz).const_mul (cL 0 * Tz 0 (3 / 2) z)⁻¹
  rw [inv_mul_cancel₀ (mul_ne_zero (cL_ne_zero 0) (Tz_ne hz))] at h
  exact h.congr fun x => by unfold nl; ring

theorem nl_mult {z : ℂ} (hz : z.im ≠ 0) : HasMultiplier (mu (-z)) (nl z) := fun w hw => by
  unfold nl; rw [fl_mult 0 (3 / 2) (-1) hz w hw]; ring

/-- The value of the derivative by the double series. -/
theorem ky_sum (hσ : 0 < σ) (j : ℕ) {s : ℝ} (hs : Real.log 10 < s) (τ : ℝ) :
    HasSum (fun p : ℕ × ℕ => mm j p * Real.exp (-s) ^ (p.1 + p.2) * (conj (cc vL (kap σ j) p) * exp ((angle σ (thL σ) j s + mm j p * τ : ℝ) * I)).re)
      (‖ze σ j‖⁻¹ * ky (nl (-kap σ j)) (nl (kap σ j)) (s + τ * I)) := by
  obtain ⟨i1, i2⟩ := im_ne hσ j
  obtain ⟨f1, f2⟩ := far_kap σ j
  set W : ℂ := ((-s : ℝ) : ℂ) + (-τ : ℝ) * I with hW
  have hw : W ∈ Low 10 := by
    rw [low_iff (by norm_num), hW]; simp; exact hs
  have e : -W = s + τ * I := by rw [hW]; push_cast; ring
  have hR : ∀ w ∈ Low 10, -w ∈ Rp := fun w hw => by have := low_ten hw; show 0 < (-w).re; linarith
  have hdb := hasSum_conj'.2 (double sized_L σ j hw)
  have h := turn_sum (c := fun p => conj (cc vL (kap σ j) p)) (m := mm j) (w := fun p => Real.exp (-s) ^ (p.1 + p.2)) (a := σ / (2 * fr j) * s) (θ := thL σ j) (τ := τ)
    (hdb.congr_fun fun p => by
      simp only [map_mul, conj_ofReal]
      congr 2
      rw [← exp_conj]; congr 1
      simp only [map_mul, conj_ofReal, conj_I]; push_cast; ring)
  have key : ∀ {z : ℂ}, Far z → z.im ≠ 0 → nl z (s + τ * I) = (cL 0 * Tz 0 (3 / 2) z)⁻¹ * sol vL z W ∧
      deriv (nl z) (s + τ * I) = -((cL 0 * Tz 0 (3 / 2) z)⁻¹ * sol' vL z W) := fun {z} hf hz => by
    have a1 := fl_eq hf hz hw
    have a2 := deriv_eqOn isOpen_Low (fl_eq hf hz) hw
    rw [(refl_sol (sol_RH hz) isOpen_Rp isOpen_Low hR).2 W hw, (hasDerivAt_sol sized_L hf hw).deriv] at a2
    simp only at a1
    rw [e] at a1 a2
    refine ⟨by unfold nl; rw [a1], ?_⟩
    have : deriv (nl z) (s + τ * I) = (cL 0 * Tz 0 (3 / 2) z)⁻¹ * deriv (fl 0 (3 / 2) (-1) z) (s + τ * I) := deriv_const_mul_field _
    rw [this, ← a2]; ring
  obtain ⟨k1, k1'⟩ := key f1 i1
  obtain ⟨k2, k2'⟩ := key f2 i2
  have hE : ky (nl (-kap σ j)) (nl (kap σ j)) (s + τ * I) = (ze σ j * conj (sol' vL (kap σ j) W * conj (sol vL (-kap σ j) W) - sol vL (kap σ j) W * conj (sol' vL (-kap σ j) W))).re := by
    unfold ky ze
    rw [k1, k1', k2, k2']
    congr 1
    simp only [map_mul, map_sub, map_neg, conj_conj]
    ring
  have hn : ‖ze σ j‖ ≠ 0 := norm_ne_zero_iff.2 (ze_ne hσ j)
  have ha : angle σ (thL σ) j s = σ / (2 * fr j) * s + thL σ j := rfl
  rw [hE, ha]
  nth_rw 2 [ze_dir hσ j]
  rw [mul_assoc, re_ofReal_mul, inv_mul_cancel_left₀ hn]
  exact h

theorem left_piece : LeftPiece := by
  intro L σ ⟨hL, h1, _⟩
  have hσ : 0 < σ := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (show 0 ≤ L by linarith)
    linarith
  have ex : ∀ j : ℕ, ∃ N : ℝ × ((ℂ → ℂ) × (ℂ → ℂ)), N.1 = -‖ze σ j‖⁻¹ ∧
      Mode potL σ (fun p => N.1 * od (kk N.2.1 N.2.2) p) (fun p => N.1 * ev (kk N.2.1 N.2.2) p) (fun p => N.1 * od (kx N.2.1 N.2.2) p) (fun p => N.1 * ev (kx N.2.1 N.2.2) p)
        (fun p => N.1 * ((-ky N.2.1 N.2.2 (dn p) - ky N.2.1 N.2.2 (up p)) / 2)) (fun p => N.1 * ((ky N.2.1 N.2.2 (up p) - ky N.2.1 N.2.2 (dn p)) / 2)) ∧
      LeftEnd (fun p => N.1 * od (kk N.2.1 N.2.2) p) (fun p => N.1 * ev (kk N.2.1 N.2.2) p) ∧
      ∀ w ∈ Rp, ky N.2.1 N.2.2 w = ky (nl (-kap σ j)) (nl (kap σ j)) w := fun j => by
    obtain ⟨i1, i2⟩ := im_ne hσ j
    have hp := kap_im_pos hσ j
    have hκ : (Real.pi * I * (((2 * j + 1 : ℕ) : ℂ) / 2 + (kap σ j).im * I) : ℂ) = Real.pi * I * kap σ j := by
      have : kap σ j = fr j + ((kap σ j).im : ℝ) * I := by rw [kap_im]; rfl
      nth_rw 2 [this]
      unfold fr; push_cast; ring
    obtain ⟨F, G, e, sF, sG, eF, eG, he, zF, tu, mk, b0, b1⟩ := ThirdCorner.corners (m := 0) (dn := 3) (lam := -1) (by norm_num) (c := 0) (R := 2 * j + 1) (by omega) hp
      (E := kap σ j ^ 2 / 4) (f := nl (-kap σ j)) (g := nl (kap σ j)) (by have := nl_sol i2; rwa [neg_sq] at this) (nl_sol i1)
      (by have := nl_mult i2; rw [neg_neg] at this; rw [hκ]; exact this) (by have := nl_mult i1; rw [hκ, ← mul_neg]; exact this) (nl_sing i2) (nl_sing i1)
    have hE : 4 * (kap σ j ^ 2 / 4).im = σ := by rw [sq_kap]; ring
    have he1 : e = -1 := he (by decide)
    have hc : potL = potential ((0 : ℕ) : ℝ) ((3 : ℕ) / 2) ((-1 : ℤ) : ℝ) 0 := rfl
    have v1 : ∀ p ∈ Dm, (coeff ((0 : ℕ) : ℝ) ((3 : ℕ) / 2) ((-1 : ℤ) : ℝ) (0 ^ 2) (up p) + kap σ j ^ 2 / 4).im = potL p / 4 + σ / 4 := fun p hp' => by
      rw [hc, potential_eq (p := p) (up_dn_mem hp'.1 hp'.2.1 hp'.2.2).1, add_im, sq_kap]; simp only [up]; ring
    have v2 : ∀ p ∈ Dm, (coeff ((0 : ℕ) : ℝ) ((3 : ℕ) / 2) ((-1 : ℤ) : ℝ) (0 ^ 2) (dn p) + kap σ j ^ 2 / 4).im = -potL p / 4 + σ / 4 := fun p hp' => by
      have e2 : dn p = (((p.1, -p.2) : ℝ × ℝ).1 : ℂ) + (((p.1, -p.2) : ℝ × ℝ).2 : ℂ) * I := by simp only [dn]; push_cast; ring
      have h3 : potL (p.1, -p.2) = -potL p := by
        simp only [potL, potential, Real.sin_neg, Real.cos_neg]; ring
      rw [← h3]; unfold potL
      rw [potential_eq (p := (p.1, -p.2)) (e2 ▸ (up_dn_mem hp'.1 hp'.2.1 hp'.2.2).2), add_im, sq_kap, ← e2]; ring
    refine ⟨(-‖ze σ j‖⁻¹, (F, G)), rfl, mode_of_kk sF sG v1 v2 (fun s hs => ?_) _, ThirdKey.LeftEnd.scale (left_of_kk zF tu b0 b1) _, fun w hw => ?_⟩
    · have h2 := mk (dn (s, Real.pi)) (show 0 < (dn (s, Real.pi)).re by simpa [dn] using hs)
      rw [he1, show dn (s, Real.pi) + 2 * Real.pi * I = up (s, Real.pi) by simp only [up, dn]; ring] at h2
      rw [h2]; ring
    · unfold ky
      simp only
      rw [eF hw, eG hw, deriv_eqOn isOpen_Rp eF hw, deriv_eqOn isOpen_Rp eG hw]
  choose N hN hM hLe hK using ex
  refine ⟨_, _, _, _, _, _, hM, hLe, fun s hs => ?_⟩
  have hs2 : jun L - 1 / 100 < s := hs.1
  unfold jun at hs2
  have he5 : (148 : ℝ) ≤ Real.exp 1 ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5)
  have he5' : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
  have hX : Real.exp (-s) ≤ 0.009 := by
    have h3 : Real.exp (-s) ≤ Real.exp (-5) := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_neg 5, he5'] at h3
    have h6 := inv_anti₀ (by norm_num) he5
    linarith [show (148 : ℝ)⁻¹ ≤ 0.009 by norm_num]
  have hlog : Real.log 10 < s := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have : Real.exp 5 ≤ Real.exp s := Real.exp_le_exp.2 (by linarith)
    rw [he5'] at this; linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨r1, r2⟩ := syn_pair (K := 10) (X := Real.exp (-s)) (by norm_num) (Real.exp_pos _).le (by linarith) (Θ := fun j => angle σ (thL σ) j s)
    (c := fun j p => conj (cc vL (kap σ j) p)) (fun j => by rw [cc_zero, map_one]) (fun j p hp => by rw [norm_conj]; exact cc_bound sized_L σ j hp)
    (Z := fun j τ => ‖ze σ j‖⁻¹ * ky (nl (-kap σ j)) (nl (kap σ j)) (s + τ * I)) fun j τ => ky_sum hσ j hlog τ
  have e : ∀ t : ℝ, dn (s, t) = s + (-t : ℝ) * I := fun t => by simp only [dn]; push_cast; ring
  have m1 : ∀ t : ℝ, up (s, t) ∈ Rp := fun t => show 0 < (up (s, t)).re by simpa [up] using hs0
  have m2 : ∀ t : ℝ, dn (s, t) ∈ Rp := fun t => show 0 < (dn (s, t)).re by simpa [dn] using hs0
  constructor
  · convert r1 using 3 with j t
    rw [hK j _ (m1 t), hK j _ (m2 t), hN, e]; simp only [up]; ring
  · convert r2 using 3 with j t
    rw [hK j _ (m1 t), hK j _ (m2 t), hN, e]; simp only [up]; ring

end LevelCrossing.ThirdLeftK
