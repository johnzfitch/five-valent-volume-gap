/-
The product of the two reflection coefficients is `W_J² Q(r + ip) / Q(r - ip)`: the signs from the reflection formula of the Gamma function cancel. With the
phase of `Q` this is the phase rule.
-/
import TwoReflections.Right
import TwoReflections.Defs
import TwoReflections.Prediction
import PhaseRule.RuleQ

namespace TwoReflections.GlueId

open Complex PhaseRule

/-- `sin (π (b - w) / 2) = (-1)^(b+1) sin (π (b + w) / 2)` for an integer `b`. -/
lemma sin_flip (b : ℤ) (w : ℂ) : sin (Real.pi * (b - w) / 2) = -((-1 : ℂ) ^ b * sin (Real.pi * (b + w) / 2)) := by
  have h : (Real.pi : ℂ) * (b - w) / 2 = b * Real.pi - Real.pi * (b + w) / 2 := by ring
  have hc : cos ((b : ℂ) * Real.pi) = (-1) ^ b := by
    have := congrArg ofReal (Real.cos_int_mul_pi b)
    push_cast at this
    exact this
  rw [h, sin_sub, sin_int_mul_pi, hc]
  ring

lemma im_ne {a p : ℝ} (hp : 0 < p) (n : ℕ) : (a : ℂ) + p * I ≠ -n := fun h => by
  have := congrArg im h
  simp at this
  exact hp.ne' this

lemma im_ne' {a p : ℝ} (hp : 0 < p) (n : ℕ) : (a : ℂ) - p * I ≠ -n := fun h => by
  have := congrArg im h
  simp at this
  exact hp.ne' this

lemma gne {a p : ℝ} (hp : 0 < p) : Gamma (a + p * I) ≠ 0 := Gamma_ne_zero (im_ne hp)
lemma gne' {a p : ℝ} (hp : 0 < p) : Gamma (a - p * I) ≠ 0 := Gamma_ne_zero (im_ne' hp)

lemma sin_ne {z : ℂ} (h : z.im ≠ 0) : sin (Real.pi * z) ≠ 0 := by
  rw [Ne, sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  have h1 : z = k := mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) (hk.trans (mul_comm _ _))
  exact h (by rw [h1]; simp)

/-- `H_{-a} = (-1)^a H_a` for an integer `a`. -/
lemma gammaH_neg (a : ℤ) {p : ℝ} (hp : 0 < p) : Left.gammaH (-(a : ℝ)) p = (-1) ^ a * Left.gammaH a p := by
  have e1 : (1 + ((-(a : ℝ) : ℝ) : ℂ) + p * I) / 2 = (((1 - a) / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have e2 : (1 + ((-(a : ℝ) : ℝ) : ℂ) - p * I) / 2 = (((1 - a) / 2 : ℝ) : ℂ) - ((p / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have e3 : (1 + ((a : ℝ) : ℂ) + p * I) / 2 = 1 - ((((1 - a) / 2 : ℝ) : ℂ) - ((p / 2 : ℝ) : ℂ) * I) := by push_cast; ring
  have e4 : (1 + ((a : ℝ) : ℂ) - p * I) / 2 = 1 - ((((1 - a) / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ) * I) := by push_cast; ring
  have hp2 : 0 < p / 2 := half_pos hp
  have h1 := Gamma_mul_Gamma_one_sub ((((1 - a) / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ) * I)
  have h2 := Gamma_mul_Gamma_one_sub ((((1 - a) / 2 : ℝ) : ℂ) - ((p / 2 : ℝ) : ℂ) * I)
  have hs1 : sin (Real.pi * ((((1 - a) / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ) * I)) ≠ 0 := sin_ne (by simpa using hp.ne')
  have h5 : sin (Real.pi * ((((1 - a) / 2 : ℝ) : ℂ) - ((p / 2 : ℝ) : ℂ) * I)) =
      (-1) ^ a * sin (Real.pi * ((((1 - a) / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ) * I)) := by
    have h := sin_flip (1 - a) (p * I)
    have e5 : (Real.pi : ℂ) * (((1 - a : ℤ) : ℂ) - p * I) / 2 = Real.pi * ((((1 - a) / 2 : ℝ) : ℂ) - ((p / 2 : ℝ) : ℂ) * I) := by push_cast; ring
    have e6 : (Real.pi : ℂ) * (((1 - a : ℤ) : ℂ) + p * I) / 2 = Real.pi * ((((1 - a) / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ) * I) := by push_cast; ring
    rw [e5, e6] at h
    rw [h, zpow_sub₀ (by norm_num), zpow_one]
    rcases Int.even_or_odd a with ha | ha
    · rw [ha.neg_one_zpow]; ring
    · rw [ha.neg_one_zpow]; ring
  have h6 : ((-1 : ℂ) ^ a) * (-1) ^ a = 1 := by rw [← mul_zpow]; simp
  have h6' : ((-1 : ℂ) ^ a) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [Left.gammaH, Left.gammaH, e1, e2, e3, e4]
  set z := (((1 - a) / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ) * I with hz
  set z' := (((1 - a) / 2 : ℝ) : ℂ) - ((p / 2 : ℝ) : ℂ) * I with hz'
  have g1 : Gamma z ≠ 0 := gne hp2
  have g2 : Gamma z' ≠ 0 := gne' hp2
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have g3 : Gamma (1 - z) = Real.pi / sin (Real.pi * z) / Gamma z := by rw [← h1]; field_simp
  have g4 : Gamma (1 - z') = Real.pi / sin (Real.pi * z') / Gamma z' := by rw [← h2]; field_simp
  rw [g3, g4, h5]
  field_simp

/-- `(Γ(1 - r + ip) / Γ(1 - r - ip))² = (Γ(r + ip) / Γ(r - ip))²` if `2r` is an integer. -/
lemma gamma_sq (R : ℕ) {p : ℝ} (hp : 0 < p) :
    (Gamma (1 - (R / 2 : ℝ) + p * I) / Gamma (1 - (R / 2 : ℝ) - p * I)) ^ 2 = (Gamma ((R / 2 : ℝ) + p * I) / Gamma ((R / 2 : ℝ) - p * I)) ^ 2 := by
  have h1 := Gamma_mul_Gamma_one_sub (((R / 2 : ℝ) : ℂ) + p * I)
  have h2 := Gamma_mul_Gamma_one_sub (((R / 2 : ℝ) : ℂ) - p * I)
  have hs1 : sin (Real.pi * (((R / 2 : ℝ) : ℂ) + p * I)) ≠ 0 := sin_ne (by simpa using hp.ne')
  have h5 : sin (Real.pi * (((R / 2 : ℝ) : ℂ) - p * I)) = -((-1) ^ (R : ℤ) * sin (Real.pi * (((R / 2 : ℝ) : ℂ) + p * I))) := by
    have h := sin_flip R (2 * p * I)
    have e5 : (Real.pi : ℂ) * (((R : ℤ) : ℂ) - 2 * p * I) / 2 = Real.pi * (((R / 2 : ℝ) : ℂ) - p * I) := by push_cast; ring
    have e6 : (Real.pi : ℂ) * (((R : ℤ) : ℂ) + 2 * p * I) / 2 = Real.pi * (((R / 2 : ℝ) : ℂ) + p * I) := by push_cast; ring
    rwa [e5, e6] at h
  have h6 : ((-1 : ℂ) ^ (R : ℤ)) ^ 2 = 1 := by rw [sq, ← mul_zpow]; simp
  have h6' : ((-1 : ℂ) ^ (R : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have e3 : 1 - ((R / 2 : ℝ) : ℂ) + p * I = 1 - (((R / 2 : ℝ) : ℂ) - p * I) := by ring
  have e4 : 1 - ((R / 2 : ℝ) : ℂ) - p * I = 1 - (((R / 2 : ℝ) : ℂ) + p * I) := by ring
  rw [e3, e4]
  set z := ((R / 2 : ℝ) : ℂ) + p * I with hz
  set z' := ((R / 2 : ℝ) : ℂ) - p * I with hz'
  have g1 : Gamma z ≠ 0 := gne hp
  have g2 : Gamma z' ≠ 0 := gne' hp
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have g3 : Gamma (1 - z) = Real.pi / sin (Real.pi * z) / Gamma z := by rw [← h1]; field_simp
  have g4 : Gamma (1 - z') = Real.pi / sin (Real.pi * z') / Gamma z' := by rw [← h2]; field_simp
  rw [g3, g4, h5]
  field_simp
  rw [h6]

lemma alg {E G₁ G₂ D₁ D₂ ρ : ℂ} (h1 : G₁ ≠ 0) (h2 : G₂ ≠ 0) (h : D₁ / G₁ + D₂ / G₂ = 2 * ρ) :
    0 = E * (2 * I * ρ) * (G₂ / G₁) + E * ((D₂ * -I * G₁ - G₂ * (D₁ * I)) / G₁ ^ 2) := by
  have h3 : 2 * I * ρ = I * (D₁ / G₁ + D₂ / G₂) := by rw [h]; ring
  rw [h3]
  field_simp
  ring

/-- `e^{2i arg Γ(J + 1 + ip)} = Γ(J + 1 + ip) / Γ(J + 1 - ip)`. -/
lemma exp_gammaPhase {J : ℝ} (hJ : 0 ≤ J) (p : ℝ) :
    exp (2 * I * (gammaPhase J p : ℝ)) = Gamma (J + 1 + p * I) / Gamma (J + 1 - p * I) := by
  have hre : ∀ (x : ℝ) (s : ℂ), s.re = 0 → ∀ n : ℕ, (J : ℂ) + 1 + s ≠ -n := fun x s hs n h => by
    have := congrArg re h
    simp [hs] at this
    have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hd : ∀ x : ℝ, HasDerivAt (fun p => gammaPhase J p) (logDeriv Gamma (J + 1 + x * I)).re x := fun x => by
    have hc := Prediction.continuous_rate hJ
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have n1 : ∀ x : ℝ, Gamma ((J : ℂ) + 1 + x * I) ≠ 0 := fun x => Gamma_ne_zero (hre x _ (by simp))
  have n2 : ∀ x : ℝ, Gamma ((J : ℂ) + 1 - x * I) ≠ 0 := fun x => by
    rw [sub_eq_add_neg]
    exact Gamma_ne_zero (hre x _ (by simp))
  have g1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Gamma ((J : ℂ) + 1 + x * I)) (deriv Gamma ((J : ℂ) + 1 + x * I) * I) x := fun x => by
    have h := (differentiableAt_Gamma _ (hre x (x * I) (by simp))).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (J : ℂ) + 1 + x * I) I x := by
      simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const I).const_add ((J : ℂ) + 1)
    exact h.comp x h2
  have g2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Gamma ((J : ℂ) + 1 - x * I)) (deriv Gamma ((J : ℂ) + 1 - x * I) * (-I)) x := fun x => by
    have h := (differentiableAt_Gamma ((J : ℂ) + 1 - x * I) (by rw [sub_eq_add_neg]; exact hre x _ (by simp))).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (J : ℂ) + 1 - x * I) (-I) x := by
      simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const I).const_sub ((J : ℂ) + 1)
    exact h.comp x h2
  have hconj : ∀ x : ℝ, logDeriv Gamma ((J : ℂ) + 1 + x * I) + logDeriv Gamma ((J : ℂ) + 1 - x * I) = 2 * ((logDeriv Gamma ((J : ℂ) + 1 + x * I)).re : ℂ) := fun x => by
    have h : (J : ℂ) + 1 - x * I = (starRingEnd ℂ) ((J : ℂ) + 1 + x * I) := by simp [sub_eq_add_neg]
    have h3 : logDeriv Gamma ((starRingEnd ℂ) ((J : ℂ) + 1 + x * I)) = (starRingEnd ℂ) (logDeriv Gamma ((J : ℂ) + 1 + x * I)) := by
      exact PhaseAux.digamma_conj _
    rw [h, h3, add_conj]
    push_cast
    ring
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => exp (2 * I * (gammaPhase J x : ℝ)) * (Gamma ((J : ℂ) + 1 - x * I) / Gamma ((J : ℂ) + 1 + x * I))) 0 x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => exp (2 * I * (gammaPhase J x : ℝ))) _ x := ((hd x).ofReal_comp.const_mul (2 * I)).cexp
    convert h1.mul ((g2 x).div (g1 x) (n1 x)) using 1
    have h4 := hconj x
    rw [logDeriv_apply, logDeriv_apply] at h4
    exact alg (n1 x) (n2 x) h4
  have hc := is_const_of_deriv_eq_zero (fun x => (hv x).differentiableAt) (fun x => (hv x).deriv) p 0
  have h0 : gammaPhase J 0 = 0 := by simp [gammaPhase]
  simp only [h0] at hc
  have m1 := n1 p
  have m2 := n2 p
  have m0 := n1 0
  simp at m0 hc
  rw [div_self m0] at hc
  rw [eq_div_iff m2]
  have h7 : exp (2 * I * (gammaPhase J p : ℝ)) * Gamma ((J : ℂ) + 1 - p * I) / Gamma ((J : ℂ) + 1 + p * I) = 1 := by rw [mul_div_assoc]; exact hc
  rwa [div_eq_one_iff_eq m1] at h7

/-- One difference `d` in the quotient `Q(r + ip) / Q(r - ip)`. -/
lemma gammaH_pair (d r p : ℝ) : Left.gammaH (d + r) p = Gamma ((1 + d + (r + p * I)) / 2) / Gamma ((1 + d + (r - p * I)) / 2) ∧
    Left.gammaH (d - r) p = Gamma ((1 + d + -(r - p * I)) / 2) / Gamma ((1 + d + -(r + p * I)) / 2) := by
  constructor <;> rw [Left.gammaH] <;> congr 2 <;> push_cast <;> ring

/-- `Q(r + ip) / Q(r - ip) = V_r² / ∏ H_{d + r} H_{d - r}`. -/
lemma quot_formula (D : Fin 3 → ℝ) (R : ℕ) {p : ℝ} (hp : 0 < p) : Rule.quot D (R / 2) p =
    (Gamma ((R / 2 : ℝ) + p * I) * Gamma (1 + (R / 2 : ℝ) + p * I) / (Gamma ((R / 2 : ℝ) - p * I) * Gamma (1 + (R / 2 : ℝ) - p * I))) ^ 2 /
      ((Left.gammaH (D 0 + R / 2) p * Left.gammaH (D 0 - R / 2) p) * (Left.gammaH (D 1 + R / 2) p * Left.gammaH (D 1 - R / 2) p) *
        (Left.gammaH (D 2 + R / 2) p * Left.gammaH (D 2 - R / 2) p)) := by
  have hsq := gamma_sq R hp
  have e1 : 1 + -(((R / 2 : ℝ) : ℂ) + p * I) = 1 - ((R / 2 : ℝ) : ℂ) - p * I := by ring
  have e2 : 1 + -(((R / 2 : ℝ) : ℂ) - p * I) = 1 - ((R / 2 : ℝ) : ℂ) + p * I := by ring
  have e3 : 1 + (((R / 2 : ℝ) : ℂ) + p * I) = 1 + ((R / 2 : ℝ) : ℂ) + p * I := by ring
  have e4 : 1 + (((R / 2 : ℝ) : ℂ) - p * I) = 1 + ((R / 2 : ℝ) : ℂ) - p * I := by ring
  have hh : ∀ (d s : ℝ) (q : ℝ), q ≠ 0 → Gamma ((1 + d + (s + q * I)) / 2) ≠ 0 := fun d s q hq => by
    refine Gamma_ne_zero fun n h => ?_
    have := congrArg im h
    simp at this
    exact hq this
  have k1 : ∀ d : ℝ, Gamma ((1 + d + (((R / 2 : ℝ) : ℂ) + p * I)) / 2) ≠ 0 := fun d => hh d _ p hp.ne'
  have k2 : ∀ d : ℝ, Gamma ((1 + d + (((R / 2 : ℝ) : ℂ) - p * I)) / 2) ≠ 0 := fun d => by
    have := hh d (R / 2) (-p) (neg_ne_zero.2 hp.ne')
    rwa [show ((-p : ℝ) : ℂ) * I = -(p * I) by push_cast; ring, ← sub_eq_add_neg] at this
  have k3 : ∀ d : ℝ, Gamma ((1 + d + -(((R / 2 : ℝ) : ℂ) + p * I)) / 2) ≠ 0 := fun d => by
    have := hh d (-(R / 2)) (-p) (neg_ne_zero.2 hp.ne')
    rwa [show ((-(R / 2 : ℝ) : ℝ) : ℂ) + ((-p : ℝ) : ℂ) * I = -(((R / 2 : ℝ) : ℂ) + p * I) by push_cast; ring] at this
  have k4 : ∀ d : ℝ, Gamma ((1 + d + -(((R / 2 : ℝ) : ℂ) - p * I)) / 2) ≠ 0 := fun d => by
    have := hh d (-(R / 2)) p hp.ne'
    rwa [show ((-(R / 2 : ℝ) : ℝ) : ℂ) + (p : ℂ) * I = -(((R / 2 : ℝ) : ℂ) - p * I) by push_cast; ring] at this
  rw [Rule.quot, bigQ, bigQ, calG, calG, calG, calG, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_three,
    (gammaH_pair (D 0) _ p).1, (gammaH_pair (D 0) _ p).2, (gammaH_pair (D 1) _ p).1, (gammaH_pair (D 1) _ p).2, (gammaH_pair (D 2) _ p).1,
    (gammaH_pair (D 2) _ p).2, e1, e2, e3, e4]
  have c1 : Gamma (1 + ((R / 2 : ℝ) : ℂ) + p * I) ≠ 0 := by
    have := gne (a := 1 + R / 2) hp
    rwa [show ((1 + (R : ℝ) / 2 : ℝ) : ℂ) = 1 + ((R / 2 : ℝ) : ℂ) by push_cast; ring] at this
  have c2 : Gamma (1 + ((R / 2 : ℝ) : ℂ) - p * I) ≠ 0 := by
    have := gne' (a := 1 + R / 2) hp
    rwa [show ((1 + (R : ℝ) / 2 : ℝ) : ℂ) = 1 + ((R / 2 : ℝ) : ℂ) by push_cast; ring] at this
  have c3 : Gamma (1 - ((R / 2 : ℝ) : ℂ) + p * I) ≠ 0 := by
    have := gne (a := 1 - R / 2) hp
    rwa [show ((1 - (R : ℝ) / 2 : ℝ) : ℂ) = 1 - ((R / 2 : ℝ) : ℂ) by push_cast; ring] at this
  have c4 : Gamma (1 - ((R / 2 : ℝ) : ℂ) - p * I) ≠ 0 := by
    have := gne' (a := 1 - R / 2) hp
    rwa [show ((1 - (R : ℝ) / 2 : ℝ) : ℂ) = 1 - ((R / 2 : ℝ) : ℂ) by push_cast; ring] at this
  have c5 : Gamma (((R / 2 : ℝ) : ℂ) + p * I) ≠ 0 := gne hp
  have c6 : Gamma (((R / 2 : ℝ) : ℂ) - p * I) ≠ 0 := gne' hp
  rw [mul_div_mul_comm, mul_pow, ← hsq]
  have a1 := k1 (D 0); have a2 := k2 (D 0); have a3 := k3 (D 0); have a4 := k4 (D 0)
  have b1 := k1 (D 1); have b2 := k2 (D 1); have b3 := k3 (D 1); have b4 := k4 (D 1)
  have d1 := k1 (D 2); have d2 := k2 (D 2); have d3 := k3 (D 2); have d4 := k4 (D 2)
  generalize Gamma ((1 + (D 0 : ℂ) + (((R / 2 : ℝ) : ℂ) + p * I)) / 2) = A1 at *
  generalize Gamma ((1 + (D 0 : ℂ) + (((R / 2 : ℝ) : ℂ) - p * I)) / 2) = A2 at *
  generalize Gamma ((1 + (D 0 : ℂ) + -(((R / 2 : ℝ) : ℂ) + p * I)) / 2) = A3 at *
  generalize Gamma ((1 + (D 0 : ℂ) + -(((R / 2 : ℝ) : ℂ) - p * I)) / 2) = A4 at *
  generalize Gamma ((1 + (D 1 : ℂ) + (((R / 2 : ℝ) : ℂ) + p * I)) / 2) = B1 at *
  generalize Gamma ((1 + (D 1 : ℂ) + (((R / 2 : ℝ) : ℂ) - p * I)) / 2) = B2 at *
  generalize Gamma ((1 + (D 1 : ℂ) + -(((R / 2 : ℝ) : ℂ) + p * I)) / 2) = B3 at *
  generalize Gamma ((1 + (D 1 : ℂ) + -(((R / 2 : ℝ) : ℂ) - p * I)) / 2) = B4 at *
  generalize Gamma ((1 + (D 2 : ℂ) + (((R / 2 : ℝ) : ℂ) + p * I)) / 2) = D1 at *
  generalize Gamma ((1 + (D 2 : ℂ) + (((R / 2 : ℝ) : ℂ) - p * I)) / 2) = D2 at *
  generalize Gamma ((1 + (D 2 : ℂ) + -(((R / 2 : ℝ) : ℂ) + p * I)) / 2) = D3 at *
  generalize Gamma ((1 + (D 2 : ℂ) + -(((R / 2 : ℝ) : ℂ) - p * I)) / 2) = D4 at *
  field_simp

/-- **The product of the two reflection coefficients.** -/
theorem refl_mul {S m dn R : ℕ} {lam : ℤ} (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hR : R % 2 = S % 2) {p : ℝ} (hp : 0 < p) :
    Left.reflLeft S m dn R p * Right.reflRight S lam R p =
      (Gamma ((S / 2 : ℝ) + 1 - p * I) / Gamma ((S / 2 : ℝ) + 1 + p * I)) ^ 2 * Rule.quot (triple m dn lam) (R / 2) p := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * a = 2 * m - dn + R := ⟨(2 * m - dn + R) / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, 2 * b = 2 * m - dn - R := ⟨(2 * m - dn - R) / 2, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : ℤ, 2 * e = lam + R := ⟨(lam + R) / 2, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f : ℤ, 2 * f = lam - R := ⟨(lam - R) / 2, by omega⟩
  have ha' : (2 : ℝ) * a = 2 * m - dn + R := by exact_mod_cast ha
  have hb' : (2 : ℝ) * b = 2 * m - dn - R := by exact_mod_cast hb
  have he' : (2 : ℝ) * e = lam + R := by exact_mod_cast he
  have hf' : (2 : ℝ) * f = lam - R := by exact_mod_cast hf
  have t0 : triple m dn lam 0 = (m : ℝ) + dn / 2 := rfl
  have t1 : triple m dn lam 1 = (m : ℝ) - dn / 2 := rfl
  have t2 : triple m dn lam 2 = (lam : ℝ) / 2 := rfl
  have h1 : Left.gammaH ((dn : ℝ) / 2 - m - R / 2) p = (-1) ^ a * Left.gammaH ((m : ℝ) - dn / 2 + R / 2) p := by
    rw [show (dn : ℝ) / 2 - m - R / 2 = -(a : ℝ) by linarith, gammaH_neg a hp, show (m : ℝ) - dn / 2 + R / 2 = a by linarith]
  have h2 : Left.gammaH ((dn : ℝ) / 2 - m + R / 2) p = (-1) ^ b * Left.gammaH ((m : ℝ) - dn / 2 - R / 2) p := by
    rw [show (dn : ℝ) / 2 - m + R / 2 = -(b : ℝ) by linarith, gammaH_neg b hp, show (m : ℝ) - dn / 2 - R / 2 = b by linarith]
  have h3 : Left.gammaH (-((lam : ℝ) / 2) - R / 2) p = (-1) ^ e * Left.gammaH ((lam : ℝ) / 2 + R / 2) p := by
    rw [show -((lam : ℝ) / 2) - R / 2 = -(e : ℝ) by linarith, gammaH_neg e hp, show (lam : ℝ) / 2 + R / 2 = e by linarith]
  have h4 : Left.gammaH (-((lam : ℝ) / 2) + R / 2) p = (-1) ^ f * Left.gammaH ((lam : ℝ) / 2 - R / 2) p := by
    rw [show -((lam : ℝ) / 2) + R / 2 = -(f : ℝ) by linarith, gammaH_neg f hp, show (lam : ℝ) / 2 - R / 2 = f by linarith]
  have hs : ((-1 : ℂ) ^ a * (-1) ^ b) * ((-1) ^ e * (-1) ^ f) = 1 := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    exact Even.neg_one_zpow (by rw [Int.even_iff]; omega)
  rw [quot_formula _ R hp, t0, t1, t2, Left.reflLeft, Right.reflRight, Left.gammaWV, h1, h2, h3, h4,
    show (dn : ℝ) / 2 + m - R / 2 = m + dn / 2 - R / 2 by ring, show (dn : ℝ) / 2 + m + R / 2 = m + dn / 2 + R / 2 by ring]
  generalize ((-1 : ℂ) ^ a) = s1 at *
  generalize ((-1 : ℂ) ^ b) = s2 at *
  generalize ((-1 : ℂ) ^ e) = s3 at *
  generalize ((-1 : ℂ) ^ f) = s4 at *
  generalize Left.gammaH ((m : ℝ) + dn / 2 + R / 2) p = x1
  generalize Left.gammaH ((m : ℝ) + dn / 2 - R / 2) p = x2
  generalize Left.gammaH ((m : ℝ) - dn / 2 + R / 2) p = x3
  generalize Left.gammaH ((m : ℝ) - dn / 2 - R / 2) p = x4
  generalize Left.gammaH ((lam : ℝ) / 2 + R / 2) p = x5
  generalize Left.gammaH ((lam : ℝ) / 2 - R / 2) p = x6
  rw [div_mul_div_comm, show s1 * x3 * (s2 * x4) * (x2 * x1) * (s3 * x5 * (s4 * x6)) = (s1 * s2 * (s3 * s4)) * (x1 * x2 * (x3 * x4) * (x5 * x6)) by ring, hs]
  ring

/-- The eigenvalue condition of the two reflections is the phase rule. -/
theorem glue_identity {S m dn R : ℕ} {lam : ℤ} (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hR0 : 0 < R)
    (hR : R % 2 = S % 2) {p : ℝ} (hp : 0 < p) :
    Left.reflLeft S m dn R p * Right.reflRight S lam R p =
      (-1) ^ delta m dn lam R * exp (2 * I * (phase (triple m dn lam) (R / 2) p - 2 * gammaPhase (S / 2) p : ℝ)) := by
  have h1 := Rule.bigQ_reflect hpar hmn hR0 (hR.trans hn.symm) hp
  have hcast : (((R : ℝ) / 2 : ℝ) : ℂ) = (R : ℂ) / 2 := by push_cast; rfl
  have hne : bigQ (triple m dn lam) ((R : ℂ) / 2 + p * I) ≠ 0 := PhaseAux.bigQ_ne_zero _ (by simpa using hp.ne')
  have h2 : Rule.quot (triple m dn lam) (R / 2) p = (-1) ^ delta m dn lam R * exp (2 * phase (triple m dn lam) (R / 2) p * I) := by
    have h3 := Rule.quot_mul (triple m dn lam) ((R : ℝ) / 2) hp
    rw [hcast] at h3
    exact mul_right_cancel₀ ((map_ne_zero _).2 hne) (h3.symm.trans h1)
  have h4 := exp_gammaPhase (J := S / 2) (by positivity) p
  have h5 : (Gamma ((S / 2 : ℝ) + 1 - p * I) / Gamma ((S / 2 : ℝ) + 1 + p * I)) ^ 2 = exp (-(4 * I * (gammaPhase (S / 2) p : ℝ))) := by
    rw [← inv_div, ← h4, ← exp_neg, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [refl_mul hn hpar hR hp, h2, h5, mul_left_comm, ← exp_add]
  congr 2
  push_cast
  ring

end TwoReflections.GlueId
