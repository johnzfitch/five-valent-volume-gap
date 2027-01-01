/-
Two neighbouring profiles. Put `Φ_k(z, w) = z ∫₀¹ φ_k(z²(1 - x²)) cos(2xzw) dx`, `S = Φ_(k+1) + Φ_k`, `D = Φ_(k+1) - Φ_k`, `P = S_z`,
`Q = D_w`. All first derivatives of `S, D, P, Q` are linear combinations of these four functions:
`S_w = 2wD`, `D_z = -2zS`, `P_z = 2wQ - 2D - 4(2k + 2 - z² + w²)S`, `P_w = -4zwS`, `Q_z = -4zwD`, `Q_w = -2zP + 2S + 4(2k + 2 - z² + w²)D`.
-/
import HarmonicGap.ProfileDecay

namespace HarmonicGap.System

open MeasureTheory Set intervalIntegral Param Laguerre

/-- `φ_(k+1) + φ_k` and its derivatives. -/
noncomputable def psi (k : ℕ) (a : ℝ) : ℝ := phi (k + 1) a + phi k a
noncomputable def psi1 (k : ℕ) (a : ℝ) : ℝ := phi1 (k + 1) a + phi1 k a
noncomputable def psi2 (k : ℕ) (a : ℝ) : ℝ := phi2 (k + 1) a + phi2 k a
/-- `φ_(k+1) - φ_k`; its derivative is `-(φ_(k+1) + φ_k)`. -/
noncomputable def del (k : ℕ) (a : ℝ) : ℝ := phi (k + 1) a - phi k a
noncomputable def npsi (k : ℕ) (a : ℝ) : ℝ := -psi k a

theorem hasDerivAt_psi (k : ℕ) (a : ℝ) : HasDerivAt (psi k) (psi1 k a) a := (hasDerivAt_phi _ a).add (hasDerivAt_phi _ a)
theorem hasDerivAt_psi1 (k : ℕ) (a : ℝ) : HasDerivAt (psi1 k) (psi2 k a) a := (hasDerivAt_phi1 _ a).add (hasDerivAt_phi1 _ a)
theorem hasDerivAt_del (k : ℕ) (a : ℝ) : HasDerivAt (del k) (npsi k a) a :=
  ((hasDerivAt_phi _ a).sub (hasDerivAt_phi _ a)).congr_deriv (by rw [phi1_succ, npsi, psi]; ring)

theorem continuous_psi (k : ℕ) : Continuous (psi k) := cont (hasDerivAt_psi k)
theorem continuous_psi1 (k : ℕ) : Continuous (psi1 k) := cont (hasDerivAt_psi1 k)
theorem continuous_psi2 (k : ℕ) : Continuous (psi2 k) := (continuous_phi2 _).add (continuous_phi2 _)
theorem continuous_del (k : ℕ) : Continuous (del k) := cont (hasDerivAt_del k)
theorem continuous_npsi (k : ℕ) : Continuous (npsi k) := (continuous_psi k).neg

theorem psi_zero (k : ℕ) : psi k 0 = 2 := by rw [psi, phi_zero, phi_zero]; norm_num
theorem del_zero (k : ℕ) : del k 0 = 0 := by rw [del, phi_zero, phi_zero]; norm_num

theorem psi_ode (k : ℕ) (a : ℝ) : a * psi2 k a + psi1 k a = a * psi k a - (2 * k + 2) * psi k a - del k a := by
  have h1 := phi_ode k a
  have h2 := phi_ode (k + 1) a
  push_cast at h2
  rw [psi, psi1, psi2, del]
  linear_combination h1 + h2

theorem del_ode (k : ℕ) (a : ℝ) : a * (-psi1 k a) + npsi k a = a * del k a - (2 * k + 2) * del k a - psi k a := by
  have h1 := phi_ode k a
  have h2 := phi_ode (k + 1) a
  have h3 := phi1_succ k a
  have h4 : phi2 (k + 1) a - phi2 k a = -psi1 k a := by
    have e : (fun a => phi1 (k + 1) a - phi1 k a) = npsi k := funext fun a => by rw [phi1_succ, npsi, psi]; ring
    exact (e ▸ (hasDerivAt_phi1 (k + 1) a).sub (hasDerivAt_phi1 k a) : HasDerivAt (npsi k) _ a).unique (hasDerivAt_psi k a).neg
  push_cast at h2
  rw [← h4, npsi, del, psi]
  linear_combination h2 - h1 - h3

theorem C_neg (f : ℝ → ℝ) (n : ℕ) (z w : ℝ) : C (fun a => -f a) n z w = -C f n z w := by
  simp only [C, mul_neg, neg_mul, intervalIntegral.integral_neg]

theorem S_neg (f : ℝ → ℝ) (n : ℕ) (z w : ℝ) : S (fun a => -f a) n z w = -S f n z w := by
  simp only [S, mul_neg, neg_mul, intervalIntegral.integral_neg]

theorem C_npsi (k n : ℕ) (z w : ℝ) : C (npsi k) n z w = -C (psi k) n z w := C_neg _ _ _ _
theorem S_npsi (k n : ℕ) (z w : ℝ) : S (npsi k) n z w = -S (psi k) n z w := S_neg _ _ _ _

noncomputable def Sg (k : ℕ) (z w : ℝ) : ℝ := z * C (psi k) 0 z w
noncomputable def Dl (k : ℕ) (z w : ℝ) : ℝ := z * C (del k) 0 z w
noncomputable def Pp (k : ℕ) (z w : ℝ) : ℝ := 2 * Real.cos (2 * z * w) + 2 * z ^ 2 * C (psi1 k) 0 z w
noncomputable def Qq (k : ℕ) (z w : ℝ) : ℝ := -(2 * z ^ 2 * S (del k) 1 z w)

section

variable (k : ℕ) {z w : ℝ → ℝ} {z' w' t : ℝ} (hz : HasDerivAt z z' t) (hw : HasDerivAt w w' t)

include hz hw

theorem hasDerivAt_Sg : HasDerivAt (fun t => Sg k (z t) (w t)) (Pp k (z t) (w t) * z' + 2 * w t * Dl k (z t) (w t) * w') t := by
  refine (hz.mul (hasDerivAt_C (hasDerivAt_psi k) (continuous_psi1 k) 0 hz hw)).congr_deriv ?_
  have p := parts_C (hasDerivAt_psi k) (continuous_psi1 k) 0 (z t) (w t)
  have q := parts_S_zero (hasDerivAt_del k) (continuous_npsi k) (z t) (w t)
  simp only [psi_zero, del_zero, S_npsi, Nat.cast_zero, zero_add] at p q ⊢
  rw [Pp, Dl]
  linear_combination -z' * p + w' * q

theorem hasDerivAt_Dl : HasDerivAt (fun t => Dl k (z t) (w t)) (-(2 * z t * Sg k (z t) (w t)) * z' + Qq k (z t) (w t) * w') t := by
  refine (hz.mul (hasDerivAt_C (hasDerivAt_del k) (continuous_npsi k) 0 hz hw)).congr_deriv ?_
  have p := parts_C (hasDerivAt_del k) (continuous_npsi k) 0 (z t) (w t)
  simp only [del_zero, C_npsi, Nat.cast_zero, zero_add] at p ⊢
  rw [Sg, Qq]
  linear_combination -z' * p

theorem hasDerivAt_phase : HasDerivAt (fun t => 2 * z t * w t) (2 * z' * w t + 2 * z t * w') t := (hz.const_mul 2).mul hw

theorem hasDerivAt_Pp : HasDerivAt (fun t => Pp k (z t) (w t))
    ((2 * w t * Qq k (z t) (w t) - 2 * Dl k (z t) (w t) - 4 * (2 * k + 2 - z t ^ 2 + w t ^ 2) * Sg k (z t) (w t)) * z' +
      -(4 * z t * w t * Sg k (z t) (w t)) * w') t := by
  refine (((hasDerivAt_phase hz hw).cos.const_mul 2).add (((hz.pow 2).const_mul 2).mul
    (hasDerivAt_C (hasDerivAt_psi1 k) (continuous_psi2 k) 0 hz hw))).congr_deriv ?_
  have o := ode_C (continuous_psi k) (continuous_psi1 k) (continuous_psi2 k) (continuous_del k) (psi_ode k) 0 (z t) (w t)
  have q := parts_S_zero (hasDerivAt_psi k) (continuous_psi1 k) (z t) (w t)
  have p := parts_C (hasDerivAt_del k) (continuous_npsi k) 0 (z t) (w t)
  simp only [psi_zero, del_zero, C_npsi, Nat.cast_zero, zero_add, Pi.pow_apply] at o p q ⊢
  rw [Qq, Dl, Sg]
  linear_combination (4 * z t * z') * o - (2 * w t * z' + 2 * z t * w') * q + 2 * z t * z' * p

theorem hasDerivAt_Qq : HasDerivAt (fun t => Qq k (z t) (w t)) (-(4 * z t * w t * Dl k (z t) (w t)) * z' +
    (-(2 * z t * Pp k (z t) (w t)) + 2 * Sg k (z t) (w t) + 4 * (2 * k + 2 - z t ^ 2 + w t ^ 2) * Dl k (z t) (w t)) * w') t := by
  refine (((hz.pow 2).const_mul 2).mul (hasDerivAt_S (hasDerivAt_del k) (continuous_npsi k) 1 hz hw)).neg.congr_deriv ?_
  have o := ode_C (continuous_del k) (continuous_npsi k) (continuous_psi1 k).neg (continuous_psi k) (del_ode k) 0 (z t) (w t)
  have q0 := parts_S_zero (hasDerivAt_del k) (continuous_npsi k) (z t) (w t)
  have q1 := parts_S (hasDerivAt_del k) (continuous_npsi k) 1 (z t) (w t)
  have p := parts_C (hasDerivAt_psi k) (continuous_psi1 k) 0 (z t) (w t)
  have hn (n : ℕ) : C (-psi1 k) n (z t) (w t) = -C (psi1 k) n (z t) (w t) := C_neg _ _ _ _
  simp only [psi_zero, del_zero, C_npsi, S_npsi, hn, Nat.cast_zero, Nat.cast_one, zero_add, Pi.pow_apply] at o p q0 q1 ⊢
  rw [Pp, Dl, Sg]
  linear_combination (-4 * z t * w') * o + (2 * z t * z') * q1 + (-2 * z t * z') * q0 + 2 * z t * w' * p + 2 * w t * w' * q0

end

theorem continuous_Sg (k : ℕ) : Continuous fun p : ℝ × ℝ => Sg k p.1 p.2 := by
  have := continuous_C (continuous_psi k) 0; unfold Sg; fun_prop
theorem continuous_Dl (k : ℕ) : Continuous fun p : ℝ × ℝ => Dl k p.1 p.2 := by
  have := continuous_C (continuous_del k) 0; unfold Dl; fun_prop
theorem continuous_Pp (k : ℕ) : Continuous fun p : ℝ × ℝ => Pp k p.1 p.2 := by
  have := continuous_C (continuous_psi1 k) 0; unfold Pp; fun_prop
theorem continuous_Qq (k : ℕ) : Continuous fun p : ℝ × ℝ => Qq k p.1 p.2 := by
  have := continuous_S (continuous_del k) 1; unfold Qq; fun_prop

/-- The four functions are bounded for `z ≥ 0`. -/
theorem bounded (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z w, 0 ≤ z →
    |Sg k z w| ≤ K ∧ |Dl k z w| ≤ K ∧ |Pp k z w| ≤ K ∧ |Qq k z w| ≤ K := by
  obtain ⟨A, hA, a⟩ := phi_bound k
  obtain ⟨B, hB, b⟩ := phi_bound (k + 1)
  obtain ⟨A', hA', a'⟩ := phi1_bound k
  obtain ⟨B', hB', b'⟩ := phi1_bound (k + 1)
  have h1 (x : ℝ) (hx : 0 ≤ x) : |psi k x| ≤ (A + B) * Real.exp (-(x / 2)) :=
    (abs_add_le _ _).trans (by linarith [a x hx, b x hx])
  have h2 (x : ℝ) (hx : 0 ≤ x) : |del k x| ≤ (A + B) * Real.exp (-(x / 2)) :=
    (abs_sub _ _).trans (by linarith [a x hx, b x hx])
  have h3 (x : ℝ) (hx : 0 ≤ x) : |psi1 k x| ≤ (A' + B') * Real.exp (-(x / 2)) :=
    (abs_add_le _ _).trans (by linarith [a' x hx, b' x hx])
  refine ⟨2 + 4 * (A + B) + 4 * (A' + B'), by positivity, fun z w hz => ?_⟩
  have i1 := Decay.mul_avg_le hz
  have i2 := Decay.sq_avg_le z
  have hs : 0 ≤ A + B := by positivity
  have hs' : 0 ≤ A' + B' := by positivity
  have j1 := mul_le_mul_of_nonneg_left i1 hs
  have j2 := mul_le_mul_of_nonneg_left i2 hs
  have j3 := mul_le_mul_of_nonneg_left i2 hs'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Sg, abs_mul, abs_of_nonneg hz]
    linarith [mul_le_mul_of_nonneg_left (Decay.abs_C_le h1 0 z w) hz]
  · rw [Dl, abs_mul, abs_of_nonneg hz]
    linarith [mul_le_mul_of_nonneg_left (Decay.abs_C_le h2 0 z w) hz]
  · have h := mul_le_mul_of_nonneg_left (Decay.abs_C_le h3 0 z w) (by positivity : 0 ≤ 2 * z ^ 2)
    have h4 := Real.abs_cos_le_one (2 * z * w)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * z ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · have h := mul_le_mul_of_nonneg_left (Decay.abs_S_le h2 1 z w) (by positivity : 0 ≤ 2 * z ^ 2)
    rw [Qq, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * z ^ 2)]
    linarith

end HarmonicGap.System
