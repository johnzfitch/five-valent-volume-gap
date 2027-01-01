/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Lemma 4.1: the frozen statement `connection` of
`PhaseRule/Equation.lean`. The unperturbed solutions are in `ConnectionGaussSing.lean` and `ConnectionKummer.lean`, the perturbation argument is
in `ConnectionFinal.lean`.
-/
import PhaseRule.ConnectionFinal
import PhaseRule.ConnectionGaussSing
import PhaseRule.ConnectionKummer

namespace PhaseRule.Connection

open Complex Filter Topology HalfStrip

theorem Gamma_ne {w : ℂ} (hw : w.im ≠ 0) : Gamma w ≠ 0 := Gamma_ne_zero fun k h => hw (by rw [h]; simp)

theorem half_im {a : ℝ} {z : ℂ} (hz : z.im ≠ 0) : ((1 + z + a) / 2).im ≠ 0 := by
  rw [show (1 + z + (a : ℂ)) / 2 = ((1 / 2 : ℝ) : ℂ) * (1 + z + a) by push_cast; ring, im_ofReal_mul]
  simpa using hz

/-- A meromorphic function without zeros outside the real axis is tame. -/
theorem tame_of {b : ℂ → ℂ} (hb : Meromorphic b) (h0 : ∀ z : ℂ, z.im ≠ 0 → b z ≠ 0) (r : ℝ) : Tame b r := by
  have key : ∀ (x : ℂ) (γ : ℝ → ℂ), Continuous γ → γ 0 = x → (∀ p, ‖γ p - x‖ = |p|) →
      ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ᶠ p in 𝓝[>] (0 : ℝ), ‖(b (γ p))⁻¹‖ ≤ D * p⁻¹ ^ N := by
    intro x γ hγ h1 h2
    obtain ⟨N, hN⟩ := (hb x).inv
    have hc := hN.continuousAt
    rw [← h1] at hc
    have h3 := ((hc.comp hγ.continuousAt).norm.tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [Function.comp] at h3
    refine ⟨‖(γ 0 - γ 0) ^ N • b⁻¹ (γ 0)‖ + 1, N, by positivity, ?_⟩
    filter_upwards [h3.eventually_le_const (lt_add_one _), self_mem_nhdsWithin] with p hp hp0
    have hp0' : 0 < p := hp0
    rw [h1, norm_smul, norm_pow, h2, abs_of_pos hp0', Pi.inv_apply] at hp
    rw [h1, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hp
  obtain ⟨D, N, hD, h1⟩ := key r (kp r) (by unfold kp; fun_prop) (by simp [kp]) (fun p => by simp [kp])
  obtain ⟨D', N', hD', h2⟩ := key (-r) (fun p => -kp r p) (by unfold kp; fun_prop) (by simp [kp]) (fun p => by simp [kp])
  refine ⟨h0, D + D', N + N', by positivity, ?_⟩
  filter_upwards [h1, h2, Ioo_mem_nhdsGT zero_lt_one] with p k1 k2 hp
  have h7 : 1 ≤ p⁻¹ := (one_le_inv₀ hp.1).2 hp.2.le
  have h8 : p⁻¹ ^ N ≤ p⁻¹ ^ (N + N') := pow_le_pow_right₀ h7 (by omega)
  have h9 : p⁻¹ ^ N' ≤ p⁻¹ ^ (N + N') := pow_le_pow_right₀ h7 (by omega)
  have h10 : 0 ≤ p⁻¹ ^ (N + N') := pow_nonneg (by linarith) _
  exact ⟨k1.trans (mul_le_mul (by linarith) h8 (pow_nonneg (by linarith) _) (by linarith)),
    k2.trans (mul_le_mul (by linarith) h9 (pow_nonneg (by linarith) _) (by linarith))⟩

theorem meromorphic_Gamma_comp {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic fun z => Gamma (f z) := fun z =>
  (Meromorphic.Gamma (f z)).comp_analyticAt (hf.analyticAt z)

theorem meromorphic_of_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f := fun z => (hf.analyticAt z).meromorphicAt

theorem tame_left (m : ℕ) (n r : ℝ) : Tame (fun z => cL m * Tz m n z) r := by
  refine tame_of ?_ (fun z hz => ?_) r
  · unfold Tz
    intro z
    exact (MeromorphicAt.const _ z).fun_mul ((meromorphic_of_diff (f := fun z => exp (-(z * Real.log 2))) (by fun_prop) z).fun_mul
      ((meromorphic_Gamma_comp (f := fun z => 1 + z) (by fun_prop) z).fun_div ((meromorphic_Gamma_comp (f := fun z => (1 + z + m + n) / 2) (by fun_prop) z).fun_mul
        (meromorphic_Gamma_comp (f := fun z => (1 + z + m - n) / 2) (by fun_prop) z))))
  · refine mul_ne_zero (cL_ne_zero m) (mul_ne_zero (exp_ne_zero _) (div_ne_zero (Gamma_ne (by simpa using hz)) (mul_ne_zero (Gamma_ne ?_) (Gamma_ne ?_))))
    · have := half_im (a := m + n) hz
      push_cast at this
      rwa [← add_assoc] at this
    · have := half_im (a := m - n) hz
      push_cast at this
      rwa [← add_sub_assoc] at this

theorem tame_right (k r : ℝ) : Tame (gz k) r := by
  refine tame_of ?_ (fun z hz => ?_) r
  · unfold gz
    intro z
    exact (meromorphic_of_diff (f := fun z => exp (z * Real.log 2)) (by fun_prop) z).fun_mul
      ((meromorphic_Gamma_comp (f := fun z => 1 + z) (by fun_prop) z).fun_div (meromorphic_Gamma_comp (f := fun z => (1 + z + k) / 2) (by fun_prop) z))
  · exact mul_ne_zero (exp_ne_zero _) (div_ne_zero (Gamma_ne (by simpa using hz)) (Gamma_ne (half_im hz)))

/-- `g(z) T(z) = 𝒢(z)`. -/
theorem gT (m dn : ℕ) (lam : ℤ) (z : ℂ) : gz ((lam : ℝ) / 2) z * (cL m * Tz m ((dn : ℝ) / 2) z) = cL m * calG (triple m dn lam) z := by
  have e : exp (z * Real.log 2) * exp (-(z * Real.log 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  unfold gz Tz calG triple
  rw [Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  rw [show (1 + z + m + (dn : ℂ) / 2) / 2 = (1 + (m + (dn : ℂ) / 2) + z) / 2 by ring, show (1 + z + m - (dn : ℂ) / 2) / 2 = (1 + (m - (dn : ℂ) / 2) + z) / 2 by ring,
    show (1 + z + (lam : ℂ) / 2) / 2 = (1 + (lam : ℂ) / 2 + z) / 2 by ring]
  push_cast at e
  generalize Gamma ((1 + (m + (dn : ℂ) / 2) + z) / 2) = a
  generalize Gamma ((1 + (m - (dn : ℂ) / 2) + z) / 2) = b
  generalize Gamma ((1 + (lam : ℂ) / 2 + z) / 2) = d
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination (cL m * Gamma (1 + z) ^ 2 * a⁻¹ * b⁻¹ * d⁻¹) * e

/-- **Lemma 4.1**. -/
theorem connection {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {R : ℕ} (hR0 : 0 < R) (hR : R % 2 = dn % 2)
    {x₀ x₁ : ℝ} (hx : 0 < x₀) :
    ∃ (N : ℕ) (C c₀ : ℝ), 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀, ∃ E η : ℝ → ℂ, ContinuousOn E (Set.Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c)) ∧
      ContinuousOn η (Set.Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c)) ∧
      ∀ p ∈ Set.Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c),
        ‖E p - ((R : ℂ) / 2 + p * I) ^ 2 / 4‖ ≤ C * c ^ 2 * FreeEnd.len c ^ N ∧ ‖η p‖ ≤ C * c ^ 2 * FreeEnd.len c ^ N ∧
        ∃ f g : ℂ → ℂ, IsSol m (dn / 2) lam (c ^ 2) (E p) f ∧ IsSol m (dn / 2) lam (c ^ 2) (E p) g ∧
          HasMultiplier (exp (Real.pi * I * (R / 2 + p * I))) f ∧ HasMultiplier (exp (-(Real.pi * I * (R / 2 + p * I)))) g ∧
          SingularAt m f 1 ∧ SingularAt m g 1 ∧ ∃ B B' : ℂ, B' ≠ 0 ∧ GrowsLike lam (c ^ 2) f B ∧ GrowsLike lam (c ^ 2) g B' ∧
            B / B' = exp (((R : ℂ) / 2 + p * I) * FreeEnd.len c) * bigQ (triple m dn lam) ((R : ℂ) / 2 + p * I) * (1 + η p) := by
  obtain ⟨N, C, -, h⟩ := assembled (x₁ := x₁) (left_family m ((dn : ℝ) / 2) lam) (right_model m ((dn : ℝ) / 2) lam) ((R : ℝ) / 2) (tame_left m _ _) (tame_right _ _)
    (cL_ne_zero m) (fun z _ => gT m dn lam z) hx
  obtain ⟨c₀, hc₀, h'⟩ := exists_c₀ h
  have e : ∀ p : ℝ, kp ((R : ℝ) / 2) p = (R : ℂ) / 2 + p * I := fun p => by unfold kp; push_cast; rfl
  have e' : ∀ p : ℝ, exp (-(Real.pi * I * ((R : ℂ) / 2 + p * I))) = mu (-((R : ℂ) / 2 + p * I)) := fun p => by unfold mu; congr 1; ring
  refine ⟨N, C, c₀, hc₀, fun c hc => ?_⟩
  have h2 := h' c hc
  simp only [e] at h2
  simp only [e']
  exact h2

end PhaseRule.Connection
