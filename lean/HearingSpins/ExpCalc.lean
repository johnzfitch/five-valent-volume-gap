/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the shift of the root of the phase equation and of the level, to first order
in `ρ`, from the expansions of the energy and of the factor `1 + η`.
-/
import HearingSpins.ExpRatio
import HearingSpins.MainBracket

namespace HearingSpins.ExpCalc

open Complex Filter Topology Set PhaseRule PhaseRule.Connection ExpSize ExpOne ExpRatio

/-- The Taylor formula of order two for the phase. -/
theorem phase_taylor (D : Fin 3 → ℝ) (r : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ Ioo (0 : ℝ) 1, ∀ p₀ ∈ Ioo (0 : ℝ) 1,
    |phase D r p - phase D r p₀ - phaseDeriv D r p₀ * (p - p₀)| ≤ K * (p - p₀) ^ 2 := by
  obtain ⟨g, h1, -, h3, h4⟩ := PhaseAux.exists_odd_extension D r
  have hc : Continuous (deriv (deriv g)) := continuous_iff_continuousAt.2 fun x => (h1 x).deriv.deriv.continuousAt
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  refine ⟨K, hK0, fun p hp p₀ hp₀ => ?_⟩
  have hsub : uIcc p₀ p ⊆ Icc 0 1 := uIcc_subset_Icc ⟨hp₀.1.le, hp₀.2.le⟩ ⟨hp.1.le, hp.2.le⟩
  have k1 : ∀ x ∈ uIcc p₀ p, ‖deriv g x - deriv g p₀‖ ≤ K * |p - p₀| := fun x hx => by
    have := (convex_uIcc p₀ p).norm_image_sub_le_of_norm_deriv_le (fun x _ => (h1 x).deriv.differentiableAt) (fun x hx => hK x (hsub hx)) left_mem_uIcc hx
    refine this.trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hx) hK0
  have k2 := (convex_uIcc p₀ p).norm_image_sub_le_of_norm_deriv_le (f := fun x => g x - deriv g p₀ * x) (C := K * |p - p₀|)
    (fun x _ => ((h1 x).differentiableAt.fun_sub (differentiableAt_id.const_mul _))) (fun x hx => by
      have e : deriv (fun x => g x - deriv g p₀ * x) x = deriv g x - deriv g p₀ := by
        have := ((h1 x).differentiableAt.hasDerivAt.fun_sub ((hasDerivAt_id x).const_mul (deriv g p₀))).deriv
        simpa using this
      rw [e]; exact k1 x hx) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← pow_two, sq_abs] at k2
  rw [h3, h3, ← (h4 p₀ hp₀.1.ne').deriv]
  refine le_of_eq_of_le ?_ k2
  congr 1; ring

variable {ι : Type*} {l : Filter ι} {ρ L : ι → ℝ}

theorem sm_im {k : ℕ} {x : ι → ℂ} (hx : Sm l ρ L k x) : Sm l ρ L k fun i => (x i).im := hx.of_le (Eventually.of_forall fun _ => abs_im_le_norm _)

theorem sin_near {u : ℝ} (hu : |u| ≤ 1) : |Real.sin u - u| ≤ u ^ 2 ∧ |Real.sin u| ≤ 2 * |u| ∧ |Real.cos u - 1| ≤ u ^ 2 := by
  have h1 := Real.sin_bound hu
  have h2 := Real.cos_bound hu
  have h0 := abs_nonneg u
  replace h1 : |Real.sin u - (u - u ^ 3 / 6)| ≤ |u| ^ 4 * (5 / 96) := by
    have : |u| ^ 5 ≤ |u| ^ 4 := pow_le_pow_of_le_one h0 hu (by norm_num)
    have := pow_nonneg h0 4
    linarith
  have e4 : |u| ^ 4 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith [mul_nonneg h0 h0, pow_le_one₀ (n := 2) h0 hu]
  have e3 : |u ^ 3 / 6| ≤ u ^ 2 / 6 := by
    rw [abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < 6 by norm_num), ← sq_abs u]
    have : |u| ^ 3 ≤ |u| ^ 2 := pow_le_pow_of_le_one h0 hu (by norm_num)
    linarith
  have k1 : |Real.sin u - u| ≤ u ^ 2 := by
    calc _ = |(Real.sin u - (u - u ^ 3 / 6)) + -(u ^ 3 / 6)| := by congr 1; ring
      _ ≤ |u| ^ 4 * (5 / 96) + u ^ 2 / 6 := (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add h1 e3)
      _ ≤ _ := by nlinarith [sq_nonneg u]
  refine ⟨k1, ?_, ?_⟩
  · have e2 : u ^ 2 ≤ |u| := by rw [← sq_abs]; nlinarith
    calc _ = |(Real.sin u - u) + u| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  · calc _ = |(Real.cos u - (1 - u ^ 2 / 2)) + -(u ^ 2 / 2)| := by congr 1; ring
      _ ≤ |u| ^ 4 * (5 / 96) + u ^ 2 / 2 := (abs_add_le _ _).trans (by rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ u ^ 2 / 2)]; exact add_le_add h2 le_rfl)
      _ ≤ _ := by nlinarith [sq_nonneg u]

/-- The size of the angle at the root. -/
theorem angle (h : Scale l ρ L) {u : ι → ℝ} {η : ι → ℂ} (hu : Sm l ρ L 1 u) (hη : Sm l ρ L 1 η)
    (hs : ∀ᶠ i in l, Real.sin (u i) * (1 + (η i).re) + Real.cos (u i) * (η i).im = 0) : Sm l ρ L 2 fun i => u i + (η i).im := by
  have h1 := ((hu.mul h hu).add h (hu.norm.mul h hη.norm)).mul h (Sm.const h (2 : ℝ))
  refine Sm.of_le (h1 : Sm l ρ L 2 _) ?_
  filter_upwards [hs, hu.small (k := 0) h one_pos, hη.small (k := 0) h one_pos] with i a1 a2 a3
  rw [Real.norm_eq_abs] at a2
  obtain ⟨b1, b2, b3⟩ := sin_near a2
  have c1 := abs_re_le_norm (η i)
  have c2 := abs_im_le_norm (η i)
  have n0 := norm_nonneg (η i)
  have e : u i + (η i).im = -(Real.sin (u i) - u i) + (-(Real.sin (u i) * (η i).re) + -((Real.cos (u i) - 1) * (η i).im)) := by linear_combination a1
  have t2 : |Real.sin (u i) * (η i).re| ≤ 2 * |u i| * ‖η i‖ := by rw [abs_mul]; gcongr
  have t3 : |(Real.cos (u i) - 1) * (η i).im| ≤ u i ^ 2 * 1 := by rw [abs_mul]; exact mul_le_mul b3 (c2.trans a3) (abs_nonneg _) (sq_nonneg _)
  refine le_trans ?_ (le_abs_self _)
  rw [e, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
  rw [abs_neg, abs_neg, abs_neg]
  nlinarith

theorem im_term (ρ t : ℝ) (z : ℂ) : ((ρ : ℂ) * (t * z)).im = ρ * (t * z.im) := by rw [im_ofReal_mul, im_ofReal_mul]

theorem kp_sq_im' (r p : ℝ) : (kp r p ^ 2 / 4).im = r * p / 2 := by
  have h := kp_sq_im r p
  rw [sub_im, one_im, sub_zero] at h
  rw [show kp r p ^ 2 / 4 = ((1 / 4 : ℝ) : ℂ) * kp r p ^ 2 by push_cast; ring, im_ofReal_mul, h]; ring

/-- **The level to second order.** -/
theorem level (h : Scale l ρ L) (D : Fin 3 → ℝ) {r : ℝ} (hr : 0 < r) (T τ : ℝ) {p p₀ : ι → ℝ} {E η : ι → ℂ} (hp : ∀ᶠ i in l, p i ∈ Ioo (0 : ℝ) 1)
    (hp₀ : ∀ᶠ i in l, p₀ i ∈ Ioo (0 : ℝ) 1) (hpi : Sm l ρ L 0 fun i => (p i)⁻¹) (hpi₀ : Sm l ρ L 0 fun i => (p₀ i)⁻¹) (hd : Sm l ρ L 1 fun i => p i - p₀ i)
    (hT : ∀ᶠ i in l, p₀ i * L i + phase D r (p₀ i) = T)
    (hs : ∀ᶠ i in l, Real.sin (p i * L i + phase D r (p i) - T) * (1 + (η i).re) + Real.cos (p i * L i + phase D r (p i) - T) * (η i).im = 0)
    (hη : Sm l ρ L 1 η) (hη2 : Sm l ρ L 2 fun i => η i - ρ i * (τ * (kp r (p i) / (kp r (p i) ^ 2 - 1) ^ 2)))
    (hE2 : Sm l ρ L 2 fun i => E i - kp r (p i) ^ 2 / 4 - ρ i * (τ * (1 / (4 * (kp r (p i) ^ 2 - 1))))) :
    Sm l ρ L 2 fun i => 4 * (E i).im - (2 * r * p₀ i + ρ i * τ * ((1 / (kp r (p₀ i) ^ 2 - 1)).im -
      2 * r / (L i + phaseDeriv D r (p₀ i)) * (kp r (p₀ i) / (kp r (p₀ i) ^ 2 - 1) ^ 2).im)) := by
  have G := good_kp h hr (hp.mono fun i hi => ⟨hi.1, hi.2.le⟩) hpi
  have G₀ := good_kp h hr (hp₀.mono fun i hi => ⟨hi.1, hi.2.le⟩) hpi₀
  -- the differences at `p` and `p₀`
  have hκ : Sm l ρ L 1 fun i => kp r (p i) - kp r (p₀ i) := ((Sm.const h I).mul h (hd.of_le (x := fun i => ((p i - p₀ i : ℝ) : ℂ))
    (Eventually.of_forall fun i => by rw [norm_real]))).congr (Eventually.of_forall fun i => by simp only [kp]; push_cast; ring)
  have ha : Sm l ρ L 1 fun i => (kp r (p i) ^ 2 - 1)⁻¹ - (kp r (p₀ i) ^ 2 - 1)⁻¹ := by
    refine ((((G.inv.mul h G₀.inv).mul h hκ).mul h (G.sm.add h G₀.sm)).neg).congr ?_
    filter_upwards [G.ne, G₀.ne] with i h1 h2
    field_simp
    ring
  have hW : Sm l ρ L 1 fun i => kp r (p i) / (kp r (p i) ^ 2 - 1) ^ 2 - kp r (p₀ i) / (kp r (p₀ i) ^ 2 - 1) ^ 2 := by
    have h1 := (hκ.mul h (G.inv.pow h 2)).add h (((ha.mul h G₀.sm).mul h (G.inv.add h G₀.inv)))
    refine h1.congr (Eventually.of_forall fun i => ?_)
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]; ring
  -- the angle
  obtain ⟨K, hK, htay⟩ := phase_taylor D r
  obtain ⟨M, hM0, hM, -⟩ := MainBracket.deriv_bound D r
  have hφ : Sm l ρ L 0 fun i => phaseDeriv D r (p₀ i) := (Sm.const h M).of_le (hp₀.mono fun i hi => (hM _ hi).trans (le_abs_self _))
  have hLφ : ∀ᶠ i in l, 1 / 2 ≤ L i + phaseDeriv D r (p₀ i) := by
    filter_upwards [hp₀, h.large.eventually_ge_atTop (M + 1)] with i h1 h2
    linarith [(abs_le.1 (hM _ h1)).1]
  have hV : Sm l ρ L 0 fun i => (L i + phaseDeriv D r (p₀ i))⁻¹ := (Sm.const h (2 : ℝ)).of_le (hLφ.mono fun i hi => by
    rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), Real.norm_of_nonneg zero_le_two]
    exact (inv_anti₀ (by norm_num) hi).trans (by norm_num))
  have hR : Sm l ρ L 2 fun i => (p i * L i + phase D r (p i) - T) - (p i - p₀ i) * (L i + phaseDeriv D r (p₀ i)) := by
    refine Sm.of_le ((Sm.const h K).mul h (hd.mul h hd) : Sm l ρ L (0 + 2) _) ?_
    filter_upwards [hp, hp₀, hT] with i h1 h2 h3
    refine le_trans ?_ (le_abs_self _)
    rw [Real.norm_eq_abs, ← h3, ← pow_two]
    refine le_of_eq_of_le ?_ (htay _ h1 _ h2)
    congr 1; ring
  have hu : Sm l ρ L 1 fun i => p i * L i + phase D r (p i) - T :=
    ((hR.mono h (by norm_num : 1 ≤ 2)).add h (hd.mul h ((Sm.len h).add h hφ))).congr (Eventually.of_forall fun i => by ring)
  have hang := angle h hu hη hs
  -- the root
  have hηi : Sm l ρ L 2 fun i => (η i).im - ρ i * (τ * (kp r (p i) / (kp r (p i) ^ 2 - 1) ^ 2).im) :=
    (sm_im hη2).congr (Eventually.of_forall fun i => by rw [sub_im, im_term])
  have hWi : Sm l ρ L 1 fun i => (kp r (p i) / (kp r (p i) ^ 2 - 1) ^ 2).im - (kp r (p₀ i) / (kp r (p₀ i) ^ 2 - 1) ^ 2).im :=
    (sm_im hW).congr (Eventually.of_forall fun i => by rw [sub_im])
  have hroot : Sm l ρ L 2 fun i => (p i - p₀ i) + ρ i * τ * ((L i + phaseDeriv D r (p₀ i))⁻¹ * (kp r (p₀ i) / (kp r (p₀ i) ^ 2 - 1) ^ 2).im) := by
    have t1 := hV.mul h ((hang.sub h hR).sub h hηi)
    have t2 := hV.mul h (((Sm.rho h).mul h (Sm.const h τ)).mul h hWi)
    refine Sm.congr ((t1 : Sm l ρ L 2 _).sub h (t2 : Sm l ρ L 2 _)) ?_
    filter_upwards [hLφ] with i hi
    have hne : L i + phaseDeriv D r (p₀ i) ≠ 0 := by linarith
    generalize (kp r (p₀ i) / (kp r (p₀ i) ^ 2 - 1) ^ 2).im = W₀
    generalize (kp r (p i) / (kp r (p i) ^ 2 - 1) ^ 2).im = W
    generalize L i + phaseDeriv D r (p₀ i) = V at hne ⊢
    field_simp
    ring
  -- the energy
  have hEi : Sm l ρ L 2 fun i => (E i).im - r * p i / 2 - ρ i * (τ * ((kp r (p i) ^ 2 - 1)⁻¹.im / 4)) :=
    (sm_im hE2).congr (Eventually.of_forall fun i => by
      rw [sub_im, im_term, sub_im, kp_sq_im', show 1 / (4 * (kp r (p i) ^ 2 - 1)) = ((1 / 4 : ℝ) : ℂ) * (kp r (p i) ^ 2 - 1)⁻¹ by
        rw [one_div, mul_inv]; push_cast; ring, im_ofReal_mul]; ring)
  have hai : Sm l ρ L 1 fun i => (kp r (p i) ^ 2 - 1)⁻¹.im - (kp r (p₀ i) ^ 2 - 1)⁻¹.im := (sm_im ha).congr (Eventually.of_forall fun i => by rw [sub_im])
  have t3 := (Sm.const h (4 : ℝ)).mul h hEi
  have t4 := (Sm.const h (2 * r)).mul h hroot
  have t5 := ((Sm.rho h).mul h (Sm.const h τ)).mul h hai
  refine Sm.congr (((t3 : Sm l ρ L (0 + 2) _).add h (t4 : Sm l ρ L (0 + 2) _)).add h (t5 : Sm l ρ L (0 + 2) _)) (Eventually.of_forall fun i => ?_)
  rw [one_div, div_eq_mul_inv (2 * r)]
  ring

end HearingSpins.ExpCalc
