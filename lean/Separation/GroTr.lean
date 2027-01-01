/-
The trace of the propagator over the period: the dependence on `ρ`, uniform for large parameters `E = z²`.
-/
import Separation.GroVolt
import PhaseRule.ConnectionTrace

namespace Separation.Volt

open Set Complex PhaseRule PhaseRule.Connection

variable {m n lam s : ℝ}

/-- A solution and its derivative on the vertical line. -/
noncomputable def ln (s : ℝ) (u : ℂ → ℂ) (t : ℝ) : ℂ := u (s + t * I)
noncomputable def ln' (s : ℝ) (u : ℂ → ℂ) (t : ℝ) : ℂ := I * deriv u (s + t * I)

lemma line_mem (hs : 0 < s) (t : ℝ) : (s + t * I : ℂ) ∈ RH := by show 0 < (s + t * I : ℂ).re; simpa using hs

lemma ln_der (hs : 0 < s) {ρ : ℝ} {E : ℂ} {u : ℂ → ℂ} (hu : Sol (qL m n lam ρ E) u) (t : ℝ) :
    HasDerivAt (ln s u) (ln' s u t) t ∧ HasDerivAt (ln' s u) (-(E + coeff m n lam ρ (s + t * I)) * ln s u t) t := by
  have hw := line_mem hs t
  have d0 : HasDerivAt (fun t : ℝ => (s + t * I : ℂ)) I t := by
    simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (s : ℂ)
  have d1 : HasDerivAt u (deriv u (s + t * I)) (s + t * I) := ((hu.1 _ hw).differentiableAt (isOpen_RH.mem_nhds hw)).hasDerivAt
  have d2 : HasDerivAt (deriv u) (deriv (deriv u) (s + t * I)) (s + t * I) := (((hu.1.deriv isOpen_RH) _ hw).differentiableAt (isOpen_RH.mem_nhds hw)).hasDerivAt
  constructor
  · exact (d1.comp t d0).congr_deriv (mul_comm _ _)
  · refine ((d2.comp t d0).const_mul I).congr_deriv ?_
    rw [hu.2 _ hw]
    unfold qL ln
    linear_combination ((coeff m n lam ρ (s + t * I) + E) * u (s + t * I)) * I_sq

/-- The solution with the data `a, b` on the line. -/
noncomputable def G (m n lam : ℝ) (hs : 0 < s) (ρ : ℝ) (E a b : ℂ) : ℝ → ℂ := ln s (fund m n lam hs ρ E a b)
noncomputable def G' (m n lam : ℝ) (hs : 0 < s) (ρ : ℝ) (E a b : ℂ) : ℝ → ℂ := ln' s (fund m n lam hs ρ E a b)

lemma G_der (hs : 0 < s) (ρ : ℝ) (E a b : ℂ) (t : ℝ) : HasDerivAt (G m n lam hs ρ E a b) (G' m n lam hs ρ E a b t) t ∧
    HasDerivAt (G' m n lam hs ρ E a b) (-(E + coeff m n lam ρ (s + t * I)) * G m n lam hs ρ E a b t) t := ln_der hs (fund_spec m n lam hs ρ E a b).1 t

lemma G_zero (hs : 0 < s) (ρ : ℝ) (E a b : ℂ) : G m n lam hs ρ E a b 0 = a ∧ G' m n lam hs ρ E a b 0 = I * b := by
  obtain ⟨-, h1, h2⟩ := fund_spec m n lam hs ρ E a b
  unfold G G' ln ln'
  rw [ofReal_zero, zero_mul, add_zero, h1, h2]; exact ⟨rfl, rfl⟩

lemma TR_G (hs : 0 < s) (ρ : ℝ) (E : ℂ) : TR m n lam hs ρ E = G m n lam hs ρ E 1 0 (2 * Real.pi) - I * G' m n lam hs ρ E 0 1 (2 * Real.pi) := by
  have e : (s + (2 * Real.pi : ℝ) * I : ℂ) = s + per := by unfold per; push_cast; ring
  unfold TR G G' ln ln'
  rw [e]
  linear_combination (deriv (fund m n lam hs ρ E 0 1) (s + per)) * I_sq

/-- The bounds of the coefficient on the line. -/
lemma co_bound (m n lam : ℝ) (hs : 0 < s) : ∃ M : ℝ, 0 < M ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ t ∈ Icc 0 (2 * Real.pi),
    ‖coeff m n lam ρ (s + t * I)‖ ≤ M ∧ ‖coeff m n lam ρ (s + t * I) - coeff m n lam 0 (s + t * I)‖ ≤ M * ρ := by
  have hK : IsCompact ((fun t : ℝ => (s + t * I : ℂ)) '' Icc 0 (2 * Real.pi)) := isCompact_Icc.image (by fun_prop)
  obtain ⟨M, hM, h⟩ := qL_compact m n lam 0 hK (by rintro _ ⟨t, -, rfl⟩; exact line_mem hs t)
  refine ⟨M + 1, by linarith, fun ρ h0 h1 t ht => ?_⟩
  obtain ⟨a1, a2⟩ := h ρ 0 h0 h1 (by simp)
  have b1 := a1 _ (mem_image_of_mem _ ht)
  have b2 := a2 0 0 le_rfl zero_le_one _ (mem_image_of_mem _ ht)
  simp only [qL, add_zero, sub_zero, norm_zero, abs_of_nonneg h0] at b1 b2
  exact ⟨by linarith, b2.trans (by nlinarith)⟩

/-- **The dependence on `ρ` and on `E`** for one solution. -/
theorem one_sol (m n lam : ℝ) (hs : 0 < s) : ∃ Z C : ℝ, 1 ≤ Z ∧ 0 < C ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ (a b : ℂ) (A : ℝ) (z : ℂ), 0 ≤ A → Z ≤ ‖z‖ → 0 ≤ z.im → ‖I * b + I * z * a‖ ≤ A → ‖I * b - I * z * a‖ ≤ A →
    (∀ t ∈ Icc 0 (2 * Real.pi), ‖G m n lam hs ρ (z ^ 2) a b t - G m n lam hs 0 (z ^ 2) a b t‖ ≤ C * ρ * A / ‖z‖ ^ 2 * Real.exp (z.im * t) ∧
      ‖G' m n lam hs ρ (z ^ 2) a b t - G' m n lam hs 0 (z ^ 2) a b t‖ ≤ C * ρ * A / ‖z‖ * Real.exp (z.im * t)) ∧
    ∀ z' : ℂ, Z ≤ ‖z'‖ → 0 ≤ z'.im → z.im ≤ z'.im + 1 → ∀ t ∈ Icc 0 (2 * Real.pi),
      ‖(G m n lam hs ρ (z ^ 2) a b t - G m n lam hs 0 (z ^ 2) a b t) - (G m n lam hs ρ (z' ^ 2) a b t - G m n lam hs 0 (z' ^ 2) a b t)‖ ≤
        C * ρ * A * ‖z ^ 2 - z' ^ 2‖ * (1 / ‖z‖ ^ 2 + 1 / (‖z‖ * ‖z'‖)) / ‖z'‖ * Real.exp (z'.im * t) ∧
      ‖(G' m n lam hs ρ (z ^ 2) a b t - G' m n lam hs 0 (z ^ 2) a b t) - (G' m n lam hs ρ (z' ^ 2) a b t - G' m n lam hs 0 (z' ^ 2) a b t)‖ ≤
        C * ρ * A * ‖z ^ 2 - z' ^ 2‖ * (1 / ‖z‖ ^ 2 + 1 / (‖z‖ * ‖z'‖)) * Real.exp (z'.im * t) := by
  obtain ⟨M, hM, hco⟩ := co_bound m n lam hs
  have hπ := Real.pi_pos
  set P := Real.exp (2 * Real.pi) with hP
  have P0 : 0 < P := Real.exp_pos _
  have P1 : 1 ≤ P := Real.one_le_exp (by positivity)
  set c₁ := 8 * Real.pi * M with hc₁
  have c10 : 0 < c₁ := by positivity
  refine ⟨max (4 * Real.pi * M) 1, c₁ + 4 * Real.pi * (P * c₁ + M * (8 * Real.pi * P)), le_max_right _ _, by positivity, fun ρ h0 h1 a b A z hA hz hy ha1 ha2 => ?_⟩
  have z0 : 0 < ‖z‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz)
  have zM : 4 * Real.pi * M ≤ ‖z‖ := (le_max_left _ _).trans hz
  -- the unperturbed solution
  have k0 : ∀ t ∈ Icc 0 (2 * Real.pi), ‖G m n lam hs 0 (z ^ 2) a b t‖ ≤ 2 * A / ‖z‖ * Real.exp (z.im * t) := fun t ht => by
    obtain ⟨i1, i2⟩ := G_zero (m := m) (n := n) (lam := lam) hs 0 (z ^ 2) a b
    have := (volt (g := G m n lam hs 0 (z ^ 2) a b) (g₁ := G' m n lam hs 0 (z ^ 2) a b) (q := fun t => coeff m n lam 0 (s + t * I)) (r := 0) (D := 0) hM.le le_rfl hA z0 zM hy
      (fun t => (G_der hs _ _ _ _ t).1) (fun t => (G_der hs _ _ _ _ t).2.congr_deriv (by simp)) (fun t ht => (hco 0 le_rfl zero_le_one t ht).1) (fun t _ => by simp) (by rw [i1, i2]; exact ha1) (by rw [i1, i2]; exact ha2) t ht).1
    simpa using this
  -- the change with `ρ`
  have k1 : ∀ t ∈ Icc 0 (2 * Real.pi), ‖G m n lam hs ρ (z ^ 2) a b t - G m n lam hs 0 (z ^ 2) a b t‖ ≤ c₁ * ρ * A / ‖z‖ ^ 2 * Real.exp (z.im * t) ∧
      ‖G' m n lam hs ρ (z ^ 2) a b t - G' m n lam hs 0 (z ^ 2) a b t‖ ≤ c₁ * ρ * A / ‖z‖ * Real.exp (z.im * t) := fun t ht => by
    obtain ⟨i1, i2⟩ := G_zero (m := m) (n := n) (lam := lam) hs 0 (z ^ 2) a b
    obtain ⟨j1, j2⟩ := G_zero (m := m) (n := n) (lam := lam) hs ρ (z ^ 2) a b
    have := volt (g := fun t => G m n lam hs ρ (z ^ 2) a b t - G m n lam hs 0 (z ^ 2) a b t) (g₁ := fun t => G' m n lam hs ρ (z ^ 2) a b t - G' m n lam hs 0 (z ^ 2) a b t)
      (q := fun t => coeff m n lam ρ (s + t * I)) (r := fun t => (coeff m n lam ρ (s + t * I) - coeff m n lam 0 (s + t * I)) * G m n lam hs 0 (z ^ 2) a b t) (D := M * ρ * (2 * A / ‖z‖)) (A := 0)
      hM.le (by positivity) le_rfl z0 zM hy (fun t => (G_der hs _ _ _ _ t).1.sub (G_der hs _ _ _ _ t).1) (fun t => ((G_der hs _ _ _ _ t).2.sub (G_der hs _ _ _ _ t).2).congr_deriv (by ring))
      (fun t ht => (hco ρ h0 h1 t ht).1) (fun t ht => by
        rw [norm_mul, mul_assoc]; exact mul_le_mul (hco ρ h0 h1 t ht).2 (k0 t ht) (norm_nonneg _) (by positivity)) (by rw [i1, i2, j1, j2]; simp) (by rw [i1, i2, j1, j2]; simp) t ht
    refine ⟨this.1.trans_eq ?_, this.2.trans_eq ?_⟩
    · rw [hc₁]; field_simp; ring
    · rw [hc₁]; field_simp; ring
  have cC : c₁ ≤ c₁ + 4 * Real.pi * (P * c₁ + M * (8 * Real.pi * P)) := by linarith [show 0 ≤ 4 * Real.pi * (P * c₁ + M * (8 * Real.pi * P)) by positivity]
  refine ⟨fun t ht => ⟨(k1 t ht).1.trans (by gcongr), (k1 t ht).2.trans (by gcongr)⟩, fun z' hz' hy' hyy t ht => ?_⟩
  have z0' : 0 < ‖z'‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz')
  have zM' : 4 * Real.pi * M ≤ ‖z'‖ := (le_max_left _ _).trans hz'
  set e := ‖z ^ 2 - z' ^ 2‖ with he
  have e0 : 0 ≤ e := norm_nonneg _
  have ex : ∀ t ∈ Icc 0 (2 * Real.pi), Real.exp (z.im * t) ≤ P * Real.exp (z'.im * t) := fun t ht => by
    rw [hP, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right hyy ht.1
    nlinarith [ht.2]
  -- the change of the unperturbed solution with `E`
  have k2 : ∀ t ∈ Icc 0 (2 * Real.pi), ‖G m n lam hs 0 (z ^ 2) a b t - G m n lam hs 0 (z' ^ 2) a b t‖ ≤ 8 * Real.pi * P * e * A / (‖z‖ * ‖z'‖) * Real.exp (z'.im * t) := fun t ht => by
    obtain ⟨i1, i2⟩ := G_zero (m := m) (n := n) (lam := lam) hs 0 (z ^ 2) a b
    obtain ⟨j1, j2⟩ := G_zero (m := m) (n := n) (lam := lam) hs 0 (z' ^ 2) a b
    have := (volt (g := fun t => G m n lam hs 0 (z ^ 2) a b t - G m n lam hs 0 (z' ^ 2) a b t) (g₁ := fun t => G' m n lam hs 0 (z ^ 2) a b t - G' m n lam hs 0 (z' ^ 2) a b t)
      (q := fun t => coeff m n lam 0 (s + t * I)) (r := fun t => (z ^ 2 - z' ^ 2) * G m n lam hs 0 (z ^ 2) a b t) (D := e * (2 * A / ‖z‖ * P)) (A := 0)
      hM.le (by positivity) le_rfl z0' zM' hy' (fun t => (G_der hs _ _ _ _ t).1.sub (G_der hs _ _ _ _ t).1) (fun t => ((G_der hs _ _ _ _ t).2.sub (G_der hs _ _ _ _ t).2).congr_deriv (by ring))
      (fun t ht => (hco 0 le_rfl zero_le_one t ht).1) (fun t ht => by
        rw [norm_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ((k0 t ht).trans ?_) e0
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ex t ht) (by positivity)) (by rw [i1, i2, j1, j2]; simp) (by rw [i1, i2, j1, j2]; simp) t ht).1
    refine this.trans_eq ?_
    field_simp; ring
  obtain ⟨i1, i2⟩ := G_zero (m := m) (n := n) (lam := lam) hs 0 (z ^ 2) a b
  obtain ⟨j1, j2⟩ := G_zero (m := m) (n := n) (lam := lam) hs ρ (z ^ 2) a b
  obtain ⟨i1', i2'⟩ := G_zero (m := m) (n := n) (lam := lam) hs 0 (z' ^ 2) a b
  obtain ⟨j1', j2'⟩ := G_zero (m := m) (n := n) (lam := lam) hs ρ (z' ^ 2) a b
  set N := 1 / ‖z‖ ^ 2 + 1 / (‖z‖ * ‖z'‖) with hN
  have N0 : 0 ≤ N := by positivity
  set D := (P * c₁ + M * (8 * Real.pi * P)) * ρ * A * e * N with hD
  have := volt (g := fun t => (G m n lam hs ρ (z ^ 2) a b t - G m n lam hs 0 (z ^ 2) a b t) - (G m n lam hs ρ (z' ^ 2) a b t - G m n lam hs 0 (z' ^ 2) a b t))
    (g₁ := fun t => (G' m n lam hs ρ (z ^ 2) a b t - G' m n lam hs 0 (z ^ 2) a b t) - (G' m n lam hs ρ (z' ^ 2) a b t - G' m n lam hs 0 (z' ^ 2) a b t))
    (q := fun t => coeff m n lam ρ (s + t * I)) (r := fun t => (z ^ 2 - z' ^ 2) * (G m n lam hs ρ (z ^ 2) a b t - G m n lam hs 0 (z ^ 2) a b t) +
      (coeff m n lam ρ (s + t * I) - coeff m n lam 0 (s + t * I)) * (G m n lam hs 0 (z ^ 2) a b t - G m n lam hs 0 (z' ^ 2) a b t)) (D := D) (A := 0)
    hM.le (by positivity) le_rfl z0' zM' hy' (fun t => ((G_der hs _ _ _ _ t).1.sub (G_der hs _ _ _ _ t).1).sub ((G_der hs _ _ _ _ t).1.sub (G_der hs _ _ _ _ t).1))
    (fun t => (((G_der hs _ _ _ _ t).2.sub (G_der hs _ _ _ _ t).2).sub ((G_der hs _ _ _ _ t).2.sub (G_der hs _ _ _ _ t).2)).congr_deriv (by ring))
    (fun t ht => (hco ρ h0 h1 t ht).1) (fun t ht => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have q1 : e * ‖G m n lam hs ρ (z ^ 2) a b t - G m n lam hs 0 (z ^ 2) a b t‖ ≤ e * (c₁ * ρ * A / ‖z‖ ^ 2 * (P * Real.exp (z'.im * t))) :=
        mul_le_mul_of_nonneg_left ((k1 t ht).1.trans (mul_le_mul_of_nonneg_left (ex t ht) (by positivity))) e0
      have q2 := mul_le_mul (hco ρ h0 h1 t ht).2 (k2 t ht) (norm_nonneg _) (by positivity)
      refine (add_le_add q1 q2).trans ?_
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc (M * ρ), ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have r1 : e * (c₁ * ρ * A / ‖z‖ ^ 2) * P = P * c₁ * ρ * A * e * (1 / ‖z‖ ^ 2) := by ring
      have r2 : M * ρ * (8 * Real.pi * P * e * A / (‖z‖ * ‖z'‖)) = M * (8 * Real.pi * P) * ρ * A * e * (1 / (‖z‖ * ‖z'‖)) := by ring
      rw [r1, r2, hD]
      have t1 : 1 / ‖z‖ ^ 2 ≤ N := le_add_of_nonneg_right (by positivity)
      have t2 : 1 / (‖z‖ * ‖z'‖) ≤ N := le_add_of_nonneg_left (by positivity)
      calc _ ≤ P * c₁ * ρ * A * e * N + M * (8 * Real.pi * P) * ρ * A * e * N := add_le_add (mul_le_mul_of_nonneg_left t1 (by positivity)) (mul_le_mul_of_nonneg_left t2 (by positivity))
        _ = _ := by ring)
    (by rw [i1, i2, j1, j2, i1', i2', j1', j2']; simp) (by rw [i1, i2, j1, j2, i1', i2', j1', j2']; simp) t ht
  have fin : 2 * (0 + 2 * Real.pi * D) ≤ (c₁ + 4 * Real.pi * (P * c₁ + M * (8 * Real.pi * P))) * ρ * A * e * N := by
    rw [hD]
    have : 0 ≤ c₁ * ρ * A * e * N := by positivity
    linarith
  exact ⟨this.1.trans (by gcongr), this.2.trans (by gcongr)⟩

end Separation.Volt
