/-
"The Sharp Five-Valent Gap at Common Spin One Half", the proof of Lemma 3.2: the angle is differentiable in
the frequency. Its derivative solves the linearised equation.
-/
import SharpHalfGap.LemmaAngleSol

namespace SharpHalfGap

open MeasureTheory Set Filter Topology

variable {c c' E : ℝ → ℝ} {w W : ℝ}

/-- The right side of the linearised equation along `β`. -/
noncomputable def linRhs (c c' E : ℝ → ℝ) (w : ℝ) (β : ℝ → ℝ) (x γ : ℝ) : ℝ :=
  (2 * w * Real.sin (2 * (w * x + β x)) + w ^ 2 * (2 * Real.cos (2 * (w * x + β x))) * (x + γ)) * E x +
    (3 * w ^ 2 * c (w * x + β x) + w ^ 3 * c' (w * x + β x) * (x + γ)) * E x ^ 2

lemma linRhs_lip (hc : Trig c c') (hw : |w| ≤ W) (β : ℝ → ℝ) (x γ γ' : ℝ) :
    |linRhs c c' E w β x γ - linRhs c c' E w β x γ'| ≤ cA W * en E x * |γ - γ'| := by
  obtain ⟨h0, h1, h2, -, -⟩ := pow_bounds hw
  have q : 0 ≤ (1 + W) ^ 3 := by positivity
  have e : linRhs c c' E w β x γ - linRhs c c' E w β x γ' =
      (w ^ 2 * (2 * Real.cos (2 * (w * x + β x))) * (γ - γ')) * E x +
      (w ^ 3 * c' (w * x + β x) * (γ - γ')) * E x ^ 2 := by unfold linRhs; ring
  rw [e]
  have p0 := abs_nonneg (γ - γ')
  refine (two_terms (p := |γ - γ'|) (q := 1) (X := |γ - γ'|) h0 p0 ?_ ?_ (by linarith) p0).trans
    (le_of_eq (by unfold en; ring))
  · have a1 : |2 * Real.cos (2 * (w * x + β x))| ≤ 2 := by
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith [Real.abs_cos_le_one (2 * (w * x + β x))]
    rw [abs_mul, abs_mul]
    have := mul_le_mul h1 a1 (abs_nonneg _) q
    exact mul_le_mul_of_nonneg_right (by linarith) p0
  · rw [abs_mul, abs_mul]
    have := mul_le_mul h2 (hc.bdd' (w * x + β x)) (abs_nonneg _) q
    exact mul_le_mul_of_nonneg_right (by linarith) p0

lemma linRhs_zero (hc : Trig c c') (hw : |w| ≤ W) (β : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    |linRhs c c' E w β x 0| ≤ cA W * ((1 + x) * en E x) := by
  obtain ⟨h0, h1, h2, h3, -⟩ := pow_bounds hw
  have q : 0 ≤ (1 + W) ^ 3 := by positivity
  unfold linRhs
  have p0 : 0 ≤ 1 + x := by linarith
  have s1 := Real.abs_sin_le_one (2 * (w * x + β x))
  have s2 := Real.abs_cos_le_one (2 * (w * x + β x))
  refine (two_terms (p := 1 + x) (q := 1) (X := 1 + x) h0 p0 ?_ ?_ (by linarith) p0).trans
    (le_of_eq (by unfold en; ring))
  · refine (abs_add_le _ _).trans ?_
    have a1 := mul_le_mul h3 s1 (abs_nonneg _) q
    have a2 := mul_le_mul h1 s2 (abs_nonneg _) q
    have e1 : |2 * w * Real.sin (2 * (w * x + β x))| = 2 * (|w| * |Real.sin (2 * (w * x + β x))|) := by
      rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
    have e2 : |w ^ 2 * (2 * Real.cos (2 * (w * x + β x))) * (x + 0)| =
        2 * (|w ^ 2| * |Real.cos (2 * (w * x + β x))|) * x := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), add_zero, abs_of_nonneg hx]; ring
    rw [e1, e2]
    have a3 := mul_le_mul_of_nonneg_right a2 hx
    nlinarith [mul_nonneg q hx]
  · refine (abs_add_le _ _).trans ?_
    have a1 := mul_le_mul h1 (hc.bdd (w * x + β x)) (abs_nonneg _) q
    have a2 := mul_le_mul h2 (hc.bdd' (w * x + β x)) (abs_nonneg _) q
    have e1 : |3 * w ^ 2 * c (w * x + β x)| = 3 * (|w ^ 2| * |c (w * x + β x)|) := by
      rw [abs_mul, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3)]; ring
    have e2 : |w ^ 3 * c' (w * x + β x) * (x + 0)| = |w ^ 3| * |c' (w * x + β x)| * x := by
      rw [abs_mul, abs_mul, add_zero, abs_of_nonneg hx]
    rw [e1, e2]
    have a3 := mul_le_mul_of_nonneg_right a2 hx
    nlinarith [mul_nonneg q hx]

/-- The second order remainder. -/
lemma betRhs_taylor (hc : Trig c c') {h G x γ : ℝ} (hw : |w| ≤ W) (hw' : |w + h| ≤ W) (hx : 0 ≤ x)
    (hγ : |γ| ≤ G) (β : ℝ → ℝ) :
    |betRhs c E (w + h) x (β x + h * γ) - (betRhs c E w x (β x) + h * linRhs c c' E w β x γ)| ≤
      cA W * (2 * h ^ 2 * (1 + G) ^ 2) * ((1 + x) ^ 2 * en E x) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := pow_bounds hw
  have q : 0 ≤ (1 + W) ^ 3 := by positivity
  have hG : 0 ≤ G := (abs_nonneg γ).trans hγ
  have hh : |h| ≤ 2 * W := by
    have := abs_sub (w + h) w; rw [add_sub_cancel_left] at this; linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = w * x + β x := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + G) * (1 + x) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; nlinarith
  obtain ⟨η, hη⟩ : ∃ η, η = h * (x + γ) := ⟨_, rfl⟩
  have hηX : |η| ≤ |h| * X := by
    rw [hη, abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
    rw [abs_of_nonneg hx, hX]; nlinarith
  have hη2 : η ^ 2 ≤ h ^ 2 * X ^ 2 := by
    rw [← sq_abs η, ← sq_abs h, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hηX 2
  have hηh : |h| * |η| ≤ h ^ 2 * X ^ 2 := by
    have := mul_le_mul_of_nonneg_left hηX (abs_nonneg h)
    have e : |h| * (|h| * X) = h ^ 2 * X := by rw [← sq_abs h]; ring
    rw [e] at this
    nlinarith [sq_nonneg h, mul_nonneg (sq_nonneg h) (mul_nonneg (by linarith : 0 ≤ X) (sub_nonneg.2 hX1))]
  have hh2 : h ^ 2 ≤ h ^ 2 * X ^ 2 := le_mul_of_one_le_right (sq_nonneg h) (one_le_pow₀ hX1)
  have ha : (w + h) * x + (β x + h * γ) = θ + η := by rw [hθ, hη]; ring
  have t1 := sin_two_taylor θ η
  have t2 := hc.tay θ η
  have l1 := sin_two_lip (θ + η) θ
  have l2 := hc.lip (θ + η) θ
  rw [add_sub_cancel_left] at l1 l2
  have b1 := Real.abs_sin_le_one (2 * (θ + η))
  have b2 := hc.bdd (θ + η)
  have e : betRhs c E (w + h) x (β x + h * γ) - (betRhs c E w x (β x) + h * linRhs c c' E w β x γ) =
      (w ^ 2 * (Real.sin (2 * (θ + η)) - Real.sin (2 * θ) - η * (2 * Real.cos (2 * θ))) +
        2 * w * h * (Real.sin (2 * (θ + η)) - Real.sin (2 * θ)) + h ^ 2 * Real.sin (2 * (θ + η))) * E x +
      (w ^ 3 * (c (θ + η) - c θ - η * c' θ) + 3 * w ^ 2 * h * (c (θ + η) - c θ) +
        (3 * w + h) * h ^ 2 * c (θ + η)) * E x ^ 2 := by
    unfold betRhs linRhs; rw [ha, ← hθ, hη]; ring
  rw [e]
  have p0 : 0 ≤ 2 * h ^ 2 * X ^ 2 := by positivity
  refine (two_terms (p := 2 * h ^ 2 * X ^ 2) (q := 1) (X := 2 * h ^ 2 * X ^ 2) h0 p0 ?_ ?_
    (by linarith) p0).trans (le_of_eq (by rw [hX]; unfold en; ring))
  · refine (abs_add_three _ _ _).trans ?_
    have m1 := mul_le_mul h1 t1 (abs_nonneg _) q
    have m2 := mul_le_mul h3 l1 (abs_nonneg _) q
    rw [← abs_mul] at m1
    have e1 : |2 * w * h * (Real.sin (2 * (θ + η)) - Real.sin (2 * θ))| =
        2 * |h| * (|w| * |Real.sin (2 * (θ + η)) - Real.sin (2 * θ)|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
    have e2 : |h ^ 2 * Real.sin (2 * (θ + η))| ≤ h ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg h)]; exact mul_le_of_le_one_right (sq_nonneg h) b1
    rw [e1]
    have m3 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ 2 * |h| by positivity)
    have m4 := mul_le_mul_of_nonneg_left hη2 q
    have m5 := mul_le_mul_of_nonneg_left hηh q
    have m6 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ h ^ 2 * X ^ 2 by positivity)
    clear * - m1 m3 m4 m5 m6 e2 hh2
    generalize (1 + W) ^ 3 = P at *
    linarith [sq_nonneg h]
  · refine (abs_add_three _ _ _).trans ?_
    have m1 := mul_le_mul h2 t2 (abs_nonneg _) q
    have m2 := mul_le_mul h1 l2 (abs_nonneg _) q
    rw [← abs_mul] at m1
    have e1 : |3 * w ^ 2 * h * (c (θ + η) - c θ)| = 3 * |h| * (|w ^ 2| * |c (θ + η) - c θ|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3)]; ring
    have e3 : |3 * w + h| ≤ 2 * (1 + W) ^ 3 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3)]
      nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]
    have e2 : |(3 * w + h) * h ^ 2 * c (θ + η)| ≤ 2 * (1 + W) ^ 3 * h ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h)]
      refine (mul_le_of_le_one_right (by positivity) b2).trans ?_
      gcongr
    rw [e1]
    have m3 := mul_le_mul_of_nonneg_left m2 (show 0 ≤ 3 * |h| by positivity)
    have m4 := mul_le_mul_of_nonneg_left hη2 q
    have m5 := mul_le_mul_of_nonneg_left hηh q
    have m6 := mul_le_mul_of_nonneg_left hh2 q
    clear * - m1 m3 m4 m5 m6 e2
    generalize (1 + W) ^ 3 = P at *
    linarith [sq_nonneg h]

namespace Coef

lemma exists_lin (hE : Coef E) (hc : Trig c c') (w : ℝ) {β : ℝ → ℝ} (hβ : ContinuousOn β (Ici 0)) :
    ∃ γ, Sol (linRhs c c' E w β) γ := by
  have hW : 0 ≤ cA |w| := cA_nonneg (abs_nonneg w)
  refine exists_sol (k := fun s => cA |w| * en E s) (g := fun s => cA |w| * ((1 + s) * en E s))
    (hE.int_en.const_mul _) (fun s _ => mul_nonneg hW (en_nonneg E s)) (hE.int_one.const_mul _)
    (fun y hy => ?_) (fun s hs => linRhs_zero hc le_rfl β hs.le) (fun s _ y y' => linRhs_lip hc le_rfl β s y y')
  have hb : ContinuousOn β (Ioi 0) := hβ.mono Ioi_subset_Ici_self
  have h1 := hc.cont
  have h2 := hc.cont'
  have h3 := hE.meas.aemeasurable (μ := volume.restrict (Ioi 0))
  have hb' : ContinuousOn (fun s => w * s + β s) (Ioi 0) := by fun_prop
  have k1 : ContinuousOn (fun s => c (w * s + β s)) (Ioi 0) := h1.comp_continuousOn hb'
  have k2 : ContinuousOn (fun s => c' (w * s + β s)) (Ioi 0) := h2.comp_continuousOn hb'
  have a1 : ContinuousOn (fun s => 2 * w * Real.sin (2 * (w * s + β s)) +
      w ^ 2 * (2 * Real.cos (2 * (w * s + β s))) * (s + y s)) (Ioi 0) := by fun_prop
  have a2 : ContinuousOn (fun s => 3 * w ^ 2 * c (w * s + β s) + w ^ 3 * c' (w * s + β s) * (s + y s)) (Ioi 0) := by
    fun_prop
  exact (((a1.aemeasurable measurableSet_Ioi).mul h3).add
    ((a2.aemeasurable measurableSet_Ioi).mul (h3.pow_const 2))).aestronglyMeasurable

/-- **The angle is differentiable in the frequency.** -/
theorem angle_deriv (hE : Coef E) (hc : Trig c c') (w : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    DifferentiableAt ℝ (fun w => angle c E w x - w * x) w := by
  obtain ⟨β, hβ⟩ : ∃ β, β = fun s => angle c E w s - w * s := ⟨_, rfl⟩
  have sb : Sol (betRhs c E w) β := by rw [hβ]; exact hE.bet_sol hc w
  obtain ⟨γ, sg⟩ := hE.exists_lin hc w sb.1
  obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := x)).exists_bound_of_continuousOn
    (sg.1.mono Icc_subset_Ici_self)
  obtain ⟨W, hWd⟩ : ∃ W, W = |w| + 1 := ⟨_, rfl⟩
  have hw : |w| ≤ W := by rw [hWd]; linarith
  have h0 : 0 ≤ W := (abs_nonneg w).trans hw
  have hW := cA_nonneg h0
  obtain ⟨C, hC⟩ : ∃ C, C = cA W * (2 * (1 + G) ^ 2) * (∫ s in 0..x, (1 + s) ^ 2 * en E s) *
    Real.exp (∫ s in 0..x, cA W * en E s) := ⟨_, rfl⟩
  have key : ∀ h : ℝ, |h| ≤ 1 → |(angle c E (w + h) x - (w + h) * x) - β x - h * γ x| ≤ C * h ^ 2 := by
    intro h hh
    have hw' : |w + h| ≤ W := (abs_add_le _ _).trans (by rw [hWd]; linarith)
    have s2 : Sol (fun s _ => betRhs c E w s (β s) + h * linRhs c c' E w β s (γ s)) fun s => β s + h * γ s := by
      refine ⟨sb.1.add (continuousOn_const.mul sg.1), fun y hy => ?_⟩
      obtain ⟨i1, e1⟩ := sb.2 y hy
      obtain ⟨i2, e2⟩ := sg.2 y hy
      refine ⟨i1.add (i2.const_mul h), ?_⟩
      dsimp only
      rw [intervalIntegral.integral_add i1 (i2.const_mul h), intervalIntegral.integral_const_mul, ← e1, ← e2]
    have h1 := sol_compare (hE.bet_sol hc (w + h)) s2 (T := x) (k := fun s => cA W * en E s)
      (r := fun s => cA W * (2 * h ^ 2 * (1 + G) ^ 2) * ((1 + s) ^ 2 * en E s))
      (ii (hE.int_en.const_mul _) hx) (fun s _ => mul_nonneg hW (en_nonneg E s))
      (ii (hE.int.const_mul _) hx) (fun s _ => by have := en_nonneg E s; positivity)
      (fun s hs => by
        have a := betRhs_sub (E := E) hc hw' hw' hs.1.le (angle c E (w + h) s - (w + h) * s) (β s + h * γ s)
        rw [sub_self, abs_zero, mul_zero, zero_mul, add_zero] at a
        have b := betRhs_taylor (E := E) hc hw hw' hs.1.le (hG s ⟨hs.1.le, hs.2.le⟩) β
        exact (abs_sub_le _ (betRhs c E (w + h) s (β s + h * γ s)) _).trans (add_le_add a b)) x ⟨hx, le_rfl⟩
    rw [intervalIntegral.integral_const_mul] at h1
    rw [sub_sub, hC]
    refine h1.trans (le_of_eq (by ring))
  have hd : HasDerivAt (fun w => angle c E w x - w * x) (γ x) w := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound C ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with h hh
      have hh : |h| ≤ 1 := by simpa using hh
      have := key h hh
      rw [hβ] at this
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h), smul_eq_mul]
      exact this
    · simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (show 1 < 2 by norm_num)
  exact hd.differentiableAt

/-- Truncation of the coefficient does not change the angle before the cut. -/
theorem angle_congr {E' : ℝ → ℝ} (hE : Coef E) (hE' : Coef E') (hc : Trig c c') (w : ℝ) {T : ℝ}
    (h : ∀ s ∈ Ioo 0 T, E s = E' s) {x : ℝ} (hx : x ∈ Icc 0 T) : angle c E w x = angle c E' w x := by
  have h1 := hE.angle_coef hE' hc (le_refl |w|) hx.1
  have h2 : ∫ s in 0..x, (|E s - E' s| + |E s ^ 2 - E' s ^ 2|) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) hx.1 fun s hs => ?_]
    · simp
    · dsimp only
      rw [h s ⟨hs.1, hs.2.trans_le hx.2⟩]; simp
  rw [h2, mul_zero, zero_mul] at h1
  linarith [abs_nonpos_iff.1 h1]

end Coef

end SharpHalfGap
