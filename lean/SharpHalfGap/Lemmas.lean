/-
"The Sharp Five-Valent Gap at Common Spin One Half": Lemmas 3.1, 3.2, 4.1 and A.2 as the paper states them.

Conventions. `p = M + 1`, `d = 1, 2`, and all indices start from 0: `phRho d M i = ρ_{i+1}`,
`phMu d M i = μ_{i+1}`.
* `coefD d M`, `lenL d M`: the coefficient `D` and the length `L` of Section 3.2; `D` is zero at the jump
  points, where the paper leaves it open.
* `coefA d`, `coefB d`: the limiting coefficients `a`, `b` of (3.11).
* `thetaM`, `phiM`: the angles from the two ends, `psiM d M ω = θ(L/2) + φ(L/2)`.
* `deltaL`, `deltaR`: the limits `δ_L`, `δ_R`.
* An angle is a solution of the integrated equation (`Sol`), as the coefficients are only integrable.
-/
import SharpHalfGap.LemmaRight
import SharpHalfGap.LemmaFinite

namespace SharpHalfGap

open MeasureTheory Set Filter Topology

/-- The four angles exist, solve the angle equation from the angle zero, and are the only solutions on
`[0, ∞)`. -/
theorem angles_spec {d : ℕ} (hd : d = 1 ∨ d = 2) (M : ℕ) (w : ℝ) :
    (Sol (angRhs cosSq (coefD d M) w) (thetaM d M w) ∧
      ∀ θ, Sol (angRhs cosSq (coefD d M) w) θ → ∀ x, 0 ≤ x → θ x = thetaM d M w x) ∧
    (Sol (angRhs sinSq (fun y => coefD d M (lenL d M - y)) w) (phiM d M w) ∧
      ∀ θ, Sol (angRhs sinSq (fun y => coefD d M (lenL d M - y)) w) θ → ∀ x, 0 ≤ x → θ x = phiM d M w x) ∧
    (Sol (angRhs cosSq (coefA d) w) (angle cosSq (coefA d) w) ∧
      ∀ θ, Sol (angRhs cosSq (coefA d) w) θ → ∀ x, 0 ≤ x → θ x = angle cosSq (coefA d) w x) ∧
    (Sol (angRhs sinSq (coefB d) w) (angle sinSq (coefB d) w) ∧
      ∀ θ, Sol (angRhs sinSq (coefB d) w) θ → ∀ x, 0 ≤ x → θ x = angle sinSq (coefB d) w x) :=
  have hb := coefB_coef (show 1 ≤ d by omega)
  ⟨⟨(coefD_coef d M).angle_sol trigL w, fun _ h _ hx => (coefD_coef d M).angle_unique trigL h hx⟩,
    ⟨(coefR_coef d M).angle_sol trigR w, fun _ h _ hx => (coefR_coef d M).angle_unique trigR h hx⟩,
    ⟨(coefA_coef d).angle_sol trigL w, fun _ h _ hx => (coefA_coef d).angle_unique trigL h hx⟩,
    ⟨hb.angle_sol trigR w, fun _ h _ hx => hb.angle_unique trigR h hx⟩⟩

/-- **Lemma 3.1.** For `(E, f) = (D(x), a(x))` and `(D(L - x), b(x))`,
`∫_0^{L/2} (|E - f| + |E² - f²|) = O(p^{-1/2} log p)`. -/
theorem lemma_approx : ∃ K : ℝ, ∀ d M : ℕ, d = 1 ∨ d = 2 → 1 ≤ M →
    (IntervalIntegrable (fun x => |coefD d M x - coefA d x| + |coefD d M x ^ 2 - coefA d x ^ 2|)
        volume 0 (lenL d M / 2) ∧
      ∫ x in 0..lenL d M / 2, (|coefD d M x - coefA d x| + |coefD d M x ^ 2 - coefA d x ^ 2|) ≤
        K * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1))) ∧
    (IntervalIntegrable (fun x => |coefD d M (lenL d M - x) - coefB d x| +
        |coefD d M (lenL d M - x) ^ 2 - coefB d x ^ 2|) volume 0 (lenL d M / 2) ∧
      ∫ x in 0..lenL d M / 2, (|coefD d M (lenL d M - x) - coefB d x| +
          |coefD d M (lenL d M - x) ^ 2 - coefB d x ^ 2|) ≤
        K * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1))) := by
  obtain ⟨K1, h1⟩ := approx_all (d := 1) (Or.inl rfl)
  obtain ⟨K2, h2⟩ := approx_all (d := 2) (Or.inr rfl)
  refine ⟨max K1 K2, fun d M hd hM => ?_⟩
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hg := (log_sqrt_facts (show 2 ≤ (M : ℝ) + 1 by linarith)).2.2.2.le
  have m1 := mul_le_mul_of_nonneg_right (le_max_left K1 K2) hg
  have m2 := mul_le_mul_of_nonneg_right (le_max_right K1 K2) hg
  rcases hd with rfl | rfl
  · obtain ⟨⟨a, b⟩, c, e⟩ := h1 M hM
    exact ⟨⟨a, b.trans m1⟩, c, e.trans m1⟩
  · obtain ⟨⟨a, b⟩, c, e⟩ := h2 M hM
    exact ⟨⟨a, b.trans m2⟩, c, e.trans m2⟩

/-- **Lemma 3.2.** The limits exist and are continuous, vanishing at zero. Uniformly on `[0, W]`,
`Ψ_M(ω) = ω ℓ_d + δ_L(ω) + δ_R(ω) + O_W(p^{-1/2} log p)` and `Ψ_M'(ω) = L + O_W(1)`. -/
theorem lemma_match :
    (∀ d : ℕ, d = 1 ∨ d = 2 →
      (∀ w : ℝ, 0 ≤ w →
        Tendsto (fun x => angle cosSq (coefA d) w x - w * x) atTop (𝓝 (deltaL d w)) ∧
        Tendsto (fun y => angle sinSq (coefB d) w y - w * y) atTop (𝓝 (deltaR d w))) ∧
      ContinuousOn (deltaL d) (Ici 0) ∧ ContinuousOn (deltaR d) (Ici 0) ∧ deltaL d 0 = 0 ∧ deltaR d 0 = 0) ∧
    ∀ W : ℝ, ∃ K : ℝ, ∀ d M : ℕ, d = 1 ∨ d = 2 → 1 ≤ M → ∀ w ∈ Icc 0 W,
      |psiM d M w - (w * phaseEll d M + deltaL d w + deltaR d w)| ≤
        K * (Real.log ((M : ℝ) + 1) / √((M : ℝ) + 1)) ∧
      DifferentiableAt ℝ (psiM d M) w ∧ |deriv (psiM d M) w - lenL d M| ≤ K := by
  refine ⟨fun d hd => ?_, fun W => ?_⟩
  · have ha := coefA_coef d
    have hb := coefB_coef (show 1 ≤ d by omega)
    exact ⟨fun w _ => ⟨ha.endPhase_tendsto trigL w, hb.endPhase_tendsto trigR w⟩,
      (ha.endPhase_continuous trigL).continuousOn, (hb.endPhase_continuous trigR).continuousOn,
      ha.endPhase_zero trigL, hb.endPhase_zero trigR⟩
  · rcases lt_or_ge W 0 with hW | hW
    · exact ⟨0, fun d M _ _ w hw => absurd (hw.1.trans hw.2) (not_le.2 hW)⟩
    obtain ⟨K1, h1⟩ := match_all (d := 1) (Or.inl rfl) hW
    obtain ⟨K2, h2⟩ := match_all (d := 2) (Or.inr rfl) hW
    refine ⟨max K1 K2, fun d M hd hM w hw => ?_⟩
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hg := (log_sqrt_facts (show 2 ≤ (M : ℝ) + 1 by linarith)).2.2.2.le
    have hw' : |w| ≤ W := by rw [abs_of_nonneg hw.1]; exact hw.2
    rcases hd with rfl | rfl
    · obtain ⟨a, b, c⟩ := h1 M hM w hw'
      exact ⟨a.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hg), b, c.trans (le_max_left _ _)⟩
    · obtain ⟨a, b, c⟩ := h2 M hM w hw'
      exact ⟨a.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hg), b, c.trans (le_max_right _ _)⟩

/-- **Lemma 4.1.** The right phase is `δ_R = 2 S(r) - S(2 r)`, `r = ω/d`. -/
theorem lemma_moment {d : ℕ} (hd : d = 1 ∨ d = 2) {w : ℝ} (hw : 0 ≤ w) :
    deltaR d w = 2 * phaseS (w / d) - phaseS (2 * (w / d)) := right_phase (by omega) hw

/-- The integrals of Lemma A.2 (`lemma_finite`) all converge. -/
theorem finite_integrable (M : ℕ) :
    IntervalIntegrable (finA M) volume 0 (lenL 1 M) ∧
    IntervalIntegrable (fun x => 2 * x * finA M x + finA M x ^ 2) volume 0 (lenL 1 M) ∧
    IntervalIntegrable (fun x => finA M x * finB M x) volume 0 (lenL 1 M) ∧
    IntervalIntegrable (finB M) volume 0 (lenL 1 M) ∧
    IntervalIntegrable (fun x => (lenL 1 M - x) * finB M x) volume 0 (lenL 1 M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (quad_integral (α := fun _ => 0) (β := fun _ => 1) (γ := fun _ => 0) fun i hi x hx => by
      rw [finA_cell hi hx]; ring).1
  · exact (quad_integral (α := fun _ => 0) (β := fun i => 2 * uF 1 M (i + 1)) (γ := fun _ => -1)
      fun i hi x hx => by rw [finA_cell hi hx]; ring).1
  · exact (quad_integral (α := fun _ => 0) (β := fun i => fD M (i + 1)) (γ := fun _ => 0)
      fun i hi x hx => by rw [finA_cell hi hx, finB_cell hi hx]; ring).1
  · exact (quad_integral (α := fun i => fD M (i + 1)) (β := fun _ => 0) (γ := fun _ => 0)
      fun i hi x hx => by rw [finB_cell hi hx]; ring).1
  · exact (quad_integral (α := fun i => fD M (i + 1) * fT M (i + 1)) (β := fun i => fD M (i + 1))
      (γ := fun _ => 0) fun i hi x hx => by
        rw [finB_cell hi hx, lenL, fT, uF_first, uF_first]; ring).1

end SharpHalfGap
