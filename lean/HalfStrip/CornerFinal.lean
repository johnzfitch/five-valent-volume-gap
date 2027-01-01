/-
The corner with two zero traces, part 19: the terms with derivatives of the logarithmic cutoff stay bounded in `L²`, so the localised pair is a
weak limit of pairs of the graph.
-/
import HalfStrip.CornerTest

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- The terms of `ps…` with derivatives of `η`. -/
noncomputable def rS (θ η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 2 * (θ p.1 * θ p.2 * (deriv η (p.1 * p.2) * p.2))

noncomputable def rT (θ η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 2 * (θ p.1 * θ p.2 * (deriv η (p.1 * p.2) * p.1))

noncomputable def rST (θ η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 2 * (deriv θ p.1 * θ p.2 * (deriv η (p.1 * p.2) * p.1) +
  θ p.1 * deriv θ p.2 * (deriv η (p.1 * p.2) * p.2) + θ p.1 * θ p.2 * (deriv η (p.1 * p.2) + p.1 * p.2 * deriv (deriv η) (p.1 * p.2)))

/-- The weight compensates the logarithmic cutoff. -/
theorem wt_lower {N γ₁ p : ℝ} (hN : 1 ≤ N) (hp : 0 < p) (h : Real.exp (-(2 * N)) ≤ p) : 1 / p ≤ Real.exp 4 * wt 0 γ₁ (1 / 2 - 1 / N) p := by
  have hN0 : 0 < N := by linarith
  have h1 : p ^ (-(2 / N)) ≤ Real.exp 4 := by
    calc p ^ (-(2 / N)) ≤ Real.exp (-(2 * N)) ^ (-(2 / N)) := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h (by simp only [Left.neg_nonpos_iff]; positivity)
      _ = Real.exp 4 := by rw [← Real.exp_mul]; congr 1; field_simp; norm_num
  have h2 : wt 0 γ₁ (1 / 2 - 1 / N) p = p⁻¹ * p ^ (2 / N) := by
    rw [wt, zero_mul, add_zero, show 2 * (1 / 2 - 1 / N) = 1 - 2 / N by ring, Real.rpow_sub hp, Real.rpow_one, inv_div, div_eq_mul_inv, mul_comm]
  have h3 : p ^ (-(2 / N)) * p ^ (2 / N) = 1 := by rw [← Real.rpow_add hp]; simp
  rw [h2, one_div]
  calc p⁻¹ = p⁻¹ * (p ^ (-(2 / N)) * p ^ (2 / N)) := by rw [h3, mul_one]
    _ ≤ p⁻¹ * (Real.exp 4 * p ^ (2 / N)) := by gcongr
    _ = _ := by ring

theorem one_le_wt {γ₁ γ₂ : ℝ} (h : 0 ≤ γ₂) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : 1 ≤ wt 0 γ₁ γ₂ p := by
  rw [wt, zero_mul, add_zero]
  exact (one_le_inv₀ (by positivity)).2 (Real.rpow_le_one hp.le hp1 (by positivity))

theorem co_r {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) : ∃ A, 0 ≤ A ∧ ∀ N, 8 ≤ N → ∀ γ₁,
    Co (wt 0 γ₁ (1 / 2 - 1 / N)) (A / N ^ 2) (fun _ => 0) (rS (thr ρ) (eta N)) (rT (thr ρ) (eta N)) (rST (thr ρ) (eta N)) := by
  obtain ⟨D, hD0, hD⟩ := exists_ST_bound
  obtain ⟨T, hT0, hT⟩ := exists_deriv_thr hρ
  refine ⟨(2 * D * (2 * T + 1)) ^ 2 * Real.exp 4, by positivity, fun N hN γ₁ => ?_⟩
  have hN0 : 0 < N := by linarith
  have hθ : ContDiff ℝ ∞ (thr ρ) := contDiff_thr ρ (k := ⊤)
  have hηs := contDiff_eta hN0
  have h1 := hθ.continuous
  have h2 : Continuous (deriv (thr ρ)) := hθ.continuous_deriv (by simp)
  have h4 : Continuous (deriv (eta N)) := hηs.continuous_deriv (by simp)
  have h5 : Continuous (deriv (deriv (eta N))) := (contDiff_infty_iff_deriv.1 hηs).2.continuous_deriv (by simp)
  set w := wt 0 γ₁ (1 / 2 - 1 / N) with hw
  set δ := Real.exp (-(2 * N)) with hδ
  have z1 : ∀ x < δ, deriv (eta N) x = 0 := fun x hx => deriv_zero_of (fun y hy => eta_zero (le_of_lt hy)) hx
  have hpos : ∀ p : ℝ, 0 < p → 0 < w p := fun p hp => by rw [hw]; unfold wt; positivity
  -- the vanishing
  have hz : ∀ p ∈ strip, ¬(p ∈ box ρ ρ ∧ δ ≤ p.1 * p.2) → rS (thr ρ) (eta N) p = 0 ∧ rT (thr ρ) (eta N) p = 0 ∧ rST (thr ρ) (eta N) p = 0 := by
    intro p hp h
    have h' : ρ < p.1 ∨ ρ < p.2 ∨ p.1 * p.2 < δ := by
      by_contra h1
      push Not at h1
      exact h ⟨⟨⟨hp.1, h1.1⟩, hp.2.1, h1.2.1⟩, h1.2.2⟩
    simp only [rS, rT, rST]
    rcases h' with h1 | h1 | h1
    · rw [thr_zero hρ h1.le, deriv_thr_zero hρ h1]; simp
    · rw [thr_zero hρ h1.le, deriv_thr_zero hρ h1]; simp
    · rw [z1 _ h1, deriv_zero_of z1 h1]; simp
  -- a bound `|g| ≤ B v / p` gives the bound of the square
  have key : ∀ (g v u : ℝ × ℝ → ℝ), (∀ p ∈ strip, ¬(p ∈ box ρ ρ ∧ δ ≤ p.1 * p.2) → g p = 0) → (∀ p ∈ strip, 0 ≤ u p) →
      (∀ p ∈ box ρ ρ, |g p| ≤ 2 * D * (2 * T + 1) / N * (v p / (p.1 * p.2))) →
      (∀ p ∈ strip, (v p / (p.1 * p.2)) ^ 2 = 1 / (p.1 * p.2) * u p) →
      ∀ p ∈ strip, g p ^ 2 ≤ (2 * D * (2 * T + 1)) ^ 2 * Real.exp 4 / N ^ 2 * (w (p.1 * p.2) * u p) := fun g v u a1 a2 a3 a4 p hp => by
    have hp0 : 0 < p.1 * p.2 := mul_pos hp.1 hp.2.1
    have u0 := a2 p hp
    by_cases h : p ∈ box ρ ρ ∧ δ ≤ p.1 * p.2
    · rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (a3 p h.1) 2).trans ?_
      rw [mul_pow, a4 p hp, div_pow]
      have := wt_lower (γ₁ := γ₁) (by linarith : 1 ≤ N) hp0 h.2
      calc _ ≤ (2 * D * (2 * T + 1)) ^ 2 / N ^ 2 * (Real.exp 4 * w (p.1 * p.2) * u p) := by gcongr
        _ = _ := by ring
    · rw [a1 p hp h, zero_pow two_ne_zero]
      have := (hpos _ hp0).le
      positivity
  have hb : ∀ p ∈ box ρ ρ, 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ 1 ∧ p.2 ≤ 1 := fun p hp => ⟨hp.1.1, hp.2.1, hp.1.2.trans hρ1, hp.2.2.trans hρ1⟩
  have ht1 : ∀ x, |thr ρ x| ≤ 1 := abs_thr_le ρ
  have hTT : ∀ p : ℝ × ℝ, |thr ρ p.1 * thr ρ p.2| ≤ 1 := fun p => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (ht1 _)).trans (ht1 _)
  have hE : ∀ p ∈ box ρ ρ, |deriv (eta N) (p.1 * p.2)| ≤ D / N / (p.1 * p.2) ∧
      |deriv (eta N) (p.1 * p.2) + p.1 * p.2 * deriv (deriv (eta N)) (p.1 * p.2)| ≤ D / N / (p.1 * p.2) := fun p hp =>
    eta_bounds (by linarith) hD (mul_pos hp.1.1 hp.2.1)
  have hbS : ∀ p ∈ box ρ ρ, |rS (thr ρ) (eta N) p| ≤ 2 * D * (2 * T + 1) / N * (p.2 / (p.1 * p.2)) := fun p hp => by
    obtain ⟨a, b, a', b'⟩ := hb p hp
    rw [rS, abs_mul, abs_mul, abs_mul (deriv _ _), abs_two, abs_of_pos b]
    calc _ ≤ 2 * (1 * (D / N / (p.1 * p.2) * p.2)) := by gcongr; exacts [hTT p, (hE p hp).1]
      _ = 2 * D * 1 / N * (p.2 / (p.1 * p.2)) := by ring
      _ ≤ _ := by gcongr; linarith
  have hbT : ∀ p ∈ box ρ ρ, |rT (thr ρ) (eta N) p| ≤ 2 * D * (2 * T + 1) / N * (p.1 / (p.1 * p.2)) := fun p hp => by
    obtain ⟨a, b, a', b'⟩ := hb p hp
    rw [rT, abs_mul, abs_mul, abs_mul (deriv _ _), abs_two, abs_of_pos a]
    calc _ ≤ 2 * (1 * (D / N / (p.1 * p.2) * p.1)) := by gcongr; exacts [hTT p, (hE p hp).1]
      _ = 2 * D * 1 / N * (p.1 / (p.1 * p.2)) := by ring
      _ ≤ _ := by gcongr; linarith
  have hbST : ∀ p ∈ box ρ ρ, |rST (thr ρ) (eta N) p| ≤ 2 * D * (2 * T + 1) / N * (1 / (p.1 * p.2)) := fun p hp => by
    obtain ⟨a, b, a', b'⟩ := hb p hp
    obtain ⟨E1, E2⟩ := hE p hp
    set E := D / N / (p.1 * p.2) with hEd
    have hE0 : 0 ≤ E := by positivity
    have t1 : |deriv (thr ρ) p.1 * thr ρ p.2 * (deriv (eta N) (p.1 * p.2) * p.1)| ≤ T * 1 * (E * 1) := by
      rw [abs_mul, abs_mul, abs_mul (deriv (eta N) _), abs_of_pos a]; gcongr; exacts [hT _, ht1 _]
    have t2 : |thr ρ p.1 * deriv (thr ρ) p.2 * (deriv (eta N) (p.1 * p.2) * p.2)| ≤ 1 * T * (E * 1) := by
      rw [abs_mul, abs_mul, abs_mul (deriv (eta N) _), abs_of_pos b]; gcongr; exacts [ht1 _, hT _]
    have t3 : |thr ρ p.1 * thr ρ p.2 * (deriv (eta N) (p.1 * p.2) + p.1 * p.2 * deriv (deriv (eta N)) (p.1 * p.2))| ≤ 1 * E := by
      rw [abs_mul]; gcongr; exact hTT p
    rw [rST, abs_mul, abs_two]
    calc _ ≤ 2 * (T * 1 * (E * 1) + 1 * T * (E * 1) + 1 * E) := by
          refine mul_le_mul_of_nonneg_left ?_ two_pos.le
          exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
      _ = _ := by rw [hEd]; ring
  have q1 : ∀ p ∈ strip, 0 < p.1 ∧ 0 < p.2 := fun p hp => ⟨hp.1, hp.2.1⟩
  refine ⟨measurable_const, by unfold rS; fun_prop, by unfold rT; fun_prop, by unfold rST; fun_prop, fun p hp => ?_,
    key _ (fun p => p.2) _ (fun p hp h => (hz p hp h).1) (fun p hp => ?_) hbS (fun p hp => ?_),
    key _ (fun p => p.1) _ (fun p hp h => (hz p hp h).2.1) (fun p hp => ?_) hbT (fun p hp => ?_), fun p hp => ?_⟩
  · obtain ⟨a, b⟩ := q1 p hp
    have := (hpos _ (mul_pos a b)).le
    unfold den; rw [zero_pow two_ne_zero]; positivity
  · obtain ⟨a, b⟩ := q1 p hp; positivity
  · obtain ⟨a, b⟩ := q1 p hp; field_simp
  · obtain ⟨a, b⟩ := q1 p hp; positivity
  · obtain ⟨a, b⟩ := q1 p hp; field_simp
  · rw [div_eq_mul_one_div (w _)]
    refine key _ (fun _ => 1) (fun p => 1 / (p.1 * p.2)) (fun p hp h => (hz p hp h).2.2) (fun p hp => ?_) hbST (fun p hp => ?_) p hp
    · obtain ⟨a, b⟩ := q1 p hp; positivity
    · obtain ⟨a, b⟩ := q1 p hp; ring

/-- The primitives on the box see only the values on the box. -/
theorem prim_indicator {ρ : ℝ} (h : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ box ρ ρ) :
    (box ρ ρ).indicator h p = h p ∧ sprim ((box ρ ρ).indicator h) p = sprim h p ∧ tprimC ((box ρ ρ).indicator h) p = tprimC h p ∧
      dprim ((box ρ ρ).indicator h) p = dprim h p := by
  refine ⟨indicator_of_mem hp h, ?_, ?_, ?_⟩
  · exact setIntegral_congr_fun measurableSet_Ioc fun x hx => indicator_of_mem (show (x, p.2) ∈ box ρ ρ from ⟨⟨hx.1, hx.2.trans hp.1.2⟩, hp.2⟩) h
  · exact setIntegral_congr_fun measurableSet_Ioc fun x hx => indicator_of_mem (show (p.1, x) ∈ box ρ ρ from ⟨hp.1, hx.1, hx.2.trans hp.2.2⟩) h
  · exact setIntegral_congr_fun (measurableSet_box _ _) fun x hx => indicator_of_mem (box_subset hp hx) h

end HalfStrip.Corner
