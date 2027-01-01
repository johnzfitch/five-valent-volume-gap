/-
The energy above the bottom controls the mass at both ends.
-/
import PairingMeasurements.SpecUpper
import PairingMeasurements.SpecOverlap

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Box Wave PairingMeasurements.Frame

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

lemma digamma_real {x : ℝ} (hx : 0 < x) : Complex.digamma (x : ℂ) = dg x := by
  have h := digamma_line hx 0
  have h2 : dgi x 0 = 0 := by
    have := norm_dgi hx 0
    rw [abs_zero, zero_mul] at this
    exact norm_le_zero_iff.1 this
  rw [h2] at h
  simpa using h

lemma tau_real (D : Dat) : tauC D (sg D) = (D.tau (sg D) : ℂ) := by
  obtain ⟨g1, g2, g3⟩ := sg_lt D
  have h0 := D.al_nonneg
  have h1 := A_pos D
  have h2 := D.hC
  have h3 : (0 : ℝ) < D.n := by exact_mod_cast D.hn
  unfold tauC Dat.tau
  rw [show (D.al : ℂ) + 1 - sg D = ((D.al + 1 - sg D : ℝ) : ℂ) by push_cast; ring, show (D.A : ℂ) + sg D = ((D.A + sg D : ℝ) : ℂ) by push_cast; ring, show (sg D : ℂ) - D.be = ((sg D - D.be : ℝ) : ℂ) by push_cast; ring,
    show (D.C : ℂ) + 1 - sg D = ((D.C + 1 - sg D : ℝ) : ℂ) by push_cast; ring, digamma_real (by linarith), digamma_real (by linarith), digamma_real (by linarith), digamma_real (by linarith)]
  push_cast; ring

/-- **The energy controls the ends.** -/
theorem coer (al be Δ C₀ Ct : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → ∀ v : ℕ → ℂ,
    c * ends D P v ≤ En D P L v - (mm ((al - be + 1) / 2) 0 - C / D.n) * nsq D v := by
  obtain ⟨c₁, _, h1, -, p1⟩ := pot_bounds al be
  obtain ⟨c₂, _, h2, -, p2⟩ := pot_bounds ((al - be + Δ) / 2) ((be - al + Δ) / 2)
  obtain ⟨C, hC, ht⟩ := tau_near al be Δ C₀ le_rfl
  refine ⟨min c₁ c₂, C, lt_min h1 h2, hC, fun D D' P P' L h v => ?_⟩
  have hD' := h.par.dual h.two
  obtain ⟨g1, g2, -⟩ := sg_lt D
  have ex := Positive.exact_lower h.two.sys g1 g2 v
  have t := ht D h.par L h.hL 0 (by simp)
  rw [Complex.ofReal_zero, mul_zero, add_zero, mul_zero, tau_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, show ga D = (al - be + 1) / 2 by rw [ga_eq, h.par.al, h.par.be]] at t
  have t1 := (abs_le.1 t).1
  have hN : 0 ≤ nsq D v := sum_nonneg fun i _ => sq_nonneg _
  have t2 := mul_le_mul_of_nonneg_right (show mm ((al - be + 1) / 2) 0 - C / D.n ≤ D.tau (sg D) - L by linarith) hN
  have a1 : min c₁ c₂ * ∑ i ∈ range D.n, ‖v i‖ ^ 2 / (1 + i) ≤ ∑ i ∈ range D.n, Real.log (1 + D.ell i) * ‖v i‖ ^ 2 - ∑ i ∈ range D.n, Psi (sg D) (D.ell i) * ‖v i‖ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have := (p1 D h.par.al h.par.be i).1
    have h3 : min c₁ c₂ / (1 + i) ≤ pot D i := (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans this
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖v i‖)
    unfold pot at this
    calc min c₁ c₂ * (‖v i‖ ^ 2 / (1 + i)) = min c₁ c₂ / (1 + i) * ‖v i‖ ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have a2 : min c₁ c₂ * ∑ κ ∈ range D.n, ‖tv D P v κ‖ ^ 2 / (1 + κ) ≤ ∑ κ ∈ range D.n, Real.log (1 + D.kay κ) * ‖tv D P v κ‖ ^ 2 - ∑ κ ∈ range D.n, Psi (D.sig - sg D) (D.kay κ) * ‖tv D P v κ‖ ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun κ _ => ?_
    have := (p2 D' hD'.al hD'.be κ).1
    have h3 : min c₁ c₂ / (1 + κ) ≤ pot D' κ := (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans this
    have := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖tv D P v κ‖)
    unfold pot at this
    rw [h.two.sg_eq, h.two.ell_eq] at this
    calc min c₁ c₂ * (‖tv D P v κ‖ ^ 2 / (1 + κ)) = min c₁ c₂ / (1 + κ) * ‖tv D P v κ‖ ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have e : ∀ κ, Positive.trans D (wgt D) P v κ = tv D P v κ := fun _ => rfl
  simp only [e] at ex
  unfold ends En
  change D.tau (sg D) * nsq D v ≤ _ at ex
  rw [mul_add]; linarith

/-- Vectors with a small energy have a small mass at the ends. -/
lemma ends_low (al be Δ C₀ Ct : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → ∀ v : ℕ → ℂ, ∀ x : ℝ, 0 ≤ x → En D P L v ≤ (mm ((al - be + 1) / 2) 0 + x) * nsq D v → ends D P v ≤ C * (x + 1 / D.n) * nsq D v := by
  obtain ⟨c, C, hc, hC, h⟩ := coer al be Δ C₀ Ct
  refine ⟨(1 + C) / c, by positivity, fun D D' P P' L hs v x hx hv => ?_⟩
  have h1 := h D D' P P' L hs v
  have hN : 0 ≤ nsq D v := sum_nonneg fun i _ => sq_nonneg _
  have he := (ends_le hs.two.sys v).1
  have hn : (0 : ℝ) < D.n := by exact_mod_cast D.hn
  have h2 : c * ends D P v ≤ (x + C / D.n) * nsq D v := by linarith
  have h4 : x + C / D.n ≤ (1 + C) * (x + 1 / D.n) := by
    have : 0 ≤ 1 / (D.n : ℝ) := by positivity
    have h5 : C / D.n = C * (1 / D.n) := by ring
    nlinarith [mul_nonneg hC hx]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc]
  have := mul_le_mul_of_nonneg_right h4 hN
  linarith

end PairingMeasurements.Spec
