/-
The number of levels of `D` below a fixed energy in one sector.
-/
import PairingMeasurements.SpecLower

namespace PairingMeasurements.Spec

open Finset Module Radial Wave ThreePairings Filter Topology Matrix

variable {S : ℕ} {d : Fin 4 → ℕ} {H : ℤ}

lemma tendsto_bigL_top (d : Fin 4 → ℕ) : Tendsto (bigL d) atTop atTop := by
  have h1 : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := (PairingMeasurements.SectorRow.tendsto_bigL d).add_atTop h1
  refine h2.congr fun b => ?_
  ring

/-- **The number of levels below `E`** is `p L / π + O(L ε)`. -/
theorem levels (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (hH : H ∈ sectors S) (E p : ℝ) (hE : E ≤ tau d 0 H ∧ p = 0 ∨ 0 < p ∧ (logDeriv Complex.Gamma (qh d 0 H + Complex.I * p / 2)).re = E) :
    Tendsto (fun b => (countBelow (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) E : ℝ) / bigL d b) atTop (𝓝 (p / Real.pi)) := by
  obtain ⟨al, be, Δ, C₀, Ct, hbe, hΔ, hC₀, hCt, hq, hsec⟩ := exists_sec hev hH
  have hπ := Real.pi_pos
  have hq0 : 0 < qh d 0 H := by unfold qh; positivity
  have hp0 : 0 ≤ p := by rcases hE with h | h
                         · exact h.2.ge
                         · exact h.1.le
  have hEp : E ≤ mm (qh d 0 H) p := by
    rcases hE with ⟨h, h'⟩ | ⟨-, h⟩
    · rw [h', mm_zero hq0]; exact h
    · rw [← h]; unfold mm
      refine le_of_eq ?_
      change (logDeriv Complex.Gamma _).re = (logDeriv Complex.Gamma _).re
      congr 3; push_cast; ring
  have hEp' : 0 < p → mm (qh d 0 H) p = E := fun h0 => by
    rcases hE with ⟨-, h'⟩ | ⟨-, h⟩
    · exact absurd h' h0.ne'
    · rw [← h]; unfold mm
      change (logDeriv Complex.Gamma _).re = (logDeriv Complex.Gamma _).re
      congr 3; push_cast; ring
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨η, dη⟩ : ∃ η, η = ε * Real.pi / 2 := ⟨_, rfl⟩
  have hη : 0 < η := by rw [dη]; positivity
  have u1 : 0 < mm (qh d 0 H) (p + η) - E := by have := mm_lt hq0 hp0 (by linarith : p < p + η); linarith
  obtain ⟨K₁, n₁, hK₁⟩ := upper_count al be Δ C₀ Ct E (p + η) _ hbe hΔ hC₀ hCt (by linarith) u1 (fun p' hp' => by
    rw [hq]; have := mm_mono hq0 (by linarith : 0 ≤ p + η) hp'; linarith)
  have hlow : ∃ (K₂ : ℝ) (n₂ : ℕ), ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₂ ≤ D.n → 0 ≤ L → ∀ (w : OrthonormalBasis (Fin D.n) ℂ (EuclideanSpace ℂ (Fin D.n))) (e : Fin D.n → ℝ), Dia (opT D P L) w e →
      (p - η) * L / Real.pi - K₂ ≤ ((univ.filter fun j => e j ≤ E).card : ℝ) := by
    by_cases h : η < p
    · have u2 : 0 < E - mm (qh d 0 H) (p - η) := by
        have := mm_lt hq0 (by linarith : 0 ≤ p - η) (by linarith : p - η < p)
        rw [hEp' (by linarith)] at this; linarith
      obtain ⟨K₂, n₂, hK₂⟩ := lower_count al be Δ C₀ Ct E (p - η) _ hbe hΔ hC₀ (by linarith) u2 (fun p' h0 hp' => by
        rw [hq]; have := mm_mono hq0 h0 hp'; linarith)
      exact ⟨K₂, n₂, fun D D' P P' L hs hn _ w e hd => hK₂ D D' P P' L hs hn w e hd⟩
    · refine ⟨0, 0, fun D D' P P' L _ _ hL w e _ => le_trans ?_ (Nat.cast_nonneg _)⟩
      push Not at h
      rw [sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hL) hπ.le
  obtain ⟨K₂, n₂, hK₂⟩ := hlow
  have ev : ∀ᶠ b in atTop, 1 + (|K₁| + |K₂|) * (4 / ε) ≤ bigL d b := (tendsto_bigL_top d).eventually_ge_atTop _
  have goal : ∀ᶠ b in atTop, dist ((countBelow (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) E : ℝ) / bigL d b) (p / Real.pi) < ε := by
    filter_upwards [hsec (max n₁ n₂), ev] with b ⟨D, D', P, P', Ξ, hs, hn, hiso⟩ hL
    obtain ⟨w, e, hd⟩ := exists_dia (D := D) (P := P) (bigL d b)
    rw [hiso.count hd]
    have k1 := le_abs_self K₁
    have k2 := le_abs_self K₂
    have k3 := abs_nonneg K₁
    have k4 := abs_nonneg K₂
    have k5 : 0 ≤ (|K₁| + |K₂|) * (4 / ε) := by positivity
    have hL0 : 0 < bigL d b := by linarith
    have a1 := hK₁ D D' P P' _ hs ((le_max_left _ _).trans hn) w e hd
    have a2 := hK₂ D D' P P' _ hs ((le_max_right _ _).trans hn) hL0.le w e hd
    have k6 : |K₁| + |K₂| ≤ ε / 4 * bigL d b := by
      have := mul_le_mul_of_nonneg_left hL (show 0 ≤ ε / 4 by positivity)
      have e : ε / 4 * (1 + (|K₁| + |K₂|) * (4 / ε)) = ε / 4 + (|K₁| + |K₂|) := by field_simp
      linarith
    have e1 : (p + η) * bigL d b / Real.pi = (p / Real.pi + ε / 2) * bigL d b := by rw [dη]; field_simp
    have e2 : (p - η) * bigL d b / Real.pi = (p / Real.pi - ε / 2) * bigL d b := by rw [dη]; field_simp
    rw [e1] at a1
    rw [e2] at a2
    have hεL := mul_pos hε hL0
    rw [Real.dist_eq, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hL0]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hL0]; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 goal
  exact ⟨N, fun b hb => hN b hb.le⟩

end PairingMeasurements.Spec
