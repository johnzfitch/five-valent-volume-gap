/-
The levels near the bottom of a sector: the limit.
-/
import PairingMeasurements.SpecBoxLow
import PairingMeasurements.SpecLevels

namespace PairingMeasurements.Spec

open Finset Module Radial Wave ThreePairings Filter Topology Matrix

variable {S : ℕ} {d : Fin 4 → ℕ} {H : ℤ}

/-- The two sectors of a record. -/
lemma record_sector {r : ℕ × ℕ} (h : TwoReflections.IsFixedRecord S r) (hH : H = r.1 ∨ H = -r.1) : H ∈ sectors S := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold sectors
  rcases hH with rfl | rfl
  · exact mem_image.2 ⟨(S + r.1) / 2, mem_range.2 (by omega), by omega⟩
  · exact mem_image.2 ⟨(S - r.1) / 2, mem_range.2 (by omega), by omega⟩

/-- **The levels near the bottom of a sector**: `L² (λ_s - τ_h)` tends to `π² c_h (s + 1)²`. -/
theorem box (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (hH : H ∈ sectors S) (s : ℕ) :
    Tendsto (fun b => bigL d b ^ 2 * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s - tau d 0 H)) atTop
      (𝓝 (Real.pi ^ 2 * (1 / 4 * ∑' k : ℕ, 1 / (qh d 0 H + k) ^ 3) * (s + 1) ^ 2)) := by
  obtain ⟨al, be, Δ, C₀, Ct, hbe, hΔ, hC₀, hCt, hq, hsec⟩ := exists_sec hev hH
  have hq0 : 0 < qh d 0 H := by unfold qh; positivity
  obtain ⟨X₁, dX⟩ : ∃ X₁, X₁ = cq (qh d 0 H) * (Real.pi * (s + 1)) ^ 2 := ⟨_, rfl⟩
  have hX₁ : 0 < X₁ := by rw [dX]; have := cq_pos hq0; positivity
  have eX : Real.pi ^ 2 * (1 / 4 * ∑' k : ℕ, 1 / (qh d 0 H + k) ^ 3) * (s + 1) ^ 2 = X₁ := by rw [dX]; unfold cq; ring
  have eτ : mm (qh d 0 H) 0 = tau d 0 H := mm_zero hq0
  rw [eX, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨C, n₁, hC, hup⟩ := box_upper al be Δ C₀ Ct hbe hΔ hC₀ s
  obtain ⟨X, dX'⟩ : ∃ X, X = max 0 (X₁ - ε / 2) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [dX']; exact le_max_left _ _
  have hXε : X₁ - ε / 2 ≤ X := by rw [dX']; exact le_max_right _ _
  have hXX : X < X₁ := by rw [dX']; exact max_lt hX₁ (by linarith)
  obtain ⟨n₂, hlow⟩ := box_lower al be Δ C₀ Ct hbe hΔ hC₀ hCt s hX0 (by rw [hq, ← dX]; exact hXX)
  have ev : ∀ᶠ b in atTop, 1 + (2 * C / ε) ^ 2 ≤ bigL d b := (tendsto_bigL_top d).eventually_ge_atTop _
  have goal : ∀ᶠ b in atTop, dist (bigL d b ^ 2 * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s - tau d 0 H)) X₁ < ε := by
    filter_upwards [hsec (max (max n₁ n₂) (s + 1)), ev] with b ⟨D, D', P, P', Ξ, hs, hn, hiso⟩ hL
    obtain ⟨w, e, hd⟩ := exists_dia (D := D) (P := P) (bigL d b)
    obtain ⟨hL1, U, hU, hUf⟩ := hup D D' P P' _ hs (((le_max_left _ _).trans (le_max_left _ _)).trans hn)
    obtain ⟨r0, r1, r2, r4, r6⟩ := rho_facts hL1
    have hL0 : 0 < bigL d b := by linarith
    have a1 := hiso.lowest_le hd ⟨U, hU, hUf⟩
    have a2 := hiso.le_lowest hd ((le_max_right _ _).trans hn) (y := mm ((al - be + 1) / 2) 0 + X / bigL d b ^ 2) fun x hx =>
      (card_le_card fun j hj => mem_filter.2 ⟨mem_univ j, (mem_filter.1 hj).2.trans hx.le⟩).trans (hlow D D' P P' _ hs (((le_max_right _ _).trans (le_max_left _ _)).trans hn) w e hd)
    rw [hq, eτ] at a1 a2
    rw [← dX] at a1
    set lam := lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s with hlam
    set L := bigL d b with hLdef
    set ρ := (√L)⁻¹ with hρ
    have e4 : L ^ 2 * ρ ^ 4 = 1 := by rw [r4]; field_simp
    have hL2 : 0 < L ^ 2 := by positivity
    have b1 : L ^ 2 * (lam - tau d 0 H) ≤ X₁ + C * ρ := by
      have := mul_le_mul_of_nonneg_left (show lam - tau d 0 H ≤ X₁ * ρ ^ 4 + C * ρ ^ 5 by linarith) hL2.le
      refine this.trans (le_of_eq ?_)
      calc L ^ 2 * (X₁ * ρ ^ 4 + C * ρ ^ 5) = (L ^ 2 * ρ ^ 4) * (X₁ + C * ρ) := by ring
        _ = _ := by rw [e4, one_mul]
    have b2 : X ≤ L ^ 2 * (lam - tau d 0 H) := by
      have := mul_le_mul_of_nonneg_left (show X / L ^ 2 ≤ lam - tau d 0 H by linarith) hL2.le
      rwa [mul_div_cancel₀ _ hL2.ne'] at this
    have b3 : C * ρ < ε := by
      have k0 : 0 ≤ 2 * C / ε := by positivity
      have k1 : 2 * C / ε ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
      have hsL : 0 < √L := Real.sqrt_pos.2 hL0
      rw [div_le_iff₀ hε] at k1
      rw [hρ, ← div_eq_mul_inv, div_lt_iff₀ hsL]
      nlinarith [mul_pos hε hsL]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 goal
  exact ⟨N, fun b hb => hN b hb.le⟩

end PairingMeasurements.Spec
