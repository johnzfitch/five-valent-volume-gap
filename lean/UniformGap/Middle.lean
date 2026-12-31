/-
"A Uniform Volume Gap at Equal Weights", Section 7, Proposition 7.1 (the lower estimate in the middle range).
-/
import UniformGap.Corner
import UniformGap.MiddleMult
import UniformGap.MiddleNeighbours
import UniformGap.MiddleInfimum

namespace UniformGap

open VolumeGap Finset

variable (c : Spins)

/-! ### FROZEN statements -/

/-- `T_i = e + s + δ` with `e = A - c`, `c = |Q - h|`, `s = x - σ(w - h)`, `σ = 1` if `Q ≥ h` and
`-1` otherwise. -/
noncomputable def Spins.midT (i : ℤ × ℤ) : ℝ :=
  open Classical in
  c.A - |c.Q - c.h| + (ex i - (if c.h ≤ c.Q then 1 else -1) * (ew i - c.h)) + c.del i

variable {c}

/-- **Proposition 7.1.** In the middle range `Q ≤ A + h < P + 2H`, so the simultaneous addition does not
occur and `N_i` is the cost of the base multiplier. -/
theorem middle (hc : c.Pairing) (hmid : |c.Q - c.h| ≤ c.A) :
    ∃ (α β : ℝ → ℝ) (b : ℤ × ℤ → ℝ), c.TgtSigns α β ∧
      (∀ i ∈ c.low, CoeffBound α β i (b i) ∧ b i ≤ 5 * min (ex i) (c.midT i) ∧
        3 / 10 ^ 7 * c.M ≤ c.W α β i ∧
        b i ^ 2 * c.N i / (c.K ^ 2 * c.W α β i) ≤
          10 ^ 10 * (1 + c.h / c.K * c.chi + min c.A c.Q / c.B)) ∧
      (c.h ≤ c.A / 100 → ∀ i ∈ c.low,
        c.B * c.K / 10 ^ 9 * max (c.h / c.A) (1 / √c.h) ≤ c.rho i * c.W α β i) ∧
      (c.A / 100 ≤ c.h → c.CornerHyp α β b) := by
  have hsign := mid_signs hc hmid
  obtain ⟨hK, -, -, -, -, -, -, -, hM1, hM2⟩ := scales hc
  obtain ⟨hB, -⟩ := pairing_basic hc
  have hchi := (chi_bounds hc).1
  have key : ∀ i ∈ c.low, CoeffBound (midAlpha c) (midBeta c) i (5 * min (ex i) (c.midT i)) ∧
      3 / 10 ^ 7 * c.M ≤ c.W (midAlpha c) (midBeta c) i ∧
      (5 * min (ex i) (c.midT i)) ^ 2 * c.N i / (c.K ^ 2 * c.W (midAlpha c) (midBeta c) i) ≤
        10 ^ 10 * (1 + c.h / c.K * c.chi + min c.A c.Q / c.B) ∧
      (c.h ≤ c.A / 100 → c.B * c.K / 10 ^ 9 * max (c.h / c.A) (1 / √c.h) ≤
        c.rho i * c.W (midAlpha c) (midBeta c) i) ∧
      (ex i ≤ c.A / 2 → c.B / 10 ^ 4 ≤ c.W (midAlpha c) (midBeta c) i) ∧
      (ex i ≤ c.A / 8 → c.A ^ 4 / (512 * ex i ^ 3) ≤ c.W (midAlpha c) (midBeta c) i) := by
    intro i hi
    obtain ⟨e, R, et, r, s, a, ds, Cy, X₂, Y₂, E, T, p, q, c₁, c₂, H⟩ := midSite hc hmid hi
    have hT : T = c.midT i := by
      rw [H.hT, H.he, H.hs]; unfold Spins.midT midSign; ring
    rw [← hT]
    obtain ⟨w1, w2⟩ := mid_weight H
    have hcost := mid_cost hc hmid hi H
    have hE := H.E0
    have hx := H.x2
    have hW0 : 0 < c.W (midAlpha c) (midBeta c) i := by linarith
    have hK0 : 0 < c.K := by have := H.A2; have := H.h1; have := H.Q1; linarith
    have hF : 0 ≤ 1 + c.h / c.K * c.chi + min c.A c.Q / c.B := by
      have := H.A2; have := H.h1; have := H.Q1
      have : 0 ≤ min c.A c.Q := le_min (by linarith) (by linarith)
      positivity
    refine ⟨mid_coeff H, by linarith, ?_, fun hh => mid_infimum hc hi hh H w1 (w2 hh), fun h2 => ?_, fun h2 => ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      set F := 1 + c.h / c.K * c.chi + min c.A c.Q / c.B
      have h3 : c.K ^ 2 * (E * F) ≤ c.K ^ 2 * (20 * c.W (midAlpha c) (midBeta c) i * F) := by
        have h4 : E ≤ 20 * c.W (midAlpha c) (midBeta c) i := by linarith
        gcongr
      linarith
    · -- `d_* ≥ 1`
      obtain ⟨e1, e2, e3, e4, e5, e6, hE'⟩ := H.E_parts
      have h3 : 1 ≤ ds := by
        have h4 := H.ds_ge; have h5 := H.hdel; have h6 := H.s1; have h7 := H.A2
        have h8 : 1 * c.A ≤ ds * c.A := by linarith
        exact le_of_mul_le_mul_right h8 (by linarith)
      have h4 : 1 * c.M ≤ ds * c.M := by gcongr; linarith
      linarith
    · obtain ⟨i1, i2, i3, i4⟩ := H.X_small h2
      obtain ⟨j1, -⟩ := H.small_E (by linarith)
      have hV : 0 ≤ c.h * c.V i := mul_nonneg (by linarith [H.h1]) H.V0
      have heA : 0 ≤ e * c.A := mul_nonneg H.e0 (by linarith)
      have h3 : c.X i ≤ 20 * c.W (midAlpha c) (midBeta c) i := by linarith
      rw [div_le_iff₀ (by positivity)]
      have h4 : 2 * ex i ^ 3 * c.X i ≤ 2 * ex i ^ 3 * (20 * c.W (midAlpha c) (midBeta c) i) := by gcongr
      have : 0 ≤ ex i ^ 3 * c.W (midAlpha c) (midBeta c) i := by positivity
      linarith
  refine ⟨midAlpha c, midBeta c, fun i => 5 * min (ex i) (c.midT i), hsign, fun i hi => ?_, fun hh i hi => ?_, fun hh => ?_⟩
  · obtain ⟨k1, k2, k3, -⟩ := key i hi
    exact ⟨k1, le_rfl, k2, k3⟩
  · exact (key i hi).2.2.2.1 hh
  · refine ⟨hsign, fun i hi => ?_⟩
    obtain ⟨k1, k2, k3, -, k5, k6⟩ := key i hi
    refine ⟨k1, by linarith, ?_, k3.trans ?_, k5, k6⟩
    · have := min_le_left (ex i) (c.midT i)
      show 5 * min (ex i) (c.midT i) ≤ 5 * ex i
      linarith
    · have hA := (cut_position hc).1
      have hm := (pairing_basic hc).2.1
      have h1 := one_le_h hc; have hQ := one_le_Q hc
      have hAP : c.A = c.P + 1 / 2 := rfl
      have h2 : c.h / c.K ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have h3 : c.h / c.K * c.chi ≤ 1 * c.chi := by gcongr
      gcongr
      linarith

end UniformGap
