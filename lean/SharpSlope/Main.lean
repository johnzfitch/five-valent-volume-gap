/-
"The Sharp Slope on Every Fixed-Difference Ray", Theorem 1.1 and Theorem 1.2 (a finite-spin region),
from the two interval checks and the calculation for the 11 270 small triples.
-/
import SharpSlope.Extension
import SharpSlope.FiniteMain
import ThreeSpin.Main
import VolumeGap.OperatorGrid

namespace SharpSlope

open Matrix Finset Module.End VolumeGap ThreeSpin

/-! ### Helpers -/

/-- Three spins `A < B < C < 3B` of one class modulo one with `C - B ≥ 3`. -/
lemma sharp_core (h1 : FirstStepCheck) (h2 : LaterStepsCheck) (h3 : SmallTriples) {a b m : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hpar : a % 2 = b % 2) (hm : 3 ≤ m) (hmb : m < b) {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) : 5 / 4 ≤ |μ| := by
  rcases Nat.lt_or_ge b 43 with hb | hb
  · rcases h3 a b m ha hab (by omega) hpar.symm (by omega) hmb with t | ⟨-, t⟩
    · have key := ray_row_bound (R := 16 / 25 * (2 * (m : ℝ) + 1) - 1 / 4) hab hpar (by omega)
        (fun y hy => by
          have h2 := t y hy
          have h3 : (0 : ℚ) < 2 * m + 1 := by positivity
          rw [div_lt_iff₀ h3] at h2
          have h4 : ((rayR b m y + 1 / 4 : ℚ) : ℝ) < ((16 / 25 * (2 * (m : ℚ) + 1) : ℚ) : ℝ) := by
            exact_mod_cast h2
          push_cast at h4
          linarith) hμ h0
      have h5 : (0 : ℝ) < 2 * m + 1 := by positivity
      have h6 : (5 / 4 : ℝ) ^ 2 ≤ μ ^ 2 := by
        by_contra hlt
        push Not at hlt
        nlinarith
      have := sq_le_sq.1 h6
      rwa [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at this
    · refine (ray_lift hab hpar ha hm (fun r hr => ?_) hμ h0).le
      obtain ⟨c, hc⟩ := t r hr
      exact ⟨_, hc.full⟩
  · refine (ray_lift hab hpar ha hm (fun r hr => ?_) hμ h0).le
    obtain ⟨x, hx, hc⟩ := weighted_extension h1 h2 ha hab hpar hb (by omega) hmb hr
    exact shellTestFull_of_represents hab hpar (by omega) hr hx hc

/-! ### FROZEN statements -/

/-- **Theorem 1.1.** Every nonzero level of `U_z`, for three positive spins and every weight, has a
modulus above `√1.53/2`, or it is `±ν_*` at the spins `1/2, 1, 1` with `|M| = 1/2`. -/
theorem sharp_slope (h1 : FirstStepCheck) (h2 : LaterStepsCheck) (h3 : SmallTriples)
    {a : Fin 3 → ℕ} (ha : ∀ i, 1 ≤ a i) {M : ℤ} {μ : ℝ} (hμ : IsUzEigenvalue a M μ) (h0 : μ ≠ 0) :
    SharpLevel a M μ := by
  by_cases hc : (∃ i j, a i % 2 ≠ a j % 2) ∨ ∃ i j, i ≠ j ∧ a i = a j
  · exact three_spin_mixed_or_equal ha hc hμ h0
  push Not at hc
  obtain ⟨hpar, hne⟩ := hc
  -- order the spins
  set σ := Tuple.sort a with hσ
  have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  refine SharpLevel.of_perm σ ?_
  rw [← isUzEigenvalue_perm a σ] at hμ
  have ha' : ∀ i, 1 ≤ (a ∘ σ) i := fun i => ha _
  have hpar' : ∀ i j, (a ∘ σ) i % 2 = (a ∘ σ) j % 2 := fun i j => hpar _ _
  have hne' : ∀ i j, i ≠ j → (a ∘ σ) i ≠ (a ∘ σ) j := fun i j hij => hne _ _ (σ.injective.ne hij)
  have h01 : (a ∘ σ) 0 < (a ∘ σ) 1 := lt_of_le_of_ne (hmono (by decide)) (hne' 0 1 (by decide))
  have h12 : (a ∘ σ) 1 < (a ∘ σ) 2 := lt_of_le_of_ne (hmono (by decide)) (hne' 1 2 (by decide))
  generalize a ∘ σ = d at *
  by_cases hd : d 2 ≤ d 1 + 4 ∨ d 0 ^ 2 ≤ 2 * d 1 ∨ 3 * d 1 ≤ d 2 ∨ (d 0 : ℤ) + |M| ≤ (d 2 : ℤ) - d 1
  · exact three_spin_ordered ha' h01 h12 hpar' hd hμ h0
  push Not at hd
  obtain ⟨d1, -, d3, -⟩ := hd
  have p1 := hpar' 0 1
  have p2 := hpar' 1 2
  obtain ⟨m, hm⟩ : ∃ m, d 2 = d 1 + 2 * m := ⟨(d 2 - d 1) / 2, by omega⟩
  have hμ1 : HasEigenvalue (toLin' (rayMatrix (d 1) (d 1 + 2 * m) (d 0) M)) (2 * μ) := by
    have := (level_iff (a := d) (finRotate 3) (by change (d 1 + d 2) % 2 = 0; omega)).1 hμ
    change HasEigenvalue (toLin' (rayMatrix (d 1) (d 2) (d 0) M)) _ at this
    rwa [hm] at this
  exact .of_five (sharp_core h1 h2 h3 (ha' 0) h01 p1 (by omega) (by omega) hμ1 (by simpa using h0))

/-- Section 1, the display after Theorem 1.1: the slope of the gap along a ray with nonzero levels is
at least `8ν_* = 4√(10 - 6√2)`. -/
theorem ray_slope (h1 : FirstStepCheck) (h2 : LaterStepsCheck) (h3 : SmallTriples) {b c a : ℕ}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (ha : 1 ≤ a) (hbc : (b + c) % 2 = 0) (M : ℤ)
    (hne : rayMatrix b c a M ≠ 0) (a₅ : ℕ → ℕ) (h5 : ∀ S : ℕ, M ≤ S → (a₅ S : ℤ) = S - M) :
    ∃ σ : ℝ, 4 * √(10 - 6 * √2) ≤ σ ∧
      Filter.Tendsto (fun S : ℕ => qmin (gridMatrix 2 2 S b c a (a₅ S)) / (S / 2)) Filter.atTop
        (nhds σ) := by
  set R := rayMatrix b c a M with hR
  have hH : R.IsHermitian := rayMatrix_isHermitian b c a M
  have hM : (a + b + c + M) % 2 = 0 := by
    by_contra h
    refine hne (Matrix.ext fun p _ => ?_)
    have := mem_raySite.1 p.2
    omega
  obtain ⟨μ, hμ, hμ0, hq⟩ := (qmin_isLeast hne hH).1
  have hν : slopeNu ≤ qmin R / 2 := by
    have hU : IsUzEigenvalue ![b, c, a] M (μ / 2) := by
      rw [isUzEigenvalue_iff hbc, mul_div_cancel₀ _ two_ne_zero]; exact hμ
    have ha' : ∀ i, 1 ≤ ![b, c, a] i := fun i => by fin_cases i <;> assumption
    have e : |μ / 2| = qmin R / 2 := by rw [abs_div, abs_two, hq]
    rcases sharp_slope h1 h2 h3 ha' hU (by simpa using hμ0) with ⟨-, h⟩ | h
    · rw [← e, h]
    · rw [← e]; exact (slopeNu_lt.trans h).le
  refine ⟨4 * qmin R, ?_, ?_⟩
  · rw [← eight_slopeNu]; linarith
  obtain ⟨K, hK⟩ := ray_asymptotic b c a M hbc hM hne
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun S : ℕ => (2 * K) * ((S : ℝ))⁻¹) ?_
    (by simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul (2 * K))
  filter_upwards [Filter.eventually_ge_atTop (a + b + c + M.natAbs + 1)] with S hS
  have hS0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have h := hK S (a₅ S) (h5 S (by omega)) (by omega) (by have := h5 S (by omega); omega)
  rw [Real.norm_eq_abs]
  have e : qmin (gridMatrix 2 2 S b c a (a₅ S)) / (S / 2) - 4 * qmin R =
      (qmin (gridMatrix 2 2 S b c a (a₅ S)) - 8 * ((S : ℝ) / 2) * (qmin R / 2)) / (S / 2) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < S / 2), div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  field_simp

/-- **Theorem 1.2 (a finite-spin region).** `A ≤ B ≤ C ≤ D`, `J ≥ 1000 C`, `D ≥ 100 A²`, in doubled
labels `S = 2J`. -/
theorem finite_region (h1 : FirstStepCheck) (h2 : LaterStepsCheck) (h3 : SmallTriples)
    {S a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hS : 1000 * c ≤ S)
    (hd : 50 * a ^ 2 ≤ d) {μ : ℝ} (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S a b c d)) μ)
    (h0 : μ ≠ 0) :
    8 * slopeNu * ((S : ℝ) / 2) < |μ| ∧
      (¬(a = 1 ∧ b = 2 ∧ c = 2 ∧ (S = d + 1 ∨ d = S + 1)) → 4.93 * ((S : ℝ) / 2) < |μ|) := by
  have hS1 : 1000 ≤ S := by omega
  have hSr : (0 : ℝ) < (S : ℝ) / 2 := by
    have : (1000 : ℝ) ≤ S := by exact_mod_cast hS1
    linarith
  by_cases hex : a = 1 ∧ b = 2 ∧ c = 2 ∧ (S = d + 1 ∨ d = S + 1)
  · refine ⟨?_, fun h => absurd hex h⟩
    obtain ⟨rfl, rfl, rfl, h | h⟩ := hex
    · obtain rfl : d = S - 1 := by omega
      exact exceptional_plus (by omega) hμ h0
    · subst h
      exact exceptional_minus (by omega) hμ h0
  · have key := finite_triple h1 h2 h3 ha hab hbc hS hd hex hμ h0
    exact ⟨(mul_lt_mul_of_pos_right slopeNu_lt_493 hSr).trans key, fun _ => key⟩

end SharpSlope
