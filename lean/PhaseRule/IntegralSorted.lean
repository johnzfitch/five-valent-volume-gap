/-
The effective length of the first level from the sorted spins `0 ≤ y ≤ z ≤ w`: the three differences of pair sums are `|y - (w - z)|`,
`y + (w - z)` and `w + z - y`.
-/
import PhaseRule.IntegralLength
import PhaseRule.IntegralCost
import FreeEnd.RulesSorted

namespace PhaseRule.IntegralSorted

open HalfStrip FreeEnd FixedDifferences IntegralLength IntegralCost Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-- The estimate `|a / f(c) - (L + s)| ≤ C / L²` for small `c`. -/
def Est (f : ℝ → ℝ) (a s : ℝ) : Prop := ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀, |a / f c - (len c + s)| ≤ C / len c ^ 2

theorem Est.congr {f g : ℝ → ℝ} {a s : ℝ} (h : Est f a s) (hfg : ∀ c, 0 < c → f c = g c) : Est g a s := by
  obtain ⟨C, c₀, hc₀, h⟩ := h
  exact ⟨C, c₀, hc₀, fun c hc => by rw [← hfg c hc.1]; exact h c hc⟩

/-- The constant `4 - 5 log 2 - γ`. -/
noncomputable def base : ℝ := 4 - 5 * Real.log 2 - Real.eulerMascheroniConstant

/-- Half-odd common spin, from a pattern. -/
theorem half_sigma (hpar : (lam - dn) % 2 = 0) (hdn : Odd dn) [Decidable (Xor (dn < 2 * m) (0 < lam))] :
    HasLength (fun c => sigma m (dn / 2) lam (Even dn) c 0) (if Xor (dn < 2 * m) (0 < lam) then Real.pi / 2 else Real.pi)
      (base - ((harmonic ((2 * m + dn - 1) / 2) : ℝ) + harmonic (((2 * m - dn : ℤ).natAbs - 1) / 2) + harmonic ((lam.natAbs - 1) / 2))) := by
  have h := hasLength_of_estimate ?_ (estimate_half (m := m) hpar hdn)
  · rwa [RulesFirst.beta_one hpar hdn, Slope.slope_half hpar hdn] at h
  · exact Rule.beta_pos ⟨one_pos, by obtain ⟨n, rfl⟩ := hdn; simp only; omega⟩

theorem half_spin {o : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4)) (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)))
    (hdn : Odd dn) [Decidable (Xor (dn < 2 * m) (0 < lam))] :
    HasLength (fun c => spinSigma o c 0) (if Xor (dn < 2 * m) (0 < lam) then Real.pi / 2 else Real.pi)
      (base - ((harmonic ((2 * m + dn - 1) / 2) : ℝ) + harmonic (((2 * m - dn : ℤ).natAbs - 1) / 2) + harmonic ((lam.natAbs - 1) / 2))) :=
  (half_sigma (parity_of_pattern h) hdn).congr fun _ hc => (spinSigma_eq π h hc 0).symm

/-- Integral common spin with the first limit `π`, from a pattern. -/
theorem int_spin {o : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4)) (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)))
    (hdn : Even dn) (hmn : 2 * m ≤ dn) (h1 : Xor (dn = 2 * m ∧ m ≠ 0) (lam = 0)) :
    Est (fun c => spinSigma o c 0) Real.pi
      (2 - Real.eulerMascheroniConstant - (cost (m + dn / 2) + cost (m - dn / 2 : ℤ).natAbs + cost (lam.natAbs / 2))) := by
  have hpar := parity_of_pattern h
  have h2 := estimate_int hpar hdn hmn h1
  rw [Slope.slope_one hpar hdn] at h2
  exact Est.congr (f := fun c => sigma m (dn / 2) lam (Even dn) c 0) h2 fun c hc => (spinSigma_eq π h hc 0).symm

/-- Half-odd common spin with the first limit `π / 2`. -/
theorem sorted_half {y z w : ℕ} (h1 : y ≤ z) (h2 : z ≤ w) (hJ : (y + z + w) % 2 = 1) (h : w - z < y) :
    HasLength (fun c => spinSigma ![0, y, z, w] c 0) (Real.pi / 2) (base - ((harmonic ((y + z - w - 1) / 2) : ℝ) +
      harmonic ((y + w - z - 1) / 2) + harmonic ((w + z - y - 1) / 2))) := by
  classical
  by_cases hy : y % 2 = 0
  · have h3 : HasPattern (y / 2) (w - z) ((y : ℤ) - (z + w)) (![0, y, z, w] ((1 : Equiv.Perm (Fin 4)) 0)) (![0, y, z, w] ((1 : Equiv.Perm (Fin 4)) 1))
        (![0, y, z, w] ((1 : Equiv.Perm (Fin 4)) 2)) (![0, y, z, w] ((1 : Equiv.Perm (Fin 4)) 3)) := by
      change |((0 : ℕ) : ℤ) - y| = _ ∧ |(z : ℤ) - w| = _ ∧ ((0 : ℕ) : ℤ) + y - (z + w) = _
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      omega
    have h4 := half_spin 1 h3 (Nat.odd_iff.2 (by omega))
    rw [ite_eq_left (by rw [Xor]; omega)] at h4
    rw [show (2 * (y / 2) + (w - z) - 1) / 2 = (y + w - z - 1) / 2 by omega,
      show ((2 * ((y / 2 : ℕ) : ℤ) - (w - z : ℕ)).natAbs - 1) / 2 = (y + z - w - 1) / 2 by omega,
      show (((y : ℤ) - (z + w)).natAbs - 1) / 2 = (w + z - y - 1) / 2 by omega, add_comm (harmonic ((y + w - z - 1) / 2) : ℝ)] at h4
    exact h4
  · have h3 : HasPattern ((w - z) / 2) y ((z : ℤ) + w - y) (![0, y, z, w] ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 0))
        (![0, y, z, w] ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1))
        (![0, y, z, w] ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2))
        (![0, y, z, w] ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3)) := by
      change |(z : ℤ) - w| = _ ∧ |((0 : ℕ) : ℤ) - y| = _ ∧ (z : ℤ) + w - (((0 : ℕ) : ℤ) + y) = _
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      omega
    have h4 := half_spin _ h3 (Nat.odd_iff.2 (by omega))
    rw [ite_eq_left (by rw [Xor]; omega)] at h4
    rw [show (2 * ((w - z) / 2) + y - 1) / 2 = (y + w - z - 1) / 2 by omega,
      show ((2 * (((w - z) / 2 : ℕ) : ℤ) - y).natAbs - 1) / 2 = (y + z - w - 1) / 2 by omega,
      show (((z : ℤ) + w - y).natAbs - 1) / 2 = (w + z - y - 1) / 2 by omega, add_comm (harmonic ((y + w - z - 1) / 2) : ℝ)] at h4
    exact h4

/-- Integral common spin with equal positive outer gaps `y`: the first limit is `π` and the cost `f(y) + f(z)`. -/
theorem sorted_int {y z : ℕ} (hy : 1 ≤ y) (h1 : y ≤ z) : Est (fun c => spinSigma ![0, y, z, y + z] c 0) Real.pi
    (2 - Real.eulerMascheroniConstant - (cost y + cost z)) := by
  have c0 : cost 0 = 0 := by rw [cost, ite_eq_left rfl]
  by_cases hp : y % 2 = 0
  · have h := int_spin (o := ![0, y, z, y + z]) (m := y / 2) (dn := y) (lam := -(2 * z)) 1 (by
      change |((0 : ℕ) : ℤ) - y| = _ ∧ |(z : ℤ) - (y + z : ℕ)| = _ ∧ ((0 : ℕ) : ℤ) + y - (z + (y + z : ℕ)) = _
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      omega) (Nat.even_iff.2 hp) (by omega) (by rw [Xor]; omega)
    rw [show y / 2 + y / 2 = y by omega, show (((y / 2 : ℕ) : ℤ) - y / 2).natAbs = 0 by omega, show (-(2 * (z : ℤ))).natAbs / 2 = z by omega, c0,
      add_zero] at h
    exact h
  · by_cases hz : z % 2 = 0
    · have h := int_spin (o := ![0, y, z, y + z]) (m := z / 2) (dn := z) (lam := -(2 * y)) (Equiv.swap 1 2) (by
        change |((0 : ℕ) : ℤ) - z| = _ ∧ |(y : ℤ) - (y + z : ℕ)| = _ ∧ ((0 : ℕ) : ℤ) + z - (y + (y + z : ℕ)) = _
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
        omega) (Nat.even_iff.2 hz) (by omega) (by rw [Xor]; omega)
      rw [show z / 2 + z / 2 = z by omega, show (((z / 2 : ℕ) : ℤ) - z / 2).natAbs = 0 by omega, show (-(2 * (y : ℤ))).natAbs / 2 = y by omega, c0,
        add_zero, add_comm (cost z)] at h
      exact h
    · have h := int_spin (o := ![0, y, z, y + z]) (m := (z - y) / 2) (dn := y + z) (lam := 0) (Equiv.swap 0 2) (by
        change |(z : ℤ) - y| = _ ∧ |((0 : ℕ) : ℤ) - (y + z : ℕ)| = _ ∧ (z : ℤ) + y - (((0 : ℕ) : ℤ) + (y + z : ℕ)) = _
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
        omega) (Nat.even_iff.2 (by omega)) (by omega) (by rw [Xor]; omega)
      rw [show (z - y) / 2 + (y + z) / 2 = z by omega, show (((z - y) / 2 : ℕ) - ((y + z : ℕ) : ℤ) / 2).natAbs = y by omega,
        show (0 : ℤ).natAbs / 2 = 0 by rfl, c0, add_zero, add_comm (cost z)] at h
      exact h

theorem zero_int : Est (fun c => spinSigma ![0, 0, 0, 0] c 0) Real.pi (2 - Real.eulerMascheroniConstant) := by
  have h := int_spin (o := ![0, 0, 0, 0]) (m := 0) (dn := 0) (lam := 0) 1 (by
    change |((0 : ℕ) : ℤ) - (0 : ℕ)| = _ ∧ |((0 : ℕ) : ℤ) - (0 : ℕ)| = _ ∧ ((0 : ℕ) : ℤ) + (0 : ℕ) - ((0 : ℕ) + (0 : ℕ)) = _
    simp) (by decide) le_rfl (by simp [Xor])
  have c0 : cost 0 = 0 := by rw [cost, ite_eq_left rfl]
  simpa [c0] using h

/-- For a natural bound there are finitely many sorted lists, so one threshold is enough. -/
theorem uniform {w : ℕ} {P : ℕ → ℕ → ℝ → Prop} (h : ∀ y z, y ≤ w → z ≤ w → ∀ᶠ c in 𝓝[>] (0 : ℝ), P y z c) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∀ y z, y ≤ w → z ≤ w → P y z c := by
  have h1 : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ y ∈ Set.Iic w, ∀ z ∈ Set.Iic w, P y z c :=
    (Filter.eventually_all_finite (Set.finite_Iic w)).2 fun y hy => (Filter.eventually_all_finite (Set.finite_Iic w)).2 fun z hz => h y z hy hz
  obtain ⟨c₀, hc₀, h2⟩ := Rule.exists_Ioo h1
  exact ⟨c₀, hc₀, fun c hc y z hy hz => h2 c hc y hy z hz⟩

end PhaseRule.IntegralSorted
