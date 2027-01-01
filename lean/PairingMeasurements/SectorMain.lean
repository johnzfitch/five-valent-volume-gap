/-
The sector `H` of the invariant space for large spins: the two bases, and the operator `D` in them.
-/
import PairingMeasurements.SectorModel
import PairingMeasurements.SectorForm
import ThreePairings.Defs

namespace PairingMeasurements.SectorRow

open Matrix Finset VolumeGap Radial SectorDat ConservedQuantity

section Dual

variable {c b₁ b₂ y : ℕ} (F : Fits c b₁ b₂ y) (F' : Fits b₁ c b₂ y)

lemma be_eq : (dat c b₁ b₂ y F).al - (dat c b₁ b₂ y F).be = |((b₁ : ℝ) - b₂) - (y - c)| / 2 := by
  change max |(b₁ : ℝ) - b₂| |(y : ℝ) - c| / 2 - (if _ then _ else _) = _
  generalize (b₁ : ℝ) - b₂ = u
  generalize (y : ℝ) - c = v
  split_ifs with h1
  · rw [max_eq_left h1]
    rcases lt_trichotomy u 0 with h | h | h
    · rw [sign_neg h, abs_of_neg h, abs_of_nonpos (by have := neg_abs_le v; rw [abs_of_neg h] at h1; linarith)]; simp; ring
    · rw [h, abs_zero] at h1; rw [h, abs_nonpos_iff.1 h1]; simp
    · rw [sign_pos h, abs_of_pos h, abs_of_nonneg (by have := le_abs_self v; rw [abs_of_pos h] at h1; linarith)]; simp; ring
  · have h1 := not_le.1 h1
    rw [max_eq_right h1.le]
    rcases lt_trichotomy v 0 with h | h | h
    · rw [sign_neg h, abs_of_neg h, abs_of_nonneg (by have := neg_abs_le u; rw [abs_of_neg h] at h1; linarith)]; simp; ring
    · rw [h, abs_zero] at h1; exact absurd (abs_nonneg u) (not_le.2 h1)
    · rw [sign_pos h, abs_of_pos h, abs_of_nonpos (by have := le_abs_self u; rw [abs_of_pos h] at h1; linarith)]; simp; ring

lemma CA_eq : (dat c b₁ b₂ y F).C - (dat c b₁ b₂ y F).A = |((b₁ : ℝ) + b₂) - (y + c)| / 2 := by
  rw [A_eq]; change max _ _ / 2 + 1 - _ = _
  rw [← max_sub_min_eq_abs']; ring

lemma num_dual : (dat b₁ c b₂ y F').n = (dat c b₁ b₂ y F).n := by
  change num b₁ c b₂ y = num c b₁ b₂ y
  have h1 := num_eq F
  have h2 := num_eq F'
  unfold low top at h1 h2
  rcases abs_cases ((b₁ : ℤ) - b₂) with a1 | a1 <;> rcases abs_cases ((y : ℤ) - c) with a2 | a2 <;> rcases abs_cases ((c : ℤ) - b₂) with a3 | a3 <;>
    rcases abs_cases ((y : ℤ) - b₁) with a4 | a4 <;> omega

lemma ell_dual (κ : ℕ) : (dat b₁ c b₂ y F').ell κ = (dat c b₁ b₂ y F).kay κ := by
  have h1 := be_eq F
  have h2 := CA_eq F
  have h3 : (dat b₁ c b₂ y F').al = max |(c : ℝ) - b₂| |(y : ℝ) - b₁| / 2 := rfl
  have h4 : ∀ p r : ℝ, max |p| |r| = (|p + r| + |p - r|) / 2 := fun p r => by
    rcases abs_cases p with a1 | a1 <;> rcases abs_cases r with a2 | a2 <;> rcases abs_cases (p + r) with a3 | a3 <;> rcases abs_cases (p - r) with a4 | a4 <;>
      rcases max_cases |p| |r| with a5 | a5 <;> linarith
  rw [h4, show (c : ℝ) - b₂ + (y - b₁) = -((b₁ + b₂) - (y + c)) by ring, abs_neg, show (c : ℝ) - b₂ - (y - b₁) = (b₁ - b₂) - (y - c) by ring] at h3
  unfold Dat.ell Dat.kay Dat.sig
  linarith

end Dual

/-- The doubled spin of the pair `(0, 4)` in the sector `H`. -/
def yy (d : Fin 4 → ℕ) (b : ℕ) (H : ℤ) : ℕ := ((b : ℤ) + d 3 + H).toNat

/-- The data of one sector. -/
structure Model (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) (H : ℤ) where
  hy : ((yy d b H : ℕ) : ℤ) = b + d 3 + H
  F : Fits (b + d 2) (b + d 0) (b + d 1) (yy d b H)
  F' : Fits (b + d 0) (b + d 2) (b + d 1) (yy d b H)
  e : ℕ → SpinIndex (ThreePairings.spins S d b) → ℂ
  f : ℕ → SpinIndex (ThreePairings.spins S d b) → ℂ
  he : Frame (ThreePairings.spins S d b) (yy d b H) (pairCas _ 1 2) (pairCas _ 2 3) (dat _ _ _ _ F) e
  hf : Frame (ThreePairings.spins S d b) (yy d b H) (pairCas _ 2 3) (pairCas _ 1 2) (dat _ _ _ _ F') f

/-- For large spins every sector has its data. -/
theorem exists_model {S : ℕ} {d : Fin 4 → ℕ} (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : ∃ u ≤ S, H = 2 * (u : ℤ) - S) {b : ℕ} (hb : S + d 0 + d 1 + d 2 + d 3 ≤ b) :
    Nonempty (Model S d b H) := by
  obtain ⟨u, hu, rfl⟩ := hH
  obtain ⟨t, ht⟩ := hev
  set H : ℤ := 2 * (u : ℤ) - S with hHd
  have hy : ((yy d b H : ℕ) : ℤ) = b + d 3 + H := by unfold yy; omega
  have F : Fits (b + d 2) (b + d 0) (b + d 1) (yy d b H) := ⟨by omega, by
    unfold low top; rw [max_le_iff, le_min_iff, le_min_iff, abs_le, abs_le, abs_le, abs_le]; push_cast; omega⟩
  have F' : Fits (b + d 0) (b + d 2) (b + d 1) (yy d b H) := ⟨by omega, by
    unfold low top; rw [max_le_iff, le_min_iff, le_min_iff, abs_le, abs_le, abs_le, abs_le]; push_cast; omega⟩
  let a := ThreePairings.spins S d b
  have O : Other (yy d b H) (a 0) (a 4) := by
    change Other _ S (b + d 3)
    exact ⟨by push_cast; omega, by push_cast; omega, by push_cast; omega, by push_cast; omega⟩
  let ρ : Equiv.Perm (Fin 5) := Equiv.swap 0 3
  have r : ρ 0 = 3 ∧ ρ 1 = 1 ∧ ρ 2 = 2 ∧ ρ 3 = 0 ∧ ρ 4 = 4 := by decide
  obtain ⟨ρ', r0', r1', r2', r3', r4'⟩ : ∃ ρ' : Equiv.Perm (Fin 5), ρ' 0 = 1 ∧ ρ' 1 = 3 ∧ ρ' 2 = 2 ∧ ρ' 3 = 0 ∧ ρ' 4 = 4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by decide⟩
  obtain ⟨r0, r1, r2, r3, r4⟩ := r
  have G : Fits (a (ρ 0)) (a (ρ 1)) (a (ρ 2)) (yy d b H) := by rw [r0, r1, r2]; exact F
  obtain ⟨e, he⟩ := exists_frame a ρ r3 r4 G O
  have G' : Fits (a (ρ' 0)) (a (ρ' 1)) (a (ρ' 2)) (yy d b H) := by
    rw [r0', r1', r2']; exact F'
  obtain ⟨f, hf⟩ := exists_frame a ρ' r3' r4' G' O
  simp only [r0, r1, r2] at he
  simp only [r0', r1', r2'] at hf
  rw [SectorBasis.pairCas_comm a 3 2] at he hf
  exact ⟨⟨hy, F, F', e, f, he, hf⟩⟩

end PairingMeasurements.SectorRow
