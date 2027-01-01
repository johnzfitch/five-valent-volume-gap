/-
The parameters of a sector (`Dat`) from the doubled spins: three spins `c, b₁, b₂` with the total spin `y`, the basis of the pair `(b₁, b₂)`.
-/
import PairingMeasurements.RadialLadder
import PairingMeasurements.SectorBasis

namespace PairingMeasurements.SectorDat

open Matrix Finset VolumeGap Radial

/-- The least label, doubled. -/
def low (c b₁ b₂ y : ℕ) : ℤ := max |(b₁ : ℤ) - b₂| |(y : ℤ) - c|
/-- The largest label, doubled. -/
def top (c b₁ b₂ y : ℕ) : ℤ := min ((b₁ : ℤ) + b₂) ((y : ℤ) + c)

/-- Three spins `c, b₁, b₂` and the total spin `y` fit together. -/
structure Fits (c b₁ b₂ y : ℕ) : Prop where
  even : (c + b₁ + b₂ + y) % 2 = 0
  le : low c b₁ b₂ y ≤ top c b₁ b₂ y

variable {c b₁ b₂ y : ℕ}

lemma low_real : ((low c b₁ b₂ y : ℤ) : ℝ) = max |(b₁ : ℝ) - b₂| |(y : ℝ) - c| := by unfold low; push_cast; rfl

/-- The number of labels. -/
def num (c b₁ b₂ y : ℕ) : ℕ := ((top c b₁ b₂ y - low c b₁ b₂ y) / 2 + 1).toNat

lemma num_eq (h : Fits c b₁ b₂ y) : (low c b₁ b₂ y : ℤ) + 2 * num c b₁ b₂ y = top c b₁ b₂ y + 2 := by
  have h1 := h.even
  have h2 := h.le
  unfold num
  have h3 : (top c b₁ b₂ y - low c b₁ b₂ y) % 2 = 0 := by
    unfold top low
    rcases abs_cases ((b₁ : ℤ) - b₂) with h4 | h4 <;> rcases abs_cases ((y : ℤ) - c) with h5 | h5 <;> omega
  omega

/-- The parameters. -/
noncomputable def dat (c b₁ b₂ y : ℕ) (h : Fits c b₁ b₂ y) : Dat where
  n := num c b₁ b₂ y
  al := max |(b₁ : ℝ) - b₂| |(y : ℝ) - c| / 2
  be := if |(y : ℝ) - c| ≤ |(b₁ : ℝ) - b₂| then SignType.sign ((b₁ : ℝ) - b₂) * ((y : ℝ) - c) / 2 else SignType.sign ((y : ℝ) - c) * ((b₁ : ℝ) - b₂) / 2
  C := max ((b₁ : ℝ) + b₂) (y + c) / 2 + 1
  hn := by unfold num; have := h.le; omega
  hbe := by
    have hs : ∀ t : ℝ, |(SignType.sign t : ℝ)| ≤ 1 := fun t => by rcases lt_trichotomy t 0 with ht | ht | ht <;> simp [ht]
    split_ifs with h1
    · rw [abs_div, abs_mul, abs_two, max_eq_left h1]
      gcongr
      exact (mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans h1
    · rw [abs_div, abs_mul, abs_two, max_eq_right (le_of_not_ge h1)]
      gcongr
      exact (mul_le_of_le_one_left (abs_nonneg _) (hs _)).trans (le_of_not_ge h1)
  hC := by
    have h1 := num_eq h
    have h2 : ((low c b₁ b₂ y : ℤ) : ℝ) + 2 * num c b₁ b₂ y = ((top c b₁ b₂ y : ℤ) : ℝ) + 2 := by exact_mod_cast h1
    rw [low_real] at h2
    have h3 : ((top c b₁ b₂ y : ℤ) : ℝ) = min ((b₁ : ℝ) + b₂) (y + c) := by unfold top; push_cast; rfl
    have h4 : min ((b₁ : ℝ) + b₂) (y + c) ≤ max ((b₁ : ℝ) + b₂) (y + c) := min_le_max
    linarith

variable (h : Fits c b₁ b₂ y)

lemma al_eq : (dat c b₁ b₂ y h).al = (low c b₁ b₂ y : ℝ) / 2 := by rw [low_real]; rfl

lemma ell_eq (i : ℕ) : (dat c b₁ b₂ y h).ell i = ((low c b₁ b₂ y + 2 * i : ℤ) : ℝ) / 2 := by unfold Dat.ell; rw [al_eq]; push_cast; ring

lemma A_eq : (dat c b₁ b₂ y h).A = min ((b₁ : ℝ) + b₂) (y + c) / 2 + 1 := by
  have h2 : ((low c b₁ b₂ y : ℤ) : ℝ) + 2 * num c b₁ b₂ y = ((top c b₁ b₂ y : ℤ) : ℝ) + 2 := by exact_mod_cast num_eq h
  have h3 : ((top c b₁ b₂ y : ℤ) : ℝ) = min ((b₁ : ℝ) + b₂) (y + c) := by unfold top; push_cast; rfl
  unfold Dat.A; rw [al_eq, ← h3]
  change _ + ((num c b₁ b₂ y : ℕ) : ℝ) = _
  linarith

lemma al_mul_be : (dat c b₁ b₂ y h).al * (dat c b₁ b₂ y h).be = ((b₁ : ℝ) - b₂) * (y - c) / 4 := by
  change max |(b₁ : ℝ) - b₂| |(y : ℝ) - c| / 2 * (if _ then _ else _) = _
  split_ifs with h1
  · rw [max_eq_left h1]; linear_combination (((y : ℝ) - c) / 4) * abs_mul_sign ((b₁ : ℝ) - b₂)
  · rw [max_eq_right (le_of_not_ge h1)]; linear_combination (((b₁ : ℝ) - b₂) / 4) * abs_mul_sign ((y : ℝ) - c)

lemma al_sq_be : (dat c b₁ b₂ y h).al ^ 2 + (dat c b₁ b₂ y h).be ^ 2 = (((b₁ : ℝ) - b₂) ^ 2 + (y - c) ^ 2) / 4 := by
  change (max |(b₁ : ℝ) - b₂| |(y : ℝ) - c| / 2) ^ 2 + (if _ then _ else _) ^ 2 = _
  have hs : ∀ t u : ℝ, |u| ≤ |t| → ((SignType.sign t : ℝ) * u) ^ 2 = u ^ 2 := fun t u htu => by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · simp [ht]
    · rw [ht, abs_zero] at htu; rw [abs_nonpos_iff.1 htu]; ring
    · simp [ht]
  split_ifs with h1
  · rw [max_eq_left h1, div_pow, div_pow, hs _ _ h1, sq_abs]; ring
  · rw [max_eq_right (le_of_not_ge h1), div_pow, div_pow, hs _ _ (le_of_not_ge h1), sq_abs]; ring

lemma A_mul_C : (dat c b₁ b₂ y h).A * (dat c b₁ b₂ y h).C = (((b₁ : ℝ) + b₂) / 2 + 1) * ((y + c) / 2 + 1) := by
  rw [A_eq]; change _ * (max _ _ / 2 + 1) = _
  rcases le_total ((b₁ : ℝ) + b₂) (y + c) with h1 | h1
  · rw [min_eq_left h1, max_eq_right h1]
  · rw [min_eq_right h1, max_eq_left h1]; ring

lemma A_sq_C : (dat c b₁ b₂ y h).A ^ 2 + (dat c b₁ b₂ y h).C ^ 2 = (((b₁ : ℝ) + b₂) / 2 + 1) ^ 2 + ((y + c) / 2 + 1) ^ 2 := by
  rw [A_eq]; change _ + (max _ _ / 2 + 1) ^ 2 = _
  rcases le_total ((b₁ : ℝ) + b₂) (y + c) with h1 | h1
  · rw [min_eq_left h1, max_eq_right h1]
  · rw [min_eq_right h1, max_eq_left h1]; ring

/-- The diagonal in terms of the Casimirs. -/
lemma vd_eq (l : ℝ) : (dat c b₁ b₂ y h).vd l = (rcas c + rcas b₁ + rcas b₂ + rcas y) / 2 - l * (l + 1) / 2 + (rcas b₁ - rcas b₂) * (rcas c - rcas y) / (2 * (l * (l + 1))) := by
  have e : (dat c b₁ b₂ y h).al * (dat c b₁ b₂ y h).be * (dat c b₁ b₂ y h).A * (dat c b₁ b₂ y h).C = -((rcas b₁ - rcas b₂) * (rcas c - rcas y)) := by
    rw [mul_assoc (_ * _), al_mul_be, A_mul_C]; unfold rcas; ring
  unfold Dat.vd
  rw [e, show (dat c b₁ b₂ y h).A ^ 2 + (dat c b₁ b₂ y h).C ^ 2 + (dat c b₁ b₂ y h).al ^ 2 + (dat c b₁ b₂ y h).be ^ 2 =
    ((dat c b₁ b₂ y h).A ^ 2 + (dat c b₁ b₂ y h).C ^ 2) + ((dat c b₁ b₂ y h).al ^ 2 + (dat c b₁ b₂ y h).be ^ 2) by ring, A_sq_C, al_sq_be]
  unfold rcas; ring

/-- The square of the links. -/
lemma cacb_eq {x : ℤ} (hx : 1 < x) : (dat c b₁ b₂ y h).cb ((x : ℝ) / 2 - 1) * (dat c b₁ b₂ y h).ca ((x : ℝ) / 2) = lf c b₁ b₂ x y := by
  have hx' : (1 : ℝ) < x := by exact_mod_cast hx
  set D := dat c b₁ b₂ y h
  have e1 : ∀ X : ℝ, (X ^ 2 - D.al ^ 2) * (X ^ 2 - D.be ^ 2) = (X ^ 2 - ((b₁ : ℝ) - b₂) ^ 2 / 4) * (X ^ 2 - ((y : ℝ) - c) ^ 2 / 4) := fun X => by
    have a1 : D.al ^ 2 + D.be ^ 2 = _ := al_sq_be h
    have a2 : D.al * D.be = _ := al_mul_be h
    linear_combination -X ^ 2 * a1 + (D.al * D.be + ((b₁ : ℝ) - b₂) * (y - c) / 4) * a2
  have e2 : ∀ X : ℝ, (D.A ^ 2 - X ^ 2) * (D.C ^ 2 - X ^ 2) = ((((b₁ : ℝ) + b₂) / 2 + 1) ^ 2 - X ^ 2) * (((y + c : ℝ) / 2 + 1) ^ 2 - X ^ 2) := fun X => by
    have a1 : D.A ^ 2 + D.C ^ 2 = _ := A_sq_C h
    have a2 : D.A * D.C = _ := A_mul_C h
    linear_combination -X ^ 2 * a1 + (D.A * D.C + (((b₁ : ℝ) + b₂) / 2 + 1) * ((y + c) / 2 + 1)) * a2
  have h1 : (x : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (x : ℝ) + 1 ≠ 0 := by linarith
  have h3 : (x : ℝ) ≠ 0 := by linarith
  have e3 : D.cb ((x : ℝ) / 2 - 1) * D.ca ((x : ℝ) / 2) =
      ((((x : ℝ) / 2) ^ 2 - D.al ^ 2) * (((x : ℝ) / 2) ^ 2 - D.be ^ 2)) * ((D.A ^ 2 - ((x : ℝ) / 2) ^ 2) * (D.C ^ 2 - ((x : ℝ) / 2) ^ 2)) / (x ^ 2 * ((x - 1) * (x + 1))) := by
    unfold Dat.cb Dat.ca
    rw [show 2 * ((x : ℝ) / 2 - 1) + 1 = x - 1 by ring, show 2 * ((x : ℝ) / 2) + 1 = x + 1 by ring, show (x : ℝ) / 2 - 1 + 1 = x / 2 by ring,
      show 2 * ((x : ℝ) / 2) = x by ring, show D.C + ((x : ℝ) / 2 - 1) + 1 = D.C + x / 2 by ring, show D.A - ((x : ℝ) / 2 - 1) - 1 = D.A - x / 2 by ring]
    field_simp; ring
  rw [e3, e1, e2]
  unfold lf pairLinkSq gridF gridG
  rw [show 4 * ((x : ℝ) / 2) ^ 2 - 1 = (x - 1) * (x + 1) by ring]
  push_cast
  field_simp; ring

include h in
/-- The sites of the row. -/
lemma mem_row {b₃ b₄ : ℕ} (hy : (y - b₃ - b₄ : ℤ) % 2 = 0) (hy1 : (b₃ : ℤ) - b₄ ≤ y) (hy2 : (b₄ : ℤ) - b₃ ≤ y) (hy3 : (y : ℤ) ≤ b₃ + b₄) {x : ℤ} :
    (x, (y : ℤ)) ∈ gridSite c b₁ b₂ b₃ b₄ ↔ ∃ i < num c b₁ b₂ y, x = low c b₁ b₂ y + 2 * i := by
  have h1 := h.even
  have h2 := num_eq h
  rw [mem_gridSite]
  dsimp only
  have hl : low c b₁ b₂ y ≤ x ↔ ((b₁ : ℤ) - b₂ ≤ x ∧ (b₂ : ℤ) - b₁ ≤ x) ∧ ((y : ℤ) - c ≤ x ∧ (c : ℤ) - y ≤ x) := by
    unfold low; rw [max_le_iff, abs_le, abs_le]; constructor <;> intro h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  have ht : x ≤ top c b₁ b₂ y ↔ x ≤ b₁ + b₂ ∧ x ≤ y + c := by unfold top; exact le_min_iff
  have hp : (low c b₁ b₂ y - b₁ - b₂) % 2 = 0 := by
    unfold low
    rcases abs_cases ((b₁ : ℤ) - b₂) with h4 | h4 <;> rcases abs_cases ((y : ℤ) - c) with h5 | h5 <;> omega
  constructor
  · rintro ⟨h3, h4, h5⟩
    have a1 := hl.2 ⟨⟨h3.1, h3.2.1⟩, by omega, by omega⟩
    have a2 := ht.2 ⟨by omega, by omega⟩
    exact ⟨((x - low c b₁ b₂ y) / 2).toNat, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    have a1 := hl.1 (by omega)
    have a2 := ht.1 (by omega)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

end PairingMeasurements.SectorDat
