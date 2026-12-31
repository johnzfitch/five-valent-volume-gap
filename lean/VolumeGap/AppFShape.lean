/-
"The Volume Gap at Five-Valent Vertices", Appendix F (`appE_jtwo.tex`): the ranges of the chains of Lemma F.3, their
types, and Lemma F.4 (routing).
-/
import VolumeGap.AppFLinks

namespace VolumeGap

open Matrix Finset

/-- `n = j + j' + 1` as a natural number, for doubled spins `a`, `b` of equal parity. -/
def natN (a b : ℕ) : ℕ := (a + b) / 2 + 1

/-- `m = |j - j'|` as a natural number, for doubled spins `a`, `b` of equal parity. -/
def natM (a b : ℕ) : ℕ := (a - b + (b - a)) / 2

lemma pairN_eq {a b : ℕ} (h : a % 2 = b % 2) : pairN a b = natN a b := by
  have e : a + b = 2 * ((a + b) / 2) := by omega
  have e' : (a : ℝ) + b = 2 * (((a + b) / 2 : ℕ) : ℝ) := by exact_mod_cast e
  unfold pairN natN; rw [e']; push_cast; ring

lemma pairM_eq {a b : ℕ} (h : a % 2 = b % 2) : pairM a b = natM a b := by
  unfold pairM natM
  rcases le_total a b with h1 | h1
  · obtain ⟨k, rfl⟩ : ∃ k, b = a + 2 * k := ⟨(b - a) / 2, by omega⟩
    rw [show (a - (a + 2 * k) + (a + 2 * k - a)) / 2 = k by omega]
    push_cast
    rw [show (a : ℝ) - (a + 2 * k) = -(2 * k) by ring, abs_neg, abs_of_nonneg (by positivity)]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, a = b + 2 * k := ⟨(a - b) / 2, by omega⟩
    rw [show (b + 2 * k - b + (b - (b + 2 * k))) / 2 = k by omega]
    push_cast
    rw [show (b : ℝ) + 2 * k - b = 2 * k by ring, abs_of_nonneg (by positivity)]; ring

/-- The **even-sum class** of Appendix F: the legs `2`–`5` are all integers (positive), or all half-integers at
least `3/2`. In doubled spins: all of one parity and all at least `2`. -/
def EvenSum (a₂ a₃ a₄ a₅ : ℕ) : Prop :=
  (a₂ % 2 = a₃ % 2 ∧ a₃ % 2 = a₄ % 2 ∧ a₄ % 2 = a₅ % 2) ∧ 2 ≤ a₂ ∧ 2 ≤ a₃ ∧ 2 ≤ a₄ ∧ 2 ≤ a₅

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The rows of `W₋` are the sites `(b, b + 2)` with `max(m₁, m₂ - 2, 0) ≤ b ≤ min(n₁ - 1, n₂ - 3)`. -/
def wallRows (n₁ m₁ n₂ m₂ : ℕ) : Finset ℕ := Ico (max m₁ (m₂ - 2)) (min n₁ (n₂ - 2))
/-- The columns of `W₋` are the sites `(b, b + 1)` with `max(m₁, m₂ - 1, 1) ≤ b ≤ min(n₁ - 1, n₂ - 2)`. -/
def wallCols (n₁ m₁ n₂ m₂ : ℕ) : Finset ℕ := Ico (max (max m₁ (m₂ - 1)) 1) (min n₁ (n₂ - 1))
/-- The rows of `M₊` are the sites `(e, e)` with `max(m₁, m₂, 1) ≤ e ≤ min(n₁ - 1, n₂ - 1)`. -/
def midRows (n₁ m₁ n₂ m₂ : ℕ) : Finset ℕ := Ico (max (max m₁ m₂) 1) (min n₁ n₂)
/-- The columns of `M₊` are the sites `(c + 1, c)` with `max(m₁ - 1, m₂, 1) ≤ c ≤ min(n₁ - 2, n₂ - 1)`. -/
def midCols (n₁ m₁ n₂ m₂ : ℕ) : Finset ℕ := Ico (max (max (m₁ - 1) m₂) 1) (min (n₁ - 1) n₂)

lemma pair_range {a b : ℕ} (h : a % 2 = b % 2) (x : ℤ) :
    ((a : ℤ) - b ≤ x ∧ (b : ℤ) - a ≤ x ∧ x ≤ a + b ∧ (x - a - b) % 2 = 0) ↔
      2 * (natM a b : ℤ) ≤ x ∧ x + 2 ≤ 2 * (natN a b : ℤ) ∧ x % 2 = 0 := by
  unfold natN natM; omega

section Ranges

variable (h1 : a₂ % 2 = a₃ % 2) (h2 : a₄ % 2 = a₅ % 2)
include h1 h2

lemma mem_wallRows {p : ℤ × ℤ} : p ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-4) ↔
    ∃ b ∈ wallRows (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), p = (2 * (b : ℤ), 2 * (b : ℤ) + 4) := by
  rw [mem_diag, mem_gridSite, pair_range h1, pair_range h2]
  generalize natN a₂ a₃ = n₁
  generalize natM a₂ a₃ = m₁
  generalize natN a₄ a₅ = n₂
  generalize natM a₄ a₅ = m₂
  simp only [wallRows, mem_Ico, Prod.ext_iff]
  constructor
  · intro h; exact ⟨(p.1 / 2).toNat, by omega, by omega, by omega⟩
  · rintro ⟨b, h3, h4, h5⟩; omega

lemma mem_wallCols {p : ℤ × ℤ} : p ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-2) ↔
    ∃ b ∈ wallCols (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), p = (2 * (b : ℤ), 2 * (b : ℤ) + 2) := by
  rw [mem_diag, mem_gridSite, pair_range h1, pair_range h2]
  generalize natN a₂ a₃ = n₁
  generalize natM a₂ a₃ = m₁
  generalize natN a₄ a₅ = n₂
  generalize natM a₄ a₅ = m₂
  simp only [wallCols, mem_Ico, Prod.ext_iff]
  constructor
  · intro h; exact ⟨(p.1 / 2).toNat, by omega, by omega, by omega⟩
  · rintro ⟨b, h3, h4, h5⟩; omega

lemma mem_midRows {p : ℤ × ℤ} : p ∈ gridDiag 4 a₂ a₃ a₄ a₅ 0 ↔
    ∃ e ∈ midRows (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), p = (2 * (e : ℤ), 2 * (e : ℤ)) := by
  rw [mem_diag, mem_gridSite, pair_range h1, pair_range h2]
  generalize natN a₂ a₃ = n₁
  generalize natM a₂ a₃ = m₁
  generalize natN a₄ a₅ = n₂
  generalize natM a₄ a₅ = m₂
  simp only [midRows, mem_Ico, Prod.ext_iff]
  constructor
  · intro h; exact ⟨(p.1 / 2).toNat, by omega, by omega, by omega⟩
  · rintro ⟨b, h3, h4, h5⟩; omega

lemma mem_midCols {p : ℤ × ℤ} : p ∈ gridDiag 4 a₂ a₃ a₄ a₅ 2 ↔
    ∃ c ∈ midCols (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), p = (2 * ((c : ℤ) + 1), 2 * (c : ℤ)) := by
  rw [mem_diag, mem_gridSite, pair_range h1, pair_range h2]
  generalize natN a₂ a₃ = n₁
  generalize natM a₂ a₃ = m₁
  generalize natN a₄ a₅ = n₂
  generalize natM a₄ a₅ = m₂
  simp only [midCols, mem_Ico, Prod.ext_iff]
  constructor
  · intro h; exact ⟨(p.2 / 2).toNat, by omega, by omega, by omega⟩
  · rintro ⟨b, h3, h4, h5⟩; omega

omit h1 h2 in
lemma card_of_param {δ : ℤ} {A : Finset ℕ} {f : ℕ → ℤ × ℤ} (hf : ∀ i j, f i = f j → i = j)
    (h : ∀ p, p ∈ gridDiag S a₂ a₃ a₄ a₅ δ ↔ ∃ b ∈ A, p = f b) : (gridDiag S a₂ a₃ a₄ a₅ δ).card = A.card := by
  classical
  have : gridDiag S a₂ a₃ a₄ a₅ δ = A.image f := by
    ext p; rw [h, mem_image]; exact ⟨fun ⟨b, h1, h2⟩ => ⟨b, h1, h2.symm⟩, fun ⟨b, h1, h2⟩ => ⟨b, h1, h2.symm⟩⟩
  rw [this, card_image_of_injective _ fun i j h => hf i j h]

lemma card_wallRows : (gridDiag 4 a₂ a₃ a₄ a₅ (-4)).card =
    min (natN a₂ a₃) (natN a₄ a₅ - 2) - max (natM a₂ a₃) (natM a₄ a₅ - 2) :=
  (card_of_param (fun i j h => by have := congrArg Prod.fst h; dsimp only at this; omega)
    fun _ => mem_wallRows h1 h2).trans (Nat.card_Ico _ _)

lemma card_wallCols : (gridDiag 4 a₂ a₃ a₄ a₅ (-2)).card =
    min (natN a₂ a₃) (natN a₄ a₅ - 1) - max (max (natM a₂ a₃) (natM a₄ a₅ - 1)) 1 :=
  (card_of_param (fun i j h => by have := congrArg Prod.fst h; dsimp only at this; omega)
    fun _ => mem_wallCols h1 h2).trans (Nat.card_Ico _ _)

end Ranges

/-! ### Types of chains -/

/-- The chain of a block `Z(δ, ρ)` starts with a row: some row lies before every column, in the order of
`u = b + c` along the path. -/
def StartsRow (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) : Prop :=
  ∃ r ∈ gridDiag S a₂ a₃ a₄ a₅ ρ, ∀ p ∈ gridDiag S a₂ a₃ a₄ a₅ δ, r.1 + r.2 < p.1 + p.2
/-- The chain starts with a column. -/
def StartsCol (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) : Prop :=
  ∃ p ∈ gridDiag S a₂ a₃ a₄ a₅ δ, ∀ r ∈ gridDiag S a₂ a₃ a₄ a₅ ρ, p.1 + p.2 < r.1 + r.2
/-- The chain ends with a row. -/
def EndsRow (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) : Prop :=
  ∃ r ∈ gridDiag S a₂ a₃ a₄ a₅ ρ, ∀ p ∈ gridDiag S a₂ a₃ a₄ a₅ δ, p.1 + p.2 < r.1 + r.2
/-- The chain ends with a column. -/
def EndsCol (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) : Prop :=
  ∃ p ∈ gridDiag S a₂ a₃ a₄ a₅ δ, ∀ r ∈ gridDiag S a₂ a₃ a₄ a₅ ρ, r.1 + r.2 < p.1 + p.2

/-- Type RC: from a row to a column. -/
def TypeRC (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) : Prop := StartsRow S a₂ a₃ a₄ a₅ δ ρ ∧ EndsCol S a₂ a₃ a₄ a₅ δ ρ
/-- Type CR: from a column to a row. -/
def TypeCR (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) : Prop := StartsCol S a₂ a₃ a₄ a₅ δ ρ ∧ EndsRow S a₂ a₃ a₄ a₅ δ ρ
/-- Type RR: both ends are rows (tall). -/
def TypeRR (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) : Prop := StartsRow S a₂ a₃ a₄ a₅ δ ρ ∧ EndsRow S a₂ a₃ a₄ a₅ δ ρ
/-- Type CC: both ends are columns. -/
def TypeCC (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) : Prop := StartsCol S a₂ a₃ a₄ a₅ δ ρ ∧ EndsCol S a₂ a₃ a₄ a₅ δ ρ

/-- A chain is wide if it has more columns than rows. -/
def Wide (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) : Prop :=
  (gridDiag S a₂ a₃ a₄ a₅ ρ).card < (gridDiag S a₂ a₃ a₄ a₅ δ).card

/-- The two diagonals of the chain are empty. -/
def NoChain (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) : Prop :=
  gridDiag S a₂ a₃ a₄ a₅ ρ = ∅ ∧ gridDiag S a₂ a₃ a₄ a₅ δ = ∅

lemma natNM {a b : ℕ} (h : a % 2 = b % 2) (ha : 2 ≤ a) (hb : 2 ≤ b) : natM a b + 3 ≤ natN a b := by
  unfold natN natM; omega

section Types

variable (h : EvenSum a₂ a₃ a₄ a₅)
include h

lemma startsRow_iff : StartsRow 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
    (natM a₂ a₃ = 0 ∨ natM a₂ a₃ + 2 ≤ natM a₄ a₅) ∧ natM a₂ a₃ + 3 ≤ natN a₄ a₅ ∧ natM a₄ a₅ < natN a₂ a₃ + 2 := by
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  unfold StartsRow
  simp only [mem_wallRows p1 p3, mem_wallCols p1 p3]
  generalize natN a₂ a₃ = n₁ at *
  generalize natM a₂ a₃ = m₁ at *
  generalize natN a₄ a₅ = n₂ at *
  generalize natM a₄ a₅ = m₂ at *
  simp only [wallRows, wallCols, mem_Ico]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, h3⟩
    have h4 := h3 (2 * ((max (max m₁ (m₂ - 1)) 1 : ℕ) : ℤ), 2 * ((max (max m₁ (m₂ - 1)) 1 : ℕ) : ℤ) + 2)
    by_cases h5 : max (max m₁ (m₂ - 1)) 1 < min n₁ (n₂ - 1)
    · have h6 := h4 ⟨_, ⟨le_rfl, h5⟩, rfl⟩
      dsimp only at h6
      omega
    · omega
  · intro h3
    refine ⟨_, ⟨max m₁ (m₂ - 2), ⟨le_rfl, by omega⟩, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    dsimp only
    omega

lemma startsCol_iff : StartsCol 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
    1 ≤ natM a₂ a₃ ∧ natM a₄ a₅ ≤ natM a₂ a₃ + 1 ∧ natM a₂ a₃ + 2 ≤ natN a₄ a₅ := by
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  unfold StartsCol
  simp only [mem_wallRows p1 p3, mem_wallCols p1 p3]
  generalize natN a₂ a₃ = n₁ at *
  generalize natM a₂ a₃ = m₁ at *
  generalize natN a₄ a₅ = n₂ at *
  generalize natM a₄ a₅ = m₂ at *
  simp only [wallRows, wallCols, mem_Ico]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, h3⟩
    have h4 := h3 (2 * ((max m₁ (m₂ - 2) : ℕ) : ℤ), 2 * ((max m₁ (m₂ - 2) : ℕ) : ℤ) + 4)
    by_cases h5 : max m₁ (m₂ - 2) < min n₁ (n₂ - 2)
    · have h6 := h4 ⟨_, ⟨le_rfl, h5⟩, rfl⟩
      dsimp only at h6
      omega
    · omega
  · intro h3
    refine ⟨_, ⟨max (max m₁ (m₂ - 1)) 1, ⟨le_rfl, by omega⟩, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    dsimp only
    omega

lemma endsRow_iff : EndsRow 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
    natN a₂ a₃ + 2 ≤ natN a₄ a₅ ∧ natM a₄ a₅ < natN a₂ a₃ + 2 := by
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  unfold EndsRow
  simp only [mem_wallRows p1 p3, mem_wallCols p1 p3]
  generalize natN a₂ a₃ = n₁ at *
  generalize natM a₂ a₃ = m₁ at *
  generalize natN a₄ a₅ = n₂ at *
  generalize natM a₄ a₅ = m₂ at *
  simp only [wallRows, wallCols, mem_Ico]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, h3⟩
    have h4 := h3 (2 * ((min n₁ (n₂ - 1) - 1 : ℕ) : ℤ), 2 * ((min n₁ (n₂ - 1) - 1 : ℕ) : ℤ) + 2)
    by_cases h5 : max (max m₁ (m₂ - 1)) 1 < min n₁ (n₂ - 1)
    · have h6 := h4 ⟨_, ⟨by omega, by omega⟩, rfl⟩
      dsimp only at h6
      omega
    · omega
  · intro h3
    refine ⟨_, ⟨min n₁ (n₂ - 2) - 1, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    dsimp only
    omega

lemma endsCol_iff : EndsCol 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
    natN a₄ a₅ ≤ natN a₂ a₃ + 1 ∧ natM a₂ a₃ + 2 ≤ natN a₄ a₅ := by
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  unfold EndsCol
  simp only [mem_wallRows p1 p3, mem_wallCols p1 p3]
  generalize natN a₂ a₃ = n₁ at *
  generalize natM a₂ a₃ = m₁ at *
  generalize natN a₄ a₅ = n₂ at *
  generalize natM a₄ a₅ = m₂ at *
  simp only [wallRows, wallCols, mem_Ico]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, h3⟩
    have h4 := h3 (2 * ((min n₁ (n₂ - 2) - 1 : ℕ) : ℤ), 2 * ((min n₁ (n₂ - 2) - 1 : ℕ) : ℤ) + 4)
    by_cases h5 : max m₁ (m₂ - 2) < min n₁ (n₂ - 2)
    · have h6 := h4 ⟨_, ⟨by omega, by omega⟩, rfl⟩
      dsimp only at h6
      omega
    · omega
  · intro h3
    refine ⟨_, ⟨min n₁ (n₂ - 1) - 1, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    dsimp only
    omega

lemma wide_iff : Wide 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔ (1 ≤ natM a₂ a₃ ∧ natM a₄ a₅ ≤ natM a₂ a₃ + 1 ∧
    natN a₄ a₅ ≤ natN a₂ a₃ + 1) ∧ natM a₂ a₃ + 2 ≤ natN a₄ a₅ := by
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  unfold Wide
  rw [card_wallRows p1 p3, card_wallCols p1 p3]
  omega

lemma noChain_iff : NoChain 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
    natN a₄ a₅ ≤ natM a₂ a₃ + 1 ∨ natN a₂ a₃ + 2 ≤ natM a₄ a₅ ∨ (natN a₄ a₅ = natM a₂ a₃ + 2 ∧
      (natM a₂ a₃ = 0 ∨ natM a₂ a₃ + 2 ≤ natM a₄ a₅)) := by
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  unfold NoChain
  rw [← card_eq_zero, ← card_eq_zero, card_wallRows p1 p3, card_wallCols p1 p3]
  omega

/-- The last sentence of Lemma F.3 for a chain with at least one site. -/
lemma wall_types (hne : ¬NoChain 4 a₂ a₃ a₄ a₅ (-2) (-4)) :
    (TypeRC 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
      (natM a₂ a₃ = 0 ∨ natM a₂ a₃ + 2 ≤ natM a₄ a₅) ∧ natN a₄ a₅ ≤ natN a₂ a₃ + 1) ∧
    (TypeCR 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
      (1 ≤ natM a₂ a₃ ∧ natM a₄ a₅ ≤ natM a₂ a₃ + 1) ∧ natN a₂ a₃ + 2 ≤ natN a₄ a₅) ∧
    (TypeRR 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
      (natM a₂ a₃ = 0 ∨ natM a₂ a₃ + 2 ≤ natM a₄ a₅) ∧ natN a₂ a₃ + 2 ≤ natN a₄ a₅) ∧
    (TypeCC 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔
      1 ≤ natM a₂ a₃ ∧ natM a₄ a₅ ≤ natM a₂ a₃ + 1 ∧ natN a₄ a₅ ≤ natN a₂ a₃ + 1) ∧
    (Wide 4 a₂ a₃ a₄ a₅ (-2) (-4) ↔ TypeCC 4 a₂ a₃ a₄ a₅ (-2) (-4)) := by
  rw [noChain_iff h] at hne
  unfold TypeRC TypeCR TypeRR TypeCC
  rw [wide_iff h, startsRow_iff h, startsCol_iff h, endsRow_iff h, endsCol_iff h]
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Types

/-- `W₊ = Z(1, 2)` is the mirror image of `W₋`: its sizes are those of `W₋` for the exchanged pairs. -/
lemma card_mirror (δ : ℤ) : (gridDiag S a₂ a₃ a₄ a₅ δ).card = (gridDiag S a₄ a₅ a₂ a₃ (-δ)).card := by
  refine card_bij (fun p _ => p.swap) (fun p hp => swap_mem_diag hp) (fun p _ q _ h => Prod.swap_injective h)
    fun p hp => ⟨p.swap, ?_, Prod.swap_swap p⟩
  have := swap_mem_diag hp
  rwa [neg_neg] at this

lemma wide_mirror : Wide S a₂ a₃ a₄ a₅ 2 4 ↔ Wide S a₄ a₅ a₂ a₃ (-2) (-4) := by
  unfold Wide; rw [card_mirror 2, card_mirror 4]

lemma noChain_mirror : NoChain S a₂ a₃ a₄ a₅ 2 4 ↔ NoChain S a₄ a₅ a₂ a₃ (-2) (-4) := by
  unfold NoChain; rw [← card_eq_zero, ← card_eq_zero, card_mirror 2, card_mirror 4, card_eq_zero, card_eq_zero]

lemma EvenSum.swap (h : EvenSum a₂ a₃ a₄ a₅) : EvenSum a₄ a₅ a₂ a₃ := by
  unfold EvenSum at h ⊢; omega

/-! ### Routing -/

/-- `m₂ ≥ m₁ + 2` or `(m₁, m₂) = (0, 1)`. -/
def FarM (m₁ m₂ : ℕ) : Prop := m₁ + 2 ≤ m₂ ∨ (m₁ = 0 ∧ m₂ = 1)

/-- Case NN of Lemma F.4: neither wall chain is wide. -/
def CaseNN (a₂ a₃ a₄ a₅ : ℕ) : Prop := ¬Wide 4 a₂ a₃ a₄ a₅ (-2) (-4) ∧ ¬Wide 4 a₂ a₃ a₄ a₅ 2 4
/-- Case C1 of Lemma F.4. -/
def CaseC1 (a₂ a₃ a₄ a₅ : ℕ) : Prop := ¬Wide 4 a₂ a₃ a₄ a₅ (-2) (-4) ∧ natN a₂ a₃ + 2 ≤ natN a₄ a₅ ∧
  FarM (natM a₂ a₃) (natM a₄ a₅)
/-- Case C3 of Lemma F.4; the second condition is `|n₂ - n₁| ≤ 1`. -/
def CaseC3 (a₂ a₃ a₄ a₅ : ℕ) : Prop := ¬Wide 4 a₂ a₃ a₄ a₅ (-2) (-4) ∧
  (natN a₂ a₃ ≤ natN a₄ a₅ + 1 ∧ natN a₄ a₅ ≤ natN a₂ a₃ + 1) ∧ FarM (natM a₂ a₃) (natM a₄ a₅)

lemma routing_sorted {b₂ b₃ b₄ b₅ : ℕ} (h : EvenSum b₂ b₃ b₄ b₅) (h1 : b₂ ≤ b₃) (h2 : b₃ ≤ b₄) (h3 : b₄ ≤ b₅) :
    (CaseNN b₂ b₃ b₄ b₅ ∨ CaseC1 b₂ b₃ b₄ b₅ ∨ CaseC3 b₂ b₃ b₄ b₅) ∨
    (CaseNN b₄ b₅ b₂ b₃ ∨ CaseC3 b₄ b₅ b₂ b₃) ∨ CaseC3 b₃ b₄ b₂ b₅ := by
  have h' := h.swap
  have h'' : EvenSum b₃ b₄ b₂ b₅ := by unfold EvenSum at h ⊢; omega
  unfold CaseNN CaseC1 CaseC3
  simp only [wide_mirror]
  rw [wide_iff h, wide_iff h', wide_iff h'']
  unfold EvenSum at h
  obtain ⟨g₁, rfl⟩ : ∃ g, b₃ = b₂ + 2 * g := ⟨(b₃ - b₂) / 2, by omega⟩
  obtain ⟨g₂, rfl⟩ : ∃ g, b₄ = b₂ + 2 * g₁ + 2 * g := ⟨(b₄ - (b₂ + 2 * g₁)) / 2, by omega⟩
  obtain ⟨g₃, rfl⟩ : ∃ g, b₅ = b₂ + 2 * g₁ + 2 * g₂ + 2 * g := ⟨(b₅ - (b₂ + 2 * g₁ + 2 * g₂)) / 2, by omega⟩
  have e1 : natN b₂ (b₂ + 2 * g₁) = b₂ + g₁ + 1 := by unfold natN; omega
  have e2 : natM b₂ (b₂ + 2 * g₁) = g₁ := by unfold natM; omega
  have e3 : natN (b₂ + 2 * g₁ + 2 * g₂) (b₂ + 2 * g₁ + 2 * g₂ + 2 * g₃) = b₂ + 2 * g₁ + 2 * g₂ + g₃ + 1 := by
    unfold natN; omega
  have e4 : natM (b₂ + 2 * g₁ + 2 * g₂) (b₂ + 2 * g₁ + 2 * g₂ + 2 * g₃) = g₃ := by unfold natM; omega
  have e5 : natN (b₂ + 2 * g₁) (b₂ + 2 * g₁ + 2 * g₂) = b₂ + 2 * g₁ + g₂ + 1 := by unfold natN; omega
  have e6 : natM (b₂ + 2 * g₁) (b₂ + 2 * g₁ + 2 * g₂) = g₂ := by unfold natM; omega
  have e7 : natN b₂ (b₂ + 2 * g₁ + 2 * g₂ + 2 * g₃) = b₂ + g₁ + g₂ + g₃ + 1 := by unfold natN; omega
  have e8 : natM b₂ (b₂ + 2 * g₁ + 2 * g₂ + 2 * g₃) = g₁ + g₂ + g₃ := by unfold natM; omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  unfold FarM
  have hb := h.2.1
  clear h h' h'' e1 e2 e3 e4 e5 e6 e7 e8 h1 h2 h3
  by_cases c1 : g₁ ≤ g₃ + 1 ∧ g₃ ≤ g₁ + 1 ∧ 2 ≤ g₁ + g₃
  · right; right; omega
  by_cases c2 : g₁ + 2 ≤ g₃
  · left; right; left; omega
  by_cases c3 : g₃ + 2 ≤ g₁
  · right; left; left; omega
  by_cases c4 : g₁ = 0
  · by_cases c5 : g₃ = 0
    · left; left; omega
    · by_cases c6 : g₂ = 0
      · left; right; right; omega
      · left; right; left; omega
  · by_cases c6 : g₂ = 0
    · right; left; right; omega
    · left; left; omega

/-- **Lemma F.4 (routing)**, for four spins in any order. -/
theorem routing_exists (h : EvenSum a₂ a₃ a₄ a₅) : ∃ b₂ b₃ b₄ b₅ : ℕ, [b₂, b₃, b₄, b₅].Perm [a₂, a₃, a₄, a₅] ∧
    EvenSum b₂ b₃ b₄ b₅ ∧ (CaseNN b₂ b₃ b₄ b₅ ∨ CaseC1 b₂ b₃ b₄ b₅ ∨ CaseC3 b₂ b₃ b₄ b₅) := by
  obtain ⟨s, hs, hp⟩ : ∃ s : List ℕ, s.Pairwise (· ≤ ·) ∧ s.Perm [a₂, a₃, a₄, a₅] :=
    ⟨_, List.pairwise_insertionSort (· ≤ ·) [a₂, a₃, a₄, a₅], List.perm_insertionSort (· ≤ ·) _⟩
  obtain ⟨b₂, b₃, b₄, b₅, rfl⟩ : ∃ b₂ b₃ b₄ b₅, s = [b₂, b₃, b₄, b₅] := by
    have hl := hp.length_eq
    match s, hl with
    | [b₂, b₃, b₄, b₅], _ => exact ⟨_, _, _, _, rfl⟩
  have hev : EvenSum b₂ b₃ b₄ b₅ := by
    have e : ∀ x ∈ [a₂, a₃, a₄, a₅], x % 2 = a₂ % 2 ∧ 2 ≤ x := by
      unfold EvenSum at h
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    have k1 := e b₂ (hp.subset (by simp))
    have k2 := e b₃ (hp.subset (by simp))
    have k3 := e b₄ (hp.subset (by simp))
    have k4 := e b₅ (hp.subset (by simp))
    unfold EvenSum; omega
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  rcases routing_sorted hev hs.1.1 hs.2.1.1 hs.2.2.1 with h1 | h1 | h1
  · exact ⟨_, _, _, _, hp, hev, h1⟩
  · refine ⟨b₄, b₅, b₂, b₃, List.Perm.trans ?_ hp, hev.swap, h1.elim Or.inl fun h2 => Or.inr (Or.inr h2)⟩
    exact List.perm_append_comm (l₁ := [b₄, b₅]) (l₂ := [b₂, b₃])
  · refine ⟨b₃, b₄, b₂, b₅, List.Perm.trans ?_ hp, by unfold EvenSum at hev ⊢; omega, Or.inr (Or.inr h1)⟩
    exact List.perm_append_comm (l₁ := [b₃, b₄]) (l₂ := [b₂]) |>.append_right [b₅]

/-- The remark and the last sentence of Lemma F.4, for every ordered pairing in case C1 or C3. -/
theorem routing_sizes (h : EvenSum a₂ a₃ a₄ a₅) :
    (CaseC1 a₂ a₃ a₄ a₅ ∨ CaseC3 a₂ a₃ a₄ a₅ → Wide 4 a₂ a₃ a₄ a₅ 2 4 ∨ NoChain 4 a₂ a₃ a₄ a₅ 2 4) ∧
    (39 ≤ a₂ ∨ 39 ≤ a₃ ∨ 39 ≤ a₄ ∨ 39 ≤ a₅ → (CaseC1 a₂ a₃ a₄ a₅ → 22 ≤ natN a₄ a₅) ∧
      (CaseC3 a₂ a₃ a₄ a₅ → 21 ≤ natN a₂ a₃ ∧ 21 ≤ natN a₄ a₅)) := by
  unfold CaseC1 CaseC3
  rw [wide_mirror, noChain_mirror, wide_iff h.swap, noChain_iff h.swap]
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  constructor
  · have k1 := natNM p1 q1 q2
    have k2 := natNM p3 q3 q4
    unfold FarM
    omega
  · intro h5
    refine ⟨fun h6 => ?_, fun h6 => ?_⟩
    · have := h6.2.1; unfold natN at this ⊢; omega
    · have := h6.2.1; unfold natN at this ⊢; omega

end VolumeGap
