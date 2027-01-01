/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 1: the number of the common frequencies of the two lists.
-/
import FreeEnd.Defs

namespace FreeEnd.Nullity

open Finset

variable {m dn : ℕ} {lam : ℤ}

/-- The frequency `j` of the list `𝒜`. -/
def leftFreq (m dn j : ℕ) : ℕ := ((dn : ℤ) - 2 * m + 2 + 4 * j).natAbs

theorem leftFree_iff {R : ℕ} : leftFree m dn R ↔ ∃ j < m, R = leftFreq m dn j := by
  unfold leftFree leftFreq
  refine exists_congr fun j => and_congr_right fun _ => ?_
  rw [Int.abs_eq_natAbs]
  exact Nat.cast_inj

/-- The frequencies of `𝒜` are distinct. -/
theorem leftFreq_inj (hmn : Even dn → 2 * m ≤ dn) {i j : ℕ} (h : leftFreq m dn i = leftFreq m dn j) : i = j := by
  unfold leftFreq at h
  rcases Nat.even_or_odd dn with he | ⟨n, hn⟩
  · have := hmn he
    omega
  · omega

theorem leftFree_finite (m dn : ℕ) : {R | leftFree m dn R}.Finite := by
  refine ((range m).image (leftFreq m dn)).finite_toSet.subset fun R hR => ?_
  obtain ⟨j, hj, rfl⟩ := leftFree_iff.1 hR
  exact mem_coe.2 (mem_image_of_mem _ (mem_range.2 hj))

open Classical in
theorem ncard_eq (hmn : Even dn → 2 * m ≤ dn) :
    {R | leftFree m dn R ∧ rightFree lam R}.ncard = ((range m).filter fun j => rightFree lam (leftFreq m dn j)).card := by
  have h : {R | leftFree m dn R ∧ rightFree lam R} = (((range m).filter fun j => rightFree lam (leftFreq m dn j)).image (leftFreq m dn) : Finset ℕ) := by
    ext R
    simp only [Set.mem_ofPred_eq, leftFree_iff, coe_image, coe_filter, mem_range, Set.mem_image]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, h⟩; exact ⟨j, ⟨hj, h⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩; exact ⟨⟨j, hj, rfl⟩, h⟩
  rw [h, Set.ncard_coe_finset, card_image_of_injective _ fun i j hij => leftFreq_inj hmn hij]

/-- For odd `λ` the list `ℬ` is `|λ - 2 - 4i|`, `i ≥ 0`. -/
theorem rightFree_odd (hl : lam % 2 = 1) (v : ℤ) (hv : v % 2 = 1) :
    rightFree lam v.natAbs ↔ (v - lam) % 4 = 2 ∧ v ≤ lam - 2 ∨ (v + lam) % 4 = 2 ∧ 2 - lam ≤ v := by
  unfold rightFree
  rw [ite_eq_left hl]
  have hk := abs_cases ((lam - 1) / 2)
  constructor
  · rintro ⟨l, h1, h2⟩
    omega
  · intro h
    refine ⟨v.natAbs / 2, by omega, ?_⟩
    omega

theorem rightFree_even (hl : lam % 2 = 0) (v : ℤ) (hv : 0 < v) : rightFree lam v.natAbs ↔ |lam| + 2 ≤ v ∧ (v - lam) % 4 = 2 := by
  unfold rightFree
  rw [ite_eq_right (by omega)]
  have hk := abs_cases lam
  constructor
  · rintro ⟨j, h1⟩
    omega
  · intro h
    exact ⟨((v - |lam| - 2) / 4).toNat, by omega⟩

theorem card_lt (m : ℕ) (t : ℤ) : (((range m).filter fun j : ℕ => (j : ℤ) < t).card : ℤ) = max 0 (min (m : ℤ) t) := by
  have : (range m).filter (fun i : ℕ => (i : ℤ) < t) = range (min m t.toNat) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]
  omega

theorem card_ge (m : ℕ) (t : ℤ) : (((range m).filter fun j : ℕ => t ≤ (j : ℤ)).card : ℤ) = m - max 0 (min (m : ℤ) t) := by
  have h := card_filter_add_card_filter_not (s := range m) fun j : ℕ => (j : ℤ) < t
  simp only [not_lt, card_range] at h
  have := card_lt m t
  omega

/-- The number of the common frequencies for even `λ`. -/
theorem common_even (hd : dn % 2 = 0) (hl : lam % 2 = 0) (hmn : 2 * m ≤ dn) :
    (((dn : ℤ) - 2 * m - lam) % 4 = 0 →
      ({R | leftFree m dn R ∧ rightFree lam R}.ncard : ℤ) = m - max 0 (min (m : ℤ) ((|lam| - dn + 2 * m) / 4))) ∧
    (((dn : ℤ) - 2 * m - lam) % 4 ≠ 0 → {R | leftFree m dn R ∧ rightFree lam R}.ncard = 0) := by
  classical
  have hk := abs_cases lam
  rw [ncard_eq fun _ => hmn]
  have h1 : ∀ j : ℕ, rightFree lam (leftFreq m dn j) ↔ |lam| ≤ (dn : ℤ) - 2 * m + 4 * j ∧ ((dn : ℤ) - 2 * m - lam) % 4 = 0 := fun j => by
    unfold leftFreq
    rw [rightFree_even hl _ (by omega)]
    omega
  simp only [h1]
  constructor
  · intro h
    rw [← card_ge]
    congr 2
    exact filter_congr fun j _ => by omega
  · intro h
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun j _ hj => h hj.2

/-- The number of the common frequencies for odd `λ`. -/
theorem common_odd (hd : dn % 2 = 1) (hl : lam % 2 = 1) :
    (((dn : ℤ) - 2 * m - lam) % 4 = 0 →
      ({R | leftFree m dn R ∧ rightFree lam R}.ncard : ℤ) = max 0 (min (m : ℤ) ((lam - dn + 2 * m) / 4))) ∧
    (((dn : ℤ) - 2 * m - lam) % 4 ≠ 0 →
      ({R | leftFree m dn R ∧ rightFree lam R}.ncard : ℤ) = max 0 (min (m : ℤ) ((lam + dn + 2 * m) / 4))) := by
  classical
  rw [ncard_eq fun h => absurd hd (by rw [Nat.even_iff.1 h]; omega)]
  have h1 : ∀ j : ℕ, rightFree lam (leftFreq m dn j) ↔ _ := fun j => rightFree_odd hl ((dn : ℤ) - 2 * m + 2 + 4 * j) (by omega)
  simp only [h1]
  constructor
  · intro h
    rw [← card_lt]
    congr 2
    exact filter_congr fun j _ => by omega
  · intro h
    have h2 := card_ge m ((2 * m - dn - lam) / 4)
    rw [filter_congr (q := fun j : ℕ => (2 * (m : ℤ) - dn - lam) / 4 ≤ j) fun j _ => by omega, h2]
    omega

end FreeEnd.Nullity
