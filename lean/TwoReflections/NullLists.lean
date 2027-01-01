/-
"Two Reflections at Fixed Common Spin", Section 5 (the exact nullity): the number of the common frequencies up to `S`, and the number of the sources
in the first row, in closed form.
-/
import FreeEnd.NullityLists
import TwoReflections.NullKer

namespace TwoReflections.NullLists

open Finset FreeEnd FreeEnd.Nullity VolumeGap UniformGap NullKer

variable {m dn S : ℕ} {lam : ℤ}

/-- The common frequencies up to `S`. -/
def common (S m dn : ℕ) (lam : ℤ) : Set ℕ := {R | R ≤ S ∧ leftFree m dn R ∧ rightFree lam R}

theorem card_between (m : ℕ) (a b : ℤ) :
    (((range m).filter fun j : ℕ => a ≤ (j : ℤ) ∧ (j : ℤ) < b).card : ℤ) = max 0 (min (m : ℤ) b - max 0 a) := by
  have : (range m).filter (fun j : ℕ => a ≤ (j : ℤ) ∧ (j : ℤ) < b) = Ico a.toNat (min m b.toNat) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, Nat.card_Ico]
  omega

open Classical in
theorem ncard_common (hmn : Even dn → 2 * m ≤ dn) :
    (common S m dn lam).ncard = ((range m).filter fun j => leftFreq m dn j ≤ S ∧ rightFree lam (leftFreq m dn j)).card := by
  have h : common S m dn lam =
      (((range m).filter fun j => leftFreq m dn j ≤ S ∧ rightFree lam (leftFreq m dn j)).image (leftFreq m dn) : Finset ℕ) := by
    ext R
    simp only [common, Set.mem_ofPred_eq, leftFree_iff, coe_image, coe_filter, mem_range, Set.mem_image]
    constructor
    · rintro ⟨h0, ⟨j, hj, rfl⟩, h⟩; exact ⟨j, ⟨hj, h0, h⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h0, h⟩, rfl⟩; exact ⟨h0, ⟨j, hj, rfl⟩, h⟩
  rw [h, Set.ncard_coe_finset, card_image_of_injective _ fun i j hij => leftFreq_inj hmn hij]

/-- Even `λ`, one residue. -/
theorem common_even {n k q : ℤ} (hd : (dn : ℤ) = 2 * n) (hl : lam = 2 * k) (hS : (S : ℤ) = 2 * q) (hmn : (m : ℤ) ≤ n) (h : (n - m - k) % 2 = 0) :
    ((common S m dn lam).ncard : ℤ) = max 0 (min (m : ℤ) ((q - n + m + 1) / 2) - max 0 ((|k| - n + m) / 2)) := by
  classical
  have hk := abs_cases lam
  have hk' := abs_cases k
  rw [ncard_common fun _ => by omega, ← card_between]
  congr 2
  refine filter_congr fun j _ => ?_
  unfold leftFreq
  rw [rightFree_even (by omega) _ (by omega)]
  omega

/-- Even `λ`, two residues. -/
theorem common_mixed {n k : ℤ} (hd : (dn : ℤ) = 2 * n) (hl : lam = 2 * k) (hmn : (m : ℤ) ≤ n) (h : (n - m - k) % 2 = 1) :
    (common S m dn lam).ncard = 0 := by
  classical
  rw [ncard_common fun _ => by omega, card_eq_zero, filter_eq_empty_iff]
  intro j _ hj
  have h1 := hj.2
  unfold leftFreq at h1
  rw [rightFree_even (by omega) _ (by omega)] at h1
  omega

/-- Odd `λ`: `δ` is one of the two signs of `dn`. -/
theorem common_odd {δ : ℤ} (hd : |δ| = dn) (hl : lam % 2 = 1) (hδ : δ % 2 = 1) (h : (δ - 2 * m - lam) % 4 = 0) :
    ((common S m dn lam).ncard : ℤ) =
      max 0 (min (m : ℤ) (min ((lam - δ + 2 * m) / 4) ((S - δ + 2 * m + 2) / 4)) - max 0 ((2 * m - δ - S + 1) / 4)) := by
  classical
  have hk := abs_cases δ
  rw [ncard_common fun h => by rcases h with ⟨r, h⟩; omega]
  by_cases hs : δ = dn
  · rw [← card_between]
    congr 2
    refine filter_congr fun j _ => ?_
    unfold leftFreq
    rw [rightFree_odd hl _ (by omega)]
    omega
  · have h1 : δ = -dn := by omega
    have h2 : ((range m).filter fun j => leftFreq m dn j ≤ S ∧ rightFree lam (leftFreq m dn j)).card =
        ((range m).filter fun j : ℕ => (2 * m - δ - S + 1) / 4 ≤ (j : ℤ) ∧ (j : ℤ) < min ((lam - δ + 2 * m) / 4) ((S - δ + 2 * m + 2) / 4)).card := by
      refine card_bij' (fun j _ => m - 1 - j) (fun j _ => m - 1 - j) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_)
      · rw [mem_filter, mem_range] at hj ⊢
        unfold leftFreq at hj
        rw [rightFree_odd hl _ (by omega)] at hj
        omega
      · rw [mem_filter, mem_range] at hj ⊢
        unfold leftFreq
        rw [rightFree_odd hl _ (by omega)]
        omega
      · rw [mem_filter, mem_range] at hj; omega
      · rw [mem_filter, mem_range] at hj; omega
    rw [h2, card_between]

/-- The number of the sources in the first row. -/
theorem card_firstRow {x y z w : ℕ} (hm : (y : ℤ) - x = 2 * m) (hd : |(z : ℤ) - w| = dn) (hb : 2 * m + S ≤ z + w) (hpar : (S + x + y + z + w) % 2 = 0) :
    ((firstRow ⟨S, x, y, z, w⟩ m).card : ℤ) = max 0 (min (m : ℤ) (min ((S + 2 * m + 2 - dn) / 4) ((S + 1) / 2))) := by
  have hk := abs_cases ((z : ℤ) - w)
  have h1 : firstRow ⟨S, x, y, z, w⟩ m = ((range m).filter fun j : ℕ => (0 : ℤ) ≤ j ∧ (j : ℤ) < min (((S : ℤ) + 2 * m + 2 - dn) / 4) (((S : ℤ) + 1) / 2)).image
      fun j : ℕ => ((2 * m, (S : ℤ) + 2 * m - 2 - 4 * j) : ℤ × ℤ) := by
    ext ⟨p, r⟩
    rw [firstRow, mem_filter, Spins.row_mem_src, Spins.row_mem_sites, mem_image]
    simp only [mem_filter, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨h2, h3⟩, h4⟩
      exact ⟨(((S : ℤ) + 2 * m - 2 - r) / 4).toNat, by omega, by omega, by omega⟩
    · rintro ⟨j, h2, h3, h4⟩
      omega
  rw [h1, card_image_of_injective _ fun a b hab => by simp only [Prod.mk.injEq] at hab; omega, card_between, max_self, sub_zero]

end TwoReflections.NullLists
