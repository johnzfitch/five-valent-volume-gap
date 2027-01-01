/-
"Two Reflections at Fixed Common Spin", Section 5 (the exact nullity): the number of the sources minus the number of the outputs of a grid with
large outer spins, for every common spin.
-/
import FreeEnd.NullityCount

namespace TwoReflections.NullCount

open Finset HalfStrip VolumeGap FreeEnd.Nullity

set_option linter.unusedVariables false

variable {S o₂ o₃ o₄ o₅ m dn : ℕ} {lam : ℤ}

/-- The sites of a diagonal. -/
theorem diag_card (h : HasPattern m dn lam o₂ o₃ o₄ o₅) (hS : (S + o₂ + o₃ + o₄ + o₅) % 2 = 0) (h1 : 2 * (2 * m + dn + |lam|) + 4 * S + 10 ≤ o₂ + o₃) {e : ℕ} (he : e ≤ S) :
    (((gridSite S o₂ o₃ o₄ o₅).filter fun p => (p.1 - p.2 + S) / 2 = (e : ℤ)).card : ℤ) =
      diag S m dn (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - S) / 2) e := by
  obtain ⟨h3, h4⟩ := pattern_abs h
  have h5 := h.2.2
  have h6 := abs_cases lam
  have h5' : (o₂ : ℤ) + o₃ - (o₄ + o₅) = lam := h5
  clear h5
  obtain ⟨A, hA⟩ : ∃ A : ℤ, (o₂ : ℤ) + o₃ = 2 * A := ⟨((o₂ : ℤ) + o₃) / 2, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (o₄ : ℤ) + o₅ - S = 2 * B := ⟨((o₄ : ℤ) + o₅ - S) / 2, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (dn : ℤ) - S = 2 * N := ⟨((dn : ℤ) - S) / 2, by omega⟩
  have hA1 : 2 * (m : ℤ) + dn + S + 4 ≤ A := by omega
  have hB1 : 2 * (m : ℤ) + dn + S + 4 ≤ B := by omega
  have hx : ∀ x : ℤ, ((o₂ : ℤ) - o₃ ≤ x ∧ (o₃ : ℤ) - o₂ ≤ x ∧ x ≤ o₂ + o₃ ∧ (x - o₂ - o₃) % 2 = 0) ↔ 2 * (m : ℤ) ≤ x ∧ x ≤ 2 * A ∧ x % 2 = 0 :=
    fun x => by omega
  have hy : ∀ y : ℤ, ((o₄ : ℤ) - o₅ ≤ y ∧ (o₅ : ℤ) - o₄ ≤ y ∧ y ≤ o₄ + o₅ ∧ (y - o₄ - o₅) % 2 = 0) ↔
      (dn : ℤ) ≤ y ∧ y ≤ 2 * B + S ∧ (y - S) % 2 = 0 := fun y => by omega
  unfold FreeEnd.Nullity.diag
  rw [show ((o₂ : ℤ) + o₃) / 2 = A by omega, show ((o₄ : ℤ) + o₅ - S) / 2 = B by omega, show ((dn : ℤ) - S) / 2 = N by omega]
  have h7 : ((gridSite S o₂ o₃ o₄ o₅).filter fun p => (p.1 - p.2 + S) / 2 = (e : ℤ)) =
      (Icc (max (m : ℤ) (max (N + e) (((e : ℤ) + 1) / 2))) (min A (B + e))).image fun l : ℤ => ((2 * l, 2 * l - 2 * e + S) : ℤ × ℤ) := by
    ext ⟨x, y⟩
    rw [mem_filter, mem_gridSite, mem_image]
    simp only [mem_Icc, Prod.mk.injEq, hx, hy, max_le_iff, le_min_iff]
    clear hx hy h3 h4 h5' h6 h1 hS hA hB h
    constructor
    · rintro ⟨⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9, a10⟩, a11⟩
      exact ⟨x / 2, ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
    · rintro ⟨l, ⟨⟨a1, a2, a3⟩, a4, a5⟩, rfl, rfl⟩
      exact ⟨⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega⟩, by omega⟩
  have h8 : max (m : ℤ) (max (N + e) (((e : ℤ) + 1) / 2)) ≤ min A (B + e) + 1 := by
    refine max_le ?_ (max_le ?_ ?_) <;> rw [← sub_le_iff_le_add] <;> refine le_min ?_ ?_ <;> omega
  rw [h7, card_image_of_injective _ fun a b hab => by simp only [Prod.mk.injEq] at hab; omega, Int.card_Icc, Int.toNat_of_nonneg (by linarith)]

/-- The sources minus the outputs, as an alternating sum. -/
theorem signed_card (h : HasPattern m dn lam o₂ o₃ o₄ o₅) (hS : (S + o₂ + o₃ + o₄ + o₅) % 2 = 0) (h1 : 2 * (2 * m + dn + |lam|) + 4 * S + 10 ≤ o₂ + o₃) :
    (((gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = true).card : ℤ) -
        ((gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = false).card =
      ∑ e ∈ range (S + 1), sgn e * diag S m dn (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - S) / 2) e := by
  have h3 : ∀ p ∈ gridSite S o₂ o₃ o₄ o₅, ((p.1 - p.2 + S : ℤ) / 2).toNat ∈ range (S + 1) := fun p hp => by
    have := mem_gridSite.1 hp
    rw [mem_range]; omega
  have h4 : ∀ b : Bool, ((gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = b).card =
      ∑ p ∈ gridSite S o₂ o₃ o₄ o₅, if isSource S p = b then 1 else 0 := fun b => Finset.card_filter _ _
  rw [h4, h4]
  push_cast
  rw [← sum_sub_distrib, ← sum_fiberwise_of_maps_to h3]
  refine sum_congr rfl fun e he => ?_
  have he' := mem_range.1 he
  rw [← diag_card h hS h1 (by omega : e ≤ S), mul_comm, ← nsmul_eq_mul, ← sum_const]
  have h5 : ((gridSite S o₂ o₃ o₄ o₅).filter fun p => ((p.1 - p.2 + S : ℤ) / 2).toNat = e) =
      (gridSite S o₂ o₃ o₄ o₅).filter fun p => (p.1 - p.2 + S) / 2 = (e : ℤ) :=
    filter_congr fun p hp => by have := mem_gridSite.1 hp; omega
  rw [h5]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
  have hp3 := mem_gridSite.1 hp1
  obtain ⟨h6, -⟩ := pattern_abs h
  unfold isSource sgn
  by_cases hs : (p.1 + p.2 - S) / 2 % 2 = 1
  · rw [ite_eq_left (show e % 2 = 1 by omega)]; simp [hs]
  · rw [ite_eq_right (show ¬e % 2 = 1 by omega)]; simp [hs]

theorem sum_lt' (q : ℕ) (t : ℤ) : ∑ i ∈ range q, (if (i : ℤ) < t then 1 else 0 : ℤ) = max 0 (min (q : ℤ) t) := by
  rw [Finset.sum_boole]
  have : (range q).filter (fun i : ℕ => (i : ℤ) < t) = range (min q t.toNat) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]
  omega

theorem step_even {m n q A B i : ℤ} (h0 : 0 ≤ i) :
    min A (B + (2 * i + 1)) + 1 - max m (max (n - q + (2 * i + 1)) (i + 1)) - (min A (B + (2 * i + 2)) + 1 - max m (max (n - q + (2 * i + 2)) (i + 1))) =
      1 - (if i < max ((m - n + q) / 2) (q - n) then 1 else 0) - (if i < (A - B) / 2 then 1 else 0) := by
  split_ifs <;> omega

theorem step_odd {m n q A B i : ℤ} (h0 : 0 ≤ i) :
    min A (B + (2 * i + 1)) + 1 - max m (max (n - q + (2 * i + 1)) (i + 1)) - (min A (B + 2 * i) + 1 - max m (max (n - q + 2 * i) i)) =
      (if i < min m ((m - n + q + 1) / 2) then 1 else 0) + (if i < (A - B + 1) / 2 then 1 else 0) - 1 := by
  split_ifs <;> omega

/-- The difference for an integral common spin. -/
theorem count_even {q n : ℕ} {A B : ℤ} (h : HasPattern m (2 * n) lam o₂ o₃ o₄ o₅)
    (h1 : 2 * (2 * m + (2 * n : ℕ) + |lam|) + 4 * (2 * q : ℕ) + 10 ≤ (o₂ : ℤ) + o₃) (hA : (o₂ : ℤ) + o₃ = 2 * A) (hB : (o₄ : ℤ) + o₅ = 2 * B + 2 * q) :
    (((gridSite (2 * q) o₂ o₃ o₄ o₅).filter fun p => isSource (2 * q) p = true).card : ℤ) -
        ((gridSite (2 * q) o₂ o₃ o₄ o₅).filter fun p => isSource (2 * q) p = false).card =
      -(min A B + 1 - max (m : ℤ) (n - q)) + (q - max 0 (min (q : ℤ) (max ((m - n + q) / 2) (q - n))) - max 0 (min (q : ℤ) ((A - B) / 2))) := by
  have hd : ∀ e : ℕ, diag (2 * q) m (2 * n) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q : ℕ)) / 2) e =
      min A (B + e) + 1 - max (m : ℤ) (max ((n : ℤ) - q + e) (((e : ℤ) + 1) / 2)) := fun e => by
    unfold FreeEnd.Nullity.diag
    rw [show ((o₂ : ℤ) + o₃) / 2 = A by omega, show ((o₄ : ℤ) + o₅ - (2 * q : ℕ)) / 2 = B by omega,
      show (((2 * n : ℕ) : ℤ) - (2 * q : ℕ)) / 2 = (n : ℤ) - q by omega]
  rw [signed_card h (by omega) h1, alt_odd]
  have h7 : ∀ i ∈ range q, diag (2 * q) m (2 * n) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q : ℕ)) / 2) (2 * i + 1) -
      diag (2 * q) m (2 * n) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q : ℕ)) / 2) (2 * i + 2) =
        1 - (if (i : ℤ) < max (((m : ℤ) - n + q) / 2) (q - n) then 1 else 0) - (if (i : ℤ) < (A - B) / 2 then 1 else 0) := fun i hi => by
    rw [hd, hd, ← step_even (m := m) (n := n) (q := q) (A := A) (B := B) (i := i) (by omega)]
    push_cast
    rw [show ((2 : ℤ) * i + 1 + 1) / 2 = i + 1 by omega, show ((2 : ℤ) * i + 2 + 1) / 2 = i + 1 by omega]
  rw [sum_congr rfl h7, sum_sub_distrib, sum_sub_distrib, sum_lt', sum_lt', hd]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  rw [show max (m : ℤ) (max ((n : ℤ) - q + 0) 0) = max (m : ℤ) (n - q) by omega, add_zero]

/-- The difference for a half-odd common spin. -/
theorem count_odd {q n : ℕ} {A B : ℤ} (h : HasPattern m (2 * n + 1) lam o₂ o₃ o₄ o₅)
    (h1 : 2 * (2 * m + (2 * n + 1 : ℕ) + |lam|) + 4 * (2 * q + 1 : ℕ) + 10 ≤ (o₂ : ℤ) + o₃) (hA : (o₂ : ℤ) + o₃ = 2 * A)
    (hB : (o₄ : ℤ) + o₅ = 2 * B + 2 * q + 1) :
    (((gridSite (2 * q + 1) o₂ o₃ o₄ o₅).filter fun p => isSource (2 * q + 1) p = true).card : ℤ) -
        ((gridSite (2 * q + 1) o₂ o₃ o₄ o₅).filter fun p => isSource (2 * q + 1) p = false).card =
      max 0 (min ((q : ℤ) + 1) (min (m : ℤ) ((m - n + q + 1) / 2))) + max 0 (min ((q : ℤ) + 1) ((A - B + 1) / 2)) - (q + 1) := by
  have hd : ∀ e : ℕ, diag (2 * q + 1) m (2 * n + 1) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q + 1 : ℕ)) / 2) e =
      min A (B + e) + 1 - max (m : ℤ) (max ((n : ℤ) - q + e) (((e : ℤ) + 1) / 2)) := fun e => by
    unfold FreeEnd.Nullity.diag
    rw [show ((o₂ : ℤ) + o₃) / 2 = A by omega, show ((o₄ : ℤ) + o₅ - (2 * q + 1 : ℕ)) / 2 = B by omega,
      show (((2 * n + 1 : ℕ) : ℤ) - (2 * q + 1 : ℕ)) / 2 = (n : ℤ) - q by omega]
  rw [signed_card h (by omega) h1, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, alt_even]
  have h7 : ∀ i ∈ range (q + 1), diag (2 * q + 1) m (2 * n + 1) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q + 1 : ℕ)) / 2) (2 * i + 1) -
      diag (2 * q + 1) m (2 * n + 1) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q + 1 : ℕ)) / 2) (2 * i) =
        (if (i : ℤ) < min (m : ℤ) (((m : ℤ) - n + q + 1) / 2) then 1 else 0) + (if (i : ℤ) < (A - B + 1) / 2 then 1 else 0) - 1 := fun i hi => by
    rw [hd, hd, ← step_odd (m := m) (n := n) (q := q) (A := A) (B := B) (i := i) (by omega)]
    push_cast
    rw [show ((2 : ℤ) * i + 1 + 1) / 2 = i + 1 by omega, show ((2 : ℤ) * i + 1) / 2 = i by omega]
  rw [sum_congr rfl h7, sum_sub_distrib, sum_add_distrib, sum_lt', sum_lt']
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

end TwoReflections.NullCount
