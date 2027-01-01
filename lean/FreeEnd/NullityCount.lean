/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 5: the number of the sources minus the number of the outputs of a
large grid. The colour is constant on the diagonals `ℓ - k = e - J`, `0 ≤ e ≤ 2J`, so the difference is an alternating sum of their lengths.
-/
import HalfStrip.Cells

namespace FreeEnd.Nullity

open Finset HalfStrip VolumeGap

set_option linter.unusedVariables false

/-- The sign of a diagonal. -/
def sgn (e : ℕ) : ℤ := if e % 2 = 1 then 1 else -1

theorem alt_even (g : ℕ → ℤ) (q : ℕ) : ∑ e ∈ range (2 * q), sgn e * g e = ∑ i ∈ range q, (g (2 * i + 1) - g (2 * i)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    have h1 : sgn (2 * q) = -1 := by unfold sgn; rw [ite_eq_right (by omega)]
    have h2 : sgn (2 * q + 1) = 1 := by unfold sgn; rw [ite_eq_left (by omega)]
    rw [h1, h2]; ring

theorem alt_odd (g : ℕ → ℤ) (q : ℕ) :
    ∑ e ∈ range (2 * q + 1), sgn e * g e = -g 0 + ∑ i ∈ range q, (g (2 * i + 1) - g (2 * i + 2)) := by
  induction q with
  | zero => simp [sgn]
  | succ q ih =>
    rw [show 2 * (q + 1) + 1 = 2 * q + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    have h1 : sgn (2 * q + 1 + 1) = -1 := by unfold sgn; rw [ite_eq_right (by omega)]
    have h2 : sgn (2 * q + 1) = 1 := by unfold sgn; rw [ite_eq_left (by omega)]
    rw [h1, h2]; ring

theorem sum_lt (q : ℕ) (t : ℤ) (h0 : 0 ≤ t) (h1 : t ≤ q) : ∑ i ∈ range q, (if (i : ℤ) < t then 1 else 0 : ℤ) = t := by
  rw [Finset.sum_boole]
  have : (range q).filter (fun i : ℕ => (i : ℤ) < t) = range t.toNat := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]
  omega

variable {S o₂ o₃ o₄ o₅ m dn : ℕ} {lam : ℤ}

/-- The length of the diagonal `e`. -/
def diag (S m dn : ℕ) (A B : ℤ) (e : ℕ) : ℤ :=
  min A (B + e) + 1 - max (m : ℤ) (max (((dn : ℤ) - S) / 2 + e) (((e : ℤ) + 1) / 2))

theorem pattern_abs (h : HasPattern m dn lam o₂ o₃ o₄ o₅) :
    ((o₂ : ℤ) - o₃ = 2 * m ∨ (o₃ : ℤ) - o₂ = 2 * m) ∧ ((o₄ : ℤ) - o₅ = dn ∨ (o₅ : ℤ) - o₄ = dn) := by
  obtain ⟨h1, h2, -⟩ := h
  have := abs_cases ((o₂ : ℤ) - o₃)
  have := abs_cases ((o₄ : ℤ) - o₅)
  omega

theorem step_even {m n q A B i : ℤ} (h0 : 0 ≤ i) (h1 : i < q) (h2 : 0 ≤ m) (h3 : 0 ≤ n) (h4 : m + n + 2 ≤ q) (h5 : A - B ≤ 2 * q)
    (h6 : 3 * q + 2 ≤ A) :
    min A (B + (2 * i + 1)) + 1 - max m (max (n - q + (2 * i + 1)) (i + 1)) - (min A (B + (2 * i + 2)) + 1 - max m (max (n - q + (2 * i + 2)) (i + 1))) =
      1 - (if i < q - n then 1 else 0) - (if i < (A - B) / 2 then 1 else 0) := by
  have e1 : max m (max (n - q + (2 * i + 1)) (i + 1)) = max m (i + 1) + if i < q - n then 0 else n - q + i := by
    split_ifs <;> omega
  have e2 : max m (max (n - q + (2 * i + 2)) (i + 1)) = max m (i + 1) + if i < q - n then 0 else n - q + i + 1 := by
    split_ifs <;> omega
  rw [e1, e2]
  split_ifs <;> omega

theorem step_odd {m n q A B i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ q) (h2 : 0 ≤ m) (h3 : 0 ≤ n) (h4 : m + n + 2 ≤ q) (h5 : A - B ≤ 2 * q + 1)
    (h6 : 3 * q + 2 ≤ A) :
    min A (B + (2 * i + 1)) + 1 - max m (max (n - q + (2 * i + 1)) (i + 1)) - (min A (B + 2 * i) + 1 - max m (max (n - q + 2 * i) i)) =
      (if i < m then 1 else 0) + (if i < (A - B + 1) / 2 then 1 else 0) - 1 := by
  have e1 : max m (max (n - q + (2 * i + 1)) (i + 1)) = max m (i + 1) + if i < q - n then 0 else n - q + i := by
    split_ifs <;> omega
  have e2 : max m (max (n - q + 2 * i) i) = max m i + if i < q - n then 0 else n - q + i := by
    split_ifs <;> omega
  rw [e1, e2]
  split_ifs <;> omega

/-- The sites of a diagonal. -/
theorem diag_card (h : HasPattern m dn lam o₂ o₃ o₄ o₅) (hS : (S + o₂ + o₃ + o₄ + o₅) % 2 = 0) (h1 : 2 * m + dn + |lam| + 4 ≤ S)
    (h2 : 3 * S + 10 ≤ o₂ + o₃) {e : ℕ} (he : e ≤ S) :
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
  have hB1 : A - B ≤ S := by omega
  have hB2 : 0 ≤ A - B := by omega
  have hA1 : 3 * (S : ℤ) + 10 ≤ 2 * A := by omega
  have h1' : 2 * (m : ℤ) + dn + 4 ≤ S := by omega
  have hx : ∀ x : ℤ, ((o₂ : ℤ) - o₃ ≤ x ∧ (o₃ : ℤ) - o₂ ≤ x ∧ x ≤ o₂ + o₃ ∧ (x - o₂ - o₃) % 2 = 0) ↔ 2 * (m : ℤ) ≤ x ∧ x ≤ 2 * A ∧ x % 2 = 0 :=
    fun x => by omega
  have hy : ∀ y : ℤ, ((o₄ : ℤ) - o₅ ≤ y ∧ (o₅ : ℤ) - o₄ ≤ y ∧ y ≤ o₄ + o₅ ∧ (y - o₄ - o₅) % 2 = 0) ↔
      (dn : ℤ) ≤ y ∧ y ≤ 2 * B + S ∧ (y - S) % 2 = 0 := fun y => by omega
  unfold diag
  rw [show ((o₂ : ℤ) + o₃) / 2 = A by omega, show ((o₄ : ℤ) + o₅ - S) / 2 = B by omega, show ((dn : ℤ) - S) / 2 = N by omega]
  have h7 : ((gridSite S o₂ o₃ o₄ o₅).filter fun p => (p.1 - p.2 + S) / 2 = (e : ℤ)) =
      (Icc (max (m : ℤ) (max (N + e) (((e : ℤ) + 1) / 2))) (min A (B + e))).image fun l : ℤ => ((2 * l, 2 * l - 2 * e + S) : ℤ × ℤ) := by
    ext ⟨x, y⟩
    rw [mem_filter, mem_gridSite, mem_image]
    simp only [mem_Icc, Prod.mk.injEq, hx, hy, max_le_iff, le_min_iff]
    clear hx hy h3 h4 h5' h6 h1 h2 hS hA hB h
    constructor
    · rintro ⟨⟨⟨a1, a2, a3⟩, ⟨a4, a5, a6⟩, a7, a8, a9, a10⟩, a11⟩
      exact ⟨x / 2, ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
    · rintro ⟨l, ⟨⟨a1, a2, a3⟩, a4, a5⟩, rfl, rfl⟩
      exact ⟨⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, by omega⟩, by omega⟩
  have h8 : max (m : ℤ) (max (N + e) (((e : ℤ) + 1) / 2)) ≤ min A (B + e) + 1 := by
    refine max_le ?_ (max_le ?_ ?_) <;> rw [← sub_le_iff_le_add] <;> refine le_min ?_ ?_ <;> omega
  rw [h7, card_image_of_injective _ fun a b hab => by simp only [Prod.mk.injEq] at hab; omega, Int.card_Icc, Int.toNat_of_nonneg (by linarith)]

/-- The sources minus the outputs, as an alternating sum. -/
theorem signed_card (h : HasPattern m dn lam o₂ o₃ o₄ o₅) (hS : (S + o₂ + o₃ + o₄ + o₅) % 2 = 0) (h1 : 2 * m + dn + |lam| + 4 ≤ S)
    (h2 : 3 * S + 10 ≤ o₂ + o₃) :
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
  rw [← diag_card h hS h1 h2 (by omega : e ≤ S), mul_comm, ← nsmul_eq_mul, ← sum_const]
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

/-- The difference for an integral common spin. -/
theorem count_even (h : HasPattern m dn lam o₂ o₃ o₄ o₅) (hS : (S + o₂ + o₃ + o₄ + o₅) % 2 = 0) (h1 : 2 * m + dn + |lam| + 4 ≤ S)
    (h2 : 3 * S + 10 ≤ o₂ + o₃) (he : S % 2 = 0) :
    2 * ((((gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = true).card : ℤ) -
        ((gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = false).card) =
      S - 2 * (((o₂ : ℤ) + o₃ + o₄ + o₅ + 4 + S) / 4) + 2 * m + dn := by
  obtain ⟨h3, h4⟩ := pattern_abs h
  have h5 := h.2.2
  have h6 := abs_cases lam
  obtain ⟨q, rfl⟩ : ∃ q, S = 2 * q := ⟨S / 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, dn = 2 * n := ⟨dn / 2, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ, (o₂ : ℤ) + o₃ = 2 * A := ⟨((o₂ : ℤ) + o₃) / 2, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (o₄ : ℤ) + o₅ - (2 * q : ℕ) = 2 * B := ⟨((o₄ : ℤ) + o₅ - (2 * q : ℕ)) / 2, by omega⟩
  have hd : ∀ e : ℕ, diag (2 * q) m (2 * n) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q : ℕ)) / 2) e =
      min A (B + e) + 1 - max (m : ℤ) (max ((n : ℤ) - q + e) (((e : ℤ) + 1) / 2)) := fun e => by
    unfold diag
    rw [show ((o₂ : ℤ) + o₃) / 2 = A by omega, show ((o₄ : ℤ) + o₅ - (2 * q : ℕ)) / 2 = B by omega,
      show (((2 * n : ℕ) : ℤ) - (2 * q : ℕ)) / 2 = (n : ℤ) - q by omega]
  rw [signed_card h hS h1 h2, alt_odd]
  have hc : (2 * m + (2 * n : ℕ) : ℤ) + |lam| + 4 ≤ (2 * q : ℕ) := h1
  push_cast at hc hB
  have h7 : ∀ i ∈ range q, diag (2 * q) m (2 * n) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q : ℕ)) / 2) (2 * i + 1) -
      diag (2 * q) m (2 * n) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q : ℕ)) / 2) (2 * i + 2) =
        1 - (if (i : ℤ) < q - n then 1 else 0) - (if (i : ℤ) < (A - B) / 2 then 1 else 0) := fun i hi => by
    have := mem_range.1 hi
    rw [hd, hd, ← step_even (m := m) (n := n) (q := q) (A := A) (B := B) (i := i) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]
    push_cast
    rw [show ((2 : ℤ) * i + 1 + 1) / 2 = i + 1 by omega, show ((2 : ℤ) * i + 2 + 1) / 2 = i + 1 by omega]
  rw [sum_congr rfl h7, sum_sub_distrib, sum_sub_distrib, sum_lt _ _ (by omega) (by omega), sum_lt _ _ (by omega) (by omega), hd]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  rw [show min A (B + 0) = B by omega, show max (m : ℤ) (max ((n : ℤ) - q + 0) 0) = m by omega]
  omega

/-- The difference for a half-odd common spin. -/
theorem count_odd (h : HasPattern m dn lam o₂ o₃ o₄ o₅) (hS : (S + o₂ + o₃ + o₄ + o₅) % 2 = 0) (h1 : 2 * m + dn + |lam| + 4 ≤ S)
    (h2 : 3 * S + 10 ≤ o₂ + o₃) (he : S % 2 = 1) :
    (((gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = true).card : ℤ) -
        ((gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = false).card = ((S + lam) / 2 + 1) / 2 - (S + 1) / 2 + m := by
  obtain ⟨h3, h4⟩ := pattern_abs h
  have h5 := h.2.2
  have h6 := abs_cases lam
  obtain ⟨q, rfl⟩ : ∃ q, S = 2 * q + 1 := ⟨S / 2, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, dn = 2 * n + 1 := ⟨dn / 2, by omega⟩
  obtain ⟨A, hA⟩ : ∃ A : ℤ, (o₂ : ℤ) + o₃ = 2 * A := ⟨((o₂ : ℤ) + o₃) / 2, by omega⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ, (o₄ : ℤ) + o₅ - (2 * q + 1 : ℕ) = 2 * B := ⟨((o₄ : ℤ) + o₅ - (2 * q + 1 : ℕ)) / 2, by omega⟩
  have hd : ∀ e : ℕ, diag (2 * q + 1) m (2 * n + 1) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q + 1 : ℕ)) / 2) e =
      min A (B + e) + 1 - max (m : ℤ) (max ((n : ℤ) - q + e) (((e : ℤ) + 1) / 2)) := fun e => by
    unfold diag
    rw [show ((o₂ : ℤ) + o₃) / 2 = A by omega, show ((o₄ : ℤ) + o₅ - (2 * q + 1 : ℕ)) / 2 = B by omega,
      show (((2 * n + 1 : ℕ) : ℤ) - (2 * q + 1 : ℕ)) / 2 = (n : ℤ) - q by omega]
  rw [signed_card h hS h1 h2, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, alt_even]
  have hc : (2 * m + (2 * n + 1 : ℕ) : ℤ) + |lam| + 4 ≤ (2 * q + 1 : ℕ) := h1
  push_cast at hc hB
  have h7 : ∀ i ∈ range (q + 1), diag (2 * q + 1) m (2 * n + 1) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q + 1 : ℕ)) / 2) (2 * i + 1) -
      diag (2 * q + 1) m (2 * n + 1) (((o₂ : ℤ) + o₃) / 2) (((o₄ : ℤ) + o₅ - (2 * q + 1 : ℕ)) / 2) (2 * i) =
        (if (i : ℤ) < m then 1 else 0) + (if (i : ℤ) < (A - B + 1) / 2 then 1 else 0) - 1 := fun i hi => by
    have := mem_range.1 hi
    rw [hd, hd, ← step_odd (m := m) (n := n) (q := q) (A := A) (B := B) (i := i) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)]
    push_cast
    rw [show ((2 : ℤ) * i + 1 + 1) / 2 = i + 1 by omega, show ((2 : ℤ) * i + 1) / 2 = i by omega]
  rw [sum_congr rfl h7, sum_sub_distrib, sum_add_distrib, sum_lt _ _ (by omega) (by omega), sum_lt _ _ (by omega) (by omega)]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  push_cast
  omega

end FreeEnd.Nullity
