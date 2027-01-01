/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 1: facts on the two lists of values, `formLevel` with the zeros and
`endLevel` without them. Below each bound there are finitely many records, the infimum is attained, `i + 1` records have values at most the
level `i`, and every record with a smaller value is among them.
-/
import FreeEnd.Defs

namespace FreeEnd.Count

open Set

/-! ### Lists in general -/

section General

variable {α : Type*} {D : Set α} {f : α → ℝ}

/-- The number `i` in increasing order among the values of `f` on `D`. -/
noncomputable def lev (D : Set α) (f : α → ℝ) (i : ℕ) : ℝ := sInf {x | (i : ℕ∞) < {q | q ∈ D ∧ f q ≤ x}.encard}

theorem lev_bdd (hfin : ∀ x, {q | q ∈ D ∧ f q ≤ x}.Finite) (i : ℕ) : BddBelow {x | (i : ℕ∞) < {q | q ∈ D ∧ f q ≤ x}.encard} := by
  obtain ⟨y, hy⟩ := ((hfin 0).image f).bddBelow
  refine ⟨min y 0, fun x hx => ?_⟩
  by_contra h
  rw [not_le, lt_min_iff] at h
  have : {q | q ∈ D ∧ f q ≤ x} = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq => ?_
    have := hy (mem_image_of_mem f (show q ∈ {q | q ∈ D ∧ f q ≤ 0} from ⟨hq.1, hq.2.trans h.2.le⟩))
    linarith [hq.2, h.1]
  rw [mem_ofPred_eq, this, encard_empty] at hx
  exact absurd hx (by simp)

theorem lev_nonempty (hinf : D.Infinite) (i : ℕ) : {x | (i : ℕ∞) < {q | q ∈ D ∧ f q ≤ x}.encard}.Nonempty := by
  obtain ⟨s, hs, hc⟩ := hinf.exists_subset_card_eq (i + 1)
  obtain ⟨x, hx⟩ := (s.finite_toSet.image f).bddAbove
  refine ⟨x, ?_⟩
  have h1 : (s : Set α) ⊆ {q | q ∈ D ∧ f q ≤ x} := fun q hq => ⟨hs hq, hx (mem_image_of_mem f hq)⟩
  refine lt_of_lt_of_le ?_ (encard_le_encard h1)
  rw [encard_coe_eq_coe_finsetCard, hc]
  exact_mod_cast Nat.lt_succ_self i

/-- The infimum is attained. -/
theorem lt_encard (hfin : ∀ x, {q | q ∈ D ∧ f q ≤ x}.Finite) (hinf : D.Infinite) (i : ℕ) :
    (i : ℕ∞) < {q | q ∈ D ∧ f q ≤ lev D f i}.encard := by
  set y := lev D f i with hy
  -- just above `y` there are no further values
  obtain ⟨d, hd, h⟩ : ∃ d > 0, ∀ q ∈ D, f q < y + d → f q ≤ y := by
    have h1 : ({q | q ∈ D ∧ f q ≤ y + 1} \ {q | f q ≤ y}).Finite := (hfin _).sdiff
    rcases ({q | q ∈ D ∧ f q ≤ y + 1} \ {q | f q ≤ y}).eq_empty_or_nonempty with h2 | h2
    · refine ⟨1, one_pos, fun q hq h3 => ?_⟩
      by_contra h4
      exact (h2 ▸ (⟨⟨hq, h3.le⟩, h4⟩ : q ∈ {q | q ∈ D ∧ f q ≤ y + 1} \ {q | f q ≤ y}) : q ∈ (∅ : Set α))
    · obtain ⟨p, hp, hmin⟩ := h1.exists_minimalFor f _ h2
      have hp2 : y < f p := not_le.1 hp.2
      refine ⟨f p - y, by linarith, fun q hq h3 => ?_⟩
      by_contra h4
      have h5 : f q < f p := by linarith
      exact absurd (hmin ⟨⟨hq, h5.le.trans hp.1.2⟩, h4⟩ h5.le) (not_le.2 h5)
  obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt (lev_nonempty (f := f) hinf i) (show lev D f i < y + d by linarith)
  exact lt_of_lt_of_le hx (encard_le_encard fun q hq => ⟨hq.1, h q hq.1 (hq.2.trans_lt hxy)⟩)

theorem lev_le (hfin : ∀ x, {q | q ∈ D ∧ f q ≤ x}.Finite) {i : ℕ} {x : ℝ} (h : (i : ℕ∞) < {q | q ∈ D ∧ f q ≤ x}.encard) :
    lev D f i ≤ x := csInf_le (lev_bdd hfin i) h

theorem lev_mono (hfin : ∀ x, {q | q ∈ D ∧ f q ≤ x}.Finite) (hinf : D.Infinite) : Monotone (lev D f) := fun i j hij =>
  lev_le hfin (lt_of_le_of_lt (by exact_mod_cast hij) (lt_encard hfin hinf j))

/-- At most `i` values are smaller than the level `i`. -/
theorem encard_lt_le (hfin : ∀ x, {q | q ∈ D ∧ f q ≤ x}.Finite) (i : ℕ) : {q | q ∈ D ∧ f q < lev D f i}.encard ≤ i := by
  by_contra h
  rw [not_le] at h
  have hf : {q | q ∈ D ∧ f q < lev D f i}.Finite := (hfin (lev D f i)).subset fun q hq => ⟨hq.1, hq.2.le⟩
  have hne : {q | q ∈ D ∧ f q < lev D f i}.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro h0; rw [h0, encard_empty] at h; exact absurd h (by simp)
  obtain ⟨p, hp, hmax⟩ := hf.exists_maximalFor f _ hne
  have h2 : lev D f i ≤ f p := lev_le hfin (lt_of_lt_of_le h (encard_le_encard fun q hq => ⟨hq.1, by
    by_contra h3
    exact h3 (hmax hq (not_le.1 h3).le)⟩))
  exact absurd hp.2 (not_lt.2 h2)

/-- There are `i + 1` members with values at most the level `i`, and every member with a smaller value is among them. -/
theorem exists_finset (hfin : ∀ x, {q | q ∈ D ∧ f q ≤ x}.Finite) (hinf : D.Infinite) (i : ℕ) :
    ∃ s : Finset α, s.card = i + 1 ∧ (∀ q ∈ s, q ∈ D ∧ f q ≤ lev D f i) ∧ ∀ q ∈ D, f q < lev D f i → q ∈ s := by
  classical
  have hf : {q | q ∈ D ∧ f q < lev D f i}.Finite := (hfin (lev D f i)).subset fun q hq => ⟨hq.1, hq.2.le⟩
  have h1 := encard_lt_le hfin i
  have h2 := lt_encard hfin hinf i
  rw [hf.encard_eq_coe_toFinset_card] at h1
  rw [(hfin _).encard_eq_coe_toFinset_card] at h2
  obtain ⟨s, h3, h4, h5⟩ := Finset.exists_subsuperset_card_eq (s := hf.toFinset) (t := (hfin (lev D f i)).toFinset) (n := i + 1)
    (fun q hq => by simp only [Finite.mem_toFinset, mem_ofPred_eq] at hq ⊢; exact ⟨hq.1, hq.2.le⟩)
    ((Nat.cast_le.1 h1).trans (Nat.le_succ i)) (Nat.succ_le_of_lt (Nat.cast_lt.1 h2))
  exact ⟨s, h5, fun q hq => by simpa using h4 hq, fun q hq h => h3 (by simpa using ⟨hq, h⟩)⟩

/-- The level is one of the values. -/
theorem exists_eq (hfin : ∀ x, {q | q ∈ D ∧ f q ≤ x}.Finite) (hinf : D.Infinite) (i : ℕ) : ∃ q ∈ D, f q = lev D f i := by
  by_contra h
  push Not at h
  have h1 := lt_encard hfin hinf i
  refine absurd (h1.trans_le (encard_le_encard fun q hq => ?_)) (not_lt.2 (encard_lt_le hfin i))
  exact ⟨hq.1, lt_of_le_of_ne hq.2 (h q hq.1)⟩

end General

/-! ### The records -/

variable {m dn : ℕ} {lam : ℤ}

theorem leftFree_le {R : ℕ} (h : leftFree m dn R) : R ≤ dn + 6 * m + 2 := by
  obtain ⟨j, hj, h⟩ := h
  have : |(dn : ℤ) - 2 * m + 2 + 4 * j| ≤ dn + 6 * m + 2 := abs_le.2 ⟨by omega, by omega⟩
  omega

theorem offset_nonneg (R : ℕ) : 0 ≤ offset m dn lam R := by
  unfold offset; split_ifs <;> norm_num

theorem offset_le_one (R : ℕ) : offset m dn lam R ≤ 1 := by
  unfold offset; split_ifs <;> norm_num

theorem half_le_offset {R : ℕ} (h : ¬(leftFree m dn R ∧ rightFree lam R)) : 1 / 2 ≤ offset m dn lam R := by
  unfold offset; rw [ite_eq_right h]; split_ifs <;> norm_num

theorem recordValue_nonneg (q : ℕ × ℕ) : 0 ≤ recordValue m dn lam q := by
  have := offset_nonneg (m := m) (dn := dn) (lam := lam) q.1
  have := Real.pi_pos
  unfold recordValue; positivity

/-- A value is zero only for the constant mode of a frequency that is free at both ends. -/
theorem recordValue_eq_zero {q : ℕ × ℕ} (hq : 0 < q.1) :
    recordValue m dn lam q = 0 ↔ q.2 = 0 ∧ leftFree m dn q.1 ∧ rightFree lam q.1 := by
  have h1 : (0 : ℝ) < Real.pi * q.1 := mul_pos Real.pi_pos (Nat.cast_pos.2 hq)
  have h0 := offset_nonneg (m := m) (dn := dn) (lam := lam) q.1
  have h2 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
  unfold recordValue
  rw [mul_eq_zero, or_iff_right h1.ne']
  constructor
  · intro h
    have h3 : (q.2 : ℝ) = 0 := by linarith
    refine ⟨Nat.cast_eq_zero.1 h3, ?_⟩
    by_contra h4
    have := half_le_offset h4
    linarith
  · rintro ⟨h3, h4⟩
    rw [h3, offset, ite_eq_left h4]; simp

/-- Finitely many records have a value below a given bound. -/
theorem finite_records (x : ℝ) : {q | IsRecord dn q ∧ recordValue m dn lam q ≤ x}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge x
  refine ((finite_Iic (dn + 6 * m + 2 + N)).prod (finite_Iic N)).subset fun q hq => ?_
  obtain ⟨⟨h1, -⟩, h2⟩ := hq
  have h0 := offset_nonneg (m := m) (dn := dn) (lam := lam) q.1
  have h3 : (1 : ℝ) ≤ q.1 := by exact_mod_cast h1
  have h4 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
  have hpi := Real.pi_gt_three
  unfold recordValue at h2
  refine ⟨mem_Iic.2 ?_, mem_Iic.2 ?_⟩
  · by_cases h5 : leftFree m dn q.1
    · exact (leftFree_le h5).trans (Nat.le_add_right _ _)
    · have h6 := half_le_offset (m := m) (dn := dn) (lam := lam) (R := q.1) fun h => h5 h.1
      have h7 : (q.1 : ℝ) ≤ N := by
        have h8 : (3 * q.1 : ℝ) * (1 / 2) ≤ Real.pi * q.1 * (q.2 + offset m dn lam q.1) := by gcongr; linarith
        linarith
      have := Nat.cast_le.1 h7
      omega
  · have h8 : (3 * 1 : ℝ) * q.2 ≤ Real.pi * q.1 * (q.2 + offset m dn lam q.1) := by gcongr; linarith
    exact Nat.cast_le.1 (show (q.2 : ℝ) ≤ N by linarith)

theorem finite_posRecords (x : ℝ) : {q | (IsRecord dn q ∧ 0 < recordValue m dn lam q) ∧ recordValue m dn lam q ≤ x}.Finite :=
  (finite_records x).subset fun _ hq => ⟨hq.1.1, hq.2⟩

theorem infinite_posRecords : {q | IsRecord dn q ∧ 0 < recordValue m dn lam q}.Infinite := by
  refine infinite_of_injective_forall_mem (f := fun j : ℕ => ((dn + 2, j + 1) : ℕ × ℕ)) (fun a b h => by simpa using h) fun j => ?_
  refine ⟨⟨by simp, by simp⟩, lt_of_le_of_ne (recordValue_nonneg _) fun h => ?_⟩
  have := ((recordValue_eq_zero (by simp)).1 h.symm).1
  simp at this

theorem infinite_records : {q | IsRecord dn q}.Infinite := (infinite_posRecords (m := 0) (dn := dn) (lam := 0)).mono fun _ hq => hq.1

/-! ### The list with the zeros -/

theorem formLevel_eq (i : ℕ) : formLevel m dn lam i = lev {q | IsRecord dn q} (recordValue m dn lam) i := rfl

/-- The infimum is attained: more than `i` records have a value at most `formLevel i`. -/
theorem formLevel_lt_encard (m dn : ℕ) (lam : ℤ) (i : ℕ) :
    (i : ℕ∞) < {q | IsRecord dn q ∧ recordValue m dn lam q ≤ formLevel m dn lam i}.encard :=
  lt_encard (D := {q | IsRecord dn q}) finite_records infinite_records i

theorem formLevel_le {i : ℕ} {x : ℝ} (h : (i : ℕ∞) < {q | IsRecord dn q ∧ recordValue m dn lam q ≤ x}.encard) : formLevel m dn lam i ≤ x :=
  lev_le (D := {q | IsRecord dn q}) finite_records h

theorem formLevel_mono (m dn : ℕ) (lam : ℤ) : Monotone (formLevel m dn lam) :=
  lev_mono (D := {q | IsRecord dn q}) finite_records infinite_records

/-- At most `i` records have a value smaller than `formLevel i`. -/
theorem encard_lt_formLevel (m dn : ℕ) (lam : ℤ) (i : ℕ) :
    {q | IsRecord dn q ∧ recordValue m dn lam q < formLevel m dn lam i}.encard ≤ i :=
  encard_lt_le (D := {q | IsRecord dn q}) finite_records i

/-- The first `i + 1` records: their values are at most `formLevel i`, and every record with a smaller value is among them. -/
theorem exists_records (m dn : ℕ) (lam : ℤ) (i : ℕ) : ∃ s : Finset (ℕ × ℕ), s.card = i + 1 ∧
    (∀ q ∈ s, IsRecord dn q ∧ recordValue m dn lam q ≤ formLevel m dn lam i) ∧
      ∀ q, IsRecord dn q → recordValue m dn lam q < formLevel m dn lam i → q ∈ s :=
  exists_finset (D := {q | IsRecord dn q}) finite_records infinite_records i

theorem exists_eq_formLevel (m dn : ℕ) (lam : ℤ) (i : ℕ) : ∃ q, IsRecord dn q ∧ recordValue m dn lam q = formLevel m dn lam i :=
  exists_eq (D := {q | IsRecord dn q}) finite_records infinite_records i

theorem formLevel_nonneg (m dn : ℕ) (lam : ℤ) (i : ℕ) : 0 ≤ formLevel m dn lam i := by
  obtain ⟨q, -, h⟩ := exists_eq_formLevel m dn lam i
  exact h ▸ recordValue_nonneg q

/-! ### The list of the positive values -/

theorem endLevel_eq (i : ℕ) :
    endLevel m dn lam i = lev {q | IsRecord dn q ∧ 0 < recordValue m dn lam q} (recordValue m dn lam) i := by
  simp only [endLevel, lev, mem_ofPred_eq, and_assoc]

theorem endLevel_lt_encard (m dn : ℕ) (lam : ℤ) (i : ℕ) :
    (i : ℕ∞) < {q | IsRecord dn q ∧ 0 < recordValue m dn lam q ∧ recordValue m dn lam q ≤ endLevel m dn lam i}.encard := by
  have := lt_encard (D := {q | IsRecord dn q ∧ 0 < recordValue m dn lam q}) finite_posRecords infinite_posRecords i
  simpa only [← endLevel_eq, mem_ofPred_eq, and_assoc] using this

theorem endLevel_le {i : ℕ} {x : ℝ}
    (h : (i : ℕ∞) < {q | IsRecord dn q ∧ 0 < recordValue m dn lam q ∧ recordValue m dn lam q ≤ x}.encard) : endLevel m dn lam i ≤ x := by
  rw [endLevel_eq]
  exact lev_le (D := {q | IsRecord dn q ∧ 0 < recordValue m dn lam q}) finite_posRecords (by simpa only [mem_ofPred_eq, and_assoc] using h)

theorem endLevel_mono (m dn : ℕ) (lam : ℤ) : Monotone (endLevel m dn lam) := by
  rw [show endLevel m dn lam = _ from funext endLevel_eq]
  exact lev_mono (D := {q | IsRecord dn q ∧ 0 < recordValue m dn lam q}) finite_posRecords infinite_posRecords

theorem encard_lt_endLevel (m dn : ℕ) (lam : ℤ) (i : ℕ) :
    {q | IsRecord dn q ∧ 0 < recordValue m dn lam q ∧ recordValue m dn lam q < endLevel m dn lam i}.encard ≤ i := by
  have := encard_lt_le (D := {q | IsRecord dn q ∧ 0 < recordValue m dn lam q}) finite_posRecords i
  simpa only [← endLevel_eq, mem_ofPred_eq, and_assoc] using this

/-- The first `i + 1` records with a positive value. -/
theorem exists_posRecords (m dn : ℕ) (lam : ℤ) (i : ℕ) : ∃ s : Finset (ℕ × ℕ), s.card = i + 1 ∧
    (∀ q ∈ s, IsRecord dn q ∧ 0 < recordValue m dn lam q ∧ recordValue m dn lam q ≤ endLevel m dn lam i) ∧
      ∀ q, IsRecord dn q → 0 < recordValue m dn lam q → recordValue m dn lam q < endLevel m dn lam i → q ∈ s := by
  have := exists_finset (D := {q | IsRecord dn q ∧ 0 < recordValue m dn lam q}) finite_posRecords infinite_posRecords i
  simpa only [← endLevel_eq, mem_ofPred_eq, and_assoc, and_imp] using this

theorem exists_eq_endLevel (m dn : ℕ) (lam : ℤ) (i : ℕ) :
    ∃ q, IsRecord dn q ∧ 0 < recordValue m dn lam q ∧ recordValue m dn lam q = endLevel m dn lam i := by
  have := exists_eq (D := {q | IsRecord dn q ∧ 0 < recordValue m dn lam q}) finite_posRecords infinite_posRecords i
  simpa only [← endLevel_eq, mem_ofPred_eq, and_assoc] using this

theorem endLevel_pos (m dn : ℕ) (lam : ℤ) (i : ℕ) : 0 < endLevel m dn lam i := by
  obtain ⟨q, -, h, h'⟩ := exists_eq_endLevel m dn lam i
  exact h' ▸ h

theorem formLevel_le_endLevel (m dn : ℕ) (lam : ℤ) (i : ℕ) : formLevel m dn lam i ≤ endLevel m dn lam i :=
  formLevel_le ((endLevel_lt_encard m dn lam i).trans_le (encard_le_encard fun _ hq => ⟨hq.1, hq.2.2⟩))

end FreeEnd.Count
