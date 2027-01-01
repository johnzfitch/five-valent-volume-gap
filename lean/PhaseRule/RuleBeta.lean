/-
The numbers `β` of the records: they are the positive members of the list of limits, and only finitely many lie below a bound.
-/
import PhaseRule.MainDefs
import PhaseRule.RuleList

namespace PhaseRule.Rule

open Filter Topology Set FreeEnd

variable {m dn : ℕ} {lam : ℤ}

lemma delta_le_one (R : ℕ) : (delta m dn lam R : ℝ) ≤ 1 := by
  rw [delta]
  split_ifs <;> simp

/-- The right side `π (j + 1 - δ / 2)` of the equation for the approximate level. -/
noncomputable def target (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) : ℝ := Real.pi * (q.2 + 1 - delta m dn lam q.1 / 2)

lemma beta_eq (q : ℕ × ℕ) : beta m dn lam q = q.1 * target m dn lam q := by
  rw [beta, target]
  ring

lemma le_target (q : ℕ × ℕ) : (q.2 : ℝ) + 1 ≤ target m dn lam q := by
  have h1 := delta_le_one (m := m) (dn := dn) (lam := lam) q.1
  have h2 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
  have h3 := Real.pi_gt_three
  rw [target]
  nlinarith

lemma target_pos (q : ℕ × ℕ) : 0 < target m dn lam q := lt_of_lt_of_le (by positivity) (le_target q)

lemma beta_pos {q : ℕ × ℕ} (hq : IsRecord dn q) : 0 < beta m dn lam q := by
  rw [beta_eq]
  exact mul_pos (by exact_mod_cast hq.1) (target_pos q)

lemma finite_beta (x : ℝ) : {q | IsRecord dn q ∧ beta m dn lam q ≤ x}.Finite := by
  refine (((finite_Iic ⌊x⌋₊).prod (finite_Iic ⌊x⌋₊))).subset fun q hq => ?_
  obtain ⟨hq, hx⟩ := hq
  have h1 : (1 : ℝ) ≤ q.1 := by exact_mod_cast hq.1
  have h2 := le_target (m := m) (dn := dn) (lam := lam) q
  have h3 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
  rw [beta_eq] at hx
  exact ⟨Nat.le_floor (by nlinarith), Nat.le_floor (by nlinarith)⟩

lemma infinite_record (dn : ℕ) : Infinite {q // IsRecord dn q} :=
  Infinite.of_injective (fun j : ℕ => (⟨(dn % 2 + 2, j), by omega, by simp⟩ : {q // IsRecord dn q})) fun a b h =>
    congrArg (fun q => q.1.2) h

lemma tendsto_beta {e : ℕ → {q // IsRecord dn q}} (he : Function.Bijective e) (hm : Monotone fun i => beta m dn lam (e i)) :
    Tendsto (fun i => beta m dn lam (e i)) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone hm fun x => ?_
  by_contra! h
  have h1 : (range fun i => (e i : ℕ × ℕ)).Finite := (finite_beta (m := m) (dn := dn) (lam := lam) x).subset (by
    rintro _ ⟨i, rfl⟩
    exact ⟨(e i).2, (h i).le⟩)
  exact (infinite_range_of_injective (Subtype.val_injective.comp he.1)) h1

/-- The record in the list with the constant modes. -/
noncomputable def shift (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) : ℕ × ℕ :=
  open Classical in if leftFree m dn q.1 ∧ rightFree lam q.1 then (q.1, q.2 + 1) else q

lemma shift_fst (q : ℕ × ℕ) : (shift m dn lam q).1 = q.1 := by
  rw [shift]
  split_ifs <;> rfl

lemma shift_injective : Function.Injective (shift m dn lam) := fun q q' h => by
  have h1 : q.1 = q'.1 := by rw [← shift_fst (m := m) (dn := dn) (lam := lam) q, h, shift_fst]
  rw [shift, shift, h1] at h
  split_ifs at h with h2
  · exact Prod.ext h1 (by simpa [h1] using h)
  · exact h

lemma recordValue_shift (q : ℕ × ℕ) : recordValue m dn lam (shift m dn lam q) = beta m dn lam q := by
  rw [recordValue, offset, shift_fst, beta, delta, shift]
  by_cases h1 : leftFree m dn q.1 <;> by_cases h2 : rightFree lam q.1 <;> simp [h1, h2, Xor] <;> ring_nf <;> simp

lemma exists_shift {q : ℕ × ℕ} (h0 : 0 < recordValue m dn lam q) : ∃ q', q'.1 = q.1 ∧ shift m dn lam q' = q := by
  by_cases h : leftFree m dn q.1 ∧ rightFree lam q.1
  · have h1 : q.2 ≠ 0 := fun h1 => by
      rw [recordValue, offset, ite_eq_left h, h1] at h0
      simp at h0
    refine ⟨(q.1, q.2 - 1), rfl, ?_⟩
    rw [shift, ite_eq_left h]
    exact Prod.ext rfl (Nat.sub_add_cancel (Nat.pos_of_ne_zero h1))
  · exact ⟨q, rfl, by rw [shift, ite_eq_right h]⟩

/-- The list of the limits is the list of the numbers `β`. -/
theorem endLevel_eq {e : ℕ → {q // IsRecord dn q}} (he : Function.Bijective e) (hm : Monotone fun i => beta m dn lam (e i)) (i : ℕ) :
    endLevel m dn lam i = beta m dn lam (e i) := by
  refine sInf_encard (e := fun k => shift m dn lam (e k)) (shift_injective.comp (Subtype.val_injective.comp he.1)) (fun x hx k hk => ?_)
    fun x hx q hq => ?_
  · refine ⟨?_, ?_, ?_⟩
    · have := (e k).2
      rw [IsRecord] at this ⊢
      rwa [shift_fst]
    · exact (beta_pos (e k).2).trans_eq (recordValue_shift _).symm
    · exact (recordValue_shift _).trans_le ((hm hk).trans hx)
  · obtain ⟨h1, h2, h3⟩ := hq
    obtain ⟨q', h4, rfl⟩ := exists_shift h2
    rw [IsRecord, ← h4] at h1
    obtain ⟨k, hk⟩ := he.2 ⟨q', h1⟩
    refine ⟨k, ?_, by simp only [hk]⟩
    rw [recordValue_shift] at h3
    refine hm.reflect_lt (show beta m dn lam (e k) < beta m dn lam (e i) from ?_)
    rw [hk]
    exact h3.trans_lt hx

end PhaseRule.Rule
