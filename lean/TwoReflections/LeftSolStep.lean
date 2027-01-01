/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the steps of `LeftRow.lean` as the recursion of `two_waves`.

The sum and the difference of the values on the diagonals `0` and `1` are the two waves; the differences between the diagonals `j - 1` and `j + 1` decay.
-/
import TwoReflections.LeftRow
import TwoReflections.LeftTwoWaves

namespace TwoReflections.Left

open Waves Finset

variable {S : ℕ} {m dn : ℤ}

/-- The variable of the expansion. -/
noncomputable def nu (S t : ℕ) : ℝ := t + S + 2

lemma nu_pos (S t : ℕ) : 1 ≤ nu S t := by
  unfold nu; have : (0 : ℝ) ≤ t := t.cast_nonneg; have : (0 : ℝ) ≤ S := S.cast_nonneg; linarith

lemma ro_nu (S t j : ℕ) : nu S t ≤ 2 * ro S t j ∧ ro S t j ≤ 2 * nu S t ∧ 2 * nu S t - ro S t j ≤ 2 * S + 3 := by
  have h1 : (0 : ℝ) ≤ t := t.cast_nonneg
  have h2 : (0 : ℝ) ≤ S := S.cast_nonneg
  have h3 : (0 : ℝ) ≤ ((j + 1) % 2 : ℕ) := Nat.cast_nonneg _
  have h4 : (((j + 1) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : (j + 1) % 2 ≤ 1)
  unfold nu ro
  refine ⟨by linarith, by linarith, by linarith⟩

lemma inv_ro (S t j : ℕ) : 1 / ro S t j ≤ 2 / nu S t := by
  have h1 := (ro_pos S t j).2
  have h2 := nu_pos S t
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith [(ro_nu S t j).1]

lemma inv_ro_sq (S t j : ℕ) : 1 / ro S t j ^ 2 ≤ 4 / nu S t ^ 2 := by
  have h1 := (ro_pos S t j).2
  have := pow_le_pow_left₀ (by positivity) (inv_ro S t j) 2
  calc 1 / ro S t j ^ 2 = (1 / ro S t j) ^ 2 := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- The differences between the diagonals. -/
noncomputable def dv (S : ℕ) (κ : ℤ) (g : Fun) (t j : ℕ) : ℂ := qv S κ g t (j + 1) - qv S κ g t (j - 1)
noncomputable def dsum (S : ℕ) (κ : ℤ) (g : Fun) (t : ℕ) : ℝ := ∑ j ∈ Ico 1 S, ‖dv S κ g t j‖
noncomputable def zv (S : ℕ) (κ : ℤ) (g : Fun) (t : ℕ) : ℂ := qv S κ g t 0 + qv S κ g t 1
noncomputable def wv (S : ℕ) (κ : ℤ) (g : Fun) (t : ℕ) : ℂ := qv S κ g t 0 - qv S κ g t 1
noncomputable def sz (S : ℕ) (κ : ℤ) (g : Fun) (t : ℕ) : ℝ := size (zv S κ g) (wv S κ g) (dsum S κ g) t

variable {κ : ℤ} {g : Fun}

lemma dsum_nonneg (t : ℕ) : 0 ≤ dsum S κ g t := sum_nonneg fun _ _ => norm_nonneg _

/-- The value on the diagonal `j` against the value on the diagonal `j % 2`. -/
lemma qv_near (t j : ℕ) (hj : j ≤ S) : ‖qv S κ g t j - qv S κ g t (j % 2)‖ ≤ ∑ i ∈ Ico 1 j, ‖dv S κ g t i‖ := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge j 2 with h | h
    · rw [Nat.mod_eq_of_lt h, sub_self, norm_zero]; exact sum_nonneg fun _ _ => norm_nonneg _
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      have h1 := ih i (by omega) (by omega)
      have e : qv S κ g t (i + 2) - qv S κ g t ((i + 2) % 2) = dv S κ g t (i + 1) + (qv S κ g t i - qv S κ g t (i % 2)) := by
        rw [dv, Nat.add_mod_right, Nat.add_sub_cancel]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h2 : Ico 1 (i + 2) = insert (i + 1) (Ico 1 (i + 1)) := by ext a; simp only [mem_Ico, mem_insert]; omega
      rw [h2, sum_insert (by simp)]
      have h3 : ∑ a ∈ Ico 1 i, ‖dv S κ g t a‖ ≤ ∑ a ∈ Ico 1 (i + 1), ‖dv S κ g t a‖ :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (by omega)) fun _ _ _ => norm_nonneg _
      linarith

lemma qv_near' (t j : ℕ) (hj : j ≤ S) : ‖qv S κ g t j - qv S κ g t (j % 2)‖ ≤ dsum S κ g t :=
  (qv_near t j hj).trans (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right hj) fun _ _ _ => norm_nonneg _)

lemma qv_two (t : ℕ) (e : ℕ) (he : e < 2) : ‖qv S κ g t e‖ ≤ (‖zv S κ g t‖ + ‖wv S κ g t‖) / 2 := by
  have h : e = 0 ∨ e = 1 := by omega
  rcases h with rfl | rfl
  · have : qv S κ g t 0 = (1 / 2 : ℂ) * (zv S κ g t + wv S κ g t) := by unfold zv wv; ring
    rw [this, norm_mul]
    have := norm_add_le (zv S κ g t) (wv S κ g t)
    norm_num; linarith
  · have : qv S κ g t 1 = (1 / 2 : ℂ) * (zv S κ g t - wv S κ g t) := by unfold zv wv; ring
    rw [this, norm_mul]
    have := norm_sub_le (zv S κ g t) (wv S κ g t)
    norm_num; linarith

lemma sz_nonneg (t : ℕ) : 0 ≤ sz S κ g t := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (dsum_nonneg t)

lemma qv_out (t j : ℕ) (hj : S < j) : qv S κ g t j = 0 := by rw [qv, Nat.choose_eq_zero_of_lt hj]; simp

/-- Every value is bounded by the size. -/
lemma qv_le (t j : ℕ) : ‖qv S κ g t j‖ ≤ sz S κ g t := by
  rcases Nat.lt_or_ge S j with h | hj
  · rw [qv_out t j h, norm_zero]; exact sz_nonneg t
  have h1 := qv_near' (κ := κ) (g := g) t j hj
  have h2 := qv_two (S := S) (κ := κ) (g := g) t (j % 2) (Nat.mod_lt _ (by norm_num))
  have h3 := norm_add_le (qv S κ g t j - qv S κ g t (j % 2)) (qv S κ g t (j % 2))
  rw [sub_add_cancel] at h3
  unfold sz size
  linarith [norm_nonneg (zv S κ g t), norm_nonneg (wv S κ g t)]

/-- A finite family of bounds has a common bound. -/
lemma common {ι : Type*} (s : Finset ι) {Q : ι → ℝ → ℕ → Prop} (mono : ∀ i C C' t t', Q i C t → C ≤ C' → t ≤ t' → Q i C' t')
    (h : ∀ i ∈ s, ∃ C t₀, 0 ≤ C ∧ Q i C t₀) : ∃ C t₀, 0 ≤ C ∧ ∀ i ∈ s, Q i C t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, fun i hi => absurd hi (notMem_empty i)⟩
  | insert a s _ ih =>
    obtain ⟨C, t₀, hC, h1⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    obtain ⟨C', t₀', hC', h2⟩ := h a (mem_insert_self a s)
    refine ⟨max C C', max t₀ t₀', hC.trans (le_max_left _ _), fun i hi => ?_⟩
    rcases mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ _ _ h2 (le_max_right _ _) (le_max_right _ _)
    · exact mono _ _ _ _ _ (h1 i hi) (le_max_left _ _) (le_max_left _ _)

/-- The two steps with the same constants for all diagonals. -/
theorem steps (hS : 0 < S) (hκ : 2 * κ = S + 4 + 2 * m + dn) (P : ℝ) : ∃ (C : ℝ) (t₀ : ℕ), 0 ≤ C ∧ ∀ t, t₀ ≤ t → ∀ (x : ℂ) (g : Fun), ‖x‖ ≤ P → Sol S m dn x g →
    (∀ j, j + 1 ≤ S → ‖qv S κ g (t + 1) (j + 1) - qv S κ g t (j + 1) + ((j / ro S t j : ℝ) : ℂ) * (qv S κ g t (j + 1) - qv S κ g t (j - 1)) +
      ((2 / ro S t j : ℝ) : ℂ) * x * qv S κ g (t + (j + 1) % 2) j‖ ≤ C / ro S t j ^ 2 * (2 * sz S κ g t + ‖qv S κ g (t + (j + 1) % 2) j‖)) ∧
    (∀ j, 1 ≤ j → j ≤ S → ‖qv S κ g (t + 1) (j - 1) - qv S κ g t (j - 1) + (((S - j) / ro S t j : ℝ) : ℂ) * (qv S κ g t (j - 1) - qv S κ g t (j + 1)) +
      ((2 / ro S t j : ℝ) : ℂ) * x * qv S κ g (t + (j + 1) % 2) j‖ ≤ C / ro S t j ^ 2 * (2 * sz S κ g t + ‖qv S κ g (t + (j + 1) % 2) j‖)) := by
  obtain ⟨C, t₀, hC, h⟩ := common (range (S + 1)) (Q := fun j C t₀ => ∀ t, t₀ ≤ t → ∀ (x : ℂ) (g : Fun), ‖x‖ ≤ P → Sol S m dn x g → j + 1 ≤ S →
    ‖qv S κ g (t + 1) (j + 1) - qv S κ g t (j + 1) + ((j / ro S t j : ℝ) : ℂ) * (qv S κ g t (j + 1) - qv S κ g t (j - 1)) +
      ((2 / ro S t j : ℝ) : ℂ) * x * qv S κ g (t + (j + 1) % 2) j‖ ≤ C / ro S t j ^ 2 * (2 * sz S κ g t + ‖qv S κ g (t + (j + 1) % 2) j‖))
    (fun j C C' t t' H h1 h2 s hs x g hx hg hj => (H s (h2.trans hs) x g hx hg hj).trans (by have := sz_nonneg (S := S) (κ := κ) (g := g) s; gcongr)) fun j _ => by
      by_cases hj : j + 1 ≤ S
      · obtain ⟨C, t₀, hC, h⟩ := qv_east (m := m) (dn := dn) hS κ hκ P j hj
        refine ⟨C, t₀, hC, fun t ht x g hx hg _ => (h t ht x g hx hg).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
        linarith [qv_le (S := S) (κ := κ) (g := g) t (j + 1), qv_le (S := S) (κ := κ) (g := g) t (j - 1)]
      · exact ⟨0, 0, le_rfl, fun t _ x g _ _ h => absurd h hj⟩
  obtain ⟨C', t₀', hC', h'⟩ := common (range (S + 1)) (Q := fun j C t₀ => ∀ t, t₀ ≤ t → ∀ (x : ℂ) (g : Fun), ‖x‖ ≤ P → Sol S m dn x g → 1 ≤ j → j ≤ S →
    ‖qv S κ g (t + 1) (j - 1) - qv S κ g t (j - 1) + (((S - j) / ro S t j : ℝ) : ℂ) * (qv S κ g t (j - 1) - qv S κ g t (j + 1)) +
      ((2 / ro S t j : ℝ) : ℂ) * x * qv S κ g (t + (j + 1) % 2) j‖ ≤ C / ro S t j ^ 2 * (2 * sz S κ g t + ‖qv S κ g (t + (j + 1) % 2) j‖))
    (fun j C C' t t' H h1 h2 s hs x g hx hg hj hj' => (H s (h2.trans hs) x g hx hg hj hj').trans (by have := sz_nonneg (S := S) (κ := κ) (g := g) s; gcongr)) fun j _ => by
      by_cases hj : 1 ≤ j ∧ j ≤ S
      · obtain ⟨C, t₀, hC, h⟩ := qv_north (m := m) (dn := dn) hS κ hκ P j hj.1 hj.2
        refine ⟨C, t₀, hC, fun t ht x g hx hg _ _ => (h t ht x g hx hg).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
        linarith [qv_le (S := S) (κ := κ) (g := g) t (j + 1), qv_le (S := S) (κ := κ) (g := g) t (j - 1)]
      · exact ⟨0, 0, le_rfl, fun t _ x g _ _ h h2 => absurd ⟨h, h2⟩ hj⟩
  refine ⟨max C C', max t₀ t₀', hC.trans (le_max_left _ _), fun t ht x g hx hg => ⟨fun j hj => ?_, fun j hj hj' => ?_⟩⟩
  · refine (h j (mem_range.2 (by omega)) t ((le_max_left _ _).trans ht) x g hx hg hj).trans ?_
    have := sz_nonneg (S := S) (κ := κ) (g := g) t
    gcongr
    exact le_max_left _ _
  · refine (h' j (mem_range.2 (by omega)) t ((le_max_right _ _).trans ht) x g hx hg hj hj').trans ?_
    have := sz_nonneg (S := S) (κ := κ) (g := g) t
    gcongr
    exact le_max_right _ _

end TwoReflections.Left
