/-
The slices `j₁ = 3/2` and `j₁ = 2`, small legs: the gap when `a₂ + a₃ < 70`.
-/
import VolumeGap.EqualWeightsSweepBlock
import VolumeGap.EqualWeightsSweepKernelT2
import VolumeGap.EqualWeightsSweepKernelD2

namespace VolumeGap

variable {a₂ a₃ a₄ a₅ : ℕ}

theorem small_T (h2 : 1 ≤ a₂) (h3 : 1 ≤ a₃) (hv : a₂ + a₃ + 2 < 72) {m : ℕ} {M' : ℤ}
    (hm : (a₂ : ℤ) - a₃ = m ∨ (a₃ : ℤ) - a₂ = m) (hM' : (a₄ : ℤ) - a₅ = M' ∨ (a₅ : ℤ) - a₄ = M')
    (h45 : 1 ≤ a₄ ∧ 1 ≤ a₅) (h : Apart 3 m M')
    (hN : a₄ + a₅ + 1 ≤ a₂ + a₃ ∨ a₄ + a₅ = a₂ + a₃ + 1) : GapAtLeast (gridMatrix 2 2 3 a₂ a₃ a₄ a₅) 3.7 := by
  have run := famT_all hv
  unfold famT at run
  rw [List.all_eq_true] at run
  have run := run m (List.mem_range.2 (by omega))
  have e : Nat.beq (m % 2) ((a₂ + a₃ + 2) % 2) = true := by rw [Nat.beq_eq]; omega
  rw [e, Bool.cond_true] at run
  simp only [fI_eq, Bool.and_eq_true, Int.ofNat_eq_natCast] at run
  push_cast at run
  have h' := h
  unfold Apart at h'
  have hB : (cond (nnB ((m : ℤ) - 1)) ((m : ℤ) + 6) 4) = if (m : ℤ) = 0 then 4 else (m : ℤ) + 6 := by
    by_cases h0 : m = 0
    · subst h0; decide +kernel
    · rw [nnB_iff.2 (by omega), ite_eq_right (by omega), Bool.cond_true]
  have hM : (m : ℤ) = 0 ∧ cond (nnB ((m : ℤ) - 1)) ((m : ℤ) + 3) 1 = 1 ∨
      1 ≤ (m : ℤ) ∧ cond (nnB ((m : ℤ) - 1)) ((m : ℤ) + 3) 1 = m + 3 := by
    by_cases h0 : m = 0
    · subst h0; exact Or.inl ⟨rfl, by decide +kernel⟩
    · exact Or.inr ⟨by omega, by rw [nnB_iff.2 (by omega), Bool.cond_true]⟩
  generalize cond (nnB ((m : ℤ) - 1)) ((m : ℤ) + 3) 1 = M at run hM
  rcases hN with hN | hN
  · exact gap_of_fam (Or.inl rfl) (fun _ => rfl) (fun h => absurd h (by norm_num)) (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by norm_num)) hm hM' h (by omega) (by omega) (by omega) (by push_cast; omega) hB run.1
  · exact gap_of_fam (Or.inl rfl) (fun _ => rfl) (fun h => absurd h (by norm_num)) (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by norm_num)) hm hM' h (by omega) (by omega) (by omega) (by push_cast; omega) hB run.2

theorem short_T (h2 : 1 ≤ a₂) (h3 : 1 ≤ a₃) (hv : a₂ + a₃ + 2 < 7) {m : ℕ} {M' : ℤ}
    (hm : (a₂ : ℤ) - a₃ = m ∨ (a₃ : ℤ) - a₂ = m) (hM' : (a₄ : ℤ) - a₅ = M' ∨ (a₅ : ℤ) - a₄ = M')
    (h : Apart 3 m M') (hN : a₄ + a₅ = a₂ + a₃ + 3) : GapAtLeast (gridMatrix 2 2 3 a₂ a₃ a₄ a₅) 3.7 := by
  have run : shortT (a₂ + a₃ + 2) m = true := by
    obtain ⟨r1, r2, r3, r4⟩ := shortT_all
    rcases (show ((a₂ : ℤ) + a₃ + 2 = 4 ∧ (m : ℤ) = 0) ∨ ((a₂ : ℤ) + a₃ + 2 = 5 ∧ (m : ℤ) = 1) ∨
      ((a₂ : ℤ) + a₃ + 2 = 6 ∧ (m : ℤ) = 0) ∨ ((a₂ : ℤ) + a₃ + 2 = 6 ∧ (m : ℤ) = 2) by omega) with
      ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · rewrite [h, h']; exact r1
    · rewrite [h, h']; exact r2
    · rewrite [h, h']; exact r3
    · rewrite [h, h']; exact r4
  unfold shortT at run
  have h' := h
  unfold Apart at h'
  have hB : (cond (nnB ((m : ℤ) - 1)) ((m : ℤ) + 6) 4) = if (m : ℤ) = 0 then 4 else (m : ℤ) + 6 := by
    by_cases h0 : m = 0
    · subst h0; decide +kernel
    · rw [nnB_iff.2 (by omega), ite_eq_right (by omega), Bool.cond_true]
  have hM : (m : ℤ) = 0 ∧ cond (nnB ((m : ℤ) - 1)) ((m : ℤ) + 3) 1 = 1 ∨
      1 ≤ (m : ℤ) ∧ cond (nnB ((m : ℤ) - 1)) ((m : ℤ) + 3) 1 = m + 3 := by
    by_cases h0 : m = 0
    · subst h0; exact Or.inl ⟨rfl, by decide +kernel⟩
    · exact Or.inr ⟨by omega, by rw [nnB_iff.2 (by omega), Bool.cond_true]⟩
  generalize cond (nnB ((m : ℤ) - 1)) ((m : ℤ) + 3) 1 = M at run hM
  exact gap_of_fam (Or.inl rfl) (fun _ => rfl) (fun h => absurd h (by norm_num)) (fun _ => ⟨rfl, rfl⟩)
      (fun h => absurd h (by norm_num)) hm hM' h (by omega) (by omega) (by omega) (by push_cast; omega) hB run

theorem small_D (h2 : 1 ≤ a₂) (h3 : 1 ≤ a₃) (hv : a₂ + a₃ + 2 < 72) {m : ℕ} {M' : ℤ}
    (hm : (a₂ : ℤ) - a₃ = m ∨ (a₃ : ℤ) - a₂ = m) (hM' : (a₄ : ℤ) - a₅ = M' ∨ (a₅ : ℤ) - a₄ = M')
    (h45 : 1 ≤ a₄ ∧ 1 ≤ a₅) (h : Apart 4 m M')
    (hN : a₄ + a₅ ≤ a₂ + a₃ ∨ a₄ + a₅ = a₂ + a₃ + 2 ∧ 2 ≤ M') :
    GapAtLeast (gridMatrix 2 2 4 a₂ a₃ a₄ a₅) 4.5579607 := by
  have run := famD_all hv
  unfold famD at run
  rw [List.all_eq_true] at run
  have run := run m (List.mem_range.2 (by omega))
  have e : Nat.beq (m % 2) ((a₂ + a₃ + 2) % 2) = true := by rw [Nat.beq_eq]; omega
  rw [e, Bool.cond_true] at run
  simp only [fI_eq, Int.ofNat_eq_natCast] at run
  push_cast at run
  have h' := h
  unfold Apart at h'
  by_cases h0 : m = 0
  · subst h0
    have e : nnB (((0 : ℕ) : ℤ) - 1) = false := by decide +kernel
    rw [e, Bool.cond_false] at run
    simp only [Bool.and_eq_true] at run
    obtain ⟨⟨r1, r2⟩, r3⟩ := run
    rcases hN with hN | hN
    · by_cases hh : (a₄ : ℤ) + a₅ + 2 ≤ ((a₂ : ℤ) + a₃ + 2) / 2
      · exact gap_of_fam (m := 0) (Or.inr rfl) (fun h => absurd h (by norm_num)) (fun _ => rfl)
          (fun h => absurd h (by norm_num)) (fun _ => ⟨rfl, rfl⟩) (by simpa using hm) hM' (by simpa using h) (by omega)
          (by omega) hh (by omega) (by simp) r1
      · exact gap_of_fam (m := 0) (Or.inr rfl) (fun h => absurd h (by norm_num)) (fun _ => rfl)
          (fun h => absurd h (by norm_num)) (fun _ => ⟨rfl, rfl⟩) (by simpa using hm) hM' (by simpa using h) (by omega)
          (by omega) (by omega) (by omega) (by simp) r2
    · exact gap_of_fam (m := 0) (Or.inr rfl) (fun h => absurd h (by norm_num)) (fun _ => rfl)
        (fun h => absurd h (by norm_num)) (fun _ => ⟨rfl, rfl⟩) (by simpa using hm) hM' (by simpa using h) (by omega)
        (by omega) (by omega) (by omega) (by simp) r3
  · rw [nnB_iff.2 (show 0 ≤ (m : ℤ) - 1 by omega), Bool.cond_true, Bool.and_eq_true] at run
    have hB : (m : ℤ) + 6 = if (m : ℤ) = 0 then 4 else (m : ℤ) + 6 := (ite_eq_right (by omega)).symm
    rcases hN with hN | hN
    · exact gap_of_fam (Or.inr rfl) (fun h => absurd h (by norm_num)) (fun _ => rfl)
        (fun h => absurd h (by norm_num)) (fun _ => ⟨rfl, rfl⟩) hm hM' h (by omega) (by omega) (by omega)
        (by push_cast; omega) hB run.1
    · exact gap_of_fam (Or.inr rfl) (fun h => absurd h (by norm_num)) (fun _ => rfl)
        (fun h => absurd h (by norm_num)) (fun _ => ⟨rfl, rfl⟩) hm hM' h (by omega) (by omega) (by omega)
        (by push_cast; omega) hB run.2

/-- The legs `(k, k + 1, l, l + 1)` with small sums. -/
theorem pair_D {k l : ℕ} (hk : 1 ≤ k) (hkl : k + 2 ≤ l) (hs : (2 * (l : ℤ) + 3) ^ 2 - (2 * k + 3) ^ 2 < 168) :
    GapAtLeast (gridMatrix 2 2 4 k (k + 1) l (l + 1)) 4.5579607 := by
  have run : pairD (((k : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) + 2) (((l : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) + 2) = true := by
    have hk' : k ≤ 7 := by
      by_contra h; push Not at h
      have : (k : ℤ) + 2 ≤ l := by exact_mod_cast hkl
      have : (8 : ℤ) ≤ k := by exact_mod_cast h
      nlinarith
    have hl' : l ≤ 9 := by
      by_contra h; push Not at h
      have : (10 : ℤ) ≤ l := by exact_mod_cast h
      have : (k : ℤ) ≤ 7 := by exact_mod_cast hk'
      have : (k : ℤ) + 2 ≤ l := by exact_mod_cast hkl
      nlinarith
    apply pairD_all (((k : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) + 2, ((l : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) + 2)
    interval_cases k <;> interval_cases l <;> first | (exfalso; norm_num at hs; done) | (simp [pairSums])
  unfold pairD at run
  have h1 : (k : ℤ) - ((k + 1 : ℕ) : ℤ) = 1 ∨ ((k + 1 : ℕ) : ℤ) - (k : ℤ) = 1 := by right; push_cast; ring
  have h2 : (l : ℤ) - ((l + 1 : ℕ) : ℤ) = 1 ∨ ((l + 1 : ℕ) : ℤ) - (l : ℤ) = 1 := by right; push_cast; ring
  refine gap_of_blk (Or.inr rfl) (fun h => absurd h (by norm_num)) (fun _ => rfl)
    (fun h => absurd h (by norm_num)) (fun _ => ⟨rfl, rfl⟩) h1 h2 (by norm_num) (by omega) le_rfl le_rfl (by norm_num) le_rfl
    (Or.inr ⟨rfl, rfl⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun B hB => ?_)
    (fun B hB => ?_) (Or.inr ⟨rfl, rfl, rfl, fun i hB => ?_, fun i hB => ?_⟩) run
  · have := mem_gridSite.1 hB
    dsimp only at this
    omega
  · have := mem_gridSite.1 hB
    dsimp only at this
    omega
  · have := mem_gridSite.1 hB
    dsimp only at this
    apply mem_gridSite.2
    dsimp only
    omega
  · have := mem_gridSite.1 hB
    dsimp only at this
    apply mem_gridSite.2
    dsimp only
    omega

end VolumeGap
