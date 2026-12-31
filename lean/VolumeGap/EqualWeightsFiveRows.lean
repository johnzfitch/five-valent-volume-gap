/-
The slice `j₁ = 5/2`, small legs: the rows of the sweep give the gap of all sorted legs `≤ 70`.
-/
import VolumeGap.EqualWeightsFiveSweep
import VolumeGap.Permute
import VolumeGap.HeronStark

namespace VolumeGap

lemma tB_pos : PosL tB := by intro p hp; simp only [tB, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
lemma tX_pos : PosL tX := by intro p hp; simp only [tX, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl; decide
lemma tC_pos : PosL tC := by intro p hp; simp only [tC, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl; decide
lemma tR_pos : PosL tR := by intro p hp; simp only [tR, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl; decide

/-- A block of the sweep for a pair `(b, c)` and a pair `(p, q)`. -/
lemma gap_of_cov {ex : Bool} {V m M f lo hi : ℕ} {t : List (ℕ × ℕ)} (ht : PosL t) (h : covT ex V m M t f lo hi = true)
    {b c p q : ℕ} (hbc : b ≤ c) (hpq : p ≤ q) (hV : V = b + c + 2) (hm : m = c - b) (h1 : lo ≤ p + q + 2) (h2 : p + q + 2 ≤ hi)
    (h3 : (p + q + 2 + lo) % 2 = 0) (hM : M ≤ q - p) (hex : ex = true → q - p = M) (hex2 : ex = true ∨ 2 ≤ M)
    (hpar : (m + M) % 2 = 1) (hpar' : (q - p + M) % 2 = 0) : GapAtLeast (gridMatrix 2 2 5 b c p q) 4.5579607 := by
  obtain ⟨N0, N1, x, y, e1, e2, hx, hy, h⟩ := covT_sound ht f lo hi h _ h1 h2 h3
  refine tri_sound h hx hy hV ?_ rfl (M := q - p) ?_ e1 e2 hM hex hex2 hpar hpar'
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

lemma gap_of_try {V m M n : ℕ} (h : tryT true V m M tR n n = true) {b c p q : ℕ} (hbc : b ≤ c) (hpq : p ≤ q)
    (hV : V = b + c + 2) (hm : m = c - b) (hn : n = p + q + 2) (hM : M = q - p) (hpar : (m + M) % 2 = 1) :
    GapAtLeast (gridMatrix 2 2 5 b c p q) 4.5579607 := by
  obtain ⟨x, y, hx, hy, h⟩ := tryT_sound tR_pos h
  refine tri_sound h hx hy hV ?_ rfl (M := q - p) ?_ (by omega) (by omega) (by omega) (fun _ => hM.symm) (Or.inl rfl) hpar (by omega)
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonpos (by omega)]; omega

lemma evT_eq (lo hi : ℕ) : evT lo hi = lo + 2 * ((hi - lo) / 2) := rfl

variable {a0 a1 a2 a3 : ℕ}

lemma rowB_gap (h : sweepB a2 = true) (h0 : 1 ≤ a0) (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h3 : a3 ≤ 70)
    (hd : a2 + 5 + a0 ≤ a3 + a1) (hs : a0 + a3 ≤ a1 + a2 + 1) (hpar : (a0 + a1 + a2 + a3 + 5) % 2 = 0) :
    GapAtLeast (gridMatrix 2 2 5 a1 a2 a0 a3) 4.5579607 := by
  have h := allT_iff h a1 (by omega) (by omega)
  unfold sweepB1 at h
  simp only [fN_eq, Bool.or_eq_true, mnB_eq, evT_eq] at h
  have elo : (cond (Nat.ble a1 6) (Nat.add (Nat.add (Nat.sub a2 a1) 5) 4) (Nat.add (Nat.add a2 3) (Nat.mod a1 2))) =
      if a1 ≤ 6 then a2 - a1 + 9 else a2 + 3 + a1 % 2 := by
    by_cases h6 : a1 ≤ 6
    · rw [Nat.ble_eq_true_of_le h6, ite_eq_left h6]; rfl
    · rw [ite_eq_right h6]
      cases h7 : Nat.ble a1 6
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h7) h6
  rw [elo] at h
  rcases h with h | h
  · have h' := blt_lt h
    change a1 + a2 + 2 + 1 < _ at h'
    exfalso; split_ifs at h' <;> omega
  · change covT false (a1 + a2 + 2) (a2 - a1) (a2 - a1 + 5) tB 8 _ (_ + 2 * ((min (a1 + a2 + 2 + 1) (a1 + 72) - _) / 2)) = true at h
    refine gap_of_cov tB_pos h h12 (by omega) rfl rfl ?_ ?_ ?_ (by omega) (fun h => by cases h) (Or.inr (by omega)) (by omega) (by omega)
    all_goals split_ifs <;> omega

lemma rowX_gap (h : sweepX a2 = true) (h0 : 1 ≤ a0) (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h3 : a3 ≤ 70)
    (hd : a2 + 5 + a0 ≤ a3 + a1) (hs : a1 + a2 + 3 ≤ a0 + a3) (hpar : (a0 + a1 + a2 + a3 + 5) % 2 = 0)
    (htop : a3 ≤ a0 + a1 + a2 + 5) :
    GapAtLeast (gridMatrix 2 2 5 a1 a2 a0 a3) 4.5579607 := by
  have h := allT_iff h a1 (by omega) (by omega)
  unfold sweepX1 at h
  simp only [fN_eq] at h
  have h := allT_iff h ((a1 - a0 + (a3 - a2) - 5) / 2) (by omega) (by change _ < 0 + (70 - a2 - 3); omega)
  unfold sweepX2 at h
  simp only [fN_eq, Bool.or_eq_true, mnB_eq, mxB_eq] at h
  change Nat.blt (2 * (70 - a2)) (5 + 2 * ((a1 - a0 + (a3 - a2) - 5) / 2) + 3) = true ∨
    Nat.blt (a1 + a2 + 2 + 3) (a2 - a1 + (5 + 2 * ((a1 - a0 + (a3 - a2) - 5) / 2))) = true ∨
    covT true (a1 + a2 + 2) (a2 - a1) (a2 - a1 + (5 + 2 * ((a1 - a0 + (a3 - a2) - 5) / 2))) tX 8
      (max (a1 + a2 + 2 + 3) (a1 + a2 + 2 + (5 + 2 * ((a1 - a0 + (a3 - a2) - 5) / 2)) + 2 - 2 * a1))
      (a1 + a2 + 2 + min (5 + 2 * ((a1 - a0 + (a3 - a2) - 5) / 2)) (2 * (70 - a2) - (5 + 2 * ((a1 - a0 + (a3 - a2) - 5) / 2)))) = true at h
  rw [show 5 + 2 * ((a1 - a0 + (a3 - a2) - 5) / 2) = a1 - a0 + (a3 - a2) by omega] at h
  rcases h with h | h | h
  · have := blt_lt h; omega
  · have := blt_lt h; omega
  · exact gap_of_cov tX_pos h h12 (by omega) rfl rfl (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (Or.inl rfl)
      (by omega) (by omega)

lemma rowC_gap (h : ∀ a, 1 ≤ a → a ≤ 70 → sweepC a = true) (h0 : 1 ≤ a0) (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3)
    (h3 : a3 ≤ 70) (hd : a3 + a1 < a2 + 5 + a0) (hpar : (a0 + a1 + a2 + a3 + 5) % 2 = 0) :
    GapAtLeast (gridMatrix 2 2 5 a0 a1 a2 a3) 4.5579607 ∨ GapAtLeast (gridMatrix 2 2 5 a1 a2 a0 a3) 4.5579607 ∨
      GapAtLeast (gridMatrix 2 2 5 a2 a3 a0 a1) 4.5579607 := by
  have h := h a0 h0 (by omega)
  unfold sweepC at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨c1, c2⟩, c3, c4⟩, ⟨c5, c6⟩, ⟨r1, r2⟩, r3, r4, r5⟩ := h
  have C : ∀ x z y0, sweepC1 a0 x z y0 = true → a1 = a0 + x → a3 = a2 + z → a1 + y0 ≤ a2 → (x + z) % 2 = 1 →
      GapAtLeast (gridMatrix 2 2 5 a0 a1 a2 a3) 4.5579607 := by
    intro x z y0 h e1 e2 e3 e4
    unfold sweepC1 at h
    simp only [fN_eq] at h
    change covT true (2 * a0 + x + 2) x z tC 8 (2 * (a0 + x + y0) + z + 2) (142 - z) = true at h
    exact gap_of_cov tC_pos h h01 h23 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun _ => by omega) (Or.inl rfl)
      e4 (by omega)
  have R : sweepR a0 a1 a2 a3 = true → GapAtLeast (gridMatrix 2 2 5 a0 a1 a2 a3) 4.5579607 ∨
      GapAtLeast (gridMatrix 2 2 5 a1 a2 a0 a3) 4.5579607 ∨ GapAtLeast (gridMatrix 2 2 5 a2 a3 a0 a1) 4.5579607 := fun h => by
    unfold sweepR at h
    simp only [Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact Or.inr (Or.inl (gap_of_try h h12 (by omega) rfl rfl rfl rfl (by change (a2 - a1 + (a3 - a0)) % 2 = 1; omega)))
    · exact Or.inl (gap_of_try h h01 h23 rfl rfl rfl rfl (by change (a1 - a0 + (a3 - a2)) % 2 = 1; omega))
    · exact Or.inr (Or.inr (gap_of_try h h23 h01 rfl rfl rfl rfl (by change (a3 - a2 + (a1 - a0)) % 2 = 1; omega)))
  obtain ⟨x, rfl⟩ : ∃ x, a1 = a0 + x := ⟨a1 - a0, by omega⟩
  obtain ⟨z, rfl⟩ : ∃ z, a3 = a2 + z := ⟨a3 - a2, by omega⟩
  have hxz : (x = 0 ∧ z = 1) ∨ (x = 0 ∧ z = 3) ∨ (x = 1 ∧ z = 0) ∨ (x = 1 ∧ z = 2) ∨ (x = 2 ∧ z = 1) ∨ (x = 3 ∧ z = 0) := by omega
  rcases hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (C 0 1 0 c1 rfl rfl (by omega) rfl)
  · exact Or.inl (C 0 3 0 c2 rfl rfl (by omega) rfl)
  · rcases Nat.lt_or_ge a2 (a0 + 1 + 2) with h | h
    · obtain rfl | rfl : a2 = a0 + 1 ∨ a2 = a0 + 2 := by omega
      · exact R r1
      · exact R r2
    · exact Or.inl (C 1 0 2 c3 rfl rfl h rfl)
  · rcases Nat.lt_or_ge a2 (a0 + 1 + 1) with h | h
    · obtain rfl : a2 = a0 + 1 := by omega
      exact R r3
    · exact Or.inl (C 1 2 1 c4 rfl rfl h rfl)
  · rcases Nat.lt_or_ge a2 (a0 + 2 + 1) with h | h
    · obtain rfl : a2 = a0 + 2 := by omega
      exact R r4
    · exact Or.inl (C 2 1 1 c5 rfl rfl h rfl)
  · rcases Nat.lt_or_ge a2 (a0 + 3 + 1) with h | h
    · obtain rfl : a2 = a0 + 3 := by omega
      exact R r5
    · exact Or.inl (C 3 0 1 c6 rfl rfl h rfl)

/-- The gap for sorted legs. -/
theorem five_sorted (HB : ∀ a, 1 ≤ a → a ≤ 70 → sweepB a = true) (HX : ∀ a, 1 ≤ a → a ≤ 70 → sweepX a = true)
    (HC : ∀ a, 1 ≤ a → a ≤ 70 → sweepC a = true) {a : Fin 4 → ℕ} (h01 : a 0 ≤ a 1) (h12 : a 1 ≤ a 2) (h23 : a 2 ≤ a 3)
    (h0 : 1 ≤ a 0) (h3 : a 3 ≤ 70) : GapAtLeast (gridMatrix 2 2 5 (a 0) (a 1) (a 2) (a 3)) 4.5579607 := by
  by_cases hne : (a 0 + a 1 + a 2 + a 3 + 5) % 2 = 0 ∧ a 3 ≤ a 0 + a 1 + a 2 + 5
  swap
  · refine gapAtLeast_of_eq_zero (fun p => ?_) _
    exfalso
    have := mem_gridSite.1 p.2
    exact hne (by omega)
  obtain ⟨hpar, htop⟩ := hne
  obtain ⟨p, p0, p1, p2, p3⟩ : ∃ p : Equiv.Perm (Fin 4), p 0 = 1 ∧ p 1 = 2 ∧ p 2 = 0 ∧ p 3 = 3 := by decide +kernel
  obtain ⟨q, q0, q1, q2, q3⟩ : ∃ q : Equiv.Perm (Fin 4), q 0 = 2 ∧ q 1 = 3 ∧ q 2 = 0 ∧ q 3 = 1 := by decide +kernel
  have hp := (gap_perm 5 a p 4.5579607).1
  have hq := (gap_perm 5 a q 4.5579607).1
  rw [p0, p1, p2, p3] at hp
  rw [q0, q1, q2, q3] at hq
  rcases Nat.lt_or_ge (a 3 + a 1) (a 2 + 5 + a 0) with hd | hd
  · rcases rowC_gap HC h0 h01 h12 h23 h3 hd hpar with h | h | h
    · exact h
    · exact hp h
    · exact hq h
  · rcases Nat.lt_or_ge (a 1 + a 2 + 1) (a 0 + a 3) with hs | hs
    · exact hp (rowX_gap (HX _ (by omega) (by omega)) h0 h01 h12 h23 h3 hd (by omega) hpar htop)
    · exact hp (rowB_gap (HB _ (by omega) (by omega)) h0 h01 h12 h23 h3 hd hs hpar)

end VolumeGap
