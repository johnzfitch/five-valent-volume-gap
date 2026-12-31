/-
"The Volume Gap at Five-Valent Vertices", Theorems 6.14 and 6.15 (the slices `j₁ = 3/2` and `j₁ = 2`), without a finite
calculation as a hypothesis: large sums by estimates, middle ones by the box checker, small ones column by column.
-/
import VolumeGap.EqualWeightsFreeFacts
import VolumeGap.EqualWeightsFreeKernel
import VolumeGap.EqualWeightsSweepSmall

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The constants of the diagonal in the middle range. -/
def lamBound (S : ℕ) : ℤ × ℤ := if S = 3 then (4, 1) else (6, 12)

/-- A second pair with a larger sum. -/
lemma short_sum (h : 2 ≤ a₂ + a₃) (key : (5 ≤ a₂ + a₃ ∧ a₂ + a₃ + 3 ≤ a₄ + a₅) ∨ a₂ + a₃ + 4 ≤ a₄ + a₅) :
    12 ≤ nSq a₄ a₅ - nSq a₂ a₃ := by
  rw [nSq_eq, nSq_eq]
  unfold nL
  have q : (2 : ℝ) ≤ a₂ + a₃ := by exact_mod_cast h
  rcases key with ⟨h5, h6⟩ | h6
  · have h5' : (5 : ℝ) ≤ a₂ + a₃ := by exact_mod_cast h5
    have h6' : (a₂ : ℝ) + a₃ + 3 ≤ a₄ + a₅ := by exact_mod_cast h6
    nlinarith
  · have h6' : (a₂ : ℝ) + a₃ + 4 ≤ a₄ + a₅ := by exact_mod_cast h6
    nlinarith

set_option maxHeartbeats 800000 in
/-- The gap from the collected inequalities, for all sums. -/
theorem gap_free (hS : S = 3 ∨ S = 4) {g l₀ l₁ : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607)
    (F : TailFacts (S / 2) (mSq a₂ a₃) l₀ l₁ (mSq a₄ a₅))
    (FL : LamL (S / 2) (mSq a₂ a₃) l₀ (mSq a₄ a₅) (lamBound S).1 (lamBound S).2) (e0 : 1 ≤ l₀) (e1 : 2 ≤ l₁)
    (e2 : mSq a₂ a₃ < l₀ ^ 2) (e3 : mSq a₂ a₃ < l₁ ^ 2)
    (cA : ∀ B, ColA S a₂ a₃ a₄ a₅ B → l₀ ≤ (B : ℝ) / 2) (cX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → l₁ ≤ (B : ℝ) / 2)
    (hpar : (a₂ + a₃ + a₄ + a₅ + S) % 2 = 0) (hp : (1 ≤ a₂ ∧ 1 ≤ a₃) ∧ 1 ≤ a₄ ∧ 1 ≤ a₅) {m : ℕ} {M' : ℤ}
    (hm : (a₂ : ℤ) - a₃ = m ∨ (a₃ : ℤ) - a₂ = m) (hM' : (a₄ : ℤ) - a₅ = M' ∨ (a₅ : ℤ) - a₄ = M')
    (h : Apart S m M') (hnear : S = 4 → a₄ + a₅ = a₂ + a₃ + 2 → 2 ≤ M') :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  obtain ⟨⟨p1, p2⟩, p34⟩ := hp
  have hnear' : S = 4 → a₄ + a₅ = a₂ + a₃ + 2 → 1 ≤ mSq a₄ a₅ := fun h5 h6 => by
    have : (2 : ℝ) ≤ M' := by exact_mod_cast hnear h5 h6
    rw [mSq_v hM']; nlinarith
  have small : a₂ + a₃ + 2 < 72 → a₄ + a₅ < a₂ + a₃ + S → GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := fun hv hN => by
    rcases hS with rfl | rfl
    · rw [h3 rfl]; exact small_T p1 p2 hv hm hM' p34 h (by omega)
    · rw [h4 rfl]
      refine small_D p1 p2 hv hm hM' p34 h ?_
      rcases (show a₄ + a₅ ≤ a₂ + a₃ ∨ a₄ + a₅ = a₂ + a₃ + 2 by omega) with h5 | h5
      · exact Or.inl h5
      · exact Or.inr ⟨h5, hnear rfl h5⟩
  by_cases hN : a₂ + a₃ + S ≤ a₄ + a₅
  · by_cases hx : S = 3 ∧ a₂ + a₃ + 2 < 7 ∧ a₄ + a₅ = a₂ + a₃ + 3
    · obtain ⟨rfl, h5, h6⟩ := hx
      rw [h3 rfl]; exact short_T p1 p2 h5 hm hM' h h6
    · refine gap_of_facts hS h3 h4 F e0 e1 e2 e3 cA cX hpar (fun h5 => absurd hN (by omega)) (fun _ => ?_) hnear'
      exact short_sum (by omega) (by omega)
  push Not at hN
  by_cases hv : a₂ + a₃ + 2 < 72
  · exact small hv hN
  by_cases hv' : 3996 ≤ a₂ + a₃
  · exact gap_of_facts hS h3 h4 F e0 e1 e2 e3 cA cX hpar (fun _ => hv') (fun h5 => absurd hN (by omega)) hnear'
  have cA' : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ (B : ℝ) / 2 := fun B hB => e0.trans (cA B hB)
  have cX' : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 2 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ < ((B : ℝ) / 2) ^ 2 := fun B hB =>
    ⟨e1.trans (cX B hB), e3.trans_le (pow_le_pow_left₀ (by linarith) (cX B hB) 2)⟩
  have hd : nL a₄ a₅ ≤ nL a₂ a₃ - (2 - S / 2) ∨ nL a₄ a₅ = nL a₂ a₃ + S / 2 - 1 := by
    rcases (show a₄ + a₅ + 4 ≤ a₂ + a₃ + S ∨ a₄ + a₅ + 2 = a₂ + a₃ + S by omega) with h5 | h5
    · left
      have : (a₄ : ℝ) + a₅ + 4 ≤ a₂ + a₃ + S := by exact_mod_cast h5
      unfold nL; linarith
    · right
      have : (a₄ : ℝ) + a₅ + 2 = a₂ + a₃ + S := by exact_mod_cast h5
      unfold nL; linarith
  have hM : (S : ℝ) / 2 = 2 → nL a₄ a₅ = nL a₂ a₃ + S / 2 - 1 → 1 ≤ mSq a₄ a₅ := fun h5 h6 => by
    have h7 : (S : ℝ) = (4 : ℕ) := by push_cast; linarith
    have h7 : S = 4 := by exact_mod_cast h7
    unfold nL at h6
    have h8 : (a₄ : ℝ) + a₅ = a₂ + a₃ + 2 := by linarith
    exact hnear' h7 (by exact_mod_cast h8)
  rcases hS with rfl | rfl
  · exact gap_mid (Or.inl rfl) h3 h4 (G := 1141) (G' := 1141) (s := 2) (s' := 3) (fun _ => ⟨rfl, rfl, rfl, rfl⟩)
      (fun h => absurd h (by norm_num)) (by simp [lamBound]) (by simp [lamBound]) F FL cA cX cA' cX' hM
      (midT_all (by omega) (by omega)) hd
  · exact gap_mid (Or.inr rfl) h3 h4 (G := 1299) (G' := 866) (s := 0) (s' := 0) (fun h => absurd h (by norm_num))
      (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (by simp [lamBound]) (by simp [lamBound]) F FL cA cX cA' cX' hM
      (midD_all (by omega) (by omega)) hd

/-- The first pair has equal legs. -/
theorem free_equal_pair (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) (h23 : a₂ = a₃)
    (hpar : (a₂ + a₃ + a₄ + a₅ + S) % 2 = 0) (hp : (1 ≤ a₂ ∧ 1 ≤ a₃) ∧ 1 ≤ a₄ ∧ 1 ≤ a₅)
    (hnear : S = 4 → a₄ + a₅ = a₂ + a₃ + 2 → a₄ ≠ a₅) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  have m0 : mSq a₂ a₃ = 0 := by unfold mSq; rw [h23]; ring
  have hq : S = 3 → 1 / 4 ≤ mSq a₄ a₅ := fun h => by
    have := mSq_ge (a := a₄) (b := a₅) (k := 1) (by omega)
    push_cast at this
    linarith
  have F : TailFacts (S / 2) (mSq a₂ a₃) 1 2 (mSq a₄ a₅) := by
    rw [m0]
    rcases hS with rfl | rfl
    · push_cast; exact facts_TZ (hq rfl)
    · rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num]
      exact facts_DZ (sq_nonneg _)
  have FL : LamL (S / 2) (mSq a₂ a₃) 1 (mSq a₄ a₅) (lamBound S).1 (lamBound S).2 := by
    rw [m0]
    rcases hS with rfl | rfl
    · intro c n2 N2 h1 h2 h3
      simp only [lamBound, ite_true]; push_cast at h2 ⊢
      exact lamL_TZ h1 h2 h3 (hq rfl)
    · rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num]
      intro c n2 N2 h1 h2 h3
      simp only [lamBound]; norm_num
      exact lamL_DZ h1 h2 h3 (sq_nonneg _)
  obtain ⟨M', hM', hM0⟩ : ∃ M' : ℤ, ((a₄ : ℤ) - a₅ = M' ∨ (a₅ : ℤ) - a₄ = M') ∧ 0 ≤ M' := by
    rcases le_total a₄ a₅ with h | h
    · exact ⟨a₅ - a₄, Or.inr rfl, by omega⟩
    · exact ⟨a₄ - a₅, Or.inl rfl, by omega⟩
  refine gap_free hS h3 h4 F FL le_rfl le_rfl (by rw [m0]; norm_num) (by rw [m0]; norm_num) (fun B hB => ?_)
    (fun B hB => ?_) hpar hp (m := 0) (by push_cast; omega) hM' (Or.inl ⟨by norm_num, hM0, fun h => by omega⟩)
    fun hS4 h => ?_
  · have hB := mem_gridSite.1 hB
    dsimp only at hB
    have : (2 : ℝ) ≤ B := by exact_mod_cast (show (2 : ℤ) ≤ B by omega)
    linarith
  · have hB := mem_gridSite.1 hB
    dsimp only at hB
    have : (4 : ℝ) ≤ B := by exact_mod_cast (show (4 : ℤ) ≤ B by omega)
    linarith
  · have := hnear hS4 h
    omega

/-- The two differences are `s` or more apart. -/
theorem free_far_pairs (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) (h23 : a₂ < a₃)
    (h45 : a₃ - a₂ + S + a₄ ≤ a₅)
    (hpar : (a₂ + a₃ + a₄ + a₅ + S) % 2 = 0) (hp : (1 ≤ a₂ ∧ 1 ≤ a₃) ∧ 1 ≤ a₄ ∧ 1 ≤ a₅) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ((a₃ : ℝ) - a₂) / 2 := ⟨_, rfl⟩
  have h23' : (a₂ : ℝ) + 1 ≤ a₃ := by exact_mod_cast h23
  have h45' : (a₃ : ℝ) - a₂ + S + a₄ ≤ a₅ := by
    have : a₃ + S + a₄ ≤ a₅ + a₂ := by omega
    have : (a₃ : ℝ) + S + a₄ ≤ a₅ + a₂ := by exact_mod_cast this
    linarith
  have hm1 : 1 / 2 ≤ m := by rw [hm]; linarith
  have m0 : mSq a₂ a₃ = m ^ 2 := by unfold mSq; rw [hm]; ring
  have hM : (m + S / 2) ^ 2 ≤ mSq a₄ a₅ := by
    unfold mSq
    rw [show (((a₄ : ℝ) - a₅) / 2) ^ 2 = (((a₅ : ℝ) - a₄) / 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) (by rw [hm]; linarith) 2
  have F : TailFacts (S / 2) (mSq a₂ a₃) (m + 1) (m + 3) (mSq a₄ a₅) := by
    rw [m0]
    rcases hS with rfl | rfl
    · push_cast at hM ⊢
      exact facts_TG hm1 hM
    · rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num] at hM ⊢
      exact facts_DG hm1 hM
  have FL : LamL (S / 2) (mSq a₂ a₃) (m + 1) (mSq a₄ a₅) (lamBound S).1 (lamBound S).2 := by
    rw [m0]
    rcases hS with rfl | rfl
    · intro c n2 N2 h1 h2 h3
      simp only [lamBound, ite_true]; push_cast at h2 hM ⊢
      exact lamL_TG hm1 h1 h2 h3 hM
    · rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num] at hM ⊢
      intro c n2 N2 h1 h2 h3
      simp only [lamBound]; norm_num
      exact lamL_DG hm1 h1 h2 h3 hM
  refine gap_free hS h3 h4 F FL (by linarith) (by linarith) (by rw [m0]; nlinarith) (by rw [m0]; nlinarith) (fun B hB => ?_)
    (fun B hB => ?_) hpar hp (m := a₃ - a₂) (M' := a₅ - a₄) (by omega) (Or.inr rfl) (Or.inr ⟨by omega, by omega⟩)
    fun hS4 h => by omega
  · have hB := mem_gridSite.1 hB
    dsimp only at hB
    have : (a₃ : ℝ) - a₂ + 2 ≤ B := by exact_mod_cast (show (a₃ : ℤ) - a₂ + 2 ≤ B by omega)
    rw [hm]; linarith
  · have hB := mem_gridSite.1 hB
    dsimp only at hB
    have : (a₃ : ℝ) - a₂ + 6 ≤ B := by exact_mod_cast (show (a₃ : ℤ) - a₂ + 6 ≤ B by omega)
    rw [hm]; linarith

/-- The gap for sorted legs; some order of the legs is one of the cases above. -/
theorem free_sorted (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) {a : Fin 4 → ℕ}
    (h01 : a 0 ≤ a 1) (h12 : a 1 ≤ a 2) (h23 : a 2 ≤ a 3) (h0 : 1 ≤ a 0) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) g := by
  by_cases hne : (a 0 + a 1 + a 2 + a 3 + S) % 2 = 0 ∧ a 3 ≤ a 0 + a 1 + a 2 + S
  swap
  · refine gapAtLeast_of_eq_zero (fun p => ?_) _
    exfalso
    have := mem_gridSite.1 p.2
    exact hne (by omega)
  obtain ⟨hpar, htop⟩ := hne
  obtain ⟨p, p0, p1, p2, p3⟩ : ∃ p : Equiv.Perm (Fin 4), p 0 = 1 ∧ p 1 = 2 ∧ p 2 = 0 ∧ p 3 = 3 := by decide +kernel
  obtain ⟨q, q0, q1, q2, q3⟩ : ∃ q : Equiv.Perm (Fin 4), q 0 = 2 ∧ q 1 = 3 ∧ q 2 = 0 ∧ q 3 = 1 := by decide +kernel
  have hp := (gap_perm S a p g).1
  have hq := (gap_perm S a q g).1
  rw [p0, p1, p2, p3] at hp
  rw [q0, q1, q2, q3] at hq
  by_cases e12 : a 1 = a 2 ∧ a 0 + 2 ≤ a 3
  · exact hp (free_equal_pair hS h3 h4 e12.1 (by omega) (by omega) (fun _ _ => by omega))
  by_cases far : a 0 + S + a 2 ≤ a 3 + a 1
  · exact hp (free_far_pairs hS h3 h4 (by omega) (by omega) (by omega) (by omega))
  by_cases e01 : a 0 = a 1
  · by_cases sp : S = 4 ∧ a 2 + a 3 = a 0 + a 1 + 2 ∧ a 2 = a 3
    · exact hq (free_equal_pair hS h3 h4 sp.2.2 (by omega) (by omega) (fun _ _ => by omega))
    · exact free_equal_pair hS h3 h4 e01 (by omega) (by omega) (fun h h' h'' => sp ⟨h, h', h''⟩)
  by_cases e23 : a 2 = a 3
  · exact hq (free_equal_pair hS h3 h4 e23 (by omega) (by omega) (fun _ _ => by omega))
  -- the legs `(k, k + 1, l, l + 1)` with `S = 4`
  have hS4 : S = 4 := by omega
  subst hS4
  have h1 : a 1 = a 0 + 1 := by omega
  have h2 : a 3 = a 2 + 1 := by omega
  have h3' : a 0 + 2 ≤ a 2 := by omega
  by_cases hs : (2 * (a 2 : ℤ) + 3) ^ 2 - (2 * a 0 + 3) ^ 2 < 168
  · rw [h1, h2, h4 rfl]; exact pair_D h0 h3' hs
  have hs' : (168 : ℝ) ≤ (2 * (a 2 : ℝ) + 3) ^ 2 - (2 * a 0 + 3) ^ 2 := by exact_mod_cast not_lt.1 hs
  have r1 : (a 1 : ℝ) = a 0 + 1 := by exact_mod_cast h1
  have r2 : (a 3 : ℝ) = a 2 + 1 := by exact_mod_cast h2
  have r3 : (a 0 : ℝ) + 2 ≤ a 2 := by exact_mod_cast h3'
  refine regime_pair (h4 rfl) (by unfold mSq; rw [r1]; ring) (by unfold mSq; rw [r2]; ring) (fun B hB => ?_)
    (by unfold nL; linarith) (by unfold nL; rw [r1, r2]; linarith)
  rcases hB with hB | hB
  · have := mem_gridSite.1 hB
    dsimp only at this
    omega
  · have := mem_gridSite.1 hB
    dsimp only at this
    omega

/-- The gap of both slices for positive legs. -/
theorem free_gap (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) {a : Fin 4 → ℕ}
    (ha : ∀ i, 1 ≤ a i) : GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) g := by
  have hm : Monotone (a ∘ Tuple.sort a) := Tuple.monotone_sort a
  exact (gap_perm S a (Tuple.sort a) _).1 (free_sorted (a := a ∘ Tuple.sort a) hS h3 h4 (hm (by decide)) (hm (by decide))
    (hm (by decide)) (ha _))

/-- **Theorem 6.14 (the slice `j₁ = 3/2`)**: `q ≥ 3.7`, without hypotheses on finite calculations. -/
theorem three_halves_gap' {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    GapAtLeast (gridMatrix 2 2 3 a b c d) 3.7 :=
  free_gap (S := 3) (a := ![a, b, c, d]) (Or.inl rfl) (fun _ => rfl) (fun h => absurd h (by norm_num))
    (by intro i; fin_cases i <;> assumption)

/-- **Theorem 6.15 (the slice `j₁ = 2`)**: `q ≥ 4.5579607`, without hypotheses on finite calculations. -/
theorem spin_two_gap' {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    GapAtLeast (gridMatrix 2 2 4 a b c d) 4.5579607 :=
  free_gap (S := 4) (a := ![a, b, c, d]) (Or.inr rfl) (fun h => absurd h (by norm_num)) (fun _ => rfl)
    (by intro i; fin_cases i <;> assumption)

end VolumeGap
