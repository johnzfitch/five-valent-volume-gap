/-
"The Volume Gap at Five-Valent Vertices", Theorems 6.14 and 6.15 (the slices `j₁ = 3/2` and `j₁ = 2`): the gap when one outer
leg has a doubled spin above `4000`. No computation enters.
-/
import VolumeGap.EqualWeightsTailFacts
import VolumeGap.EqualWeightsTailShort
import VolumeGap.EqualWeightsTailPair
import VolumeGap.HeronStark
import VolumeGap.Permute

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The gap from the collected inequalities, by the difference of the two sums. -/
theorem gap_of_facts (hS : S = 3 ∨ S = 4) {g l₀ l₁ : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607)
    (F : TailFacts (S / 2) (mSq a₂ a₃) l₀ l₁ (mSq a₄ a₅)) (e0 : 1 ≤ l₀) (e1 : 2 ≤ l₁)
    (e2 : mSq a₂ a₃ < l₀ ^ 2) (e3 : mSq a₂ a₃ < l₁ ^ 2)
    (cA : ∀ B, ColA S a₂ a₃ a₄ a₅ B → l₀ ≤ (B : ℝ) / 2) (cX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → l₁ ≤ (B : ℝ) / 2)
    (hpar : (a₂ + a₃ + a₄ + a₅ + S) % 2 = 0) (hbig : a₄ + a₅ < a₂ + a₃ + S → 3996 ≤ a₂ + a₃)
    (hshort : a₂ + a₃ + S ≤ a₄ + a₅ → 12 ≤ nSq a₄ a₅ - nSq a₂ a₃)
    (hnear : S = 4 → a₄ + a₅ = a₂ + a₃ + 2 → 1 ≤ mSq a₄ a₅) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  have p0 : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg _
  have p1 : (0 : ℝ) ≤ a₃ := Nat.cast_nonneg _
  have cA' : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ < ((B : ℝ) / 2) ^ 2 := fun B hB =>
    ⟨e0.trans (cA B hB), e2.trans_le (pow_le_pow_left₀ (by linarith) (cA B hB) 2)⟩
  have cX' : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 2 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ < ((B : ℝ) / 2) ^ 2 := fun B hB =>
    ⟨e1.trans (cX B hB), e3.trans_le (pow_le_pow_left₀ (by linarith) (cX B hB) 2)⟩
  rcases (show a₄ + a₅ + (4 - S) ≤ a₂ + a₃ ∨ a₄ + a₅ = a₂ + a₃ + (S - 2) ∨ a₂ + a₃ + S ≤ a₄ + a₅ by omega)
    with h | h | h
  · have h' : (a₄ : ℝ) + a₅ + (4 - S) ≤ a₂ + a₃ := by
      have : a₄ + a₅ + 4 ≤ a₂ + a₃ + S := by omega
      have : (a₄ : ℝ) + a₅ + 4 ≤ a₂ + a₃ + S := by exact_mod_cast this
      linarith
    have hbig' : (3996 : ℝ) ≤ a₂ + a₃ := by exact_mod_cast hbig (by omega)
    have hnN : nL a₄ a₅ ≤ nL a₂ a₃ - (2 - S / 2) := by unfold nL; linarith
    refine regime_long hS h3 h4 (by unfold nL; linarith) hnN (fun B hB => (cA' B hB).1) (fun B hB => (cX' B hB).1)
      (fun B hB => ⟨F.hA0 _ (cA B hB), F.hB0 _ (cA B hB), F.hC0 _ (cA B hB), F.lamM _ _ _ (cA B hB) ?_ ?_⟩)
      (fun B hB => ⟨F.hA1 _ (cX B hB), F.hB1 _ (cX B hB), F.hE1 _ (cX B hB), F.hC1 _ (cX B hB)⟩)
    · obtain ⟨b1, -, -, -, b5⟩ := colA_facts hS hB
      rw [nSq_eq]; exact pow_le_pow_left₀ (by linarith) b5 2
    · obtain ⟨b1, -, -, -, b5⟩ := colA_facts hS hB
      rw [nSq_eq, nSq_eq]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · have h' : (a₄ : ℝ) + a₅ + 2 = a₂ + a₃ + S := by
      have : a₄ + a₅ + 2 = a₂ + a₃ + S := by omega
      exact_mod_cast this
    have hbig' : (3996 : ℝ) ≤ a₂ + a₃ := by exact_mod_cast hbig (by omega)
    have hnN : nL a₄ a₅ = nL a₂ a₃ + S / 2 - 1 := by unfold nL; linarith
    have hM : (S : ℝ) / 2 = 2 → 1 ≤ mSq a₄ a₅ := fun h1 => by
      have h2 : (S : ℝ) = (4 : ℕ) := by push_cast; linarith
      have h2 : S = 4 := by exact_mod_cast h2
      exact hnear h2 (by omega)
    refine regime_near hS h3 h4 (by unfold nL; linarith) hnN (fun B hB => (cA' B hB).1) cX'
      (fun B hB => ⟨F.hD _ _ hM (cA B hB) (colA_facts hS hB).2.2.1, ?_⟩) (fun B hB => ?_)
    · rw [nSq_eq, nSq_eq, hnN]
      exact F.lamP _ _ hM (cA B hB) (colA_facts hS hB).2.2.1
    · rw [nSq_eq, nSq_eq, hnN]
      exact F.vP _ _ hM (cX B hB) (colX_facts hS hB).2.2.1
  · have h' : (a₂ : ℝ) + a₃ + S ≤ a₄ + a₅ := by exact_mod_cast h
    have hn1 : 1 ≤ nL a₂ a₃ := by unfold nL; linarith
    have hnN : nL a₂ a₃ + S / 2 ≤ nL a₄ a₅ := by unfold nL; linarith
    have hNs : (nL a₂ a₃ + S / 2) ^ 2 ≤ nSq a₄ a₅ := by
      rw [nSq_eq]; exact pow_le_pow_left₀ (by linarith) hnN 2
    refine regime_short hS h3 h4 (hshort h) cA' cX' (fun B hB => ⟨?_, ?_⟩) (fun B hB => ?_)
    · exact F.vI0 _ _ _ (cA B hB) (colA_facts hS hB).2.2.1 hNs
    · exact F.lamI _ _ _ (cA B hB) (colA_facts hS hB).2.2.1 hNs
    · exact F.vI1 _ _ _ (cX B hB) (colX_facts hS hB).2.2.1 hNs

lemma mSq_ge {a b k : ℕ} (h : a + k ≤ b ∨ b + k ≤ a) : ((k : ℝ) / 2) ^ 2 ≤ mSq a b := by
  unfold mSq
  rw [sq_le_sq, abs_of_nonneg (by positivity)]
  rcases h with h | h
  · have : (a : ℝ) + k ≤ b := by exact_mod_cast h
    exact le_abs.2 (Or.inr (by linarith))
  · have : (b : ℝ) + k ≤ a := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by linarith))

/-- Large sums, in the form used above. -/
lemma big_sums (hS : S = 3 ∨ S = 4) (hbig : 7998 ≤ a₂ + a₃ + a₄ + a₅) :
    (a₄ + a₅ < a₂ + a₃ + S → 3996 ≤ a₂ + a₃) ∧ (a₂ + a₃ + S ≤ a₄ + a₅ → 12 ≤ nSq a₄ a₅ - nSq a₂ a₃) := by
  refine ⟨fun h => by omega, fun h => ?_⟩
  have h1 : a₂ + a₃ + 3 ≤ a₄ + a₅ := by omega
  have h1' : (a₂ : ℝ) + a₃ + 3 ≤ a₄ + a₅ := by exact_mod_cast h1
  have h2 : (7998 : ℝ) ≤ a₂ + a₃ + a₄ + a₅ := by exact_mod_cast hbig
  rw [nSq_eq, nSq_eq]
  unfold nL
  nlinarith

/-- The first pair has equal legs. -/
theorem gap_equal_pair (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) (h23 : a₂ = a₃)
    (hpar : (a₂ + a₃ + a₄ + a₅ + S) % 2 = 0) (hbig : 7998 ≤ a₂ + a₃ + a₄ + a₅)
    (hnear : S = 4 → a₄ + a₅ = a₂ + a₃ + 2 → a₄ ≠ a₅) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  have m0 : mSq a₂ a₃ = 0 := by unfold mSq; rw [h23]; ring
  have F : TailFacts (S / 2) (mSq a₂ a₃) 1 2 (mSq a₄ a₅) := by
    rw [m0]
    rcases hS with rfl | rfl
    · have := mSq_ge (a := a₄) (b := a₅) (k := 1) (by omega)
      push_cast at this ⊢
      exact facts_TZ (by linarith)
    · rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num]
      exact facts_DZ (sq_nonneg _)
  refine gap_of_facts hS h3 h4 F le_rfl le_rfl (by rw [m0]; norm_num) (by rw [m0]; norm_num) (fun B hB => ?_)
    (fun B hB => ?_) hpar (big_sums hS hbig).1 (big_sums hS hbig).2 fun hS4 h => ?_
  · have hB := mem_gridSite.1 hB
    dsimp only at hB
    have : (2 : ℝ) ≤ B := by exact_mod_cast (show (2 : ℤ) ≤ B by omega)
    linarith
  · have hB := mem_gridSite.1 hB
    dsimp only at hB
    have : (4 : ℝ) ≤ B := by exact_mod_cast (show (4 : ℤ) ≤ B by omega)
    linarith
  · have := hnear hS4 h
    have := mSq_ge (a := a₄) (b := a₅) (k := 2) (by omega)
    norm_num at this
    exact this

/-- The two differences are `s` or more apart. -/
theorem gap_far_pairs (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) (h23 : a₂ < a₃)
    (h45 : a₃ - a₂ + S + a₄ ≤ a₅)
    (hpar : (a₂ + a₃ + a₄ + a₅ + S) % 2 = 0) (hbig : 7998 ≤ a₂ + a₃ + a₄ + a₅) :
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
  refine gap_of_facts hS h3 h4 F (by linarith) (by linarith) (by rw [m0]; nlinarith) (by rw [m0]; nlinarith) (fun B hB => ?_)
    (fun B hB => ?_) hpar (big_sums hS hbig).1 (big_sums hS hbig).2 fun hS4 h => ?_
  · have hB := mem_gridSite.1 hB
    dsimp only at hB
    have : (a₃ : ℝ) - a₂ + 2 ≤ B := by exact_mod_cast (show (a₃ : ℤ) - a₂ + 2 ≤ B by omega)
    rw [hm]; linarith
  · have hB := mem_gridSite.1 hB
    dsimp only at hB
    have : (a₃ : ℝ) - a₂ + 6 ≤ B := by exact_mod_cast (show (a₃ : ℤ) - a₂ + 6 ≤ B by omega)
    rw [hm]; linarith
  · have := mSq_ge (a := a₄) (b := a₅) (k := 2) (by omega)
    norm_num at this
    exact this

/-- The gap for sorted legs with a large last one; some order of the legs is one of the cases above. -/
theorem tail_sorted (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) {a : Fin 4 → ℕ}
    (h01 : a 0 ≤ a 1) (h12 : a 1 ≤ a 2) (h23 : a 2 ≤ a 3) (hbig : 4000 < a 3) :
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
  · exact hp (gap_equal_pair hS h3 h4 e12.1 (by omega) (by omega) (fun _ _ => by omega))
  by_cases far : a 0 + S + a 2 ≤ a 3 + a 1
  · exact hp (gap_far_pairs hS h3 h4 (by omega) (by omega) (by omega) (by omega))
  by_cases e01 : a 0 = a 1
  · by_cases sp : S = 4 ∧ a 2 + a 3 = a 0 + a 1 + 2 ∧ a 2 = a 3
    · exact hq (gap_equal_pair hS h3 h4 sp.2.2 (by omega) (by omega) (fun _ _ => by omega))
    · exact gap_equal_pair hS h3 h4 e01 (by omega) (by omega) (fun h h' h'' => sp ⟨h, h', h''⟩)
  by_cases e23 : a 2 = a 3
  · exact hq (gap_equal_pair hS h3 h4 e23 (by omega) (by omega) (fun _ _ => by omega))
  -- the legs `(k, k + 1, l, l + 1)` with `S = 4`
  have hS4 : S = 4 := by omega
  subst hS4
  have h1 : a 1 = a 0 + 1 := by omega
  have h2 : a 3 = a 2 + 1 := by omega
  have h3' : a 1 < a 2 := by omega
  have r1 : (a 1 : ℝ) = a 0 + 1 := by exact_mod_cast h1
  have r2 : (a 3 : ℝ) = a 2 + 1 := by exact_mod_cast h2
  have r3 : (a 1 : ℝ) + 1 ≤ a 2 := by exact_mod_cast h3'
  have r4 : (4000 : ℝ) < a 3 := by exact_mod_cast hbig
  refine regime_pair (h4 rfl) (by unfold mSq; rw [r1]; ring) (by unfold mSq; rw [r2]; ring) (fun B hB => ?_)
    (by unfold nL; linarith) (by unfold nL; nlinarith)
  rcases hB with hB | hB
  · have := mem_gridSite.1 hB
    dsimp only at this
    omega
  · have := mem_gridSite.1 hB
    dsimp only at this
    omega

/-- **The tails of Theorems 6.14 and 6.15**: `q ≥ 3.7` for `S = 3` and `q ≥ 4.5579607` for `S = 4` when some leg is above
`4000`. -/
theorem tail_gap (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) {a : Fin 4 → ℕ}
    (hbig : ∃ i, 4000 < a i) : GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) g := by
  have hm : Monotone (a ∘ Tuple.sort a) := Tuple.monotone_sort a
  refine (gap_perm S a (Tuple.sort a) _).1 (tail_sorted (a := a ∘ Tuple.sort a) hS h3 h4 (hm (by decide)) (hm (by decide))
    (hm (by decide)) ?_)
  obtain ⟨i, hi⟩ := hbig
  have h1 : (a ∘ Tuple.sort a) ((Tuple.sort a).symm i) ≤ (a ∘ Tuple.sort a) 3 := hm (Fin.le_last _)
  simp only [Function.comp, Equiv.apply_symm_apply] at h1 ⊢
  omega

end VolumeGap
