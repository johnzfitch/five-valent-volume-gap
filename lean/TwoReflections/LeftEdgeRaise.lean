/-
"Two Reflections at Fixed Common Spin", the left problem: the raising operator on the grid.
-/
import TwoReflections.LeftEdge

namespace TwoReflections.Left

variable {S : ℕ} {m dn i k : ℤ} {g h : Fun}

/-- **Raising stays on the grid.** -/
theorem left_raise_aux {R : ℕ} {x : ℂ} (hpar : (dn - S) % 2 = 0) (h : IsLeft S m dn R x g) :
    IsLeft (S + 2) m dn R x (cut (S + 2) m dn (raise (off S) m (dn / 2) g)) := by
  have hs := h.support
  have hmod : ((S + 2 : ℕ) : ℤ) % 2 = (S : ℤ) % 2 := by omega
  have cS : ((S + 2 : ℕ) : ℤ) = S + 2 := by push_cast; rfl
  have ho : off (S + 2) = off S := by rw [off_eq, off_eq, hmod]
  have hJ : ((S + 2 : ℕ) : ℂ) / 2 = S / 2 + 1 := by push_cast; ring
  have rE0 : ∀ i : ℤ, i + 1 + m = 0 → rE m i = 0 := fun i h => by
    rw [rE, show (i : ℂ) + 1 + m = 0 by exact_mod_cast h, zero_div]
  have rN0 : ∀ k : ℤ, 2 * k + S % 2 = -dn - 2 → rN (dn / 2) (off S + k) = 0 := fun k h => by
    rw [rN, snd_eq h]; push_cast; ring
  have hcut := fun (i k : ℤ) => op_cut (S := S + 2) (m := m) (dn := dn) (i := i) (k := k) (g := raise (off S) m (dn / 2) g) (by omega)
    (fun hm (i k : ℤ) hi => by
      have a1 : rE m i * g (i + 1) k = 0 := by
        by_cases h1 : i + 1 + m = 0
        · rw [rE0 _ h1, zero_mul]
        · rw [hs _ _ (by unfold OnGrid; grind), mul_zero]
      rw [raise, a1, hs (i - 1), hs i (k - 1), hs i (k + 1)]
      · ring
      all_goals unfold OnGrid; grind)
    (fun hm (i k : ℤ) hi => by
      rw [hmod] at hi
      have a1 : rN (dn / 2) (off S + k) * g i (k + 1) = 0 := by
        by_cases h1 : 2 * k + S % 2 = -dn - 2
        · rw [rN0 _ h1, zero_mul]
        · rw [hs _ _ (by unfold OnGrid; grind), mul_zero]
      rw [raise, a1, hs (i - 1), hs i (k - 1), hs (i + 1)]
      · ring
      all_goals unfold OnGrid; grind)
    (fun (i k : ℤ) hi => by
      rw [hmod, cS] at hi
      rw [raise, hs (i - 1), hs i (k - 1), hs (i + 1), hs i (k + 1)]
      · ring
      all_goals unfold OnGrid; grind)
  have hop : ∀ i k, OnGrid (S + 2) m dn i k → raise (off S) m (dn / 2) (opM (off S) (S / 2) m (dn / 2) g) i k = R * x * raise (off S) m (dn / 2) g i k ∧
      raise (off S) m (dn / 2) (opC (off S) (S / 2) m (dn / 2) g) i k = ((R / 2) ^ 2 + x ^ 2) * raise (off S) m (dn / 2) g i k := fun i k hon => by
    unfold OnGrid at hon
    rw [hmod, cS] at hon
    have hsite : ∀ i' k', (m ≤ 0 ∨ |m| ≤ i') → (dn ≤ 0 ∨ |dn| ≤ 2 * k' + S % 2) → (S : ℤ) ≤ 2 * i' + (2 * k' + S % 2) →
        opM (off S) (S / 2) m (dn / 2) g i' k' = R * x * g i' k' ∧ opC (off S) (S / 2) m (dn / 2) g i' k' = ((R / 2) ^ 2 + x ^ 2) * g i' k' :=
      fun i' k' a b c => by
        by_cases h1 : OnGrid S m dn i' k'
        · exact ⟨h.eqM _ _ h1, h.eqC _ _ h1⟩
        · obtain ⟨h2, h3⟩ := op_off hpar hs h1 a b c
          rw [h2, h3, hs _ _ h1]; simp
    have e1 := hsite (i + 1) k (by grind) (by grind) (by grind)
    have e2 := hsite i (k + 1) (by grind) (by grind) (by grind)
    have e3 : rW m i * opM (off S) (S / 2) m (dn / 2) g (i - 1) k = R * x * (rW m i * g (i - 1) k) ∧
        rW m i * opC (off S) (S / 2) m (dn / 2) g (i - 1) k = ((R / 2) ^ 2 + x ^ 2) * (rW m i * g (i - 1) k) := by
      by_cases h1 : i = m
      · rw [rW, h1, sub_self]; simp
      · obtain ⟨h2, h3⟩ := hsite (i - 1) k (by grind) (by grind) (by grind)
        rw [h2, h3]; constructor <;> ring
    have e4 : rS (dn / 2) (off S + k) * opM (off S) (S / 2) m (dn / 2) g i (k - 1) = R * x * (rS (dn / 2) (off S + k) * g i (k - 1)) ∧
        rS (dn / 2) (off S + k) * opC (off S) (S / 2) m (dn / 2) g i (k - 1) = ((R / 2) ^ 2 + x ^ 2) * (rS (dn / 2) (off S + k) * g i (k - 1)) := by
      by_cases h1 : 2 * k + S % 2 = dn
      · rw [rS, snd_eq h1, sub_self]; simp
      · obtain ⟨h2, h3⟩ := hsite i (k - 1) (by grind) (by grind) (by grind)
        rw [h2, h3]; constructor <;> ring
    simp only [raise, e1, e2, e3, e4]
    constructor <;> ring
  have hcomm : ∀ i k, OnGrid (S + 2) m dn i k →
      opM (off S) (S / 2 + 1) m (dn / 2) (raise (off S) m (dn / 2) g) i k = raise (off S) m (dn / 2) (opM (off S) (S / 2) m (dn / 2) g) i k ∧
      opC (off S) (S / 2 + 1) m (dn / 2) (raise (off S) m (dn / 2) g) i k = raise (off S) m (dn / 2) (opC (off S) (S / 2) m (dn / 2) g) i k :=
        fun i k hon => by
    unfold OnGrid at hon
    rw [hmod, cS] at hon
    have q0 : (0 : ℤ) ≤ 2 * k + S % 2 := by grind
    have w : ∀ c : ℤ, 2 * k + S % 2 ≠ -c → 2 * (off S + k) + c ≠ 0 := fun c hc h => hc (by
      rw [snd_eq rfl] at h
      have h1 : ((2 * k + S % 2 + c : ℤ) : ℂ) = 0 := by push_cast at h ⊢; linear_combination h
      have := Int.cast_eq_zero.1 h1; omega)
    have t0 : 2 * (off S + k) + 1 ≠ 0 := by simpa using w 1 (by omega)
    have t2 : 2 * (off S + k) + 3 ≠ 0 := by simpa using w 3 (by omega)
    by_cases hk : 2 * k + S % 2 = 1
    · have hh : off S + (k : ℂ) = 1 / 2 := by rw [snd_eq hk]; push_cast; ring
      have hd : dn = -1 ∨ dn = 1 := by grind
      rcases hd with hd | hd
      · have hn : (dn : ℂ) / 2 = -1 / 2 := by rw [hd]; push_cast; ring
        rw [hn]
        have hg : ∀ i j, j < k → g i j = 0 := fun i j hj => hs _ _ (by unfold OnGrid; grind)
        exact ⟨raise_opM_neg hh hg, raise_opC_neg hh hg⟩
      · have hn : (dn : ℂ) / 2 = 1 / 2 := by rw [hd]; push_cast; ring
        rw [hn]
        exact ⟨raise_M_half _ _ _ _ _ _ hh, raise_C_half _ _ _ _ _ _ hh⟩
    · have t1 : 2 * (off S + k) - 1 ≠ 0 := by simpa [sub_eq_add_neg] using w (-1) (by omega)
      exact ⟨raise_opM _ _ _ _ _ _ _ t0 t1 t2, raise_opC _ _ _ _ _ _ _ t0 t1 t2⟩
  refine ⟨fun i k h1 => cut_off h1, fun i k hon => ?_, fun i k hon => ?_⟩
  · have := (hcut i k hon).1
    rw [ho, hJ] at this ⊢
    rw [this, (hcomm i k hon).1, (hop i k hon).1, cut_on hon]
  · have := (hcut i k hon).2
    rw [ho, hJ] at this ⊢
    rw [this, (hcomm i k hon).2, (hop i k hon).2, cut_on hon]

end TwoReflections.Left
