/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the abstract estimate of a triangular block with
two chains. Sequences on `ℤ` with step `2` and finite support.
-/
import Mathlib

namespace VolumeGap

open Finset

/-- The sequence vanishes outside the inner part of the window. -/
def InWin (K : ℤ) (f : ℤ → ℝ) : Prop := ∀ B, f B ≠ 0 → -K + 2 ≤ B ∧ B ≤ K - 2

lemma sum_shift {K : ℤ} {f : ℤ → ℝ} (hf : InWin K f) :
    ∑ B ∈ Icc (-K) K, f (B + 2) = ∑ B ∈ Icc (-K) K, f B := by
  have h1 : ∑ B ∈ Icc (-K) K, f (B + 2) = ∑ B ∈ Icc (-K + 2) (K + 2), f B := by
    rw [← Finset.map_add_right_Icc, Finset.sum_map]; rfl
  rw [h1]
  have h2 : ∑ B ∈ Icc (-K + 2) (K - 2), f B = ∑ B ∈ Icc (-K + 2) (K + 2), f B :=
    sum_subset (Icc_subset_Icc le_rfl (by omega)) fun B _ hB => by
      by_contra h; exact hB (mem_Icc.2 (hf B h))
  have h3 : ∑ B ∈ Icc (-K + 2) (K - 2), f B = ∑ B ∈ Icc (-K) K, f B :=
    sum_subset (Icc_subset_Icc (by omega) (by omega)) fun B _ hB => by
      by_contra h; exact hB (mem_Icc.2 (hf B h))
  rw [← h2, h3]

lemma InWin.mono {K : ℤ} {f g : ℤ → ℝ} (hf : InWin K f) (h : ∀ B, f B = 0 → g B = 0) : InWin K g :=
  fun B hB => hf B fun h0 => hB (h B h0)

/-- The weights of a chain: `u` is the gain at the upper column of a row, `w` the cost at the lower one. -/
structure ChainWeights (C : ℤ → Prop) (q p u w : ℤ → ℝ) : Prop where
  link : ∀ B, C (B + 2) → (0 < q B ^ 2 + w B ∧ u (B + 2) * (q B ^ 2 + w B) ≤ w B * p B ^ 2) ∨
    (¬C B ∧ u (B + 2) ≤ p B ^ 2)
  top : ∀ B, C B → ¬C (B + 2) → 0 ≤ q B ^ 2 + w B

theorem chain_bound {C : ℤ → Prop} {q p u w a : ℤ → ℝ} (H : ChainWeights C q p u w) {K : ℤ}
    (ha : InWin K a) (hC : ∀ B, ¬C B → a B = 0) :
    ∑ B ∈ Icc (-K) K, (u B - w B) * a B ^ 2 ≤ ∑ B ∈ Icc (-K) K, (q B * a B + p B * a (B + 2)) ^ 2 := by
  have h1 : ∀ B, u (B + 2) * a (B + 2) ^ 2 - w B * a B ^ 2 ≤ (q B * a B + p B * a (B + 2)) ^ 2 := by
    intro B
    by_cases hB2 : C (B + 2)
    · rcases H.link B hB2 with ⟨h0, h⟩ | ⟨h0, h⟩
      · refine le_of_mul_le_mul_left ?_ h0
        have := mul_le_mul_of_nonneg_right h (sq_nonneg (a (B + 2)))
        nlinarith [sq_nonneg ((q B ^ 2 + w B) * a B + q B * p B * a (B + 2))]
      · rw [hC B h0]
        nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (a (B + 2)))]
    · rw [hC _ hB2]
      by_cases hB : C B
      · nlinarith [mul_nonneg (H.top B hB hB2) (sq_nonneg (a B))]
      · rw [hC _ hB]; norm_num
  have h2 := sum_le_sum fun B (_ : B ∈ Icc (-K) K) => h1 B
  rw [sum_sub_distrib] at h2
  rw [sum_shift (f := fun B => u B * a B ^ 2) (ha.mono fun B h => by simp [h])] at h2
  simp only [sub_mul, sum_sub_distrib]
  exact h2

/-- The block of two chains: the first rows touch only `a`, the second ones `a` by `n₁`, `n₂` and `x` by `q'`, `p'`. The
square of the coupling is `ρ` times the square of the first rows plus the diagonal `Λ`. -/
theorem block_bound {C D : ℤ → Prop} {q p q' p' n₁ n₂ u w u' w' a x Λ : ℤ → ℝ} {ρ ε lam : ℝ} {K : ℤ}
    (H : ChainWeights C q p u w) (H' : ChainWeights D q' p' u' w') (ha : InWin K a) (hx : InWin K x)
    (hC : ∀ B, ¬C B → a B = 0) (hD : ∀ B, ¬D B → x B = 0) (hε : 0 < ε) (hρ : 0 ≤ 1 - ε * ρ)
    (hcross : ∀ B, C B → C (B + 2) → n₁ (B + 2) * n₂ (B + 2) = ρ * (q B * p B))
    (hdiag : ∀ B, C B → n₁ (B + 2) ^ 2 + n₂ B ^ 2 ≤ ρ * (q B ^ 2 + p (B - 2) ^ 2) + Λ B)
    (hV : ∀ B, C B → lam ≤ (1 - ε * ρ) * (u B - w B) - ε * Λ B)
    (hV' : ∀ B, D B → lam * (1 + ε) ≤ ε * (u' B - w' B)) :
    lam * (∑ B ∈ Icc (-K) K, a B ^ 2 + ∑ B ∈ Icc (-K) K, x B ^ 2) ≤
      ∑ B ∈ Icc (-K) K, (q B * a B + p B * a (B + 2)) ^ 2 +
        ∑ B ∈ Icc (-K) K, (n₁ B * a (B - 2) + n₂ B * a B + (q' B * x B + p' B * x (B + 2))) ^ 2 := by
  have e1 := chain_bound H ha hC
  have e2 := chain_bound H' hx hD
  -- the square of the coupling
  have e3 : ∑ B ∈ Icc (-K) K, (n₁ B * a (B - 2) + n₂ B * a B) ^ 2 ≤
      ρ * ∑ B ∈ Icc (-K) K, (q B * a B + p B * a (B + 2)) ^ 2 + ∑ B ∈ Icc (-K) K, Λ B * a B ^ 2 := by
    have win : InWin K a := ha
    have s1 : ∑ B ∈ Icc (-K) K, (n₁ B * a (B - 2) + n₂ B * a B) ^ 2 =
        ∑ B ∈ Icc (-K) K, (n₁ (B + 2) ^ 2 + n₂ B ^ 2) * a B ^ 2 +
          ∑ B ∈ Icc (-K) K, 2 * (n₁ (B + 2) * n₂ (B + 2)) * (a B * a (B + 2)) := by
      have t1 : ∀ f : ℤ → ℝ, InWin K (fun B => f (B + 2)) → (∀ B, a B = 0 → f (B + 2) = 0) →
          ∑ B ∈ Icc (-K) K, f B = ∑ B ∈ Icc (-K) K, f (B + 2) := by
        intro f h1 h2
        have h3 : ∑ B ∈ Icc (-K) K, f B = ∑ B ∈ Icc (-K - 2) (K - 2), f (B + 2) := by
          have e : Icc (-K) K = (Icc (-K - 2) (K - 2)).map (addRightEmbedding (2 : ℤ)) := by
            rw [Finset.map_add_right_Icc]; congr 1 <;> ring
          rw [e, Finset.sum_map]; rfl
        rw [h3]
        have h4 : ∑ B ∈ Icc (-K) (K - 2), f (B + 2) = ∑ B ∈ Icc (-K - 2) (K - 2), f (B + 2) :=
          sum_subset (Icc_subset_Icc (by omega) le_rfl) fun B h5 h6 => by
            by_contra h; have := h1 B h; exact h6 (mem_Icc.2 ⟨by omega, (mem_Icc.1 h5).2⟩)
        have h5 : ∑ B ∈ Icc (-K) (K - 2), f (B + 2) = ∑ B ∈ Icc (-K) K, f (B + 2) :=
          sum_subset (Icc_subset_Icc le_rfl (by omega)) fun B h5 h6 => by
            by_contra h; have := h1 B h; exact h6 (mem_Icc.2 ⟨(mem_Icc.1 h5).1, this.2⟩)
        rw [← h4, h5]
      have a1 := t1 (fun B => n₁ B ^ 2 * a (B - 2) ^ 2)
        (win.mono fun B h => by simp [h]) (fun B h => by simp [h])
      have a2 := t1 (fun B => 2 * (n₁ B * n₂ B) * (a (B - 2) * a B))
        (win.mono fun B h => by simp [h]) (fun B h => by simp [h])
      simp only [add_sub_cancel_right] at a1 a2
      rw [← a2]
      simp only [add_mul, sum_add_distrib]
      rw [← a1, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun B _ => by ring
    have s2 : ∑ B ∈ Icc (-K) K, (q B * a B + p B * a (B + 2)) ^ 2 =
        ∑ B ∈ Icc (-K) K, (q B ^ 2 + p (B - 2) ^ 2) * a B ^ 2 +
          ∑ B ∈ Icc (-K) K, 2 * (q B * p B) * (a B * a (B + 2)) := by
      have a1 := sum_shift (K := K) (f := fun B => p (B - 2) ^ 2 * a B ^ 2) (win.mono fun B h => by simp [h])
      simp only [add_sub_cancel_right] at a1
      simp only [add_mul, sum_add_distrib]
      rw [← a1, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun B _ => by ring
    rw [s1, s2, mul_add, mul_sum, mul_sum]
    have s3 : ∑ B ∈ Icc (-K) K, 2 * (n₁ (B + 2) * n₂ (B + 2)) * (a B * a (B + 2)) =
        ∑ B ∈ Icc (-K) K, ρ * (2 * (q B * p B) * (a B * a (B + 2))) := sum_congr rfl fun B _ => by
      by_cases h1 : C B
      · by_cases h2 : C (B + 2)
        · rw [hcross B h1 h2]; ring
        · rw [hC _ h2]; ring
      · rw [hC _ h1]; ring
    have s4 : ∑ B ∈ Icc (-K) K, (n₁ (B + 2) ^ 2 + n₂ B ^ 2) * a B ^ 2 ≤
        ∑ B ∈ Icc (-K) K, ρ * ((q B ^ 2 + p (B - 2) ^ 2) * a B ^ 2) + ∑ B ∈ Icc (-K) K, Λ B * a B ^ 2 := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun B _ => ?_
      by_cases h1 : C B
      · have := mul_le_mul_of_nonneg_right (hdiag B h1) (sq_nonneg (a B))
        linarith
      · rw [hC _ h1]; norm_num
    rw [s3]; linarith
  -- the second rows
  have e4 : ∀ B, ε * (q' B * x B + p' B * x (B + 2)) ^ 2 - ε * (1 + ε) * (n₁ B * a (B - 2) + n₂ B * a B) ^ 2 ≤
      (1 + ε) * (n₁ B * a (B - 2) + n₂ B * a B + (q' B * x B + p' B * x (B + 2))) ^ 2 := fun B => by
    nlinarith [sq_nonneg ((1 + ε) * (n₁ B * a (B - 2) + n₂ B * a B) + (q' B * x B + p' B * x (B + 2)))]
  have e5 := sum_le_sum fun B (_ : B ∈ Icc (-K) K) => e4 B
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at e5
  have e6 : lam * ∑ B ∈ Icc (-K) K, a B ^ 2 ≤ (1 - ε * ρ) * ∑ B ∈ Icc (-K) K, (u B - w B) * a B ^ 2 -
      ε * ∑ B ∈ Icc (-K) K, Λ B * a B ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun B _ => ?_
    by_cases h1 : C B
    · have := mul_le_mul_of_nonneg_right (hV B h1) (sq_nonneg (a B))
      linarith
    · rw [hC _ h1]; norm_num
  have e7 : lam * (1 + ε) * ∑ B ∈ Icc (-K) K, x B ^ 2 ≤ ε * ∑ B ∈ Icc (-K) K, (u' B - w' B) * x B ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun B _ => ?_
    by_cases h1 : D B
    · have := mul_le_mul_of_nonneg_right (hV' B h1) (sq_nonneg (x B))
      linarith
    · rw [hD _ h1]; norm_num
  have e8 := mul_le_mul_of_nonneg_left e1 hρ
  have e9 := mul_le_mul_of_nonneg_left e2 hε.le
  have e10 := mul_le_mul_of_nonneg_left e3 hε.le
  set A2 := ∑ B ∈ Icc (-K) K, a B ^ 2
  set X2 := ∑ B ∈ Icc (-K) K, x B ^ 2
  set R1 := ∑ B ∈ Icc (-K) K, (q B * a B + p B * a (B + 2)) ^ 2
  set R2 := ∑ B ∈ Icc (-K) K, (n₁ B * a (B - 2) + n₂ B * a B + (q' B * x B + p' B * x (B + 2))) ^ 2
  set NN := ∑ B ∈ Icc (-K) K, (n₁ B * a (B - 2) + n₂ B * a B) ^ 2
  have hε1 : 0 < 1 + ε := by linarith
  refine le_of_mul_le_mul_left ?_ hε1
  have e11 : lam * A2 ≤ R1 - ε * NN := by linarith
  have e12 := mul_le_mul_of_nonneg_left e11 hε1.le
  linarith

end VolumeGap
