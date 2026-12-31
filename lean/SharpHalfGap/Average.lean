/-
"The Sharp Five-Valent Gap at Common Spin One Half", equation (convex): averages of a convex
function over centred grids of spacing one increase with the number of points.
-/
import Mathlib.Analysis.Convex.Mul
import SharpHalfGap.Kernel

namespace SharpHalfGap

open Finset

/-- `g(t) = 1 / (t (M + 1 + t))`. -/
noncomputable def gg (M : ℕ) (t : ℝ) : ℝ := 1 / (t * (M + 1 + t))

lemma gg_convex (M : ℕ) : ConvexOn ℝ (Set.Ioi 0) (gg M) := by
  have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun t : ℝ => t⁻¹ := by
    simpa using convexOn_zpow (𝕜 := ℝ) (-1)
  have h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) fun t : ℝ => ((M : ℝ) + 1 + t)⁻¹ := by
    refine (h1.translate_right ((M : ℝ) + 1)).subset (fun t ht => ?_) (convex_Ioi 0)
    have ht' : (0 : ℝ) < t := ht
    show (0 : ℝ) < (M : ℝ) + 1 + t
    positivity
  have h3 := h1.mul h2 (fun t ht => (inv_pos.2 ht).le)
    (fun t ht => by have ht' : (0 : ℝ) < t := ht; positivity) (by
      intro s hs t ht hst
      have hs' : (0 : ℝ) < s := hs
      have ht' : (0 : ℝ) < t := ht
      have : t < s := by
        by_contra hcon
        exact absurd hst (not_lt.2 (inv_anti₀ (by positivity) (by linarith)))
      exact inv_anti₀ ht' this.le)
  refine h3.congr fun t _ => ?_
  simp [gg, mul_comm]

/-- One more point: extend each end by half a step. -/
lemma avg_step {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ioi 0) g) {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) * ∑ k ∈ range n, g (p + 1 / 2 + k) ≤ n * ∑ k ∈ range (n + 1), g (p + k) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set T := ∑ k ∈ range (n + 1), g (p + k) with hT
  have hmid : 2 * ∑ k ∈ range n, g (p + 1 / 2 + k) ≤ 2 * T - (g p + g (p + n)) := by
    have e1 : T = ∑ k ∈ range n, g (p + k) + g (p + n) := sum_range_succ _ _
    have e2 : T = ∑ k ∈ range n, g (p + (k + 1 : ℕ)) + g p := by
      rw [hT, sum_range_succ']; simp
    have : 2 * ∑ k ∈ range n, g (p + 1 / 2 + k) ≤
        ∑ k ∈ range n, g (p + k) + ∑ k ∈ range n, g (p + (k + 1 : ℕ)) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      have h := hg.2 (x := p + k) (y := p + (k + 1 : ℕ))
        (show (0 : ℝ) < _ by positivity) (show (0 : ℝ) < _ by positivity)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at h
      rw [show 1 / 2 * (p + (k : ℝ)) + 1 / 2 * (p + ((k + 1 : ℕ) : ℝ)) = p + 1 / 2 + k by
        push_cast; ring] at h
      linarith
    linarith
  have hchord : T ≤ (n + 1) / 2 * (g p + g (p + n)) := by
    have hk : ∀ k ∈ range (n + 1), g (p + k) ≤ g p + k * ((g (p + n) - g p) / n) := by
      intro k hk
      have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have h := hg.2 (x := p) (y := p + n) hp (show (0 : ℝ) < _ by positivity)
        (show (0 : ℝ) ≤ 1 - k / n by rw [sub_nonneg, div_le_one hn0]; exact hk')
        (show (0 : ℝ) ≤ k / n by positivity) (by ring)
      simp only [smul_eq_mul] at h
      rw [show (1 - (k : ℝ) / n) * p + k / n * (p + n) = p + k by field_simp; ring] at h
      refine h.trans (le_of_eq ?_)
      field_simp
      ring
    have hs : ∑ k ∈ range (n + 1), (k : ℝ) = (n + 1) * n / 2 := by
      have := Finset.sum_range_id_mul_two (n + 1)
      have := congrArg (Nat.cast (R := ℝ)) this
      push_cast at this
      linarith
    refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← sum_mul, hs, sum_const, card_range, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  nlinarith

/-- **The averages increase**: `m` more points about the same midpoint. -/
lemma avg_le {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Ioi 0) g) {p : ℝ} (hp : 0 < p) (m : ℕ) :
    ∀ n : ℕ, 1 ≤ n → ((n : ℝ) + m) * ∑ k ∈ range n, g (p + m / 2 + k) ≤
      n * ∑ k ∈ range (n + m), g (p + k) := by
  induction m with
  | zero => intro n _; simp
  | succ m ih =>
    intro n hn
    have h1 := avg_step hg (show 0 < p + (m : ℝ) / 2 by positivity) hn
    have h2 := ih (n + 1) (by omega)
    rw [show n + 1 + m = n + (m + 1) by ring] at h2
    have e : ∀ k : ℕ, p + ((m + 1 : ℕ) : ℝ) / 2 + k = p + (m : ℝ) / 2 + 1 / 2 + k := fun k => by
      push_cast; ring
    simp only [e]
    push_cast at h2 ⊢
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
    have a1 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (n : ℝ) + 1 + m by positivity)
    have a2 := mul_le_mul_of_nonneg_left h2 hn0.le
    nlinarith

end SharpHalfGap
