/-
"Two Reflections at Fixed Common Spin", the quasi-mode of a record: the vector with its residual, and the level next to the prediction.
-/
import TwoReflections.ModeLower
import TwoReflections.ModeRoot
import TwoReflections.ModeSpec
import TwoReflections.ModeCap
import HalfStrip.OperatorScale

namespace TwoReflections.Mode

open Filter Topology Finset Real VolumeGap PhaseRule HalfStrip

/-- The pattern gives the data of the grid. -/
lemma pat_of_pattern {S m dn x y z w : ℕ} {lam : ℤ} (hp : HasPattern m dn lam x y z w) :
    Pat S lam x y z w ((secondSmallest x y z w + 1 : ℕ) : ℝ) (S + 2 * m + 2 * dn + |(lam : ℝ)| + 1) := by
  obtain ⟨p1, p2, p3⟩ := hp
  have q1 := congrArg (fun r : ℤ => (r : ℝ)) p1
  have q2 := congrArg (fun r : ℤ => (r : ℝ)) p2
  have q3 := congrArg (fun r : ℤ => (r : ℝ)) p3
  push_cast at q1 q2 q3
  have a1 := abs_le.1 q1.le
  have a2 := abs_le.1 q2.le
  have a3 := abs_nonneg (lam : ℝ)
  have a4 := neg_abs_le (lam : ℝ)
  have a5 := le_abs_self (lam : ℝ)
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hs := Op.secondSmallest_mem x y z w
  refine ⟨by linarith, ?_, ?_, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, by linarith, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩ <;>
  · push_cast
    rcases hs with h | h | h | h <;> rw [h] <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The quasi-mode of a record**, an explicit vector with a small residual. -/
theorem quasi_mode_vector {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn)
    {q : ℕ × ℕ} (hq : IsFixedRecord S q) : ∃ C F K : ℝ, 0 ≤ C ∧ ∃ B₀ : ℕ, ∀ x y z w : ℕ, HasPattern m dn lam x y z w → B₀ ≤ secondSmallest x y z w →
      ∀ M : ℕ, M = secondSmallest x y z w + 1 → ∃ p ∈ Set.Ioo (0 : ℝ) 1, 3 / 10 ≤ p * Real.log M ∧
        p * Real.log M - 2 * gammaPhase (S / 2) p + phase (triple m dn lam) (q.1 / 2) p = π * (q.2 + 1 - delta m dn lam q.1 / 2) ∧
        ∃ g b b' b'', Ends S m dn q.1 lam p M F K g b b' b'' ∧ 1 / 300 ≤ ∑ s : gridSite S x y z w, ‖mode S m dn q.1 lam p M g b s‖ ^ 2 ∧
          ∑ s : gridSite S x y z w, ‖∑ s' : gridSite S x y z w, (gridMatrix 2 2 S x y z w s s' : ℂ) * mode S m dn q.1 lam p M g b s' -
            ((2 * M * (q.1 * p) : ℝ) : ℂ) * mode S m dn q.1 lam p M g b s‖ ^ 2 ≤ (2 * M) ^ 2 * (C * (1 / √M)) := by
  obtain ⟨hR0, hRS, hR⟩ := hq
  obtain ⟨F, hF, hL⟩ := left_data (a := m) hn hR0 hRS hR
  obtain ⟨K, hK⟩ := ModeCap.right_full (S := S) (lam := lam) (R := q.1) (by omega) hR0 hRS hR
  set D : ℝ := S + 2 * m + 2 * dn + |(lam : ℝ)| + 1 with hD
  have hsq : Tendsto (fun M : ℕ => √(M : ℝ)) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨B₀, hB⟩ := eventually_atTop.1 (((blocks S m dn lam q (m + dn + S + 2) D K).and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (160 * D ^ 2))).and
    (hsq.eventually_ge_atTop (8 * D + 2 * (m + dn + S + 3))))
  refine ⟨|resC S D F K| * ((S + 1) * (13 + 32 * zz)), F, K, mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (by linarith [zz_nonneg])), B₀, fun x y z w hp hs M hM => ?_⟩
  have P := pat_of_pattern (S := S) hp
  rw [← hM, ← hD] at P
  obtain ⟨⟨⟨p, hp0, he, A₁, A₂, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩, hM1⟩, hM2⟩ := hB M (by omega)
  have hp1 : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hp0.1, hp0.2.le⟩
  obtain ⟨g, g1, g2⟩ := hL p hp1
  obtain ⟨b, b', b'', b1, b2⟩ := hK p hp1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have E : Ends S m dn q.1 lam p M F K g b b' b'' :=
    ⟨hF, b1, b2, g1, fun i k h => (g2 i k h).1, fun i k h => (g2 i k h).2.2, fun i k h => (g2 i k h).2.1, by
      have := rule_of_prediction hn hpar hmn hR0 hR hp0.1 hM0 he
      push_cast at this ⊢; exact this⟩
  refine ⟨p, hp0, ?_, he, g, b, b', b'', E, mode_lower hn hp P E c1 c2 c3 c4 c5 c6 c7 c8 c9, (total_residual hn hS hRS hp P hp1 hM1 hM2 E).trans ?_⟩
  · have d1 : (1 : ℝ) ≤ A₁ := by exact_mod_cast (by omega : 1 ≤ A₁)
    have d2 : (1 : ℝ) ≤ A₂ := by exact_mod_cast (by omega : 1 ≤ A₂)
    have d3 := P.one
    have d4 := (c9 A₁ A₂ le_rfl (by linarith) le_rfl (by linarith)).1
    have d5 : Real.log (A₂ / A₁) ≤ Real.log M := Real.log_le_log (by positivity) ((div_le_self (by linarith) d1).trans (by linarith))
    have d6 := mul_le_mul_of_nonneg_left d5 hp0.1.le
    linarith [Real.pi_gt_three]
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) ?_) (by positivity)) (by positivity)
    exact mul_nonneg (by positivity) (by linarith [zz_nonneg])

/-- **The level of a record**: some level is within `O(M^{-1/4})` of the prediction. -/
theorem quasi_mode {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn)
    {q : ℕ × ℕ} (hq : IsFixedRecord S q) : ∃ C : ℝ, ∃ B₀ : ℕ, ∀ x y z w : ℕ, HasPattern m dn lam x y z w → B₀ ≤ secondSmallest x y z w →
      ∃ i v, IsPrediction S m dn lam ((secondSmallest x y z w : ℝ) + 1) q v ∧
        |level (gridMatrix 2 2 S x y z w) i / (2 * ((secondSmallest x y z w : ℝ) + 1)) - v| ≤ C * ((secondSmallest x y z w : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, F, K, hC, B₀, hB⟩ := quasi_mode_vector hS hn hpar hmn hq
  have ho : ∀ᶠ M : ℕ in atTop, √(300 * C) * Real.log M ≤ 1 / 10 * (M : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := ((isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).def
      (show (0 : ℝ) < 1 / 10 / (√(300 * C) + 1) by positivity)
    filter_upwards [h1, eventually_ge_atTop 1] with M h2 h3
    have h4 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
    simp only [Function.comp, Real.norm_eq_abs, abs_of_nonneg h4, abs_of_nonneg (show 0 ≤ (M : ℝ) ^ (1 / 4 : ℝ) by positivity)] at h2
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ √(300 * C) + 1 by positivity)
    have h6 : (√(300 * C) + 1) * (1 / 10 / (√(300 * C) + 1) * (M : ℝ) ^ (1 / 4 : ℝ)) = 1 / 10 * (M : ℝ) ^ (1 / 4 : ℝ) := by field_simp
    linarith
  obtain ⟨B₁, hB₁⟩ := eventually_atTop.1 ho
  refine ⟨√(300 * C), max B₀ B₁, fun x y z w hp hs => ?_⟩
  obtain ⟨p, hp0, hpL, he, g, b, b', b'', -, h1, h2⟩ := hB x y z w hp ((le_max_left _ _).trans hs) _ rfl
  have h3 := hB₁ (secondSmallest x y z w + 1) (by have := (le_max_right B₀ B₁).trans hs; omega)
  have hcast : ((secondSmallest x y z w + 1 : ℕ) : ℝ) = (secondSmallest x y z w : ℝ) + 1 := by push_cast; ring
  rw [hcast] at he h2 h3 hpL h1
  have hM : (0 : ℝ) < (secondSmallest x y z w : ℝ) + 1 := by positivity
  generalize (secondSmallest x y z w : ℝ) + 1 = M at *
  have hM4 : M ^ (-(1 / 4 : ℝ)) * M ^ (1 / 4 : ℝ) = 1 := by rw [← rpow_add hM]; norm_num
  have hM5 : (M ^ (-(1 / 4 : ℝ))) ^ 2 = 1 / √M := by
    rw [← rpow_natCast, ← rpow_mul hM.le, sqrt_eq_rpow, one_div (M ^ _), ← rpow_neg hM.le]; norm_num
  have hx : 0 < M ^ (-(1 / 4 : ℝ)) := by positivity
  have hx' : 0 < M ^ (1 / 4 : ℝ) := by positivity
  set W : gridSite S x y z w → ℂ := fun s => mode S m dn q.1 lam p M g b s with hW
  have hW0 : W ≠ 0 := fun h => by
    have : ∑ s : gridSite S x y z w, ‖W s‖ ^ 2 = 0 := by rw [h]; simp
    rw [hW] at this; linarith
  obtain ⟨i, hi⟩ := exists_eigenvalue (gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := x) (a₃ := y) (a₄ := z) (a₅ := w)) hW0 (t := 2 * M * (q.1 * p))
    (ε := 2 * M * (√(300 * C) * M ^ (-(1 / 4 : ℝ)))) (by positivity) (h2.trans (by
      have h4 : (2 * M * (√(300 * C) * M ^ (-(1 / 4 : ℝ)))) ^ 2 = (2 * M) ^ 2 * (300 * C * (1 / √M)) := by
        rw [mul_pow, mul_pow (√_), sq_sqrt (by positivity), hM5]
      rw [h4]
      have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * M) ^ 2 * (300 * C * (1 / √M)) by positivity)
      linarith))
  have hR1 : (1 : ℝ) ≤ q.1 := by exact_mod_cast hq.1
  have hlow : √(300 * C) * M ^ (-(1 / 4 : ℝ)) < q.1 * p := by
    have hlog : 0 < Real.log M := by by_contra! h; nlinarith [hp0.1]
    have h4 : √(300 * C) * M ^ (-(1 / 4 : ℝ)) * Real.log M ≤ 1 / 10 := by
      calc _ = M ^ (-(1 / 4 : ℝ)) * (√(300 * C) * Real.log M) := by ring
        _ ≤ M ^ (-(1 / 4 : ℝ)) * (1 / 10 * M ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h3 hx.le
        _ = 1 / 10 * (M ^ (-(1 / 4 : ℝ)) * M ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [hM4, mul_one]
    have h5 : √(300 * C) * M ^ (-(1 / 4 : ℝ)) < p := lt_of_mul_lt_mul_right (h4.trans_lt (by linarith)) hlog.le
    nlinarith [hp0.1]
  have hpos : 0 < (gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := x) (a₃ := y) (a₄ := z) (a₅ := w)).eigenvalues i := by
    have h4 := (abs_le.1 hi).1
    have h5 := mul_lt_mul_of_pos_left hlow (show 0 < 2 * M by positivity)
    linarith
  obtain ⟨k, hk⟩ := exists_level _ i hpos
  refine ⟨k, q.1 * p, ⟨p, hp0, rfl, he⟩, ?_⟩
  rw [hk]
  have h6 : ∀ e : ℝ, e / (2 * M) - q.1 * p = (e - 2 * M * (q.1 * p)) / (2 * M) := fun e => by field_simp
  rw [h6, abs_div, abs_of_pos (show 0 < 2 * M by positivity), div_le_iff₀ (by positivity)]
  linarith

end TwoReflections.Mode
