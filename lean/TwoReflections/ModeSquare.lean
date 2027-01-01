/-
"Two Reflections at Fixed Common Spin", the wave: the squares of the norms of the quasi-mode and of the explicit wave differ by `O(1)`.
-/
import TwoReflections.ModeNorm

namespace TwoReflections.Mode

open Finset Real VolumeGap PhaseRule

/-- Two sums over the rows. -/
lemma sum_rows (k : ℕ) : ∑ i ∈ range k, 1 / √((i : ℝ) + 2) ^ 3 ≤ 2 - 2 / √((k : ℝ) + 1) ∧ ∑ i ∈ range k, 1 / √((i : ℝ) + 2) ≤ 2 * √((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [sum_range_succ, sum_range_succ, show (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 by push_cast; ring]
    have hs : 0 < √((k : ℝ) + 1) := sqrt_pos.2 (by positivity)
    have ht : 0 < √((k : ℝ) + 2) := sqrt_pos.2 (by positivity)
    have hs2 : √((k : ℝ) + 1) ^ 2 = k + 1 := sq_sqrt (by positivity)
    have ht2 : √((k : ℝ) + 2) ^ 2 = k + 2 := sq_sqrt (by positivity)
    have hst : √((k : ℝ) + 1) ≤ √((k : ℝ) + 2) := sqrt_le_sqrt (by linarith)
    generalize √((k : ℝ) + 1) = s at *
    generalize √((k : ℝ) + 2) = t at *
    have e : (t - s) * (t + s) = 1 := by linear_combination ht2 - hs2
    constructor
    · have : 1 / t ^ 3 ≤ 2 / s - 2 / t := by
        have e2 : 2 / s - 2 / t = 2 * (t - s) / (s * t) := by field_simp
        rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : s * t ≤ t ^ 2 := by nlinarith
        have h4 : 1 ≤ 2 * (t - s) * t := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg t)]
      linarith
    · have : 1 / t ≤ 2 * (t - s) := by rw [div_le_iff₀ ht]; nlinarith
      linarith

section

variable {S a dn R x y z w : ℕ} {lam : ℤ} {g : Left.Fun}

/-- The square of the quasi-mode at a site. -/
theorem square_close (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M p F K B : ℝ} {b b' b'' : ℕ → ℝ → ℂ}
    (hp0 : 0 < p) (hM : 16 ≤ M) (hB : ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B) (E : Ends S a dn R lam p M F K g b b' b'')
    {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) :
    |‖mode S a dn R lam p M g b q‖ ^ 2 - ‖flat S R lam p M q‖ ^ 2| ≤ (F + K + B * 2) ^ 2 * (1 / √(row q) ^ 3 + 1 / (√(row q) * √M)) := by
  obtain ⟨-, hdS, -, -, -, -, -, hr⟩ := site_facts hS hq
  have hN0 : 0 < row q := by linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨h1, h2⟩ := amp_close hpar hS hp hp0 hM hB E hq
  have h3 := norm_midAmp (S := S) (R := R) (lam := lam) (n := dia S q) hp0 hM0 hN0 hB
  have e1 : ‖mode S a dn R lam p M g b q‖ ^ 2 = wt S (dia S q) (row q) ^ 2 * ‖modeAmp S a dn R lam p M g b (dia S q + 1) (row q)‖ ^ 2 := by
    unfold mode vec
    rw [norm_mul, norm_mul, norm_I_zpow, one_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _), mul_pow]
  have e2 : ‖flat S R lam p M q‖ ^ 2 = wt S (dia S q) (row q) ^ 2 * ‖midAmp S R lam p M (dia S q) (row q)‖ ^ 2 := by
    unfold flat
    rw [norm_mul, norm_mul, norm_I_zpow, one_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg _ _ _), mul_pow]
  rw [e1, e2, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h4 := wt_sq_le hdS hN0
  have hsN : 0 < √(row q) := sqrt_pos.2 hN0
  have hsM : 0 < √M := sqrt_pos.2 hM0
  have hNN : √(row q) ^ 2 = row q := sq_sqrt hN0.le
  rw [sqrt_div hN0.le] at h1
  generalize modeAmp S a dn R lam p M g b (dia S q + 1) (row q) = α at *
  generalize midAmp S R lam p M (dia S q) (row q) = μ at *
  have h5 := abs_norm_sub_norm_le α μ
  have h6 : |‖α‖ ^ 2 - ‖μ‖ ^ 2| ≤ (F + K + B * 2) * (1 / √(row q) + √(row q) / √M) * (F + K + B * 2) := by
    rw [show ‖α‖ ^ 2 - ‖μ‖ ^ 2 = (‖α‖ - ‖μ‖) * (‖α‖ + ‖μ‖) by ring, abs_mul, abs_of_nonneg (show 0 ≤ ‖α‖ + ‖μ‖ by positivity)]
    exact mul_le_mul (h5.trans h1) (add_le_add h2 h3) (by positivity) ((norm_nonneg _).trans h1)
  refine (mul_le_mul h4 h6 (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [← hNN, sqrt_sq hsN.le]
  field_simp

/-- **The norm of the quasi-mode.** -/
theorem mode_norm (hpar : dn % 2 = S % 2) (hS : 0 < S) (hp : HalfStrip.HasPattern a dn lam x y z w) {M D p F K B : ℝ} (P : Pat S lam x y z w M D) {b b' b'' : ℕ → ℝ → ℂ}
    (hp0 : 0 < p) (hM : 16 ≤ M) (hD : D ≤ M) (hB : ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B) (E : Ends S a dn R lam p M F K g b b' b'') :
    |∑ q : gridSite S x y z w, ‖mode S a dn R lam p M g b q‖ ^ 2 - ∑ q : gridSite S x y z w, ‖flat S R lam p M q‖ ^ 2| ≤
      (F + K + B * 2) ^ 2 * ((S + 1) * 32) := by
  have hM0 : 0 < M := by linarith
  have hsM : 0 < √M := sqrt_pos.2 hM0
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q _ => square_close hpar hS hp hp0 hM hB E q.2).trans ?_)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_coe_sort (gridSite S x y z w) fun q => 1 / √(row q) ^ 3 + 1 / (√(row q) * √M)]
  let G : ℤ → ℝ := fun r => 8 * (1 / √((r : ℝ) + 2) ^ 3) + 2 / √M * (1 / √((r : ℝ) + 2))
  have h1 : ∀ q ∈ gridSite S x y z w, 1 / √(row q) ^ 3 + 1 / (√(row q) * √M) ≤ G (q.1 + q.2) := fun q hq => by
    obtain ⟨-, -, p1, p2, -, -, -, hr⟩ := site_facts hS hq
    have hr0 : (0 : ℝ) ≤ ((q.1 + q.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ q.1 + q.2)
    have e : √(row q) = √(((q.1 + q.2 : ℤ) : ℝ) + 2) / 2 := by
      rw [show row q = (((q.1 + q.2 : ℤ) : ℝ) + 2) / 2 ^ 2 by unfold row; push_cast; ring, sqrt_div (by positivity), sqrt_sq (by norm_num)]
    have ht : 0 < √(((q.1 + q.2 : ℤ) : ℝ) + 2) := sqrt_pos.2 (by positivity)
    simp only [G]
    rw [e]
    generalize √(((q.1 + q.2 : ℤ) : ℝ) + 2) = t at *
    exact le_of_eq (by field_simp; ring)
  refine (sum_le_sum h1).trans ((sum_sites fun r => by positivity).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  have h2 : ∑ r ∈ Icc (0 : ℤ) (x + y + z + w), G r = ∑ i ∈ range (x + y + z + w + 1), G (i : ℤ) := by
    symm
    refine sum_bij (fun i _ => (i : ℤ)) (fun i hi => ?_) (fun i _ j _ h => by exact_mod_cast h) (fun r hr => ?_) fun _ _ => rfl
    · rw [mem_range] at hi; rw [mem_Icc]; omega
    · rw [mem_Icc] at hr; exact ⟨r.toNat, by rw [mem_range]; omega, by omega⟩
  rw [h2]
  simp only [G, sum_add_distrib, ← mul_sum, Int.cast_natCast]
  obtain ⟨s1, s2⟩ := sum_rows (x + y + z + w + 1)
  have h3 : √(((x + y + z + w + 1 : ℕ) : ℝ) + 1) ≤ 4 * √M := by
    rw [show 4 * √M = √(16 * M) by rw [sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    refine sqrt_le_sqrt ?_
    push_cast
    linarith [(abs_le.1 P.left).2, (abs_le.1 P.right).2]
  have h4 : 2 / √M * ∑ i ∈ range (x + y + z + w + 1), 1 / √((i : ℝ) + 2) ≤ 16 := by
    refine (mul_le_mul_of_nonneg_left (s2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))) (by positivity)).trans_eq ?_
    field_simp; norm_num
  have h5 : 0 ≤ 2 / √(((x + y + z + w + 1 : ℕ) : ℝ) + 1) := by positivity
  linarith

end

end TwoReflections.Mode
