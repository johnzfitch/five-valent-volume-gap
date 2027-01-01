/-
"Two Reflections at Fixed Common Spin", the low levels, part 18: a vector `F` with `A² F = σ² F` is almost orthogonal to a quasi-mode at another place, and the pairing
with the explicit wave in the coordinates.
-/
import TwoReflections.LowSites
import TwoReflections.LowWave

namespace TwoReflections.Low

open Finset Real VolumeGap Mode

lemma cs_mixed {ι : Type*} [Fintype ι] (f : ι → ℝ) (v : ι → ℂ) : ‖∑ i, (f i : ℂ) * v i‖ ≤ √(∑ i, f i ^ 2) * √(∑ i, ‖v i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  have h := sum_mul_le_sqrt_mul_sqrt univ (fun i => |f i|) fun i => ‖v i‖
  simp only [sq_abs] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- **Two different places.** -/
lemma orth_place {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, A i j = A j i) {f : ι → ℝ} {W : ι → ℂ} {σ μ r : ℝ} (hσ : 0 ≤ σ) (hμ : 0 < μ)
    (hf : ∀ i, ∑ j, A i j * ∑ k, A j k * f k = σ ^ 2 * f i) (hW : ∑ i, ‖∑ j, (A i j : ℂ) * W j - μ * W i‖ ^ 2 ≤ r ^ 2) (hr : 0 ≤ r) :
    |σ - μ| * ‖∑ i, (f i : ℂ) * W i‖ ≤ √(∑ i, f i ^ 2) * r := by
  set v : ι → ℂ := fun i => ∑ j, (A i j : ℂ) * W j - μ * W i with hv
  set Af : ι → ℝ := fun i => ∑ j, A i j * f j with hAf
  have sw : ∀ (g : ι → ℝ) (V : ι → ℂ), ∑ i, (g i : ℂ) * ∑ j, (A i j : ℂ) * V j = ∑ i, ((∑ j, A i j * g j : ℝ) : ℂ) * V i := fun g V => by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    push_cast
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by rw [hA i j]; ring
  have h1 : ∑ i, ((σ ^ 2 * f i : ℝ) : ℂ) * W i = ∑ i, (Af i : ℂ) * v i + μ * ∑ i, (f i : ℂ) * v i + μ ^ 2 * ∑ i, (f i : ℂ) * W i := by
    have e1 : ∀ g : ι → ℝ, ∑ i, (g i : ℂ) * v i = ∑ i, ((∑ j, A i j * g j : ℝ) : ℂ) * W i - μ * ∑ i, (g i : ℂ) * W i := fun g => by
      rw [← sw g W, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by rw [hv]; ring
    rw [e1 Af, e1 f]
    have e2 : ∀ i, ∑ j, A i j * Af j = σ ^ 2 * f i := hf
    simp only [e2]
    ring
  have h2 : (((σ - μ) * (σ + μ) : ℝ) : ℂ) * ∑ i, (f i : ℂ) * W i = ∑ i, (Af i : ℂ) * v i + μ * ∑ i, (f i : ℂ) * v i := by
    have e3 : ∑ i, ((σ ^ 2 * f i : ℝ) : ℂ) * W i = (σ : ℂ) ^ 2 * ∑ i, (f i : ℂ) * W i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by push_cast; ring
    rw [e3] at h1
    push_cast
    linear_combination h1
  have h3 : ∑ i, Af i ^ 2 = σ ^ 2 * ∑ i, f i ^ 2 := by
    have : ∑ i, Af i * Af i = ∑ i, f i * ∑ j, A i j * Af j := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [hAf]; simp only; rw [sum_mul]
      exact sum_congr rfl fun i _ => by rw [hA i j]; ring
    simp only [sq (Af _)]
    rw [this, mul_sum]
    exact sum_congr rfl fun i _ => by rw [show ∑ j, A i j * Af j = σ ^ 2 * f i from hf i]; ring
  have hv2 : √(∑ i, ‖v i‖ ^ 2) ≤ r := sqrt_le_iff.2 ⟨hr, hW⟩
  have h4 : ‖∑ i, (Af i : ℂ) * v i‖ ≤ σ * √(∑ i, f i ^ 2) * r := by
    refine (cs_mixed _ _).trans ?_
    rw [h3, sqrt_mul (sq_nonneg σ), sqrt_sq hσ]
    exact mul_le_mul_of_nonneg_left hv2 (by positivity)
  have h5 : ‖∑ i, (f i : ℂ) * v i‖ ≤ √(∑ i, f i ^ 2) * r := (cs_mixed _ _).trans (mul_le_mul_of_nonneg_left hv2 (sqrt_nonneg _))
  have h6 := congrArg norm h2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < σ + μ by linarith)] at h6
  have h7 : ‖∑ i, (Af i : ℂ) * v i + μ * ∑ i, (f i : ℂ) * v i‖ ≤ (σ + μ) * (√(∑ i, f i ^ 2) * r) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ]
    linarith [mul_le_mul_of_nonneg_left h5 hμ.le]
  rw [← h6] at h7
  exact le_of_mul_le_mul_left (by linarith) (show 0 < σ + μ by linarith)

variable {S m dn x y z w : ℕ} {lam : ℤ} {M : ℝ}

/-- **The pairing with the explicit wave.** -/
theorem pair_flat (hS : 0 < S) (hp : HalfStrip.HasPattern m dn lam x y z w) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {Z : ℕ} (hZ : ∀ n ≤ S, ∀ k, Z ≤ k → amp S F n k = 0)
    (hM : 0 < M) (R : ℕ) (p : ℝ) : ∑ q : gridSite S x y z w, (F q : ℂ) * flat S R lam p M q = Complex.I * ∑ n ∈ range (S + 1), ∑ k ∈ range Z,
      ((amp S F n k * (Left.profile S R n / S.choose n) / rk S k : ℝ) : ℂ) * shp (Right.reflRight S lam R p) (p * (log (rk S k) - log M)) := by
  have hz : ∀ n ≤ S, ∀ k, F (srcSite S n k) = 0 ↔ amp S F n k = 0 := fun n hn k => by
    have h1 : 0 < √(rk S k) := sqrt_pos.2 (rk_pos _ _)
    have h2 : 0 < √(S.choose n : ℝ) := sqrt_pos.2 (by exact_mod_cast Nat.choose_pos hn)
    unfold amp
    simp [h1.ne', h2.ne']
  rw [sum_src (H := fun q => (F q : ℂ) * flat S R lam p M q) hS (fun q hq => by rw [hF q hq]; simp) (Z := Z) fun n hn k hk => by
    rw [(hz n hn k).2 (hZ n hn k hk)]; simp, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn' := Nat.lt_succ_iff.1 (mem_range.1 hn)
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h0 := amp_even hp hF h k
    rw [(hz n hn' k).2 h0, h0]; simp
  have hr := rk_pos S k
  have h1 : 0 < √(rk S k) := sqrt_pos.2 hr
  have h2 : 0 < √(S.choose n : ℝ) := sqrt_pos.2 (by exact_mod_cast Nat.choose_pos hn')
  have e : ((srcSite S n k).1 + (srcSite S n k).2 - S) / 2 = 2 * (k : ℤ) + 1 := by unfold srcSite; dsimp only; omega
  have h3 : Complex.I ^ (2 * (k : ℤ) + 1) = (-1) ^ k * Complex.I := by
    rw [show 2 * (k : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_succ, pow_mul, Complex.I_sq]
  have h4 : (-1) ^ k * F (srcSite S n k) * wt S n (rk S k) = amp S F n k / (S.choose n * rk S k) := by
    unfold wt amp
    have s1 := mul_self_sqrt hr.le
    have s2 := mul_self_sqrt (show (0 : ℝ) ≤ S.choose n by positivity)
    rw [← s1, ← s2, sqrt_mul_self h1.le, sqrt_mul_self h2.le]
    field_simp
  have h6 := congrArg (fun r : ℝ => (r : ℂ)) h4
  push_cast at h6
  unfold flat
  rw [dia_src, row_src, e, h3, midAmp_eq S R lam p hM hr h]
  push_cast
  generalize shp (Right.reflRight S lam R p) (p * (log (rk S k) - log M)) = c
  linear_combination (Complex.I * Left.profile S R n * c) * h6

end TwoReflections.Low
