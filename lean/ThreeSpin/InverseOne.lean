/-
Helper for Proposition 4.2 of "The Three-Spin Limit of the Five-Valent Volume Operator" (`m = 1`), with
the harmonic sums used for `m = 1, 2`.

* `hSum n = ∑_{j < n} 1/(j + 1)`, `hSum_le_log`;
* `odd_sum_le`: `|∑_{u ≠ v} 1/(2(u - v))| ≤ hSum b / 2`;
* `rayR_one_le`: `R ≤ π²/12 + hSum b / 8` for `m = 1`;
* `ray_one_sq`: `25/16 < μ²` for `m = 1`.
-/
import ThreeSpin.InverseInterp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

/-- The harmonic sum. -/
noncomputable def hSum (n : ℕ) : ℝ := ∑ j ∈ range n, 1 / ((j : ℝ) + 1)

lemma hSum_mono {n n' : ℕ} (h : n ≤ n') : hSum n ≤ hSum n' :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => by positivity

lemma hSum_nonneg (n : ℕ) : 0 ≤ hSum n := sum_nonneg fun _ _ => by positivity

lemma hSum_le_log (n : ℕ) : hSum n ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  unfold harmonic at h
  push_cast at h
  unfold hSum
  simpa using h

/-- Opposite distances cancel. -/
lemma odd_sum_le {b : ℕ} (k₀ : Fin (b + 1)) :
    |∑ k ∈ univ.erase k₀, 1 / (nd b k - nd b k₀)| ≤ hSum b / 2 := by
  rw [sum_univ_erase k₀ fun k => 1 / (nd b k - nd b k₀), sum_erase_sides k₀.2]
  have e1 : ∑ j ∈ range (k₀ : ℕ), 1 / (nd b ((k₀ : ℕ) - 1 - j) - nd b k₀) =
      -(1 / 2) * hSum k₀ := by
    unfold hSum
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [nd_sub, Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * ((k₀ : ℝ) - (1 + j) - k₀) = -(2 * (j + 1)) by ring]
    field_simp
  have e2 : ∑ j ∈ range (b + 1 - 1 - k₀), 1 / (nd b ((k₀ : ℕ) + 1 + j) - nd b k₀) =
      1 / 2 * hSum (b + 1 - 1 - k₀) := by
    unfold hSum
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [nd_sub]
    push_cast
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * ((k₀ : ℝ) + 1 + j - k₀) = 2 * (j + 1) by ring]
    field_simp
  rw [e1, e2, abs_le]
  have h1 := hSum_mono (show (k₀ : ℕ) ≤ b by omega)
  have h2 := hSum_mono (show b + 1 - 1 - (k₀ : ℕ) ≤ b by omega)
  have h3 := hSum_nonneg k₀
  have h4 := hSum_nonneg (b + 1 - 1 - k₀)
  constructor <;> linarith

lemma node_index {a b : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) {y : ℤ} (hy : y ∈ nodes a) :
    ∃ k₀ : Fin (b + 1), y = 2 * (k₀ : ℕ) - b ∧ |nd b k₀| ≤ b - 2 := by
  have h := mem_nodes.1 hy
  refine ⟨⟨((y + b) / 2).toNat, by omega⟩, by dsimp only; omega, ?_⟩
  rw [← nd_cast, show ((2 * ((((y + b) / 2).toNat : ℕ) : ℤ) - b : ℤ)) = y by omega, abs_le]
  have h1 : -(b : ℤ) + 2 ≤ y := by omega
  have h2 : y ≤ (b : ℤ) - 2 := by omega
  have h1' : -(b : ℝ) + 2 ≤ y := by exact_mod_cast h1
  have h2' : (y : ℝ) ≤ b - 2 := by exact_mod_cast h2
  constructor <;> linarith

theorem rayR_one_le {a b : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) {y : ℤ} (hy : y ∈ nodes a) :
    (rayR b 1 y : ℝ) ≤ Real.pi ^ 2 / 12 + hSum b / 8 := by
  obtain ⟨k₀, rfl, hk⟩ := node_index hab hpar hy
  rw [rayR_eq]
  have hw : ∀ x, wR b 1 x = ((b : ℝ) + 2) ^ 2 - x ^ 2 := fun x => by unfold wR; simp
  simp_rw [hw]
  set v := nd b k₀ with hv
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hW : 8 * (b : ℝ) ≤ (b + 2) ^ 2 - v ^ 2 := by
    have := sq_abs v; have := abs_nonneg v; nlinarith
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hWp : 0 < ((b : ℝ) + 2) ^ 2 - v ^ 2 := by linarith
  have h1 : ∑ k ∈ univ.erase k₀, (((b : ℝ) + 2) ^ 2 - nd b k ^ 2) /
      ((nd b k - v) ^ 2 * (((b : ℝ) + 2) ^ 2 - v ^ 2)) ≤
      ∑ k ∈ univ.erase k₀, (1 / (nd b k - v) ^ 2 +
        -(2 * v / (((b : ℝ) + 2) ^ 2 - v ^ 2)) * (1 / (nd b k - v))) := by
    refine sum_le_sum fun k hk => ?_
    have h4 := nd_sub_sq_ge (b := b) fun h' : (k : ℕ) = k₀ => (mem_erase.1 hk).1 (Fin.ext h')
    rw [← hv] at h4
    have hd : nd b k - v ≠ 0 := fun h => by rw [h] at h4; norm_num at h4
    have : (((b : ℝ) + 2) ^ 2 - nd b k ^ 2) / ((nd b k - v) ^ 2 * (((b : ℝ) + 2) ^ 2 - v ^ 2)) =
        1 / (nd b k - v) ^ 2 + -(2 * v / (((b : ℝ) + 2) ^ 2 - v ^ 2)) * (1 / (nd b k - v)) -
          1 / (((b : ℝ) + 2) ^ 2 - v ^ 2) := by
      have := hWp.ne'
      field_simp; ring
    rw [this]
    have : 0 < 1 / (((b : ℝ) + 2) ^ 2 - v ^ 2) := by positivity
    linarith
  refine h1.trans ?_
  rw [sum_add_distrib, ← mul_sum]
  refine add_le_add (sum_inv_sq_le k₀) ?_
  have h2 := odd_sum_le k₀
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_neg, abs_div, abs_of_pos hWp, abs_mul, abs_two]
  have h3 : 2 * |v| / (((b : ℝ) + 2) ^ 2 - v ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ hWp]; linarith
  calc _ ≤ 1 / 4 * (hSum b / 2) := by gcongr
    _ = _ := by ring

lemma pi_sq_lt : Real.pi ^ 2 < 9.87 := by
  have := Real.pi_lt_d6; have := Real.pi_pos; nlinarith

lemma sizeP_one : sizeP 1 = 4 / Real.pi := by
  unfold sizeP
  have := gam_zero_sq
  rw [Nat.cast_one, gam_one_eq]
  linear_combination 4 * this

/-- **Proposition 4.2.** -/
theorem ray_one_sq {a b : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * 1) a M)) μ) (h0 : μ ≠ 0) : 25 / 16 < μ ^ 2 := by
  have hpi := pi_sq_lt
  have hl2 := Real.log_two_lt_d9
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hlog64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  rcases le_or_gt (b : ℝ) 64 with hb | hb
  · have h1 : hSum b ≤ 5.16 := by
      have h2 := hSum_le_log b
      have h3 := Real.log_le_log (by linarith) hb
      linarith
    have := ray_row hab hpar (R := 3 / 2) (fun y hy => (rayR_one_le hab hpar hy).trans (by linarith))
      hμ h0
    push_cast at this
    linarith
  -- `b = 64 s⁸`
  set s : ℝ := (b / 64) ^ (1 / 8 : ℝ) with hs
  have hs8 : s ^ 8 = b / 64 := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow (by linarith) (by norm_num)
  have hlog : Real.log b ≤ Real.log 64 + 8 * (s - 1) := by
    have e : (b : ℝ) = 64 * s ^ 8 := by rw [hs8]; ring
    rw [e, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < s)
    push_cast; linarith
  have hR : ∀ y ∈ nodes a, (rayR b 1 y : ℝ) ≤ (1.23 * s) ^ 2 := fun y hy => by
    refine (rayR_one_le hab hpar hy).trans ?_
    have h2 := hSum_le_log b
    nlinarith
  obtain ⟨ξ, hξ, c, hc, hξ0⟩ := inv_ray_basis b 1
  obtain ⟨χ, hχ⟩ := spin_basis a
  have key := ray_interp hab hpar le_rfl hξ (fun k => (hξ0 k).1.ne') hχ (L := 1.23 * s)
    (by positivity) (fun ψ₀ _ => by
      obtain ⟨h, h1, h2⟩ := zeroRow hab hpar hc hξ0 hR (invHat ξ χ (rayZ' b 1 a ψ₀))
      refine ⟨h, fun j _ _ => ?_, by rwa [sqn_hat hξ hχ] at h2⟩
      rw [raySolve, solve_apply]
      exact sum_eq_zero fun l _ => by rw [h1 l, mul_zero]) hμ h0
  have hP : 2.62 ≤ sizeP 1 ^ 4 := by
    rw [sizeP_one, div_pow, le_div_iff₀ (by positivity)]
    have : Real.pi ^ 4 ≤ 9.87 ^ 2 := by
      rw [show Real.pi ^ 4 = (Real.pi ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hpi.le 2
    nlinarith
  have hB : bSq 1 = 81 / 32 := by unfold bSq; norm_num
  have hD : 64 * s ^ 8 ≤ Dlt b 1 := by rw [hs8]; unfold Dlt; push_cast; linarith
  have hcp := cp_lt
  have hcp0 := cp_pos
  have hs0 : 0 < s := by linarith
  have lo : 420 * s ^ 8 ≤ sizeP 1 ^ 4 * bSq 1 * Dlt b 1 := by
    rw [hB]
    calc 420 * s ^ 8 ≤ 2.62 * (81 / 32) * (64 * s ^ 8) := by nlinarith [pow_pos hs0 8]
      _ ≤ _ := by gcongr
  have up : ((1.23 * s) ^ 2 + 1 / 4) ^ 3 * (1.23 * s + cp) ^ 2 ≤ 27 * s ^ 8 := by
    have u1 : (1.23 * s) ^ 2 + 1 / 4 ≤ 1.77 * s ^ 2 := by nlinarith
    have u2 : 1.23 * s + cp ≤ 2.14 * s := by nlinarith
    calc _ ≤ (1.77 * s ^ 2) ^ 3 * (2.14 * s) ^ 2 := by gcongr
      _ = (1.77 ^ 3 * 2.14 ^ 2) * s ^ 8 := by ring
      _ ≤ _ := by gcongr; norm_num
  by_contra hcon
  have h8 : μ ^ 8 ≤ (25 / 16) ^ 4 := by
    rw [show μ ^ 8 = (μ ^ 2) ^ 4 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (not_lt.1 hcon) 4
  have : 420 * s ^ 8 ≤ 27 * s ^ 8 * (25 / 16) ^ 4 :=
    lo.trans (key.trans (mul_le_mul up h8 (by positivity) (by positivity)))
  nlinarith [pow_pos hs0 8]

end ThreeSpin
