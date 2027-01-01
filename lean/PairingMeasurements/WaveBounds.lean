/-
Uniform bounds for the ground state, the phase and the modulus of the waves. The constants depend only on `α`, `β`, `C - A` and the bound for `y`.
-/
import PairingMeasurements.WavePolar

namespace PairingMeasurements.Wave

open Finset Radial SectorRow Box

/-- A sequence with the increments `θ / (j + 1) + O(1 / (j + 1)²)`. -/
lemma incr {X : ℕ → ℝ} {θ K : ℝ} {m n : ℕ} (hmn : m ≤ n) (h : ∀ j, m ≤ j → j < n → |X (j + 1) - X j - θ / (j + 1)| ≤ K / (j + 1) ^ 2) :
    |X n - X m - θ * (Real.log (1 + n) - Real.log (1 + m))| ≤ (K + |θ|) * (2 / (m + 1) - 2 / (n + 1)) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have h1 := h n hmn (by omega)
    have h2 := ih fun j h1 h2 => h j h1 (by omega)
    have hn : (0 : ℝ) < n + 1 := by positivity
    have h3 : |Real.log (1 + (n + 1 : ℕ)) - Real.log (1 + n) - 1 / (n + 1)| ≤ 1 / (n + 1) ^ 2 := by
      have := log_step hn (h := 1) (by linarith)
      rw [show (1 : ℝ) + (n + 1 : ℕ) = n + 1 + 1 by push_cast; ring, show (1 : ℝ) + n = n + 1 by ring]
      refine this.trans ?_
      rw [one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h4 : |θ / (n + 1) - θ * (Real.log (1 + (n + 1 : ℕ)) - Real.log (1 + n))| ≤ |θ| / (n + 1) ^ 2 := by
      rw [show θ / (n + 1) - θ * (Real.log (1 + (n + 1 : ℕ)) - Real.log (1 + n)) = -(θ * (Real.log (1 + (n + 1 : ℕ)) - Real.log (1 + n) - 1 / (n + 1))) by ring, abs_neg, abs_mul]
      calc _ ≤ |θ| * (1 / (n + 1) ^ 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = _ := by ring
    have hK : 0 ≤ K := by
      have := (abs_nonneg _).trans h1
      by_contra hK
      exact absurd (div_neg_of_neg_of_pos (not_le.1 hK) (by positivity : (0 : ℝ) < (n + 1) ^ 2)) (not_lt.2 this)
    have h5 : (K + |θ|) / (n + 1) ^ 2 ≤ (K + |θ|) * (2 / (n + 1) - 2 / ((n + 1 : ℕ) + 1)) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 2 / ((n : ℝ) + 1) - 2 / ((n + 1 : ℕ) + 1) = 2 / ((n + 1) * (n + 2)) := by push_cast; field_simp; ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [n.cast_nonneg (α := ℝ)]
    calc _ = |(X n - X m - θ * (Real.log (1 + n) - Real.log (1 + m))) + (X (n + 1) - X n - θ / (n + 1)) + (θ / (n + 1) - θ * (Real.log (1 + (n + 1 : ℕ)) - Real.log (1 + n)))| := by
          congr 1; ring
      _ ≤ (K + |θ|) * (2 / (m + 1) - 2 / (n + 1)) + K / (n + 1) ^ 2 + |θ| / (n + 1) ^ 2 := (abs_add_three _ _ _).trans (add_le_add (add_le_add h2 h1) h4)
      _ ≤ _ := by rw [add_assoc, ← add_div]; linarith

lemma incr' {X : ℕ → ℝ} {θ K : ℝ} {m n : ℕ} (hK : 0 ≤ K) (hmn : m ≤ n) (h : ∀ j, m ≤ j → j < n → |X (j + 1) - X j - θ / (j + 1)| ≤ K / (j + 1) ^ 2) :
    |X n - X m - θ * (Real.log (1 + n) - Real.log (1 + m))| ≤ 2 * (K + |θ|) / (m + 1) := by
  refine (incr hmn h).trans ?_
  have : 0 ≤ (K + |θ|) * (2 / ((n : ℝ) + 1)) := by positivity
  have e : 2 * (K + |θ|) / ((m : ℝ) + 1) = (K + |θ|) * (2 / (m + 1)) := by ring
  rw [e]; linarith

lemma arctan_near (t : ℝ) : |Real.arctan t - t| ≤ |t| ^ 3 := by
  have h : ∀ t : ℝ, 0 ≤ t → t - t ^ 3 ≤ Real.arctan t ∧ Real.arctan t ≤ t := fun t ht => by
    have h0 : 0 ≤ Real.arctan t := Real.arctan_nonneg.2 ht
    have hc := Real.cos_arctan_pos t
    have hp : 0 < 1 + t ^ 2 := by positivity
    constructor
    · have h1 := Real.sin_le h0
      have h2 := Real.cos_le_one (Real.arctan t)
      have h3 : Real.sin (Real.arctan t) * Real.cos (Real.arctan t) = t / (1 + t ^ 2) := by
        rw [Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, mul_one, Real.mul_self_sqrt hp.le]
      have h4 : 0 ≤ Real.sin (Real.arctan t) := Real.sin_arctan_nonneg.2 ht
      have h5 : t / (1 + t ^ 2) ≤ Real.arctan t := by rw [← h3]; nlinarith
      refine le_trans ?_ h5
      rw [le_div_iff₀ hp]
      nlinarith [pow_nonneg ht 5]
    · have := Real.le_tan h0 (Real.arctan_lt_pi_div_two t)
      rwa [Real.tan_arctan] at this
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_le]; constructor <;> linarith [h t ht, pow_nonneg ht 3]
  · have h1 := h (-t) (by linarith)
    rw [Real.arctan_neg] at h1
    rw [abs_of_nonpos ht, abs_le]
    have := pow_nonneg (neg_nonneg.2 ht) 3
    constructor <;> linarith [h1.1, h1.2]

lemma arctan_step {x y Y : ℝ} (hx : 1 / 2 ≤ x) (hy : |y| ≤ Y) (j : ℕ) : |Real.arctan (y / (x + j)) - y / (j + 1)| ≤ |y| * (2 * |1 - x| + 8 * Y ^ 2) / (j + 1) ^ 2 := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hj0 := j.cast_nonneg (α := ℝ)
  have h0 : ((j : ℝ) + 1) / 2 ≤ x + j := by linarith
  have hp : 0 < x + j := by linarith
  have h1 := arctan_near (y / (x + j))
  have h2 : |y / (x + j)| ≤ 2 * |y| / (j + 1) := by
    rw [abs_div, abs_of_pos hp, div_le_div_iff₀ hp hj]; nlinarith [abs_nonneg y]
  have h3 : |y / (x + j)| ^ 3 ≤ |y| * (8 * Y ^ 2) / (j + 1) ^ 2 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) h2 3).trans ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : |y| ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hy 2
    have a2 : ((j : ℝ) + 1) ^ 2 ≤ (j + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (2 * |y|) ^ 3 * ((j : ℝ) + 1) ^ 2 = 8 * |y| * |y| ^ 2 * (j + 1) ^ 2 := by ring
      _ ≤ 8 * |y| * Y ^ 2 * (j + 1) ^ 3 := by gcongr
      _ = _ := by ring
  have h4 : |y / (x + j) - y / (j + 1)| ≤ |y| * (2 * |1 - x|) / (j + 1) ^ 2 := by
    have : y / (x + j) - y / (j + 1) = y * (1 - x) / ((x + j) * (j + 1)) := by field_simp; ring
    rw [this, abs_div, abs_mul, abs_of_pos (mul_pos hp hj), div_le_div_iff₀ (mul_pos hp hj) (by positivity)]
    have : 0 ≤ |y| * |1 - x| := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h0 (mul_nonneg this hj.le)]
  calc _ = |(Real.arctan (y / (x + j)) - y / (x + j)) + (y / (x + j) - y / (j + 1))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (h1.trans h3) h4)
    _ = _ := by ring

lemma lm_bounds {x : ℝ} (hx : 1 / 2 ≤ x) (y : ℝ) (j : ℕ) : 0 ≤ lm (x + j) y ∧ lm (x + j) y ≤ 2 * y ^ 2 / (j + 1) ^ 2 := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hj0 := j.cast_nonneg (α := ℝ)
  have h0 : ((j : ℝ) + 1) / 2 ≤ x + j := by linarith
  have hp : 0 < x + j := by linarith
  have h1 : 0 ≤ (y / (x + j)) ^ 2 := sq_nonneg _
  unfold lm
  refine ⟨div_nonneg (Real.log_nonneg (by linarith)) two_pos.le, ?_⟩
  have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + (y / (x + j)) ^ 2 by positivity)
  have h3 : (y / (x + j)) ^ 2 ≤ 4 * y ^ 2 / (j + 1) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((j : ℝ) + 1) ^ 2 ≤ 4 * (x + j) ^ 2 := by nlinarith
    nlinarith [sq_nonneg y]
  have e : 2 * y ^ 2 / ((j : ℝ) + 1) ^ 2 = 4 * y ^ 2 / (j + 1) ^ 2 / 2 := by ring
  rw [e]; linarith

section Uniform

variable {al be : ℝ} (Y : ℝ)

/-- **The phase** is `2y log (1 + i)`, up to small errors. -/
lemma ph_ratio (al be : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Dat, D.al = al → D.be = be → ∀ y, |y| ≤ Y → ∀ m i : ℕ, m ≤ i →
    |ph D y i - ph D y m - 2 * y * (Real.log (1 + i) - Real.log (1 + m))| ≤ C * |y| / (m + 1) := by
  let q := (al - be + 1) / 2
  let Q := 2 * al + 2 - q
  refine ⟨2 * ((2 * |1 - q| + 8 * Y ^ 2) + (2 * |1 - Q| + 8 * Y ^ 2) + 2), by positivity, fun D h1 h2 y hy m i hmi => ?_⟩
  have hq : ga D = q := by rw [ga_eq, h1, h2]
  have hQ : gb D = Q := by change _ = 2 * al + 2 - q; rw [← hq]; unfold ga gb; rw [h1]; ring
  have h := incr' (X := ph D y) (θ := 2 * y) (K := |y| * (2 * |1 - q| + 8 * Y ^ 2) + |y| * (2 * |1 - Q| + 8 * Y ^ 2)) (by positivity) hmi fun j _ _ => ?_
  · refine h.trans (le_of_eq ?_)
    rw [abs_mul, abs_two]; ring
  · have a1 := arctan_step (hq ▸ ga_pos D) hy j
    have a2 := arctan_step (show 1 / 2 ≤ Q by rw [← hQ]; linarith [gb_pos D]) hy j
    have e : ph D y (j + 1) - ph D y j - 2 * y / (j + 1) = (Real.arctan (y / (q + j)) - y / (j + 1)) + (Real.arctan (y / (Q + j)) - y / (j + 1)) := by
      unfold ph; rw [sum_range_succ, hq, hQ]; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans (le_of_eq ?_)); ring

/-- The modulus is almost constant. -/
lemma lr_ratio (D : Dat) {y : ℝ} (hy : |y| ≤ Y) {m i : ℕ} (hmi : m ≤ i) : |lr D y i - lr D y m| ≤ 4 * Y ^ 2 / (m + 1) := by
  have h2 : y ^ 2 ≤ Y ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have h := incr' (X := lr D y) (θ := 0) (K := 2 * Y ^ 2) (by positivity) hmi fun j _ _ => ?_
  · rw [zero_mul, sub_zero, abs_zero, add_zero] at h
    refine h.trans (le_of_eq (by ring))
  · have a1 := lm_bounds (ga_pos D) y j
    have a2 := lm_bounds (show 1 / 2 ≤ gb D by linarith [gb_pos D]) y j
    have e : lr D y (j + 1) - lr D y j - 0 / (j + 1) = lm (ga D + j) y - lm (gb D + j) y := by unfold lr; rw [sum_range_succ]; ring
    have h3 : 2 * y ^ 2 / ((j : ℝ) + 1) ^ 2 ≤ 2 * Y ^ 2 / (j + 1) ^ 2 := by gcongr
    rw [e, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end Uniform

end PairingMeasurements.Wave
