/-
"The Volume Gap at Five-Valent Vertices", Appendix D: lower bounds for the pencil at `j₁ = 1`, for
sequences. The edges have the numbers `0, …, n` and the labels `e i`, `e (i + 1) = e i + 1`; the site
`i < n` lies between the edges `i` and `i + 1` and has the label `e i`.

These bounds replace the estimates of the Hardy product and the finite part of the paper:
* two different pairs: `ℰ(Φ) ≥ ¼ ∑ (|α| + |β| / (ℓ(ℓ+1))) Φ²`, where `P₂ - P₁ = α e² - β`;
* identical pairs with `m = 0`: the comparison function is the harmonic number;
* identical pairs with `m > 0`: the flux `J_e = A_e (Φ_e - Φ_{e-1})` vanishes at both ends, and `P`
  is a comparison function for it.
-/
import VolumeGap.SpinOneHardy

namespace VolumeGap

open Finset

variable {n : ℕ} {e p q Φ : ℕ → ℝ}

/-- Two different pairs. -/
lemma chain_gap_ne (he : ∀ i, 1 / 2 ≤ e i) (hs : ∀ i, e (i + 1) = e i + 1)
    (hp : ∀ i ≤ n, 0 ≤ p i) (hq : ∀ i ≤ n, 0 ≤ q i) {α β : ℝ}
    (hD : ∀ i ≤ n, q i - p i = α * e i ^ 2 - β)
    (hl : ∀ i < n, 2 * (2 * e i + 1) ≤ |α| * (e i * (e i + 1)) + |β|)
    (h0 : Φ 0 = 0) (hn : Φ (n + 1) = 0) :
    1 / 2 * ∑ i ∈ range n, (2 * e i + 1) / (e i * (e i + 1)) * Φ (i + 1) ^ 2 ≤
      ∑ i ∈ range (n + 1), ((√(p i) + √(q i)) ^ 2 / (8 * e i) * (Φ (i + 1) - Φ i) ^ 2 +
        (√(p i) - √(q i)) ^ 2 / (8 * e i) * (Φ (i + 1) + Φ i) ^ 2) := by
  have h1 : ∑ i ∈ range (n + 1), (|β| - |α| * e i ^ 2) / (4 * e i) *
        (Φ (i + 1) ^ 2 - Φ i ^ 2) ≤
      ∑ i ∈ range (n + 1), ((√(p i) + √(q i)) ^ 2 / (8 * e i) * (Φ (i + 1) - Φ i) ^ 2 +
        (√(p i) - √(q i)) ^ 2 / (8 * e i) * (Φ (i + 1) + Φ i) ^ 2) := by
    refine sum_le_sum fun i hi => ?_
    have hi : i ≤ n := by have := mem_range.1 hi; omega
    refine edge_lower (by linarith [he i]) ?_
    rw [Real.sq_sqrt (hp i hi), Real.sq_sqrt (hq i hi), abs_sub_comm (p i), hD i hi,
      abs_sub_comm (α * _)]
    have := abs_abs_sub_abs_le β (α * e i ^ 2)
    rwa [abs_mul, abs_of_nonneg (sq_nonneg (e i))] at this
  refine le_trans ?_ h1
  rw [sum_by_parts (fun i => (|β| - |α| * e i ^ 2) / (4 * e i)) (fun i => Φ i ^ 2), h0, hn, mul_sum]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero]
  refine sum_le_sum fun i hi => ?_
  have h2 := hl i (mem_range.1 hi)
  have h3 : 0 < e i := by linarith [he i]
  rw [← mul_assoc, hs i]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have h4 : (|β| - |α| * e i ^ 2) / (4 * e i) - (|β| - |α| * (e i + 1) ^ 2) / (4 * (e i + 1)) -
      1 / 2 * ((2 * e i + 1) / (e i * (e i + 1))) =
      (|α| * (e i * (e i + 1)) + |β| - 2 * (2 * e i + 1)) / (4 * (e i * (e i + 1))) := by
    field_simp; ring
  have h5 : 0 ≤ (|α| * (e i * (e i + 1)) + |β| - 2 * (2 * e i + 1)) / (4 * (e i * (e i + 1))) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- Identical pairs with `m = 0`. -/
lemma chain_gap_zero (he : ∀ i, e i = (i : ℝ) + 1) {N : ℝ} (hp : ∀ i ≤ n, 0 ≤ p i)
    (hP : ∀ i ≤ n, p i = (N ^ 2 - e i ^ 2) * e i ^ 2) (h0 : Φ 0 = 0) (hn : Φ (n + 1) = 0) :
    1 / 2 * ∑ i ∈ range n, (2 * e i + 1) / (e i * (e i + 1)) * Φ (i + 1) ^ 2 ≤
      ∑ i ∈ range (n + 1), p i / (2 * e i) * (Φ (i + 1) - Φ i) ^ 2 := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, w = fun k => ∑ j ∈ range k, 1 / ((j : ℝ) + 1) := ⟨_, rfl⟩
  have hw0 : w 0 = 0 := by rw [hw]; simp
  have hws : ∀ i, w (i + 1) = w i + 1 / e i := fun i => by
    rw [hw, he]; exact sum_range_succ _ _
  have hep : ∀ i, 1 ≤ e i := fun i => by rw [he]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hwn : ∀ i, 0 ≤ w i := fun i => by rw [hw]; positivity
  have hwp : ∀ i, 0 < w (i + 1) := fun i => by
    rw [hws]
    exact add_pos_of_nonneg_of_pos (hwn i) (one_div_pos.2 (by linarith [hep i]))
  have hwl : ∀ i, w (i + 1) ≤ e i := fun i => by
    induction i with
    | zero => rw [hws, hw0, he]; norm_num
    | succ i ih =>
      rw [hws]
      have h1 : 1 / e (i + 1) ≤ 1 := by
        rw [div_le_one (by linarith [hep (i + 1)])]; exact hep _
      have h2 : e (i + 1) = e i + 1 := by rw [he, he]; push_cast; ring
      linarith
  have h1 : ∑ i ∈ range (n + 1), (N ^ 2 - e i ^ 2) / 2 *
        (Φ (i + 1) ^ 2 / w (i + 1) - Φ i ^ 2 / w i) ≤
      ∑ i ∈ range (n + 1), p i / (2 * e i) * (Φ (i + 1) - Φ i) ^ 2 := by
    refine sum_le_sum fun i hi => ?_
    have hi : i ≤ n := by have := mem_range.1 hi; omega
    have h2 := sub_mul_sub_le_sq (x := Φ i) (y := Φ (i + 1)) (hwn i) (hwn (i + 1))
      (fun h => by
        rcases i with _ | i
        · exact h0
        · exact absurd h (hwp i).ne')
      (fun h => absurd h (hwp i).ne')
    have h3 : 0 < e i := by linarith [hep i]
    have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg (hp i hi) (by linarith : 0 ≤ 2 * e i))
    refine le_trans (le_of_eq ?_) h4
    rw [hws, hP i hi]
    field_simp
    ring
  refine le_trans ?_ h1
  rw [sum_by_parts (fun i => (N ^ 2 - e i ^ 2) / 2) (fun i => Φ i ^ 2 / w i), h0, hn, mul_sum]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero, add_zero,
    sub_zero]
  refine sum_le_sum fun i _ => ?_
  have h2 : e (i + 1) = e i + 1 := by rw [he, he]; push_cast; ring
  have h3 := hep i
  have h4 : Φ (i + 1) ^ 2 / e i ≤ Φ (i + 1) ^ 2 / w (i + 1) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (hwp i) (hwl i)
  have h5 : (N ^ 2 - e i ^ 2) / 2 - (N ^ 2 - e (i + 1) ^ 2) / 2 = (2 * e i + 1) / 2 := by
    rw [h2]; ring
  rw [h5]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (by linarith))
  have h6 : (2 * e i + 1) / 2 * (Φ (i + 1) ^ 2 / e i) -
      1 / 2 * ((2 * e i + 1) / (e i * (e i + 1)) * Φ (i + 1) ^ 2) =
      (2 * e i + 1) * Φ (i + 1) ^ 2 / (2 * (e i + 1)) := by
    have : e i ≠ 0 := by linarith
    have : e i + 1 ≠ 0 := by linarith
    field_simp; ring
  have h7 : 0 ≤ (2 * e i + 1) * Φ (i + 1) ^ 2 / (2 * (e i + 1)) := by
    have : 0 ≤ e i := by linarith
    positivity
  linarith

/-- Identical pairs with `m > 0`: an eigenvalue `ν > 0` of the pencil is at least `3/2`. The
constants are the kernel, and the flux of an eigenvector vanishes at both ends. -/
lemma chain_gap_pos (he : ∀ i, 1 / 2 ≤ e i) (hs : ∀ i, e (i + 1) = e i + 1) {N m : ℝ}
    (hp : ∀ i ≤ n, 0 ≤ p i) (hP : ∀ i ≤ n, p i = (N ^ 2 - e i ^ 2) * (e i ^ 2 - m ^ 2))
    (hp0 : p 0 = 0) (hpn : p n = 0) (h0 : Φ 0 = 0) (hn : Φ (n + 1) = 0) {ν : ℝ}
    (hrow : ∀ i < n, p i / (2 * e i) * (Φ (i + 1) - Φ i) -
      p (i + 1) / (2 * e (i + 1)) * (Φ (i + 2) - Φ (i + 1)) =
        ν * ((2 * e i + 1) / (e i * (e i + 1)) * Φ (i + 1)))
    (hpos : 0 < ∑ i ∈ range (n + 1), p i / (2 * e i) * (Φ (i + 1) - Φ i) ^ 2) : 3 / 2 ≤ ν := by
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℝ, J = fun i => p i / (2 * e i) * (Φ (i + 1) - Φ i) := ⟨_, rfl⟩
  have hJ0 : J 0 = 0 := by rw [hJ]; simp [hp0]
  have hJn : J n = 0 := by rw [hJ]; simp [hpn]
  have hrow' : ∀ i < n, J i - J (i + 1) = ν * ((2 * e i + 1) / (e i * (e i + 1)) * Φ (i + 1)) :=
    fun i hi => by rw [hJ]; exact hrow i hi
  have hep : ∀ i, 0 < e i := fun i => by linarith [he i]
  -- the form in the flux
  have h1 : ∑ i ∈ range (n + 1), p i / (2 * e i) * (Φ (i + 1) - Φ i) ^ 2 =
      ∑ i ∈ range n, (J i - J (i + 1)) * Φ (i + 1) := by
    have := sum_by_parts J Φ n
    rw [h0, hn, mul_zero, mul_zero, add_zero, sub_zero] at this
    rw [← this, hJ]
    exact sum_congr rfl fun i _ => by ring
  have h2 : ν * ∑ i ∈ range (n + 1), p i / (2 * e i) * (Φ (i + 1) - Φ i) ^ 2 =
      ∑ i ∈ range n, e i * (e i + 1) / (2 * e i + 1) * (J (i + 1) - J i) ^ 2 := by
    rw [h1, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h3 := hrow' i (mem_range.1 hi)
    have h4 := hep i
    have h5 : ν * Φ (i + 1) = e i * (e i + 1) / (2 * e i + 1) * (J i - J (i + 1)) := by
      rw [h3]; field_simp
    linear_combination (J i - J (i + 1)) * h5
  have h3 : ∑ i ∈ range (n + 1), p i / (2 * e i) * (Φ (i + 1) - Φ i) ^ 2 =
      ∑ i ∈ range (n + 1), 2 * e i * (J i ^ 2 / p i) := by
    refine sum_congr rfl fun i _ => ?_
    have h4 := (hep i).ne'
    rw [hJ]
    by_cases h5 : p i = 0
    · simp [h5]
    · field_simp
  -- the comparison function `P` for the flux
  have h4 : 3 / 4 * ∑ i ∈ range n, (N ^ 2 + m ^ 2 - (2 * (e i * (e i + 1)) + 1)) *
        (J (i + 1) ^ 2 / p (i + 1) - J i ^ 2 / p i) ≤
      ∑ i ∈ range n, e i * (e i + 1) / (2 * e i + 1) * (J (i + 1) - J i) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    have hz : ∀ j, p j = 0 → J j = 0 := fun j hj => by rw [hJ]; simp [hj]
    have h5 := sub_mul_sub_le_sq (hp i hi.le) (hp (i + 1) hi) (hz i) (hz (i + 1))
    have h6 := hep i
    have h7 : p (i + 1) - p i =
        (2 * e i + 1) * (N ^ 2 + m ^ 2 - (2 * (e i * (e i + 1)) + 1)) := by
      rw [hP i hi.le, hP (i + 1) hi, hs]; ring
    rw [h7] at h5
    have h8 : 3 / 4 ≤ e i * (e i + 1) := by nlinarith [he i]
    calc _ = 3 / 4 / (2 * e i + 1) * ((2 * e i + 1) *
          (N ^ 2 + m ^ 2 - (2 * (e i * (e i + 1)) + 1)) *
            (J (i + 1) ^ 2 / p (i + 1) - J i ^ 2 / p i)) := by field_simp
      _ ≤ 3 / 4 / (2 * e i + 1) * (J (i + 1) - J i) ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h8 (by positivity))
        (sq_nonneg _)
  have h5 : ∑ i ∈ range n, (N ^ 2 + m ^ 2 - (2 * (e i * (e i + 1)) + 1)) *
        (J (i + 1) ^ 2 / p (i + 1) - J i ^ 2 / p i) =
      2 * ∑ i ∈ range (n + 1), 2 * e i * (J i ^ 2 / p i) := by
    rcases n with _ | k
    · simp [hJ0]
    · rw [sum_by_parts (fun i => N ^ 2 + m ^ 2 - (2 * (e i * (e i + 1)) + 1))
        (fun i => J i ^ 2 / p i), sum_range_succ, sum_range_succ', hJ0, hJn]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero,
        add_zero, sub_zero]
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [hs i]; ring
  rw [h5, ← h3, ← h2] at h4
  refine le_of_mul_le_mul_right ?_ hpos
  linarith

end VolumeGap
