/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: from the reduced inequalities to the weights of the
two chains, `n₂ ≤ n₁`. The weight of the row `L = c` is `n (n - c) (1/4 + d c)`, `n = r²`, `d = 1/r`.
-/
import VolumeGap.EqualWeightsCoreV

namespace VolumeGap

/-- The weight of a row, `n (n - L) (1/4 + d L)`. -/
noncomputable def rowW (n d L : ℝ) : ℝ := n * (n - L) * (1 / 4 + d * L)

variable {r d c m κ π t δ : ℝ}

/-- The gain of a column of the first chain is at least `n (1/4 + d c) + (4 t c + 10 c² + 9 n²/c)/n`. -/
theorem first_chain_gain (hr : 36 ≤ r) (hd : d * r = 1) (hc : 1 ≤ c) (hA : c + 1 ≤ r ^ 2) (hm0 : 0 ≤ m)
    (hm : m ≤ c - 1) (hκ : 0 ≤ κ) (k1 : c * (c - m - 1) ≤ κ) (k2 : κ ≤ 5 / 4 * c ^ 2) (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * r ^ 2 * (r ^ 2 - c)) (h1 : (c + 1) * κ + m * c ≤ c * π) (h2 : κ + c ≤ π) (hδ : t + c ≤ δ)
    (hq : 0 ≤ ((r ^ 2 - c) * (r ^ 2 + c) - δ) * κ) :
    r ^ 2 * (1 / 4 + d * c) + (4 * t * c + 10 * c ^ 2) * d ^ 2 + 9 * r ^ 2 / c ≤
      rowW (r ^ 2) d c * ((r ^ 2 - c) * (r ^ 2 + c) * π) /
        (((r ^ 2 - c) * (r ^ 2 + c) - δ) * κ + rowW (r ^ 2) d c) - rowW (r ^ 2) d (c + 1) := by
  have hd0 := d_pos hr hd
  have hc0 : 0 < c := by linarith
  have hA1 : 1 ≤ r ^ 2 - c := by linarith
  have hA0 : 0 < r ^ 2 - c := by linarith
  have hn : 0 < r ^ 2 := by positivity
  have e2 : r ^ 2 * d ^ 2 = 1 := by linear_combination (d * r + 1) * hd
  have e1 : r ^ 2 * d = r := by linear_combination r * hd
  set A := r ^ 2 - c with hAdef
  set f := 1 / 4 + d * c with hf
  have hf0 : 0 < f := by positivity
  have hw : rowW (r ^ 2) d c = r ^ 2 * A * f := rfl
  have hw' : rowW (r ^ 2) d (c + 1) = r ^ 2 * A * f - r ^ 2 * f + r ^ 2 * (A - 1) * d := by
    unfold rowW; rw [hf, hAdef]; ring
  have hw0 : 0 < r ^ 2 * A * f := by positivity
  rw [hw, hw', le_sub_iff_add_le, le_div_iff₀ (by linarith)]
  have key := core_ineq hr hd hc hA hm0 hm hκ k1 k2 ht0 ht
  rw [← hAdef, ← hf] at key
  set M := max (9 / c - d) 0 with hMdef
  have hM1 : 9 / c - d ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := le_max_right _ _
  set Y := (r ^ 2 + c) * κ + r ^ 2 * f with hY
  -- the sum `q² + w` over `A`
  set Q := (A * (r ^ 2 + c) - δ) * κ + r ^ 2 * A * f with hQ
  have hQ0 : 0 < Q := by linarith
  have hδκ : 0 ≤ δ * κ := mul_nonneg (by linarith [mul_nonneg ht0 hc0.le]) hκ
  have hQY : Q = A * Y - δ * κ := by rw [hQ, hY]; ring
  have g1 : A * coreG r c = A * (r ^ 2 * f * (f + d)) := by
    unfold coreG; rw [hf]
    linear_combination (-A * (c / 2 + 1 / 4)) * e1 - A * (c ^ 2 + c) * e2
  -- the part of the links
  have g2 : A * (r ^ 2 + c) * (c / 4 + d * m * c) ≤ A * (r ^ 2 + c) * (f * π - (f + d) * κ) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left h1 hd0.le
    rw [hf]; nlinarith
  have g3 : f * (t + c) * κ ≤ f * δ * κ := by gcongr
  set R := 4 * t * c * d ^ 4 + 10 * c ^ 2 * d ^ 4 + 9 / c with hR
  have g4 : (R - d) * Q ≤ (4 * t * c * d ^ 4 + 10 * c ^ 2 * d ^ 4 + M) * (A * Y) := by
    have k3 : (R - d) * Q ≤ (4 * t * c * d ^ 4 + 10 * c ^ 2 * d ^ 4 + M) * Q :=
      mul_le_mul_of_nonneg_right (by rw [hR]; linarith) hQ0.le
    refine k3.trans (mul_le_mul_of_nonneg_left (by rw [hQY]; linarith) (by positivity))
  have g5 := mul_le_mul_of_nonneg_left (key.trans (add_le_add g2 g3)) hA0.le
  rw [g1] at g5
  have eR : (4 * t * c + 10 * c ^ 2) * d ^ 2 + 9 * r ^ 2 / c = r ^ 2 * R := by
    rw [hR, mul_add, mul_div_assoc']
    linear_combination (-(4 * t * c + 10 * c ^ 2) * d ^ 2) * e2
  -- everything divided by `n A`
  have fin : 0 ≤ A * f * (A * (r ^ 2 + c) * π - Q) - (A * d + (R - d)) * Q := by
    have e : A * f * (A * (r ^ 2 + c) * π - Q) - A * d * Q =
        A * (A * (r ^ 2 + c) * (f * π - (f + d) * κ) + f * δ * κ) + A * d * (δ * κ) -
          A * (A * (r ^ 2 * f * (f + d))) := by
      rw [hQ]; ring
    have h3 : 0 ≤ A * d * (δ * κ) := by positivity
    clear_value Q Y M R f A
    linarith
  have h4 := mul_nonneg hn.le fin
  rw [add_assoc (r ^ 2 * f), eR]
  clear_value Q Y M R f A
  linarith

end VolumeGap
