/-
"Square-root growth for four outer spins of bounded diameter", Section 3: one chain. With `b = m + N`, the form
`(N - 1) ‖f‖² - ⟨f, L f⟩` of a chain bounds the second moment of the label and a weighted Dirichlet form from
below, and it is of the order of the Dirichlet form for functions on labels comparable to `√b`.
-/
import SquareRootGrowth.DiamKernel
import VolumeGap.StarkSpectrum

namespace SquareRootGrowth.Diam

open Finset VolumeGap Matrix

/-- The energy of an array on the chain with the lowest label `m` and `N` sites. -/
noncomputable def enX (N m : ℕ) (f : ℕ → ℝ) : ℝ :=
  ((N : ℝ) - 1) * ∑ i ∈ range N, f i ^ 2 - 2 * ∑ i ∈ range (N - 1), starkLink N m (i + 1) * (f i * f (i + 1))

/-- `√((b² - t²)(t² - m²))`, `b = m + N`. -/
noncomputable def pP (N m t : ℕ) : ℝ := √((((m : ℝ) + N) ^ 2 - t ^ 2) * ((t : ℝ) ^ 2 - m ^ 2))

lemma link_eq {N m i : ℕ} (hi : i + 1 < N) (x y : ℝ) : starkLink N m (i + 1) * (x * y) =
    pP N m (m + i + 1) * (x / √(2 * ((m + i : ℕ) : ℝ) + 1) * (y / √(2 * ((m + i + 1 : ℕ) : ℝ) + 1))) := by
  have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi.le
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have e : starkLink N m (i + 1) = pP N m (m + i + 1) / (√(2 * ((m + i : ℕ) : ℝ) + 1) * √(2 * ((m + i + 1 : ℕ) : ℝ) + 1)) := by
    unfold starkLink starkSq pP
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by
      push_cast
      exact mul_nonneg (by nlinarith) (by nlinarith))]
    congr 1
    push_cast
    congr 1 <;> ring
  rw [e]; field_simp

lemma pP_le {N m t : ℕ} (hb : 0 < m + N) (ht : t ≤ m + N) :
    pP N m t ≤ t * (((m : ℝ) + N) - t ^ 2 / (2 * ((m : ℝ) + N))) := by
  have hbr : (0 : ℝ) < (m : ℝ) + N := by exact_mod_cast hb
  have ht' : (t : ℝ) ≤ (m : ℝ) + N := by exact_mod_cast ht
  have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  unfold pP
  generalize (m : ℝ) + N = b at *
  have h1 : (t : ℝ) ^ 2 / (2 * b) ≤ b := by rw [div_le_iff₀ (by positivity)]; nlinarith
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg h0 (by linarith), ?_⟩
  have h2 : b ^ 2 - (t : ℝ) ^ 2 ≤ (b - t ^ 2 / (2 * b)) ^ 2 := by
    have : (b - (t : ℝ) ^ 2 / (2 * b)) ^ 2 = b ^ 2 - t ^ 2 + (t ^ 2 / (2 * b)) ^ 2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg ((t : ℝ) ^ 2 / (2 * b))]
  rw [mul_pow]
  have h3 : 0 ≤ b ^ 2 - (t : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_nonneg h3 (sq_nonneg (m : ℝ)), mul_le_mul_of_nonneg_left h2 (sq_nonneg (t : ℝ))]

lemma pP_bot (N m : ℕ) : pP N m m = 0 := by unfold pP; simp
lemma pP_top (N m : ℕ) : pP N m (m + N) = 0 := by unfold pP; simp

/-- Regrouping of the two squares of each link by the sites. -/
lemma sum_links (N : ℕ) (P a : ℕ → ℝ) (h0 : P 0 = 0) (hN : P N = 0) :
    ∑ i ∈ range (N - 1), P (i + 1) * (a i + a (i + 1)) = ∑ i ∈ range N, (P i + P (i + 1)) * a i := by
  rcases N with _ | n
  · simp
  simp only [Nat.add_sub_cancel, mul_add, add_mul, sum_add_distrib]
  rw [sum_range_succ' (fun i => P i * a i), sum_range_succ (fun i => P (i + 1) * a i), h0, hN]
  ring

/-- **The lower bound of the energy.** -/
lemma enX_lower (N m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range N, ((m + i : ℕ) : ℝ) ^ 2 / (2 * ((m : ℝ) + N)) * f i ^ 2 +
      ∑ i ∈ range (N - 1), pP N m (m + i + 1) *
        (f (i + 1) / √(2 * ((m + i + 1 : ℕ) : ℝ) + 1) - f i / √(2 * ((m + i : ℕ) : ℝ) + 1)) ^ 2 ≤
    enX N m f + (1 + m) * ∑ i ∈ range N, f i ^ 2 := by
  set h : ℕ → ℝ := fun i => f i / √(2 * ((m + i : ℕ) : ℝ) + 1) with hh
  have e1 : 2 * ∑ i ∈ range (N - 1), starkLink N m (i + 1) * (f i * f (i + 1)) =
      ∑ i ∈ range (N - 1), pP N m (m + i + 1) * (h i ^ 2 + h (i + 1) ^ 2) -
        ∑ i ∈ range (N - 1), pP N m (m + i + 1) * (h (i + 1) - h i) ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [link_eq (by have := mem_range.1 hi; omega)]
    simp only [hh, ← add_assoc]; ring
  have e2 := sum_links N (fun i => pP N m (m + i)) (fun i => h i ^ 2) (pP_bot N m) (pP_top N m)
  simp only [← add_assoc] at e2
  have e3 : ∑ i ∈ range N, (pP N m (m + i) + pP N m (m + i + 1)) * h i ^ 2 ≤
      ∑ i ∈ range N, (((m : ℝ) + N) - ((m + i : ℕ) : ℝ) ^ 2 / (2 * ((m : ℝ) + N))) * f i ^ 2 := by
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    have hb : 0 < m + N := by omega
    have hbr : (0 : ℝ) < (m : ℝ) + N := by exact_mod_cast hb
    have h1 := pP_le (t := m + i) hb (by omega)
    have h2 := pP_le (t := m + i + 1) hb (by omega)
    have e : f i ^ 2 = (2 * ((m + i : ℕ) : ℝ) + 1) * h i ^ 2 := by
      simp only [hh]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
    rw [e, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((add_le_add h1 h2).trans ?_) (sq_nonneg _)
    rw [Nat.cast_succ (m + i)]
    have h0 : (0 : ℝ) ≤ ((m + i : ℕ) : ℝ) := Nat.cast_nonneg _
    generalize ((m + i : ℕ) : ℝ) = t at *
    generalize (m : ℝ) + N = b at *
    rw [← sub_nonneg]
    have : (b - t ^ 2 / (2 * b)) * (2 * t + 1) - (t * (b - t ^ 2 / (2 * b)) + (t + 1) * (b - (t + 1) ^ 2 / (2 * b))) =
        (t + 1) * (2 * t + 1) / (2 * b) := by field_simp; ring
    rw [this]; positivity
  have e4 : ∑ i ∈ range N, (((m : ℝ) + N) - ((m + i : ℕ) : ℝ) ^ 2 / (2 * ((m : ℝ) + N))) * f i ^ 2 =
      ((m : ℝ) + N) * ∑ i ∈ range N, f i ^ 2 - ∑ i ∈ range N, ((m + i : ℕ) : ℝ) ^ 2 / (2 * ((m : ℝ) + N)) * f i ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have e5 : ∑ i ∈ range (N - 1), pP N m (m + i + 1) * (f (i + 1) / √(2 * ((m + i + 1 : ℕ) : ℝ) + 1) -
      f i / √(2 * ((m + i : ℕ) : ℝ) + 1)) ^ 2 = ∑ i ∈ range (N - 1), pP N m (m + i + 1) * (h (i + 1) - h i) ^ 2 := by
    simp only [hh, ← add_assoc]
  rw [e5]
  unfold enX
  linarith

/-- The second moment of the label. -/
lemma label_moment {N m : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) : ∑ i ∈ range N, ((m + i : ℕ) : ℝ) ^ 2 * f i ^ 2 ≤
    2 * ((m : ℝ) + N) * (enX N m f + (1 + m) * ∑ i ∈ range N, f i ^ 2) := by
  have hbr : (0 : ℝ) < (m : ℝ) + N := by exact_mod_cast (show 0 < m + N by omega)
  have h := enX_lower N m f
  have h1 : 0 ≤ ∑ i ∈ range (N - 1), pP N m (m + i + 1) *
        (f (i + 1) / √(2 * ((m + i + 1 : ℕ) : ℝ) + 1) - f i / √(2 * ((m + i : ℕ) : ℝ) + 1)) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have e : ∑ i ∈ range N, ((m + i : ℕ) : ℝ) ^ 2 * f i ^ 2 =
      2 * ((m : ℝ) + N) * ∑ i ∈ range N, ((m + i : ℕ) : ℝ) ^ 2 / (2 * ((m : ℝ) + N)) * f i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The right side of the lower bound is nonnegative. -/
lemma enX_nonneg (N m : ℕ) (f : ℕ → ℝ) : 0 ≤ enX N m f + (1 + m) * ∑ i ∈ range N, f i ^ 2 := by
  refine le_trans (add_nonneg (sum_nonneg fun i _ => ?_) (sum_nonneg fun i _ => ?_)) (enX_lower N m f)
  · positivity
  · exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

lemma pP_ge {N m u : ℕ} (hu : m + 1 ≤ u) (hu' : 4 * u ≤ 3 * (m + N)) :
    ((m : ℝ) + N) * u / (2 * (m + 1)) ≤ pP N m u := by
  have h1 : (m : ℝ) + 1 ≤ u := by exact_mod_cast hu
  have h2 : 4 * (u : ℝ) ≤ 3 * ((m : ℝ) + N) := by exact_mod_cast hu'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold pP
  generalize (m : ℝ) + N = b at *
  generalize (u : ℝ) = u at *
  generalize (m : ℝ) = m at *
  refine Real.le_sqrt_of_sq_le ?_
  have a1 : b ^ 2 / 4 ≤ b ^ 2 - u ^ 2 := by nlinarith
  have a2 : u ^ 2 / (m + 1) ^ 2 ≤ u ^ 2 - m ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : (m + 1) ^ 2 ≤ u ^ 2 := by gcongr
    nlinarith [mul_nonneg hm (by linarith : 0 ≤ m + 2), mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ m * (m + 2)),
      mul_nonneg hm (sq_nonneg (m + 1))]
  calc (b * u / (2 * (m + 1))) ^ 2 = b ^ 2 / 4 * (u ^ 2 / (m + 1) ^ 2) := by field_simp; ring
    _ ≤ _ := mul_le_mul a1 a2 (by positivity) (le_trans (by positivity) a1)

lemma tele (h : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) : h j - h i = ∑ s ∈ Ico i j, (h (s + 1) - h s) :=
  (sum_Ico_sub h hij).symm

/-- **The sup bound.** -/
lemma enX_sup {N m M : ℕ} (hM : 1 ≤ M) (hMb : 4 * M ≤ m + N) (f : ℕ → ℝ) {i : ℕ} (hi : i < N) :
    f i ^ 2 ≤ 2 / M * ∑ i ∈ range N, f i ^ 2 +
      8 * M * (m + 1) / ((m : ℝ) + N) * (enX N m f + (1 + m) * ∑ i ∈ range N, f i ^ 2) := by
  have hbr : (0 : ℝ) < (m : ℝ) + N := by exact_mod_cast (show 0 < m + N by omega)
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hQ := enX_nonneg N m f
  have hS : 0 ≤ ∑ i ∈ range N, f i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hc : m + N < 2 * (m + i)
  · have h1 := label_moment (N := N) (m := m) (by omega) f
    have h2 : ((m + i : ℕ) : ℝ) ^ 2 * f i ^ 2 ≤ ∑ i ∈ range N, ((m + i : ℕ) : ℝ) ^ 2 * f i ^ 2 :=
      single_le_sum (f := fun i => ((m + i : ℕ) : ℝ) ^ 2 * f i ^ 2) (fun _ _ => by positivity) (mem_range.2 hi)
    have h3 : (m : ℝ) + N ≤ 2 * ((m + i : ℕ) : ℝ) := by exact_mod_cast hc.le
    generalize ((m + i : ℕ) : ℝ) = t at *
    generalize enX N m f + (1 + m) * ∑ i ∈ range N, f i ^ 2 = Q at *
    have h4 : ((m : ℝ) + N) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    have h5 : ((m : ℝ) + N) * f i ^ 2 ≤ 8 * Q := by
      have := mul_le_mul_of_nonneg_right h4 (sq_nonneg (f i))
      have : ((m : ℝ) + N) * (((m : ℝ) + N) * f i ^ 2) ≤ ((m : ℝ) + N) * (8 * Q) := by nlinarith
      exact le_of_mul_le_mul_left this hbr
    have h6 : f i ^ 2 ≤ 8 * Q / ((m : ℝ) + N) := by rw [le_div_iff₀ hbr]; linarith
    have h7 : 8 * Q / ((m : ℝ) + N) ≤ 8 * M * (m + 1) / ((m : ℝ) + N) * Q := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hbr.le
      nlinarith [mul_nonneg hQ (by nlinarith : (0 : ℝ) ≤ M * (m + 1) - 1)]
    have : 0 ≤ 2 / (M : ℝ) * ∑ i ∈ range N, f i ^ 2 := by positivity
    linarith
  -- a good point in the window
  obtain ⟨j, hj, hjf⟩ : ∃ j ∈ Ico i (i + M), f j ^ 2 ≤ 1 / M * ∑ i ∈ range N, f i ^ 2 := by
    refine exists_le_of_sum_le (nonempty_Ico.2 (by omega)) ?_
    rw [sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => by
      have := mem_Ico.1 hx; exact mem_range.2 (by omega)) fun _ _ _ => sq_nonneg _
  obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
  set h : ℕ → ℝ := fun i => f i / √(2 * ((m + i : ℕ) : ℝ) + 1) with hh
  have hf : ∀ i, f i ^ 2 = (2 * ((m + i : ℕ) : ℝ) + 1) * h i ^ 2 := fun i => by
    simp only [hh]; rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  set Q := enX N m f + (1 + m) * ∑ i ∈ range N, f i ^ 2 with hQd
  have hD : ∑ s ∈ Ico i j, pP N m (m + s + 1) * (h (s + 1) - h s) ^ 2 ≤ Q := by
    have h1 := enX_lower N m f
    have h2 : 0 ≤ ∑ i ∈ range N, ((m + i : ℕ) : ℝ) ^ 2 / (2 * ((m : ℝ) + N)) * f i ^ 2 :=
      sum_nonneg fun _ _ => by positivity
    have h3 : ∑ s ∈ Ico i j, pP N m (m + s + 1) * (h (s + 1) - h s) ^ 2 ≤
        ∑ s ∈ range (N - 1), pP N m (m + s + 1) * (h (s + 1) - h s) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (fun x hx => by
        have := mem_Ico.1 hx; exact mem_range.2 (by omega)) fun _ _ _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    simp only [hh, ← add_assoc] at h3 ⊢
    linarith
  set t : ℝ := ((m + i : ℕ) : ℝ) with ht
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  set c : ℝ := ((m : ℝ) + N) * (t + 1) / (2 * (m + 1)) with hcd
  have hc0 : 0 < c := by positivity
  have hP : ∀ s ∈ Ico i j, c ≤ pP N m (m + s + 1) := fun s hs => by
    have := mem_Ico.1 hs
    refine le_trans ?_ (pP_ge (N := N) (m := m) (u := m + s + 1) (by omega) (by omega))
    have : t + 1 ≤ ((m + s + 1 : ℕ) : ℝ) := by rw [ht]; exact_mod_cast (by omega : m + i + 1 ≤ m + s + 1)
    rw [hcd]; gcongr
  have hdiff : (h j - h i) ^ 2 ≤ M * (Q / c) := by
    rw [tele h hj1]
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [Nat.card_Ico]
    have h1 : ∑ s ∈ Ico i j, (h (s + 1) - h s) ^ 2 ≤ Q / c := by
      rw [le_div_iff₀ hc0, sum_mul]
      refine (sum_le_sum fun s hs => ?_).trans hD
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hP s hs) (sq_nonneg _)
    have h2 : ((j - i : ℕ) : ℝ) ≤ M := by exact_mod_cast (by omega : j - i ≤ M)
    exact mul_le_mul h2 h1 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have e1 : h i ^ 2 ≤ 2 * h j ^ 2 + 2 * (h j - h i) ^ 2 := by nlinarith [sq_nonneg (h i - 2 * h j)]
  have e2 : (2 * t + 1) * h j ^ 2 ≤ f j ^ 2 := by
    rw [hf j]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : t ≤ ((m + j : ℕ) : ℝ) := by rw [ht]; exact_mod_cast (by omega : m + i ≤ m + j)
    linarith
  have e3 : (2 * t + 1) * (M * (Q / c)) ≤ 4 * M * (m + 1) / ((m : ℝ) + N) * Q := by
    have : 4 * M * (m + 1) / ((m : ℝ) + N) * Q = (2 * t + 2) * (M * (Q / c)) := by rw [hcd]; field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [hf i]
  calc (2 * t + 1) * h i ^ 2 ≤ (2 * t + 1) * (2 * h j ^ 2 + 2 * (M * (Q / c))) := by gcongr; linarith
    _ = 2 * ((2 * t + 1) * h j ^ 2) + 2 * ((2 * t + 1) * (M * (Q / c))) := by ring
    _ ≤ 2 * (1 / M * ∑ i ∈ range N, f i ^ 2) + 2 * (4 * M * (m + 1) / ((m : ℝ) + N) * Q) := by linarith
    _ = _ := by ring

end SquareRootGrowth.Diam
