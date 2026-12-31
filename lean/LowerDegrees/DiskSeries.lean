/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the reference solution `X`: its equations, by
telescoping (`conv_certX`), and its size (`certX_diag`).
-/
import LowerDegrees.DiskOne

namespace LowerDegrees.Disk

open Finset Filter Topology

/-! ### The recurrence -/

/-- multiplication by `z` -/
def shift (u : ℕ → ℚ) (j : ℕ) : ℚ := if j = 0 then 0 else u (j - 1)

/-- the product of two power series -/
def cv (u v : ℕ → ℚ) (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), u j * v (n - j)

theorem cv_shift (u v : ℕ → ℚ) (n : ℕ) : cv u (shift v) n = cv (shift u) v n := by
  unfold cv
  rw [sum_range_succ, sum_range_succ']
  simp only [shift, Nat.sub_self, ↓reduceIte, mul_zero, add_zero, zero_mul, Nat.succ_ne_zero, Nat.add_sub_cancel]
  refine sum_congr rfl fun j hj => ?_
  have : j < n := by simpa using hj
  rw [ite_eq_right (by omega), Nat.sub_sub]

theorem certB_rec (i j : ℕ) : certB i j + shift (certB i) j =
    ((i : ℚ) + 3) / (i + 3 / 2) * certB (i + 1) j + (i : ℚ) / (i + 3 / 2) * shift (certB (i - 1)) j := by
  have d1 := certD_succ
  rcases Nat.lt_or_ge (i + 1) j with h | h
  · obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [shift, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, certB]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [shift, ↓reduceIte, certB, zero_le, Nat.sub_zero, d1]
    push_cast; field_simp; ring
  obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simp only [shift, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rcases Nat.eq_or_lt_of_le h with h | h
  · obtain rfl : i = j := by omega
    simp only [certB, le_refl, ↓reduceIte, Nat.sub_self]
    rw [ite_eq_right (by omega)]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [d1]; push_cast; field_simp; ring
    · rw [ite_eq_right (by omega), d1]; push_cast; field_simp; ring
  · obtain ⟨q, rfl⟩ : ∃ q, i = j + 1 + q := ⟨i - (j + 1), by omega⟩
    simp only [certB]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show j + 1 + q - (j + 1) = q by omega, show j + 1 + q - j = q + 1 by omega,
      show j + 1 + q + 1 - (j + 1) = q + 1 by omega, show j + 1 + q - 1 - j = q by omega,
      show j + 1 + q - 1 = j + q by omega, d1, d1]
    push_cast; field_simp; ring

theorem certT_zero (l : ℕ) : certT 0 l = 0 := by simp [certT]
theorem certT_nonneg (i l : ℕ) : 0 ≤ certT i l := by unfold certT; split_ifs <;> positivity
theorem certT_le (i l : ℕ) : certT i l ≤ 2 * i := by
  unfold certT
  split_ifs with h
  · positivity
  · have : (0 : ℚ) < i := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [div_le_iff₀ (by positivity)]
    have hl : (0 : ℚ) ≤ l := by positivity
    have : (i : ℚ) ^ 2 ≤ (i + l) ^ 2 := by gcongr; linarith
    calc 2 * (i : ℚ) ^ 3 = 2 * i * i ^ 2 := by ring
      _ ≤ _ := by gcongr

theorem certX_eq (i l : ℕ) : certX i l = (if l = 0 then 1 else 0) + certT i l + shift (certT i) l -
    ((i : ℚ) + 2) / (i + 1 / 2) * certT (i - 1) l - ((i : ℚ) + 1) / (i + 5 / 2) * shift (certT (i + 1)) l := by
  unfold certX shift
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · split_ifs <;> simp [certT_zero]
  · rw [ite_eq_right (by omega : ¬ i = 0)]; split_ifs <;> ring

/-- the two boundary terms -/
def bdA (n i : ℕ) : ℚ := ((i : ℚ) + 2) / (i + 1 / 2) * cv (certB i) (certT (i - 1)) n
def bdC (n i : ℕ) : ℚ := (i : ℚ) / (i + 3 / 2) * cv (shift (certB (i - 1))) (certT i) n

theorem cv_certX (n i : ℕ) : cv (certB i) (certX i) n = certB i n + bdA n (i + 1) + bdC n i - bdA n i - bdC n (i + 1) := by
  have h1 : cv (certB i) (certX i) n = certB i n + (cv (certB i) (certT i) n + cv (certB i) (shift (certT i)) n) -
      ((i : ℚ) + 2) / (i + 1 / 2) * cv (certB i) (certT (i - 1)) n -
      ((i : ℚ) + 1) / (i + 5 / 2) * cv (certB i) (shift (certT (i + 1))) n := by
    have h0 : certB i n = ∑ j ∈ range (n + 1), certB i j * (if n - j = 0 then 1 else 0) := by
      rw [sum_eq_single n]
      · simp
      · intro j hj hne
        rw [ite_eq_right (by have := mem_range.1 hj; omega), mul_zero]
      · simp
    rw [h0]
    unfold cv
    simp only [certX_eq, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have h2 : cv (certB i) (certT i) n + cv (certB i) (shift (certT i)) n =
      ((i : ℚ) + 3) / (i + 3 / 2) * cv (certB (i + 1)) (certT i) n +
        (i : ℚ) / (i + 3 / 2) * cv (shift (certB (i - 1))) (certT i) n := by
    rw [cv_shift]
    unfold cv
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := certB_rec i j
    linear_combination certT i (n - j) * this
  rw [h1, h2, cv_shift]
  unfold bdA bdC
  simp only [Nat.add_sub_cancel]
  push_cast
  rw [show (i : ℚ) + 1 + 2 = i + 3 by ring, show (i : ℚ) + 1 + 1 / 2 = i + 3 / 2 by ring,
    show (i : ℚ) + 1 + 3 / 2 = i + 5 / 2 by ring]
  ring

theorem sum_cv_certX (n K : ℕ) : ∑ i ∈ range K, cv (certB i) (certX i) n =
    ∑ i ∈ range K, certB i n + bdA n K - bdC n K := by
  induction K with
  | zero =>
    have : bdA n 0 = 0 := by simp [bdA, cv, certT_zero]
    simp [this, bdC]
  | succ K ih => rw [sum_range_succ, sum_range_succ, ih, cv_certX]; ring

/-! ### Limits -/

theorem tendsto_of_sq {u : ℕ → ℝ} {C : ℝ} (h : ∀ K, u K ^ 2 ≤ C * (1 / ((K : ℝ) + 1))) : Tendsto u atTop (𝓝 0) := by
  have h1 : Tendsto (fun K => u K ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) h (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)
  have h2 := h1.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2

theorem tendsto_certB (j : ℕ) : Tendsto (fun i : ℕ => ((certB i j * (i + 1) : ℚ) : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_sq (C := ((certD j ^ 2 : ℚ) : ℝ)) fun i => ?_
  have h := certB_sq_le i j
  have : (certB i j * ((i : ℚ) + 1)) ^ 2 ≤ certD j ^ 2 * (1 / (i + 1)) := by
    have e : 2 / 3 * (1 / ((i : ℚ) + 1) - 1 / (i + 2)) = 2 / (3 * ((i + 1) * (i + 2))) := by field_simp; ring
    rw [e, mul_comm, ← le_div_iff₀ (by positivity)] at h
    rw [mul_pow]
    calc _ ≤ certD j ^ 2 * (2 / (3 * (((i : ℚ) + 1) * (i + 2)))) / (2 * i + 3) * (i + 1) ^ 2 := by gcongr
      _ = certD j ^ 2 * (2 * (i + 1) / (3 * (i + 2) * (2 * i + 3))) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℚ) ≤ i := by positivity
        nlinarith
  have t := (Rat.cast_le (K := ℝ)).2 this
  push_cast at t ⊢
  exact t

theorem cv_nonneg {u v : ℕ → ℚ} (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j) (n : ℕ) : 0 ≤ cv u v n :=
  sum_nonneg fun j _ => mul_nonneg (hu j) (hv _)

theorem shift_nonneg {u : ℕ → ℚ} (hu : ∀ j, 0 ≤ u j) (j : ℕ) : 0 ≤ shift u j := by
  unfold shift; split_ifs; exacts [le_rfl, hu _]

theorem tendsto_bdA (n : ℕ) : Tendsto (fun K => ((bdA n K : ℚ) : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_finsetSum (range (n + 1)) fun j _ => tendsto_certB j).const_mul 8
  simp only [sum_const_zero, mul_zero] at h
  refine squeeze_zero (fun K => ?_) (fun K => ?_) h
  · unfold bdA
    exact_mod_cast mul_nonneg (by positivity) (cv_nonneg (certB_nonneg K) (certT_nonneg _) n)
  · have h1 : cv (certB K) (certT (K - 1)) n ≤ 2 * ∑ j ∈ range (n + 1), certB K j * (K + 1) := by
      unfold cv; rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h2 := certT_le (K - 1) (n - j)
      have h3 : ((K - 1 : ℕ) : ℚ) ≤ K + 1 := by
        have : K - 1 ≤ K + 1 := by omega
        exact_mod_cast this
      calc _ ≤ certB K j * (2 * (K + 1)) := mul_le_mul_of_nonneg_left (by linarith) (certB_nonneg _ _)
        _ = _ := by ring
    have h4 : ((K : ℚ) + 2) / (K + 1 / 2) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg K : (0 : ℚ) ≤ K)]
    have h5 : bdA n K ≤ 8 * ∑ j ∈ range (n + 1), certB K j * (K + 1) := by
      unfold bdA
      calc _ ≤ 4 * (2 * ∑ j ∈ range (n + 1), certB K j * ((K : ℚ) + 1)) :=
            mul_le_mul h4 h1 (cv_nonneg (certB_nonneg K) (certT_nonneg _) n) (by norm_num)
        _ = _ := by ring
    exact_mod_cast h5

theorem tendsto_bdC (n : ℕ) : Tendsto (fun K => ((bdC n K : ℚ) : ℝ)) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := (tendsto_finsetSum (range (n + 1)) fun j _ => tendsto_certB j).const_mul 2
  simp only [sum_const_zero, mul_zero] at h
  refine squeeze_zero (fun K => ?_) (fun K => ?_) h
  · unfold bdC
    exact_mod_cast mul_nonneg (by positivity) (cv_nonneg (shift_nonneg (certB_nonneg _)) (certT_nonneg _) n)
  · have h1 : cv (shift (certB K)) (certT (K + 1)) n ≤ 2 * ∑ j ∈ range (n + 1), certB K j * (K + 1) := by
      rw [← cv_shift]
      unfold cv; rw [mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h2 : shift (certT (K + 1)) (n - j) ≤ 2 * (K + 1) := by
        unfold shift
        split_ifs
        · positivity
        · exact_mod_cast certT_le (K + 1) (n - j - 1)
      calc _ ≤ certB K j * (2 * (K + 1)) := mul_le_mul_of_nonneg_left h2 (certB_nonneg _ _)
        _ = _ := by ring
    have h4 : ((K + 1 : ℕ) : ℚ) / ((K + 1 : ℕ) + 3 / 2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h5 : bdC n (K + 1) ≤ 2 * ∑ j ∈ range (n + 1), certB K j * (K + 1) := by
      unfold bdC
      rw [Nat.add_sub_cancel]
      calc _ ≤ 1 * (2 * ∑ j ∈ range (n + 1), certB K j * ((K : ℚ) + 1)) :=
            mul_le_mul h4 h1 (cv_nonneg (shift_nonneg (certB_nonneg _)) (certT_nonneg _) n) (by norm_num)
        _ = _ := by ring
    exact_mod_cast h5

/-- The first layer: `∑_i B_{ij} = 1`. -/
theorem tendsto_sum_certB (j : ℕ) : Tendsto (fun K : ℕ => ((∑ i ∈ range K, certB i j : ℚ) : ℝ)) atTop (𝓝 1) := by
  have hd : ∀ (j : ℕ) (K : ℕ), certB (K + j) j = certD j * certD K / (2 * ((K : ℚ) + j + 1) * (K + j + 2)) := by
    intro j K; unfold certB; rw [ite_eq_left (by omega), Nat.add_sub_cancel]; push_cast; rfl
  have key : ∀ j : ℕ, Tendsto (fun K : ℕ => ((∑ k ∈ range K, certB (k + j) j : ℚ) : ℝ)) atTop (𝓝 1) := by
    intro j
    induction j with
    | zero =>
      have h : ∀ K : ℕ, ∑ k ∈ range K, certB (k + 0) 0 = 1 - certD K / (K + 1) := by
        intro K
        induction K with
        | zero => simp [certD]
        | succ K ih =>
          rw [sum_range_succ, ih, hd, certD_succ, show certD 0 = 1 by simp [certD]]; push_cast; field_simp; ring
      simp only [h]
      have h2 : Tendsto (fun K : ℕ => ((certD K / (K + 1) : ℚ) : ℝ)) atTop (𝓝 0) := by
        refine tendsto_of_sq (C := 4 / 3) fun K => ?_
        have : (certD K / ((K : ℚ) + 1)) ^ 2 ≤ 4 / 3 * (1 / (K + 1)) := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          refine (certD_sq_le K).trans (le_of_sub_nonneg ?_)
          have : 4 / 3 * (1 / ((K : ℚ) + 1)) * (K + 1) ^ 2 - (4 * K + 3) / 3 = 1 / 3 := by field_simp; ring
          rw [this]; norm_num
        have t := (Rat.cast_le (K := ℝ)).2 this
        push_cast at t ⊢
        exact t
      simpa using tendsto_const_nhds.sub h2
    | succ j ih =>
      have h : ∀ K : ℕ, ∑ k ∈ range K, certB (k + (j + 1)) (j + 1) = ∑ k ∈ range K, certB (k + j) j -
          certD j / (j + 1) * (K * certD K / (2 * ((K : ℚ) + j + 1) * (K + j + 2))) := by
        intro K
        induction K with
        | zero => simp
        | succ K ih =>
          rw [sum_range_succ, sum_range_succ, ih, hd, hd, certD_succ, certD_succ]; push_cast; field_simp; ring
      simp only [h]
      have h2 : Tendsto (fun K : ℕ => ((K * certD K / (2 * ((K : ℚ) + j + 1) * (K + j + 2)) : ℚ) : ℝ)) atTop
          (𝓝 0) := by
        refine tendsto_of_sq (C := 4 / 3) fun K => ?_
        have : (K * certD K / (2 * ((K : ℚ) + j + 1) * (K + j + 2))) ^ 2 ≤ 4 / 3 * (1 / (K + 1)) := by
          have h0 : 0 ≤ (K : ℚ) * certD K / (2 * ((K : ℚ) + j + 1) * (K + j + 2)) := by
            have := certD_pos K; positivity
          have h3 : (K : ℚ) * certD K / (2 * ((K : ℚ) + j + 1) * (K + j + 2)) ≤ certD K / (K + 1) := by
            have := certD_pos K
            have hj : (0 : ℚ) ≤ j := by positivity
            have hK : (0 : ℚ) ≤ K := by positivity
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have : (K : ℚ) * (K + 1) ≤ 2 * ((K : ℚ) + j + 1) * (K + j + 2) := by nlinarith [mul_nonneg hj hK]
            calc _ = certD K * ((K : ℚ) * (K + 1)) := by ring
              _ ≤ _ := by gcongr
          refine (pow_le_pow_left₀ h0 h3 2).trans ?_
          rw [div_pow, div_le_iff₀ (by positivity)]
          refine (certD_sq_le K).trans (le_of_sub_nonneg ?_)
          have : 4 / 3 * (1 / ((K : ℚ) + 1)) * (K + 1) ^ 2 - (4 * K + 3) / 3 = 1 / 3 := by field_simp; ring
          rw [this]; norm_num
        have t := (Rat.cast_le (K := ℝ)).2 this
        push_cast at t ⊢
        exact t
      have h3 := ih.sub (h2.const_mul ((certD j / (j + 1) : ℚ) : ℝ))
      simp only [mul_zero, sub_zero] at h3
      convert h3 using 2
      push_cast; ring
  rw [← tendsto_add_atTop_iff_nat j]
  convert key j using 2 with K
  rw [add_comm K j, sum_range_add, sum_eq_zero fun i hi => ?_, zero_add]
  · simp only [add_comm]
  · unfold certB; rw [ite_eq_right (by simpa using hi)]

/-- The partial sums of the equations of `X`. -/
theorem tendsto_certX (n : ℕ) :
    Tendsto (fun K : ℕ => ((∑ i ∈ range K, cv (certB i) (certX i) n : ℚ) : ℝ)) atTop (𝓝 1) := by
  simp only [sum_cv_certX]
  push_cast
  have := ((tendsto_sum_certB n).add (tendsto_bdA n)).sub (tendsto_bdC n)
  simpa using this

end LowerDegrees.Disk
