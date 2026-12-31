/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the tail of the reference solution `X`,
`∑_{i + l = h} X_{i,l}²/(2i + 3) ≤ 5/h²` for `h > 1024` (eq:tailref), and sums over antidiagonals.
-/
import LowerDegrees.DiskSeries

namespace LowerDegrees.Disk

open Finset Filter Topology

theorem certX_zero_right {i : ℕ} (hi : 1 ≤ i) : certX i 0 = 9 / (2 * i + 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  rw [certX_eq]
  simp only [shift, ↓reduceIte, Nat.add_sub_cancel, certT, Nat.succ_ne_zero]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · norm_num
  · have : (0 : ℚ) < p := by exact_mod_cast hp
    rw [ite_eq_right (by omega)]; push_cast; field_simp; ring

theorem certX_zero_left {l : ℕ} (hl : 1 ≤ l) : certX 0 l = -(4 / (5 * (l : ℚ) ^ 2)) := by
  obtain ⟨p, rfl⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
  rw [certX_eq]
  simp only [shift, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, certT]
  push_cast; field_simp; ring

/-- `X` for `i, l ≥ 1`, with `h = i + l`. -/
theorem certX_pos {i l : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l) (h : ℚ) (hh : h = i + l) :
    certX i l = 2 / h ^ 2 * (-(18 * (i ^ 2 + 3 * i - 1) / ((2 * i + 1) * (2 * i + 5)))) +
      2 * ((2 * h - 1) / (h ^ 2 * (h - 1) ^ 2)) * ((3 * i ^ 3 + 6 * i ^ 2 - 10 * i + 4) / (2 * i + 1)) := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, l = q + 1 := ⟨l - 1, by omega⟩
  have h1 : h = p + q + 2 := by rw [hh]; push_cast; ring
  have h2 : certT p (q + 1) = 2 * (p : ℚ) ^ 3 / (p + q + 1) ^ 2 := by
    unfold certT
    split_ifs with h0
    · subst h0; simp
    · push_cast; ring_nf
  rw [certX_eq]
  simp only [shift, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h2]
  unfold certT
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  subst h1
  have h3 : (p : ℚ) + q + 2 - 1 = p + q + 1 := by ring
  rw [h3]
  have h4 : ((p + 1 + 1 : ℕ) : ℚ) + q = p + q + 2 := by push_cast; ring
  have h5 : ((p + 1 : ℕ) : ℚ) + (q + 1 : ℕ) = p + q + 2 := by push_cast; ring
  have h6 : ((p + 1 : ℕ) : ℚ) + q = p + q + 1 := by push_cast; ring
  rw [h4, h5, h6]
  push_cast
  field_simp
  ring

theorem certX_sq_le {i l : ℕ} (h : ℚ) (hh : h = i + l) (h0 : 1024 < h) (hl : 1 ≤ l) :
    certX i l ^ 2 ≤ 81 / h ^ 4 + 37 * (i + 1) ^ 4 / h ^ 6 := by
  have hp : 0 < h := by linarith
  have hB : 0 ≤ 37 * ((i : ℚ) + 1) ^ 4 / h ^ 6 := by positivity
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [certX_zero_left hl]
    have : h = l := by rw [hh]; simp
    rw [← this]
    have e : (-(4 / (5 * h ^ 2))) ^ 2 = 16 / 25 / h ^ 4 := by field_simp; norm_num
    have : 16 / 25 / h ^ 4 ≤ 81 / h ^ 4 := by gcongr; norm_num
    rw [e]; linarith
  have hi' : (1 : ℚ) ≤ i := by exact_mod_cast hi
  rw [certX_pos hi hl h hh]
  set S := 18 * ((i : ℚ) ^ 2 + 3 * i - 1) / ((2 * i + 1) * (2 * i + 5)) with hS
  set V := (3 * (i : ℚ) ^ 3 + 6 * i ^ 2 - 10 * i + 4) / (2 * i + 1) with hV
  have s0 : 0 ≤ S := div_nonneg (by nlinarith) (by positivity)
  have s1 : S ≤ 9 / 2 := by rw [hS, div_le_iff₀ (by positivity)]; nlinarith
  have v0 : 0 ≤ V := div_nonneg (by nlinarith [mul_nonneg (sub_nonneg.2 hi') (sq_nonneg (i : ℚ))]) (by positivity)
  have v1 : V ≤ 3 / 2 * (i + 1) ^ 2 := by
    rw [hV, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (sub_nonneg.2 hi') (sq_nonneg (i : ℚ))]
  have hh1 : 0 < h - 1 := by linarith
  have w1 : (2 * h - 1) / (h ^ 2 * (h - 1) ^ 2) ≤ 101 / 50 / h ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * h - 1) * h ≤ 101 / 50 * (h - 1) ^ 2 := by nlinarith
    calc _ = (2 * h - 1) * h * h ^ 2 := by ring
      _ ≤ 101 / 50 * (h - 1) ^ 2 * h ^ 2 := by gcongr
      _ = _ := by ring
  have w0 : 0 ≤ (2 * h - 1) / (h ^ 2 * (h - 1) ^ 2) := div_nonneg (by linarith) (by positivity)
  set a := 2 / h ^ 2 * S with ha
  set b := 2 * ((2 * h - 1) / (h ^ 2 * (h - 1) ^ 2)) * V with hb
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  have a1 : a ≤ 9 / h ^ 2 := by
    calc a ≤ 2 / h ^ 2 * (9 / 2) := by rw [ha]; gcongr
      _ = _ := by ring
  have b1 : b ≤ 303 / 50 * (i + 1) ^ 2 / h ^ 3 := by
    calc b ≤ 2 * (101 / 50 / h ^ 3) * (3 / 2 * (i + 1) ^ 2) := by rw [hb]; gcongr
      _ = _ := by ring
  have a2 := pow_le_pow_left₀ a0 a1 2
  have b2 := pow_le_pow_left₀ b0 b1 2
  have e1 : (9 / h ^ 2) ^ 2 = 81 / h ^ 4 := by rw [div_pow]; ring
  have e2 : (303 / 50 * ((i : ℚ) + 1) ^ 2 / h ^ 3) ^ 2 ≤ 37 * (i + 1) ^ 4 / h ^ 6 := by
    have : (303 / 50 * ((i : ℚ) + 1) ^ 2 / h ^ 3) ^ 2 = (303 / 50) ^ 2 * (i + 1) ^ 4 / h ^ 6 := by
      rw [div_pow]; ring
    rw [this]; gcongr; norm_num
  have e3 : (2 / h ^ 2 * -S + b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by rw [ha]; ring
  rw [e3]
  have := mul_nonneg a0 b0
  linarith

theorem sum_cubes (h : ℕ) : ∑ i ∈ range h, ((i : ℚ) + 1) ^ 3 = (h : ℚ) ^ 2 * (h + 1) ^ 2 / 4 := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ, ih]; push_cast; ring

/-- (eq:tailref) on one antidiagonal -/
theorem certX_diag {h : ℕ} (hh : 1024 < h) :
    ∑ i ∈ range (h + 1), certX i (h - i) ^ 2 / (2 * i + 3) ≤ 5 / (h : ℚ) ^ 2 := by
  have h0 : (1024 : ℚ) < h := by exact_mod_cast hh
  have hp : (0 : ℚ) < h := by linarith
  rw [sum_range_succ, Nat.sub_self, certX_zero_right (by omega)]
  have h1 : ∑ i ∈ range h, certX i (h - i) ^ 2 / (2 * (i : ℚ) + 3) ≤
      ∑ i ∈ range h, (27 / (h : ℚ) ^ 4 + 37 / 2 / (h : ℚ) ^ 6 * ((i : ℚ) + 1) ^ 3) := by
    refine sum_le_sum fun i hi => ?_
    have hi' : i < h := by simpa using hi
    have h2 := certX_sq_le (i := i) (l := h - i) h (by rw [Nat.cast_sub hi'.le]; ring) h0 (by omega)
    have hi0 : (0 : ℚ) ≤ i := by positivity
    calc _ ≤ (81 / (h : ℚ) ^ 4 + 37 * (i + 1) ^ 4 / (h : ℚ) ^ 6) / (2 * i + 3) := by gcongr
      _ = 81 / (h : ℚ) ^ 4 / (2 * i + 3) + 37 / (h : ℚ) ^ 6 * (i + 1) ^ 3 * ((i + 1) / (2 * i + 3)) := by
          field_simp
      _ ≤ 81 / (h : ℚ) ^ 4 / 3 + 37 / (h : ℚ) ^ 6 * (i + 1) ^ 3 * (1 / 2) := by
          have : ((i : ℚ) + 1) / (2 * i + 3) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          gcongr
          linarith
      _ = _ := by ring
  rw [sum_add_distrib, ← mul_sum, sum_cubes, sum_const, card_range, nsmul_eq_mul] at h1
  have h3 : (9 / (2 * (h : ℚ) + 1)) ^ 2 / (2 * h + 3) ≤ 81 / 8 / (h : ℚ) ^ 3 := by
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (0 : ℚ) ≤ (h : ℚ) ^ 2 := by positivity
    nlinarith
  have h4 : (h : ℚ) * (27 / (h : ℚ) ^ 4) + 37 / 2 / (h : ℚ) ^ 6 * ((h : ℚ) ^ 2 * (h + 1) ^ 2 / 4) +
      81 / 8 / (h : ℚ) ^ 3 ≤ 5 / (h : ℚ) ^ 2 := by
    have : 5 / (h : ℚ) ^ 2 - ((h : ℚ) * (27 / (h : ℚ) ^ 4) + 37 / 2 / (h : ℚ) ^ 6 * ((h : ℚ) ^ 2 * (h + 1) ^ 2 / 4) +
      81 / 8 / (h : ℚ) ^ 3) = (3 * (h : ℚ) ^ 2 - 371 * h - 37) / (8 * (h : ℚ) ^ 4) := by field_simp; ring
    have h5 : 0 ≤ (3 * (h : ℚ) ^ 2 - 371 * h - 37) / (8 * (h : ℚ) ^ 4) := div_nonneg (by nlinarith) (by positivity)
    linarith
  linarith

/-! ### Sums over antidiagonals -/

theorem hasSum_tail {H : ℕ} (hH : 1 ≤ H) :
    HasSum (fun h : ℕ => if h ≤ H then (0 : ℝ) else 1 / ((h : ℝ) - 1) - 1 / h) (1 / H) := by
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have h : ∀ n, ∑ h ∈ range (n + (H + 1)), (if h ≤ H then (0 : ℝ) else 1 / ((h : ℝ) - 1) - 1 / h) =
        1 / H - 1 / ((n : ℝ) + H) := by
      intro n
      induction n with
      | zero => rw [zero_add, sum_eq_zero fun i hi => ite_eq_left (by simpa [Nat.lt_succ_iff] using hi)]; simp
      | succ n ih =>
        rw [show n + 1 + (H + 1) = n + (H + 1) + 1 by ring, sum_range_succ, ih, ite_eq_right (by omega)]
        push_cast; ring_nf
    rw [← tendsto_add_atTop_iff_nat (H + 1)]
    simp only [h]
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + H)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub this
  · intro h
    split_ifs with g
    · exact le_rfl
    · have : (H : ℝ) + 1 ≤ h := by exact_mod_cast (by omega : H + 1 ≤ h)
      show (0 : ℝ) ≤ _
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- A nonnegative family on pairs, from bounds on its antidiagonals. -/
theorem pair_sum {F : ℕ × ℕ → ℝ} (hF : ∀ p, 0 ≤ F p) {u : ℕ → ℝ} {c : ℝ} (hu : HasSum u c)
    (h : ∀ h, ∑ i ∈ range (h + 1), F (i, h - i) ≤ u h) : ∃ e, HasSum F e ∧ e ≤ c := by
  have h' : ∀ n, ∑ p ∈ antidiagonal n, F p ≤ u n := fun n => by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; exact h n
  have h0 : ∀ n, 0 ≤ ∑ p ∈ antidiagonal n, F p := fun n => sum_nonneg fun p _ => hF p
  have e1 : ∀ n, ∑' q : antidiagonal n, F q = ∑ p ∈ antidiagonal n, F p := fun n => by
    rw [tsum_fintype]; exact Finset.sum_coe_sort (antidiagonal n) F
  have s1 : Summable fun q : Σ n : ℕ, antidiagonal n => F q.2 := by
    rw [summable_sigma_of_nonneg fun q => hF _]
    refine ⟨fun n => (hasSum_fintype _).summable, ?_⟩
    simp only [e1]
    exact Summable.of_nonneg_of_le h0 h' hu.summable
  have s2 : Summable F := by
    rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff]; exact s1
  refine ⟨_, s2.hasSum, ?_⟩
  have e2 : ∑' p, F p = ∑' q : Σ n : ℕ, antidiagonal n, F q.2 :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).tsum_eq F).symm
  rw [e2, s1.tsum_sigma]
  simp only [e1]
  rw [← hu.tsum_eq]
  exact (Summable.of_nonneg_of_le h0 h' hu.summable).tsum_le_tsum h' hu.summable

end LowerDegrees.Disk
