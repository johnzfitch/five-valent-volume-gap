/-
The block sums of the amplitude `w₀ / √(1 + i)`: two neighbours differ by `O(η²)`. The sine waves as multiples of `w₀ sin (2 y log (1 + i))`.
-/
import PairingMeasurements.FrameBlock
import PairingMeasurements.FrameSlow

namespace PairingMeasurements.Frame

open Finset Radial SectorRow Box Wave

variable {D : Dat} {al be Δ : ℝ}

/-- The amplitude, normalised. -/
noncomputable def rho (D : Dat) (i : ℕ) : ℝ := w0 D i / ee i

lemma rho_slow (al be Δ : ℝ) (hbe : |be| ≤ al) : ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ K ∧ ∀ D, Par al be Δ D → D.Weight (wgt D) → ∀ m ≤ D.n, (∀ i < m, D.ell i ≤ D.A / 2) →
    (∀ i < m, c ≤ rho D i ∧ rho D i ≤ C) ∧ ∀ i < m, ∀ j ≤ i, |rho D i - rho D j| ≤ K * (((i : ℝ) - j) / (1 + j)) := by
  obtain ⟨c, C, hc, hC, h1⟩ := w0_bounds al be Δ hbe
  have hb := abs_le.1 hbe
  obtain ⟨K, hK, h2⟩ := om0_step al be Δ ((al + be + 1) / 2) hbe (by linarith) (by linarith)
  refine ⟨√c, √C, √C * (K + 1), Real.sqrt_pos.2 hc, Real.sqrt_pos.2 hC, by positivity, fun D hD hW m hm hA => ?_⟩
  have hs : sg D = (al + be + 1) / 2 := by unfold sg; rw [hD.al, hD.be]
  have hpos : ∀ i < m, 0 < rho D i := fun i hi => div_pos (w0_pos D hW (by omega)) (ee_pos i)
  have hrho : ∀ i < m, √c ≤ rho D i ∧ rho D i ≤ √C := fun i hi => by
    obtain ⟨a1, a2⟩ := h1 D hD i (by omega)
    have a2 := a2 (hA i hi)
    have e : rho D i ^ 2 = w0 D i ^ 2 * (1 + i) := by unfold rho; rw [div_pow, ee_sq]; field_simp
    have hx : (0 : ℝ) < 1 + i := by positivity
    rw [le_div_iff₀ hx] at a1
    rw [div_le_iff₀ hx] at a2
    exact ⟨Real.sqrt_le_iff.2 ⟨(hpos i hi).le, by rw [e]; exact a2⟩, Real.le_sqrt_of_sq_le (by rw [e]; exact a1)⟩
  refine ⟨hrho, fun i hi j hji => ?_⟩
  have hj : j < m := by omega
  have hlog : ∀ i < m, Real.log (rho D i) = Real.log (om0 D (sg D) i) - Real.log (D.z 0 (sg D)) + Real.log (1 + i) / 2 := fun i hi => by
    have e : om0 D (sg D) i = D.z 0 (sg D) * w0 D i := w0_eq D (by omega)
    unfold rho ee
    rw [e, Real.log_mul (z0_pos D 0).ne' (w0_pos D hW (by omega)).ne', Real.log_div (w0_pos D hW (by omega)).ne' (by positivity), Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_sqrt (by positivity)]
    ring
  have b1 := slow (X := fun i => Real.log (om0 D (sg D) i)) hK hji fun l hl1 hl2 => by rw [hs]; exact h2 D hD hW l (by omega) (hA _ (by omega))
  have hij : (j : ℝ) ≤ i := by exact_mod_cast hji
  have hj0 := j.cast_nonneg (α := ℝ)
  have b2 := log_ratio (show (0 : ℝ) < 1 + i by linarith) (show (0 : ℝ) < 1 + j by linarith)
  rw [min_eq_right (by linarith), show (1 : ℝ) + i - (1 + j) = i - j by ring, abs_of_nonneg (show (0 : ℝ) ≤ i - j by linarith)] at b2
  have b3 : |Real.log (rho D i) - Real.log (rho D j)| ≤ (K + 1) * (((i : ℝ) - j) / (1 + j)) := by
    rw [hlog i hi, hlog j hj]
    have h0 : 0 ≤ ((i : ℝ) - j) / (1 + j) := div_nonneg (by linarith) (by linarith)
    rw [mul_div_assoc] at b1
    have := abs_le.1 b1; have := abs_le.1 b2
    rw [abs_le]; constructor <;> linarith
  have hC' := Real.sqrt_pos.2 hC
  have b4 := exp_lip (M := Real.log √C) (Real.log_le_log (hpos i hi) (hrho i hi).2) (Real.log_le_log (hpos j hj) (hrho j hj).2)
  rw [Real.exp_log (hpos i hi), Real.exp_log (hpos j hj), Real.exp_log hC'] at b4
  rw [mul_assoc]
  exact b4.trans (mul_le_mul_of_nonneg_left b3 hC'.le)

/-- The block sum. -/
noncomputable def Wb (D : Dat) (m : ℕ) (η : ℝ) (r : ℕ) : ℝ := ∑ i ∈ range m with blk η i = r, w0 D i * ee i

lemma Wb_bounds (al be Δ : ℝ) (hbe : |be| ≤ al) : ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ K ∧ ∀ D, Par al be Δ D → D.Weight (wgt D) → ∀ m ≤ D.n, (∀ i < m, D.ell i ≤ D.A / 2) → ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ r : ℕ,
    Real.exp (-(r * η)) ≤ η ^ 2 → ((r + 1) * η ≤ Real.log (1 + (m : ℝ)) → c * η ≤ Wb D m η r ∧ Wb D m η r ≤ C * η) ∧ ((r + 1 + 1) * η ≤ Real.log (1 + (m : ℝ)) → |Wb D m η (r + 1) - Wb D m η r| ≤ K * η ^ 2) := by
  obtain ⟨c, C, K, hc, hC, hK, h⟩ := rho_slow al be Δ hbe
  refine ⟨c / 2, 3 / 2 * C, 12 * K + 4 * C, by positivity, by positivity, by positivity, fun D hD hW m hm hA η hη hη4 r hr => ?_⟩
  obtain ⟨h1, h2⟩ := h D hD hW m hm hA
  let μ : ℕ → ℝ := fun r => ∑ i ∈ range m with blk η i = r, 1 / (1 + (i : ℝ))
  have hterm : ∀ i, w0 D i * ee i = rho D i * (1 / (1 + (i : ℝ))) := fun i => by
    unfold rho; rw [← ee_sq]; have := (ee_pos i).ne'; field_simp
  have hμ : ∀ r' : ℕ, r ≤ r' → (r' + 1) * η ≤ Real.log (1 + (m : ℝ)) → |μ r' - η| ≤ 2 * η ^ 2 := fun r' hr' hm' => by
    refine (block_sum hη hm').trans (mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) hr) (by norm_num))
    have : (r : ℝ) ≤ r' := by exact_mod_cast hr'
    nlinarith
  have hmem : ∀ {r' i}, i ∈ (range m).filter (fun i => blk η i = r') → i < m ∧ blk η i = r' := fun h => ⟨mem_range.1 (mem_filter.1 h).1, (mem_filter.1 h).2⟩
  constructor
  · intro hm1
    have a := abs_le.1 (hμ r le_rfl hm1)
    have q : 2 * η ^ 2 ≤ η / 2 := by nlinarith
    constructor
    · calc _ ≤ c * μ r := by have : η / 2 ≤ μ r := by linarith
                             nlinarith
        _ ≤ _ := by unfold Wb; rw [mul_sum]; exact sum_le_sum fun i hi => by rw [hterm]; exact mul_le_mul_of_nonneg_right (h1 i (hmem hi).1).1 (by positivity)
    · calc _ ≤ C * μ r := by unfold Wb; rw [mul_sum]; exact sum_le_sum fun i hi => by rw [hterm]; exact mul_le_mul_of_nonneg_right (h1 i (hmem hi).1).2 (by positivity)
        _ ≤ _ := by have : μ r ≤ 3 / 2 * η := by linarith
                    nlinarith
  · intro hm2
    have hr0 : (0 : ℝ) ≤ r := r.cast_nonneg
    have a := abs_le.1 (hμ r le_rfl (by nlinarith))
    have a' := abs_le.1 (hμ (r + 1) (by omega) (by push_cast; exact hm2))
    have q : 2 * η ^ 2 ≤ η / 2 := by nlinarith
    have hne : ((range m).filter fun i => blk η i = r).Nonempty := by
      by_contra hc
      rw [not_nonempty_iff_eq_empty] at hc
      have : μ r = 0 := by simp only [μ]; rw [hc, sum_empty]
      linarith
    obtain ⟨j₀, hj₀⟩ := hne
    obtain ⟨j1, j2⟩ := hmem hj₀
    have hdist : ∀ i < m, blk η i = r ∨ blk η i = r + 1 → |rho D i - rho D j₀| ≤ K * (4 * η) := fun i hi hb => by
      have key : ∀ i j : ℕ, j ≤ i → Real.log (1 + (i : ℝ)) - Real.log (1 + j) ≤ 2 * η → ((i : ℝ) - j) / (1 + j) ≤ 4 * η := fun i j hji hl => by
        have k1 := Real.exp_le_exp.2 hl
        have hj : (0 : ℝ) < 1 + j := by positivity
        rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_log hj] at k1
        have k2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := 2 * η) (by rw [abs_of_pos (by linarith)]; linarith))).2
        rw [abs_of_pos (by linarith)] at k2
        have k3 : ((i : ℝ) - j) / (1 + j) = (1 + (i : ℝ)) / (1 + j) - 1 := by field_simp; ring
        rw [k3]; linarith
      obtain ⟨b1, b2⟩ := (blk_iff hη j₀ r).1 j2
      have b3 : r * η ≤ Real.log (1 + (i : ℝ)) ∧ Real.log (1 + (i : ℝ)) < (r + 2) * η := by
        rcases hb with hb | hb
        · have := (blk_iff hη i _).1 hb; constructor <;> nlinarith [this.1, this.2]
        · have := (blk_iff hη i _).1 hb; push_cast at this; constructor <;> nlinarith [this.1, this.2]
      rcases le_total j₀ i with hij | hij
      · exact (h2 i hi j₀ hij).trans (mul_le_mul_of_nonneg_left (key i j₀ hij (by nlinarith [b3.1, b3.2])) hK)
      · rw [abs_sub_comm]
        exact (h2 j₀ j1 i hij).trans (mul_le_mul_of_nonneg_left (key j₀ i hij (by nlinarith [b3.1, b3.2])) hK)
    have hdev : ∀ r', r' = r ∨ r' = r + 1 → |Wb D m η r' - rho D j₀ * μ r'| ≤ K * (4 * η) * μ r' := fun r' hr' => by
      unfold Wb
      simp only [μ]
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      rw [hterm, ← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (1 + i) by positivity)]
      exact mul_le_mul_of_nonneg_right (hdist i (hmem hi).1 (by rw [(hmem hi).2]; exact hr')) (by positivity)
    have d1 := hdev r (Or.inl rfl)
    have d2 := hdev (r + 1) (Or.inr rfl)
    obtain ⟨e1, e2⟩ := h1 j₀ j1
    have d3 : |rho D j₀ * μ (r + 1) - rho D j₀ * μ r| ≤ C * (4 * η ^ 2) := by
      rw [← mul_sub, abs_mul, abs_of_pos (hc.trans_le e1)]
      exact mul_le_mul e2 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hC.le
    have d4 : K * (4 * η) * μ r ≤ K * (4 * η) * (3 / 2 * η) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have d5 : K * (4 * η) * μ (r + 1) ≤ K * (4 * η) * (3 / 2 * η) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have := abs_le.1 d1; have := abs_le.1 d2; have := abs_le.1 d3
    rw [abs_le]; constructor <;> linarith

/-- The phase that makes the waves equal to `sin (2 y log (1 + i))` at the right end. -/
noncomputable def pha (D : Dat) (y : ℝ) : ℝ := ph D y D.n - 2 * y * Real.log (1 + D.n)

lemma pha_bound (al be Y : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Dat, D.al = al → D.be = be → ∀ y, |y| ≤ Y → |pha D y| ≤ C * |y| := by
  obtain ⟨C, hC, h⟩ := ph_ratio Y al be
  refine ⟨C, hC, fun D h1 h2 y hy => ?_⟩
  have := h D h1 h2 y hy 0 D.n (Nat.zero_le _)
  rw [ph_zero] at this
  simp only [Nat.cast_zero, add_zero, Real.log_one, sub_zero, zero_add, div_one] at this
  exact this

lemma us_sine (al be Y : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Dat, D.al = al → D.be = be → ∀ y, |y| ≤ Y → ∀ i < D.n,
    |us D y (pha D y) i - Real.exp (lr D y D.n) * (w0 D i * Real.sin (2 * y * Real.log (1 + (i : ℝ))))| ≤ C * (|w0 D i| / (1 + i)) ∧ |lr D y D.n| ≤ 4 * Y ^ 2 := by
  obtain ⟨C, hC, h⟩ := ph_ratio Y al be
  refine ⟨Real.exp (4 * Y ^ 2) * (4 * Y ^ 2 + C * |Y|), by positivity, fun D h1 h2 y hy i hi => ?_⟩
  have lr0 : ∀ i, |lr D y i| ≤ 4 * Y ^ 2 := fun i => by
    have := lr_ratio Y D hy (Nat.zero_le i)
    rw [lr_zero, sub_zero] at this; simpa using this
  refine ⟨?_, lr0 _⟩
  have hx : (0 : ℝ) < 1 + i := by positivity
  have a1 := h D h1 h2 y hy i D.n hi.le
  have a2 := lr_ratio Y D hy hi.le
  have hY : |y| ≤ |Y| := hy.trans (le_abs_self Y)
  have b1 : |Real.sin (ph D y i - pha D y) - Real.sin (2 * y * Real.log (1 + (i : ℝ)))| ≤ C * |Y| / (1 + i) := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    have : ph D y i - pha D y - 2 * y * Real.log (1 + (i : ℝ)) = -(ph D y D.n - ph D y i - 2 * y * (Real.log (1 + D.n) - Real.log (1 + i))) := by unfold pha; ring
    rw [this, abs_neg]
    have a3 := a1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY hC) (show (0 : ℝ) ≤ i + 1 by positivity))
    rwa [add_comm (i : ℝ) 1] at a3
  have b2 : |Real.exp (lr D y i) - Real.exp (lr D y D.n)| ≤ Real.exp (4 * Y ^ 2) * (4 * Y ^ 2 / (1 + i)) := by
    refine (exp_lip ((le_abs_self _).trans (lr0 i)) ((le_abs_self _).trans (lr0 _))).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [abs_sub_comm, add_comm 1 (i : ℝ)]; exact a2
  have e : us D y (pha D y) i - Real.exp (lr D y D.n) * (w0 D i * Real.sin (2 * y * Real.log (1 + (i : ℝ)))) =
      w0 D i * (Real.exp (lr D y i) * (Real.sin (ph D y i - pha D y) - Real.sin (2 * y * Real.log (1 + (i : ℝ)))) + (Real.exp (lr D y i) - Real.exp (lr D y D.n)) * Real.sin (2 * y * Real.log (1 + (i : ℝ)))) := by
    unfold us md; ring
  rw [e, abs_mul]
  have b3 : |Real.exp (lr D y i) * (Real.sin (ph D y i - pha D y) - Real.sin (2 * y * Real.log (1 + (i : ℝ)))) + (Real.exp (lr D y i) - Real.exp (lr D y D.n)) * Real.sin (2 * y * Real.log (1 + (i : ℝ)))| ≤
      Real.exp (4 * Y ^ 2) * (C * |Y| / (1 + i)) + Real.exp (4 * Y ^ 2) * (4 * Y ^ 2 / (1 + i)) * 1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.2 ((le_abs_self _).trans (lr0 i))) b1 (abs_nonneg _) (Real.exp_pos _).le
    · rw [abs_mul]; exact mul_le_mul b2 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left b3 (abs_nonneg _)).trans (le_of_eq (by ring))

end PairingMeasurements.Frame
