/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4: the first layer after the correction, (4.5)
and (4.7): its cost is bounded.
-/
import LowerDegrees.SimCoef

namespace LowerDegrees

open Finset Polynomial SharpSlope ThreeSpin

/-! ### Sums -/

theorem sim_sum_sq (M : ℕ) : ∑ n ∈ Icc 1 M, 1 / (n : ℝ) ^ 2 ≤ 3 := by
  have := sim_row M (n := 1) le_rfl
  rw [Nat.cast_one, div_one] at this
  refine le_trans (sum_le_sum fun n hn => ?_) this
  rw [max_eq_right (mem_Icc.1 hn).1]

theorem sim_sum_cube (M : ℕ) : ∑ n ∈ Icc 1 M, 1 / (n : ℝ) ^ 3 ≤ 3 := by
  refine le_trans (sum_le_sum fun n hn => ?_) (sim_sum_sq M)
  have : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ this (by norm_num))

/-- `∑_{n ≤ T} n ≤ T²`. -/
theorem sim_sum_low (M : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ∑ n ∈ Icc 1 M, (if (n : ℝ) ≤ T then (n : ℝ) else 0) ≤ T ^ 2 := by
  rw [← sum_filter]
  have h1 : ∀ n ∈ (Icc 1 M).filter (fun n : ℕ => (n : ℝ) ≤ T), (n : ℝ) ≤ T := fun n hn => (mem_filter.1 hn).2
  refine (sum_le_card_nsmul _ _ T h1).trans ?_
  have h2 : (Icc 1 M).filter (fun n : ℕ => (n : ℝ) ≤ T) ⊆ Icc 1 ⌊T⌋₊ := by
    intro n hn
    obtain ⟨h3, h4⟩ := mem_filter.1 hn
    exact mem_Icc.2 ⟨(mem_Icc.1 h3).1, Nat.le_floor h4⟩
  have h3 := card_le_card h2
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h3
  have h4 : ((#((Icc 1 M).filter fun n : ℕ => (n : ℝ) ≤ T) : ℕ) : ℝ) ≤ T :=
    le_trans (by exact_mod_cast h3) (Nat.floor_le hT)
  rw [nsmul_eq_mul, sq]
  exact mul_le_mul_of_nonneg_right h4 hT

theorem sim_step_rpow {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ (-1 - s) ≤ 1 / s * ((n : ℝ) ^ (-s) - ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set x : ℝ := ((n + 1 : ℕ) : ℝ) with hx
  have hnx : (n : ℝ) = x * (1 - 1 / x) := by rw [mul_sub, mul_one_div_cancel m0.ne', hx]; push_cast; ring
  have h0 : 0 < 1 - 1 / x := by
    have : 0 < x * (1 - 1 / x) := by rw [← hnx]; exact n0
    exact pos_of_mul_pos_right this m0.le
  have h1 : 1 + s / x ≤ (1 - 1 / x) ^ (-s) := by
    rw [Real.rpow_def_of_pos h0]
    have a1 := Real.add_one_le_exp (Real.log (1 - 1 / x) * -s)
    have a2 := Real.log_le_sub_one_of_pos h0
    have a3 := mul_le_mul_of_nonneg_right a2 hs.le
    have : s / x = 1 / x * s := by ring
    linarith
  have e1 : (n : ℝ) ^ (-s) = x ^ (-s) * (1 - 1 / x) ^ (-s) := by rw [hnx, Real.mul_rpow m0.le h0.le]
  have e2 : x ^ (-1 - s) = x ^ (-s) / x := by
    rw [show -1 - s = -s - 1 by ring, Real.rpow_sub_one m0.ne']
  have p : 0 < x ^ (-s) := Real.rpow_pos_of_pos m0 _
  rw [e1, e2, one_div, ← div_eq_inv_mul, le_div_iff₀ hs]
  have := mul_le_mul_of_nonneg_left h1 p.le
  have e3 : x ^ (-s) / x * s = x ^ (-s) * (s / x) := by ring
  rw [e3]; linarith

/-- `∑_{n > T} n^{-1-s} ≲ T^{-s}`. -/
theorem sim_sum_high {s T : ℝ} (hs : 0 < s) (hT : 0 < T) (M : ℕ) :
    ∑ n ∈ Icc 1 M, (if (n : ℝ) ≤ T then 0 else (n : ℝ) ^ (-1 - s)) ≤ (1 + 1 / s) * T ^ (-s) := by
  have Tp : 0 < T ^ (-s) := Real.rpow_pos_of_pos hT _
  have key : ∑ n ∈ Icc 1 M, (if (n : ℝ) ≤ T then 0 else (n : ℝ) ^ (-1 - s)) ≤
      if (M : ℝ) ≤ T then 0 else (1 + 1 / s) * T ^ (-s) - 1 / s * (M : ℝ) ^ (-s) := by
    induction M with
    | zero => simp [hT.le]
    | succ M ih =>
      rw [sum_Icc_succ_top (by omega)]
      by_cases h1 : ((M + 1 : ℕ) : ℝ) ≤ T
      · have h2 : (M : ℝ) ≤ T := by push_cast at h1; linarith
        rw [ite_eq_left h2] at ih
        rw [ite_eq_left h1, ite_eq_left h1]; linarith
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : (M : ℝ) ≤ T
        · rw [ite_eq_left h2] at ih
          have x1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
          have a1 : ((M + 1 : ℕ) : ℝ) ^ (-1 - s) ≤ ((M + 1 : ℕ) : ℝ) ^ (-s) :=
            Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
          have a2 : ((M + 1 : ℕ) : ℝ) ^ (-s) ≤ T ^ (-s) :=
            Real.rpow_le_rpow_of_nonpos hT (not_le.1 h1).le (by linarith)
          have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 1 / s)
          linarith
        · rw [ite_eq_right h2] at ih
          have : 1 ≤ M := by
            rcases Nat.eq_zero_or_pos M with rfl | h
            · exact absurd (by simpa using hT.le) h2
            · exact h
          linarith [sim_step_rpow hs this]
  refine key.trans ?_
  split_ifs
  · positivity
  · have : 0 ≤ 1 / s * (M : ℝ) ^ (-s) := by positivity
    linarith

theorem sim_rpow_half {n : ℕ} (hn : 1 ≤ n) : ((n : ℝ)) ^ (-(3 / 2) : ℝ) = 1 / √(n : ℝ) * (1 / n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (-(3 / 2) : ℝ) = -(1 / 2) + -1 by norm_num, Real.rpow_add n0, Real.rpow_neg n0.le,
    ← Real.sqrt_eq_rpow, Real.rpow_neg_one, one_div, one_div]

section
variable {ν : ℤ → ℚ} {b m a : ℕ} {N : ℕ → ℝ} {K c ε δ : ℝ}

/-- The correction vanishes past the cutoff. -/
theorem simCorr_cut {g : ℝ} (hg : 0 ≤ g) (r i l : ℕ) (h : 1 ≤ g * (i : ℝ) ^ 2) :
    simCorr ν b m a g r i l = 0 := by
  have up : ∀ k : ℕ, i ≤ k → 1 ≤ g * (k : ℝ) ^ 2 := fun k hk =>
    h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hk) 2) hg)
  rw [simCorr, simA_cut m _ h, simA_cut m _ (up (i + 1) (by omega)), simA_cut m _ (up (i + 2) (by omega)),
    simA_cut m _ (up (i + 1) (by omega))]
  simp

/-- The first difference at `l = 0`. -/
theorem simE_first (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    |simE (simPhi m) (n - 1) 0 - simE (simPhi m) n 0 - 1 / √(n : ℝ) * (1 / n) * -simGamma m| ≤
      C * (1 / √(n : ℝ) * (1 / n) ^ 2) := by
  obtain ⟨D, hD, h⟩ := simExp_sqrt
  have γ0 : 0 ≤ simGamma m := by unfold simGamma; positivity
  refine ⟨2 * simGamma m * (D + 2), by positivity, fun n hn => ?_⟩
  rcases hn.eq_or_lt with rfl | hn2
  · have e : simE (simPhi m) 1 0 = -2 * simGamma m := by
      rw [simE, ite_eq_left (by omega)]; simp [simPhi_zero]
    rw [Nat.sub_self, simE_zero, e]
    simp only [Nat.cast_one, Real.sqrt_one, div_one, one_pow, mul_one, one_mul]
    rw [show 0 - -2 * simGamma m - -simGamma m = 3 * simGamma m by ring, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg γ0 hD]
  · have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have e0 : simE (simPhi m) n 0 = 1 / √(n : ℝ) * (-2 * simGamma m) := by
      rw [simE, ite_eq_left (by omega), Nat.cast_zero, zero_div, simPhi_zero]
    have e1 : simE (simPhi m) (n - 1) 0 =
        1 / √(n : ℝ) * (1 / √(1 + -(1 / (n : ℝ))) * (-2 * simGamma m)) := by
      rw [simE, ite_eq_left (by omega), sim_pred_eval _ hn2, Nat.cast_zero, zero_div, zero_div, simPhi_zero,
        sub_eq_add_neg]
    rw [e0, e1]
    set v := 1 / (n : ℝ) with hv
    have v0 : 0 < v := by positivity
    have v1 : v ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) n0
    have h1 := h (-v) (by rw [abs_neg, abs_of_pos v0]; exact v1)
    rw [abs_neg, abs_of_pos v0] at h1
    have h2 : |1 / √(1 + -v) - 1 - v / 2| ≤ (D + 2) * v ^ 2 := by
      have v3 : v ^ 3 ≤ v ^ 2 := by nlinarith [sq_nonneg v]
      have := mul_le_mul_of_nonneg_left v3 hD
      rw [abs_le] at h1 ⊢
      constructor <;> nlinarith [h1.1, h1.2, sq_nonneg v]
    have e : 1 / √(n : ℝ) * (1 / √(1 + -v) * (-2 * simGamma m)) - 1 / √(n : ℝ) * (-2 * simGamma m) -
        1 / √(n : ℝ) * v * -simGamma m =
        -(1 / √(n : ℝ) * (2 * simGamma m) * (1 / √(1 + -v) - 1 - v / 2)) := by ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    ring

set_option maxHeartbeats 800000 in
/-- The correction in the first layer. -/
theorem simCorr_zero (hm : 1 ≤ m) (hK : 0 < K) (hd : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : ℤ → ℚ} {b a : ℕ} {N : ℕ → ℝ}, SimDelta K c δ → Profile ν b m a N K c ε → a < b →
    ∀ r ≤ a, ∀ i ≤ r, |simCorr ν b m a (simCutG δ N r) r i 0 -
        1 / √((i + 1 : ℕ) : ℝ) * (1 / ((i + 1 : ℕ) : ℝ)) * -simGamma m| ≤
      C * (1 / √((i + 1 : ℕ) : ℝ) * ((1 / ((i + 1 : ℕ) : ℝ)) ^ 2 + simCutG δ N r * (i + 1 : ℕ))) := by
  obtain ⟨E, hE⟩ := simLocal_exists (φ := simPhi m) rfl
  obtain ⟨P, hP, hp⟩ := simP_cut (c := c) (ε := ε) hm hK hd
  obtain ⟨F, hF, hf⟩ := simE_first m
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have E0 := hE.nonneg
  have γ0 : 0 ≤ simGamma m := by unfold simGamma; positivity
  set κ : ℝ := ((m : ℝ) ^ 2 - 1 / 4) / 2 with hκ
  have κ0 : 0 ≤ κ := by rw [hκ]; nlinarith
  obtain ⟨T, hT⟩ : ∃ T, T = E + P + F + κ + simGamma m + K * δ ^ 2 + 100 := ⟨_, rfl⟩
  have Kd : 0 < K * δ ^ 2 := by positivity
  have T0 : 0 ≤ T := by rw [hT]; positivity
  refine ⟨4 * T ^ 2 + T, by positivity, fun {ν b a N} hδ h hab r hr i hir => ?_⟩
  have g0 : 0 ≤ simCutG δ N r := by unfold simCutG; positivity
  obtain ⟨n, hn⟩ : ∃ n, n = i + 1 := ⟨_, rfl⟩
  have n1 : 1 ≤ n := by omega
  have nR : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have q0 := (simQ_near (n := n) (t := i) hδ h hr n1 (by omega)).2
  have p0 := (hp hδ h hab r hr n n1 (by omega)).1
  have ff := hf n n1
  rw [simCorr, ite_eq_right (by omega), add_zero, ← hn, mul_zero, Nat.sub_zero]
  have ei : simA m (simCutG δ N r) i 0 = simA m (simCutG δ N r) (n - 1) 0 := by congr 1; omega
  have ep : simP b m i = simP b m (n - 1) := by congr 1; omega
  rw [ei, ep]
  simp only [simA]
  generalize linkV ν b m a (r - i) = Q0 at *
  generalize simCutG δ N r = g at *
  obtain ⟨v, hv⟩ : ∃ v, v = 1 / (n : ℝ) := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  have nv : (n : ℝ) * v = 1 := by rw [hv]; field_simp
  have v1 : v ≤ 1 := by rw [hv, div_le_one (by linarith)]; exact nR
  rw [← hv] at p0 ff ⊢
  have w0 : 0 < 1 / √(n : ℝ) := by positivity
  have gn : g ≤ g * n := by nlinarith
  have s0 : 0 ≤ g * n := by positivity
  have sq1 : ((n - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le _ _) 2
  have szE : ∀ {x y : ℝ}, 0 ≤ y → x ≤ E * y → x ≤ T * y := fun hy hx =>
    hx.trans (mul_le_mul_of_nonneg_right (by rw [hT]; linarith) hy)
  have xn : v * |simX g n - 1| ≤ T * (g * n) := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [simX_le g0 n])]
    calc v * (1 - simX g n) ≤ v * (2 * g * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (simX_one g0 n) v0.le
      _ = 2 * (g * n) * (n * v) := by ring
      _ ≤ _ := by rw [nv, mul_one]; exact mul_le_mul_of_nonneg_right (by rw [hT]; linarith) s0
  refine sim_combine_zero (K := T) w0.le v0.le s0 (by rw [abs_of_nonneg (simX_nonneg _ _)]; exact simX_le g0 n)
    (szE w0.le (hE.size n 0)) (szE w0.le (hE.pred_size n 0 n1))
    (by rw [abs_neg, abs_of_nonneg γ0, hT]; linarith)
    (ff.trans (mul_le_mul_of_nonneg_right (by rw [hT]; linarith) (by positivity))) xn
    ((simX_pred g0 n1).trans ?_) ?_ (q0.trans ?_)
  · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by rw [hT]; linarith) s0
  · have x0 := simX_nonneg g (n - 1)
    have e : simX g (n - 1) * (simP b m (n - 1) - 1) =
        simX g (n - 1) * (simP b m (n - 1) - (1 - κ * v ^ 2)) - simX g (n - 1) * (κ * v ^ 2) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have h2 : |simX g (n - 1) * (κ * v ^ 2)| ≤ κ * v ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (simX_le g0 _)
    have v3 : v ^ 3 ≤ v ^ 2 := pow_le_pow_of_le_one v0.le v1 (by norm_num)
    calc _ ≤ P * (v ^ 3 + g) + κ * v ^ 2 := add_le_add p0 h2
      _ ≤ P * (v ^ 2 + g * n) + κ * (v ^ 2 + g * n) := by gcongr; linarith
      _ = (P + κ) * (v ^ 2 + g * n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hT]; linarith) (by positivity)
  · calc K * δ ^ 2 * g ≤ K * δ ^ 2 * (g * n) := mul_le_mul_of_nonneg_left gn Kd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hT]; linarith) s0

end

end LowerDegrees
