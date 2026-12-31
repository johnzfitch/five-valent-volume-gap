/-
"Square-root growth on the half-step family", Section 8: one dyadic shell carries a small part of the mass.
-/
import SquareRootGrowth.GrowthNear

namespace SquareRootGrowth

open Finset UniformGap

section
variable {Γ q C F : ℝ} {K a R : ℕ} {w : ℕ → ℕ → ℝ}

/-- **The columns near the free wall.** -/
lemma near_sum (h : Reg Γ K a R q) (hC : 1 ≤ C) (hCq : C ≤ q) (hF0 : 0 ≤ F)
    (hF : forceN K a w = a ^ 2 * F) (hs : Shell C q F K (K * R + 4 * Sz K R q) w) {M : ℕ}
    (hM : (M : ℝ) * R ^ 2 ≤ 2 * K * q ^ 6) (hW : (R : ℝ) ^ 2 ≤ K * q ^ 6) :
    ∑ n ∈ range M, 1 / √(2 * n + 1 : ℝ) * Pc K R w n ≤ 40000 * C * Γ ^ 2 * (K * R * √K) * (F / q) := by
  have hq := h.q0; have hK := h.K0; have hR := h.R1; have hΓ := h.Γ1
  have hR0 : (0 : ℝ) < R := by linarith
  have hK00 : (0 : ℝ) < K := by linarith
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  set θ : ℝ := √K / R with hθ
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hθ0 : 0 < θ := by positivity
  have eK : (K : ℝ) = (θ * R) ^ 2 := by rw [hθ, div_mul_cancel₀ _ hR0.ne', Real.sq_sqrt hK00.le]
  have esK : √(K : ℝ) = θ * R := by rw [hθ, div_mul_cancel₀ _ hR0.ne']
  -- the first good column
  set z := ⌊(K : ℝ) / (R ^ 2 * q ^ 6)⌋₊ with hz
  have hx0 : 0 ≤ (K : ℝ) / (R ^ 2 * q ^ 6) := by positivity
  have z1 : (K : ℝ) ≤ (z + 1) * (R ^ 2 * q ^ 6) := by
    rw [← div_le_iff₀ (by positivity)]; exact (Nat.lt_floor_add_one _).le
  have z2 : (z : ℝ) * (R ^ 2 * q ^ 6) ≤ K := by
    rw [← le_div_iff₀ (by positivity)]; exact Nat.floor_le hx0
  have h16 : 16 * q ^ 6 ≤ (R : ℝ) ^ 2 := by
    calc 16 * q ^ 6 ≤ q * q ^ 6 := by gcongr; linarith [h.q1000]
      _ = q ^ 7 * 1 := by ring
      _ ≤ R * R := mul_le_mul (h.qRn (by omega)) hR zero_le_one (by linarith)
      _ = _ := by ring
  have hq6 : 1 ≤ q ^ 6 := one_le_pow₀ h.q1
  have hMK : M ≤ K := by
    have : (M : ℝ) ≤ K := by
      refine le_of_mul_le_mul_right (hM.trans ?_) hR2
      nlinarith
    exact_mod_cast this
  have hzr0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hzK : 4 * z ≤ K := by
    have : 4 * (z : ℝ) ≤ K := by
      refine le_of_mul_le_mul_right ?_ hR2
      have h1 : (z : ℝ) * R ^ 2 * 1 ≤ z * R ^ 2 * q ^ 6 := by gcongr
      nlinarith
    exact_mod_cast this
  have h2z : ((2 * z : ℕ) : ℝ) * R ^ 2 ≤ 2 * K * q ^ 6 := by
    push_cast
    have h1 : (z : ℝ) * R ^ 2 * 1 ≤ z * R ^ 2 * q ^ 6 := by gcongr
    have h2 : (K : ℝ) * 1 ≤ K * q ^ 6 := by gcongr
    linarith
  -- the units
  set U := (K * R * √K : ℝ) * (F / q) with hU
  have hU0 : 0 ≤ U := by positivity
  have hCΓ : C ≤ C * Γ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hΓ)
  have hsM : √(M : ℝ) ≤ 3 / 2 * θ * q ^ 3 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    refine le_of_mul_le_mul_right (hM.trans ?_) hR2
    rw [eK]
    have : 0 ≤ (θ * R) ^ 2 * q ^ 6 := by positivity
    calc _ ≤ 9 / 4 * ((θ * R) ^ 2 * q ^ 6) := by linarith
      _ = _ := by ring
  -- the good columns
  have hg : ∑ n ∈ Ico z M, 1 / √(2 * n + 1 : ℝ) * Pc K R w n ≤ 3549 * (C * Γ ^ 2) * U := by
    have hb : ∀ n : ℕ, z ≤ n → 1 / √(2 * n + 1 : ℝ) ≤ q ^ 3 / θ := by
      intro n hn
      have hnr : (z : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) hθ0, one_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (n : ℝ) + 1 ≤ 2 * n + 1 by linarith)) (by positivity))
      have : θ ≤ √((q ^ 3) ^ 2 * ((n : ℝ) + 1)) := by
        refine Real.le_sqrt_of_sq_le (le_of_mul_le_mul_right ?_ hR2)
        calc θ ^ 2 * (R : ℝ) ^ 2 = K := by rw [eK]; ring
          _ ≤ _ := z1
          _ ≤ (n + 1) * (R ^ 2 * q ^ 6) := by gcongr
          _ = _ := by ring
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at this
    refine (good_sum h hC hCq hF0 hF hs z1 hM hMK (ω := fun n => 1 / √(2 * n + 1 : ℝ)) (fun n => by positivity)
      hb (by positivity)).trans ?_
    have hsum : ∑ n ∈ Ico z M, 1 / √(2 * n + 1 : ℝ) ≤ 3 * θ * q ^ 3 := by
      have t1 : ∑ n ∈ Ico z M, 1 / √(2 * n + 1 : ℝ) ≤ ∑ n ∈ Ico 0 M, 1 / √(2 * n + 1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (Nat.zero_le _) le_rfl) fun n _ _ => by positivity
      have t2 := sum_inv_sqrt (Nat.zero_le M)
      push_cast at t2; rw [sub_zero] at t2
      linarith
    have t1 : (∑ n ∈ Ico z M, 1 / √(2 * n + 1 : ℝ)) * (500 * C * Γ ^ 2 * (K * R) * (R * F / q ^ 4)) ≤
        1500 * (C * Γ ^ 2) * U := by
      refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans (le_of_eq ?_)
      rw [hU, esK]; field_simp; ring
    have t2 : q ^ 3 / θ * (2049 * C * K ^ 2 * F / q ^ 4) = 2049 * C * U := by
      rw [hU, esK, eK]; field_simp
    rw [t2]
    have := mul_le_mul_of_nonneg_right hCΓ hU0
    linarith
  rcases Nat.eq_zero_or_pos z with h0 | hzp
  · rw [h0] at hg
    rw [range_eq_Ico]
    refine hg.trans ?_
    have : 0 ≤ C * Γ ^ 2 * U := by positivity
    calc _ = 3549 * (C * Γ ^ 2 * U) := by ring
      _ ≤ 40000 * (C * Γ ^ 2 * U) := by gcongr; norm_num
      _ = _ := by rw [hU]; ring
  -- the wall
  have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hzp
  have hsz : 0 < √(z : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsz1 : √(z : ℝ) * q ^ 3 ≤ θ := by
    refine abs_le_of_sq_le_sq' ?_ hθ0.le |>.2
    rw [mul_pow, Real.sq_sqrt hzr0]
    refine le_of_mul_le_mul_right ?_ hR2
    calc _ = (z : ℝ) * (R ^ 2 * q ^ 6) := by ring
      _ ≤ K := z2
      _ = _ := by rw [eK]; ring
  have hsz2 : 1 / √(z : ℝ) ≤ 3 / 2 * q ^ 3 / θ := by
    rw [div_le_div_iff₀ hsz hθ0, one_mul]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hzr0]
    refine le_of_mul_le_mul_right ?_ hR2
    have h1 : 0 ≤ (R : ℝ) ^ 2 * q ^ 6 := by positivity
    calc θ ^ 2 * (R : ℝ) ^ 2 = K := by rw [eK]; ring
      _ ≤ (z + 1) * (R ^ 2 * q ^ 6) := z1
      _ ≤ (9 / 4 * z) * (R ^ 2 * q ^ 6) := by gcongr; linarith
      _ = _ := by ring
  have hw1 := wall_sum h hC hs hzp hzK
  have hg2 := good_sum h hC hCq hF0 hF hs z1 h2z (by omega) (ω := fun _ => 1) (fun _ => zero_le_one) (b := 1)
    (fun _ _ => le_rfl) zero_le_one
  simp only [one_mul, sum_const, Nat.card_Ico, show 2 * z - z = z by omega, nsmul_eq_mul, mul_one] at hg2
  have hww : ∑ n ∈ range z, 1 / √(2 * n + 1 : ℝ) * Pc K R w n ≤ 14726 * (C * Γ ^ 2) * U := by
    have t1 : 4 / √(z : ℝ) * ∑ m ∈ Ico z (2 * z), Pc K R w m ≤ 2000 * (C * Γ ^ 2) * U + 12294 * C * U := by
      refine (mul_le_mul_of_nonneg_left hg2 (by positivity)).trans ?_
      have t3 : 4 / √(z : ℝ) * (z * (500 * C * Γ ^ 2 * (K * R) * (R * F / q ^ 4))) ≤ 2000 * (C * Γ ^ 2) * U := by
        have e : 4 / √(z : ℝ) * (z * (500 * C * Γ ^ 2 * (K * R) * (R * F / q ^ 4))) =
            √(z : ℝ) * q ^ 3 * (2000 * C * Γ ^ 2 * (K * R) * (R * F / q ^ 7)) := by
          have := Real.mul_self_sqrt hzr0
          field_simp
          rw [Real.sq_sqrt hzr0]; ring
        rw [e]
        refine (mul_le_mul_of_nonneg_right hsz1 (by positivity)).trans ?_
        have e2 : θ * (2000 * C * Γ ^ 2 * (K * R) * (R * F / q ^ 7)) = 2000 * (C * Γ ^ 2) * U * (1 / q ^ 6) := by
          rw [hU, esK]; field_simp
        rw [e2]
        exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; exact hq6)
      have t4 : 4 / √(z : ℝ) * (2049 * C * K ^ 2 * F / q ^ 4) ≤ 12294 * C * U := by
        calc _ = 1 / √(z : ℝ) * (4 * (2049 * C * K ^ 2 * F / q ^ 4)) := by ring
          _ ≤ 3 / 2 * q ^ 3 / θ * (4 * (2049 * C * K ^ 2 * F / q ^ 4)) := mul_le_mul_of_nonneg_right hsz2 (by positivity)
          _ = _ := by rw [hU, esK, eK]; field_simp; ring
      rw [mul_add]; linarith
    have t2 : 432 * √(z : ℝ) * (C * q ^ 2 * K * R ^ 2 * F) ≤ 432 * C * U := by
      calc _ = √(z : ℝ) * q ^ 3 * (432 * C * K * R ^ 2 * F / q) := by field_simp
        _ ≤ θ * (432 * C * K * R ^ 2 * F / q) := mul_le_mul_of_nonneg_right hsz1 (by positivity)
        _ = _ := by rw [hU, esK]; field_simp
    have := mul_le_mul_of_nonneg_right hCΓ hU0
    linarith
  have hsub : ∑ n ∈ range M, 1 / √(2 * n + 1 : ℝ) * Pc K R w n ≤
      ∑ n ∈ range z, 1 / √(2 * n + 1 : ℝ) * Pc K R w n + ∑ n ∈ Ico z M, 1 / √(2 * n + 1 : ℝ) * Pc K R w n := by
    have hnn : ∀ n : ℕ, 0 ≤ 1 / √(2 * n + 1 : ℝ) * Pc K R w n := fun n => mul_nonneg (by positivity) (Pc_nonneg n)
    rcases le_total z M with hc | hc
    · rw [range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (Nat.zero_le _) hc]
    · exact (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hc) fun n _ _ => hnn n).trans
        (le_add_of_nonneg_right (sum_nonneg fun n _ => hnn n))
  have : 0 ≤ C * Γ ^ 2 * U := by positivity
  calc _ ≤ 40000 * (C * Γ ^ 2 * U) := by linarith
    _ = _ := by rw [hU]; ring

end

end SquareRootGrowth
