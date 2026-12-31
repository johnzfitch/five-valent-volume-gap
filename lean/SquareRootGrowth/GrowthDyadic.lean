/-
"Square-root growth on the half-step family", Section 8: the dyadic shells, and the tail.
-/
import SquareRootGrowth.GrowthTail
import SquareRootGrowth.GrowthClose

namespace SquareRootGrowth

open Finset UniformGap

section
variable {Γ q C F : ℝ} {K a R : ℕ} {w : ℕ → ℕ → ℝ}

/-- The part of one row. -/
noncomputable def Gr (K : ℕ) (w : ℕ → ℕ → ℝ) (i : ℕ) : ℝ := ∑ l ∈ range K, w i (l + 1) ^ 2 / Dn K i (l + 1)

lemma Gr_nonneg (i : ℕ) : 0 ≤ Gr K w i := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Dn_pos _ _ _).le

lemma Shell.mono {C' : ℝ} {i₁ : ℕ} (h : Shell C q F K i₁ w) (hC : C ≤ C') (hF0 : 0 ≤ F) : Shell C' q F K i₁ w := by
  have h1 : 0 ≤ q ^ 2 * F := by positivity
  have h2 := mul_le_mul_of_nonneg_right hC h1
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (K : ℝ))
  exact ⟨h.mass.trans (by linarith), h.edge.trans (by linarith), h.incr.trans (by linarith)⟩

lemma rows_shift (g : ℕ → ℝ) (J : ℕ) : ∑ i ∈ Ico J (2 * J), g i = ∑ s ∈ range J, g (J + s) := by
  rw [sum_Ico_eq_sum_range, show 2 * J - J = J by omega]

/-- **One shell with the walls far apart.** -/
lemma shell_mid (h : Reg Γ K a R q) (hC : 1 ≤ C) (hCq : C ≤ q) (hF0 : 0 ≤ F) (hw0 : ∀ i, w i 0 = 0)
    (hF : forceN K a w = a ^ 2 * F) (hs : Shell C q F K (K * R + 4 * Sz K R q) w) :
    ∑ i ∈ Ico (K * R) (2 * (K * R)), Gr K w i ≤ 40300 * C * Γ ^ 2 * (F / q) := by
  have hq := h.q0; have hK := h.K0; have hR := h.R1; have hΓ := h.Γ1
  have hR0 : (0 : ℝ) < R := by linarith
  have hK00 : (0 : ℝ) < K := by linarith
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hK00
  have hI : K ≤ K * R := Nat.le_mul_of_pos_right K h.R1'
  have hSJ : K * R ≤ Sz K R q := by
    have h1 : (K : ℝ) * R * 1 ≤ K * R * q ^ 30 := mul_le_mul_of_nonneg_left (one_le_pow₀ h.q1) (by linarith [h.J1])
    have h2 : ((K * R : ℕ) : ℝ) ≤ Sz K R q := by push_cast; linarith [(Reg.S_low : (K : ℝ) * R * q ^ 30 ≤ Sz K R q)]
    exact_mod_cast h2
  set Y : ℝ := K * q ^ 6 / R ^ 2 with hY
  have hY0 : 0 < Y := by positivity
  have hYR : Y * R ^ 2 = K * q ^ 6 := by rw [hY]; field_simp
  have hq6 : 1 ≤ q ^ 6 := one_le_pow₀ h.q1
  have hYK : Y ≤ K := by
    rw [hY, div_le_iff₀ hR2]
    refine mul_le_mul_of_nonneg_left ?_ hK00.le
    exact (h.qRn (by omega)).trans (by nlinarith)
  have hYw : (K : ℝ) / R ^ 2 ≤ Y := by
    rw [hY]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hK00.le hq6) hR2.le
  set θ : ℝ := √K / R with hθ
  have hθ0 : 0 < θ := by positivity
  have eK : (K : ℝ) = (θ * R) ^ 2 := by rw [hθ, div_mul_cancel₀ _ hR0.ne', Real.sq_sqrt hK00.le]
  have esK : √(K : ℝ) = θ * R := by rw [hθ, div_mul_cancel₀ _ hR0.ne']
  have esY : √Y = θ * q ^ 3 := by
    have : Y = (θ * q ^ 3) ^ 2 := by rw [hY, eK]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  have eY : Y = (θ * q ^ 3) ^ 2 := by rw [← esY, Real.sq_sqrt hY0.le]
  set u : ℝ := 1 / (K * R * √K) with hu
  have hu0 : 0 < u := by positivity
  set c : ℕ → ℝ := fun n => if 2 * (n : ℝ) + 1 < Y then u * (1 / √(2 * n + 1 : ℝ)) else 0 with hc
  have hc0 : ∀ n, 0 ≤ c n := fun n => by simp only [hc]; split_ifs <;> positivity
  -- one site
  have hpt : ∀ i, K * R ≤ i → ∀ l ∈ range K, w i (l + 1) ^ 2 / Dn K i (l + 1) ≤
      (if 2 * ((l : ℝ) + 1) < Y then w i (l + 1) ^ 2 / Dn K i (l + 1) else 0) +
        1 / (K * R * √(K * Y)) * w i (l + 1) ^ 2 + c (K - 1 - l) * w i (l + 1) ^ 2 := by
    intro i hi l hl
    rw [mem_range] at hl
    have hw2 := sq_nonneg (w i (l + 1))
    have p2 : 0 ≤ 1 / (K * R * √(K * Y)) * w i (l + 1) ^ 2 := by positivity
    have p3 : 0 ≤ c (K - 1 - l) * w i (l + 1) ^ 2 := mul_nonneg (hc0 _) hw2
    have hD := Dn_pos K i (l + 1)
    split_ifs with h1
    · linarith
    push Not at h1
    have hn : ((K - 1 - l : ℕ) : ℝ) = K - 1 - l := by
      rw [Nat.sub_sub]; push_cast [show 1 + l ≤ K by omega]; ring
    have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    rw [zero_add, div_eq_mul_one_div, mul_comm]
    by_cases h2 : 2 * ((K - 1 - l : ℕ) : ℝ) + 1 < Y
    · have h3 := Dn_wall h.win.K1 h.R1' hi (show 1 ≤ l + 1 by omega) hl (m := 2 * ((K : ℝ) - 1 - l) + 1)
        (by linarith) (by
          rw [hn] at h2; push_cast
          have : (K : ℝ) ≤ 2 * (l + 1) := by linarith
          calc _ ≤ 2 * ((l : ℝ) + 1) * (2 * ((K : ℝ) - 1 - l) + 1) := mul_le_mul_of_nonneg_right this (by linarith)
            _ = _ := by ring)
      have h4 : c (K - 1 - l) = 1 / (K * R * √(K * (2 * ((K : ℝ) - 1 - l) + 1))) := by
        simp only [hc]
        rw [ite_eq_left h2, hn, hu, Real.sqrt_mul hK00.le]
        have : 0 < √(2 * ((K : ℝ) - 1 - l) + 1) := Real.sqrt_pos.2 (by linarith)
        field_simp
      rw [h4] at p3 ⊢
      have := mul_le_mul_of_nonneg_right h3 hw2
      linarith
    · push Not at h2
      rw [hn] at h2
      have h3 := Dn_wall h.win.K1 h.R1' hi (show 1 ≤ l + 1 by omega) hl (m := Y) hY0 (by
          push_cast
          rcases le_total (K : ℝ) (2 * (l + 1)) with h5 | h5
          · calc (K : ℝ) * Y ≤ (2 * (l + 1)) * (2 * ((K : ℝ) - 1 - l) + 1) := mul_le_mul h5 h2 hY0.le (by linarith)
              _ = _ := by ring
          · calc (K : ℝ) * Y ≤ (2 * ((K : ℝ) - (l + 1)) + 1) * (2 * (l + 1)) :=
                  mul_le_mul (by linarith) h1 hY0.le (by linarith))
      have := mul_le_mul_of_nonneg_right h3 hw2
      linarith
  -- the three parts
  have hrow : ∀ i ∈ Ico (K * R) (2 * (K * R)), Gr K w i ≤ 216 * (R * (Y * √Y) / (K * √K)) *
      ∑ l ∈ range K, K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2 +
        1 / (K * R * √(K * Y)) * ∑ l ∈ range K, w i (l + 1) ^ 2 + ∑ n ∈ range K, c n * w i (K - n) ^ 2 := by
    intro i hi
    rw [mem_Ico] at hi
    unfold Gr
    refine (sum_le_sum (hpt i hi.1)).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter]
    refine add_le_add (add_le_add (incoming_row h.win.K1 h.R1' hw0 hi.1 hi.2.le hY0 hYK hYw) le_rfl) (le_of_eq ?_)
    rw [← sum_range_reflect (fun n => c n * w i (K - n) ^ 2) K]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl
    rw [show K - (K - 1 - l) = l + 1 by omega]
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hsub : Ico (K * R) (2 * (K * R)) ⊆ Ico K (K * R + 4 * Sz K R q) := Ico_subset_Ico hI (by omega)
  have hE : ∑ i ∈ Ico (K * R) (2 * (K * R)), ∑ l ∈ range K,
      K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2 ≤ C * q ^ 2 * F :=
    (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sum_nonneg fun l hl => by
      have : (l : ℝ) + 1 ≤ K := by exact_mod_cast mem_range.1 hl
      have h2 : 0 ≤ mn K i l := le_min zero_le_one (by have := VV_pos K i; positivity)
      exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hK00.le (by linarith)) (sq_nonneg _)) h2)
        (sq_nonneg _)).trans hs.edge
  have hM : ∑ i ∈ Ico (K * R) (2 * (K * R)), ∑ l ∈ range K, w i (l + 1) ^ 2 ≤ C * q ^ 2 * K ^ 2 * F :=
    (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sum_nonneg fun l _ => sq_nonneg _).trans hs.mass
  have hCΓ : C ≤ C * Γ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hΓ)
  have hFq : 0 ≤ F / q := by positivity
  have hCF := mul_le_mul_of_nonneg_right hCΓ hFq
  have T1 : 216 * (R * (Y * √Y) / (K * √K)) * (C * q ^ 2 * F) ≤ 216 * (C * (F / q)) := by
    have e : 216 * (R * (Y * √Y) / (K * √K)) * (C * q ^ 2 * F) = 216 * (C * (F / q)) * (q ^ 12 / R ^ 2) := by
      rw [esY, esK, eY, eK]; field_simp
    rw [e]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one hR2]
    exact (h.qRn (by omega)).trans (by nlinarith)
  have T2 : 1 / (K * R * √(K * Y)) * (C * q ^ 2 * K ^ 2 * F) = C * (F / q) := by
    rw [Real.sqrt_mul hK00.le, esY, esK, eK]; field_simp
  have T3 : ∑ i ∈ Ico (K * R) (2 * (K * R)), ∑ n ∈ range K, c n * w i (K - n) ^ 2 ≤
      40000 * C * Γ ^ 2 * (F / q) := by
    rw [rows_shift, sum_comm]
    have e : ∀ n, ∑ s ∈ range (K * R), c n * w (K * R + s) (K - n) ^ 2 = c n * Pc K R w n := fun n => by
      unfold Pc fc; rw [mul_sum]
    simp_rw [e]
    rcases le_or_gt Y 1 with hY1 | hY1
    · refine le_trans (le_of_eq (sum_eq_zero fun n _ => ?_)) (by positivity)
      simp only [hc]
      rw [ite_eq_right (by push Not; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]), zero_mul]
    set M := ⌈Y / 2⌉₊
    have hM1 : (M : ℝ) * R ^ 2 ≤ 2 * K * q ^ 6 := by
      have : (M : ℝ) ≤ 2 * Y := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ Y / 2)]
      calc _ ≤ 2 * Y * R ^ 2 := by gcongr
        _ = _ := by rw [mul_assoc, hYR]; ring
    have hW : (R : ℝ) ^ 2 ≤ K * q ^ 6 := by rw [← hYR]; exact le_mul_of_one_le_left hR2.le hY1.le
    have h1 := near_sum h hC hCq hF0 hF hs hM1 hW
    have hnn : ∀ n : ℕ, 0 ≤ u * (1 / √(2 * n + 1 : ℝ) * Pc K R w n) := fun n =>
      mul_nonneg hu0.le (mul_nonneg (by positivity) (Pc_nonneg n))
    calc ∑ n ∈ range K, c n * Pc K R w n ≤ ∑ n ∈ range M, u * (1 / √(2 * n + 1 : ℝ) * Pc K R w n) := by
          have h2 : ∀ n ∈ range K, c n * Pc K R w n ≤
              if n ∈ range M then u * (1 / √(2 * n + 1 : ℝ) * Pc K R w n) else 0 := by
            intro n _
            simp only [hc]
            by_cases h3 : 2 * (n : ℝ) + 1 < Y
            · have h4 : n ∈ range M := by
                rw [mem_range]
                have : (n : ℝ) < M := lt_of_lt_of_le (by linarith) (Nat.le_ceil (Y / 2))
                exact_mod_cast this
              rw [ite_eq_left h3, ite_eq_left h4]; exact le_of_eq (by ring)
            · rw [ite_eq_right h3, zero_mul]; split_ifs <;> [exact hnn n; exact le_rfl]
          refine (sum_le_sum h2).trans ?_
          rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg (fun n hn => (mem_filter.1 hn).2) fun n _ _ => hnn n
      _ ≤ u * (40000 * C * Γ ^ 2 * (K * R * √K) * (F / q)) := by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h1 hu0.le
      _ = _ := by rw [hu]; field_simp
  have S1 := (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 216 * (R * (Y * √Y) / (K * √K)))).trans T1
  have S2 := (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 1 / (K * R * √(K * Y)))).trans (le_of_eq T2)
  have hCF0 : 0 ≤ C * (F / q) := by positivity
  linarith

/-- **One shell with the walls close together**: the mass alone. -/
lemma shell_far (hK : 1 ≤ K) (hR : 1 ≤ R) (hq : 1 ≤ q) (hC : 0 ≤ C) (hF0 : 0 ≤ F) (h : K * q ^ 8 ≤ (R : ℝ) ^ 2)
    (hM : ∑ i ∈ Ico (K * R) (2 * (K * R)), ∑ l ∈ range K, w i (l + 1) ^ 2 ≤ C * q ^ 2 * K ^ 2 * F) :
    ∑ i ∈ Ico (K * R) (2 * (K * R)), Gr K w i ≤ C * (F / q) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hK0
  have hq0 : 0 < q := by linarith
  have h1 : ∀ i ∈ Ico (K * R) (2 * (K * R)), Gr K w i ≤ 1 / (K * R * √K) * ∑ l ∈ range K, w i (l + 1) ^ 2 := by
    intro i hi
    rw [mem_Ico] at hi
    unfold Gr
    rw [mul_sum]
    refine sum_le_sum fun l hl => ?_
    rw [mem_range] at hl
    have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have h3 := Dn_wall hK hR hi.1 (show 1 ≤ l + 1 by omega) hl (m := 1) one_pos (by push_cast; nlinarith)
    rw [mul_one] at h3
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans ?_
  have h2 : √(K : ℝ) * q ^ 4 ≤ R := by
    refine abs_le_of_sq_le_sq' ?_ hR0.le |>.2
    rw [mul_pow, Real.sq_sqrt hK0.le]; exact le_trans (le_of_eq (by ring)) h
  have hKK := Real.mul_self_sqrt hK0.le
  have e : 1 / (K * R * √K) * (C * q ^ 2 * K ^ 2 * F) = √K * q ^ 4 / R * (C * F / q ^ 2) := by
    field_simp; rw [Real.sq_sqrt hK0.le]
  rw [e]
  calc _ ≤ 1 * (C * F / q ^ 2) := mul_le_mul_of_nonneg_right ((div_le_one hR0).2 h2) (by positivity)
    _ ≤ _ := by
      rw [one_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_left (by positivity) hq0 (by nlinarith)

end

end SquareRootGrowth
