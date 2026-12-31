/-
"Square-root growth for four outer spins of bounded diameter", Section 2, Lemma (green): from the rational gauge back to
the arrays `w (i, l)`, `k = i + l - 1`, and the model operator with the links `A_k = √((k² - m²)/(4 k² - 1))`.
-/
import SquareRootGrowth.DiamFirstKernel

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

/-- The link of the model. -/
noncomputable def Ak (m : ℕ) (x : ℝ) : ℝ := √((x ^ 2 - (m : ℝ) ^ 2) / (4 * x ^ 2 - 1))

/-- The model operator, equation (model), at the output `(i, l)` of the row `i + l`. -/
noncomputable def Md (m : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  Ak m ((i : ℝ) + l + 1) * w (i + 1) (l + 1) + Ak m ((i : ℝ) + l) * w i l - (w i (l + 1) + w (i + 1) l) / 2

/-- The gauge. -/
noncomputable def nu (m k : ℕ) : ℝ := √((2 * (k : ℝ) + 1) / ((k + m).descFactorial (2 * m) : ℝ))

lemma nu_nonneg (m k : ℕ) : 0 ≤ nu m k := Real.sqrt_nonneg _
lemma dF_pos {m k : ℕ} (h : m ≤ k) : (0 : ℝ) < ((k + m).descFactorial (2 * m) : ℝ) := by
  exact_mod_cast Nat.descFactorial_pos.2 (by omega)
lemma nu_sq (m k : ℕ) : nu m k ^ 2 = (2 * (k : ℝ) + 1) / ((k + m).descFactorial (2 * m) : ℝ) := Real.sq_sqrt (by positivity)
lemma nu_pos {m k : ℕ} (h : m ≤ k) : 0 < nu m k := by
  have := dF_pos h; exact Real.sqrt_pos.2 (by positivity)
lemma nu_lt {m k : ℕ} (h : k < m) : nu m k = 0 := by
  unfold nu; rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]; simp

lemma dF_step {m k : ℕ} (h : m ≤ k) :
    ((k : ℝ) - m + 1) * ((k + 1 + m).descFactorial (2 * m) : ℝ) = (k + m + 1) * ((k + m).descFactorial (2 * m) : ℝ) := by
  have h2 := Nat.succ_descFactorial (k + m) (2 * m)
  have h3 : (((k + m + 1 - 2 * m : ℕ)) : ℝ) = (k : ℝ) - m + 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [← h3, show k + 1 + m = k + m + 1 by ring]; exact_mod_cast h2

lemma Ak_sq {m k : ℕ} (h : m ≤ k) : Ak m ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1 - m) * (k + 1 + m) / ((2 * k + 1) * (2 * k + 3)) := by
  have h' : (m : ℝ) ≤ k := by exact_mod_cast h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold Ak
  rw [show ((k : ℝ) + 1) ^ 2 - (m : ℝ) ^ 2 = ((k : ℝ) + 1 - m) * (k + 1 + m) by ring,
    show 4 * ((k : ℝ) + 1) ^ 2 - 1 = (2 * k + 1) * (2 * k + 3) by ring, Real.sq_sqrt]
  exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)

lemma Ak_nonneg (m : ℕ) (x : ℝ) : 0 ≤ Ak m x := Real.sqrt_nonneg _
lemma Ak_self (m : ℕ) : Ak m m = 0 := by unfold Ak; simp

lemma nu_up {m k : ℕ} (h : m ≤ k) : Ak m ((k : ℝ) + 1) * nu m (k + 1) = ((k : ℝ) - m + 1) / (2 * k + 1) * nu m k := by
  have h' : (m : ℝ) ≤ k := by exact_mod_cast h
  have hd : 0 < (k : ℝ) - m + 1 := by linarith
  refine (sq_eq_sq₀ (mul_nonneg (Ak_nonneg _ _) (nu_nonneg _ _)) (mul_nonneg (by positivity) (nu_nonneg _ _))).1 ?_
  rw [mul_pow, mul_pow, Ak_sq h, nu_sq, nu_sq]
  have h1 := dF_pos h; have h2 := dF_pos (show m ≤ k + 1 by omega); have h3 := dF_step h
  have e : ((k + 1 + m).descFactorial (2 * m) : ℝ) = (k + m + 1) * ((k + m).descFactorial (2 * m) : ℝ) / ((k : ℝ) - m + 1) := by
    rw [← h3]; field_simp
  rw [e]; push_cast
  generalize ((k + m).descFactorial (2 * m) : ℝ) = F at *
  have : (0 : ℝ) < k + m + 1 := by positivity
  field_simp; ring

lemma nu_down {m k : ℕ} (h : m ≤ k) : Ak m ((k : ℝ) + 1) * nu m k = ((k : ℝ) + 1 + m) / (2 * k + 3) * nu m (k + 1) := by
  have h' : (m : ℝ) ≤ k := by exact_mod_cast h
  have hd : 0 < (k : ℝ) - m + 1 := by linarith
  refine (sq_eq_sq₀ (mul_nonneg (Ak_nonneg _ _) (nu_nonneg _ _)) (mul_nonneg (by positivity) (nu_nonneg _ _))).1 ?_
  rw [mul_pow, mul_pow, Ak_sq h, nu_sq, nu_sq]
  have h1 := dF_pos h; have h2 := dF_pos (show m ≤ k + 1 by omega); have h3 := dF_step h
  have e : ((k + 1 + m).descFactorial (2 * m) : ℝ) = (k + m + 1) * ((k + m).descFactorial (2 * m) : ℝ) / ((k : ℝ) - m + 1) := by
    rw [← h3]; field_simp
  rw [e]; push_cast
  generalize ((k + m).descFactorial (2 * m) : ℝ) = F at *
  have : (0 : ℝ) < k + m + 1 := by positivity
  field_simp; ring

lemma rpow_half_sq {x : ℝ} (hx : 0 < x) (m : ℕ) : (x ^ ((1 / 2 : ℝ) - m)) ^ 2 = x / x ^ (2 * m) := by
  rw [← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hx.le, show ((1 / 2 : ℝ) - m) * ((2 : ℕ) : ℝ) = 1 - ((2 * m : ℕ) : ℝ) by
    push_cast; ring, Real.rpow_sub hx, Real.rpow_one, Real.rpow_natCast]

lemma nu_ge {m p : ℕ} (h : m ≤ p) : (1 / 2 : ℝ) ^ m * ((p : ℝ) + 1) ^ ((1 / 2 : ℝ) - m) ≤ nu m p := by
  have hp : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have h' : (m : ℝ) ≤ p := by exact_mod_cast h
  refine abs_le_of_sq_le_sq' ?_ (nu_nonneg _ _) |>.2
  rw [mul_pow, rpow_half_sq hp, nu_sq, ← pow_mul, mul_comm m 2, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (dF_pos h)]
  have h2 : ((p + m).descFactorial (2 * m) : ℝ) ≤ (2 * ((p : ℝ) + 1)) ^ (2 * m) := by
    have : ((p + m).descFactorial (2 * m) : ℝ) ≤ (((p + m) ^ (2 * m) : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_le_pow (p + m) (2 * m)
    refine this.trans ?_
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  calc (1 / 2 : ℝ) ^ (2 * m) * ((p : ℝ) + 1) * ((p + m).descFactorial (2 * m) : ℝ)
      ≤ (1 / 2 : ℝ) ^ (2 * m) * ((p : ℝ) + 1) * (2 * ((p : ℝ) + 1)) ^ (2 * m) := by gcongr
    _ = ((1 / 2 : ℝ) * 2) ^ (2 * m) * (((p : ℝ) + 1) * ((p : ℝ) + 1) ^ (2 * m)) := by rw [mul_pow, mul_pow]; ring
    _ ≤ (2 * (p : ℝ) + 1) * ((p : ℝ) + 1) ^ (2 * m) := by
        rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul]; gcongr; linarith

lemma nu_le (m : ℕ) {k : ℕ} (hk : 1 ≤ k) : nu m k ≤ 2 * ((m : ℝ) + 1) ^ m * (k : ℝ) ^ ((1 / 2 : ℝ) - m) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  by_cases h : m ≤ k
  · have h' : (m : ℝ) ≤ k := by exact_mod_cast h
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, rpow_half_sq hk0, nu_sq, mul_pow, ← pow_mul, mul_comm m 2, ← mul_div_assoc,
      div_le_div_iff₀ (dF_pos h) (by positivity)]
    have h1 : (((k + m + 1 - 2 * m) ^ (2 * m) : ℕ) : ℝ) ≤ ((k + m).descFactorial (2 * m) : ℝ) := by
      exact_mod_cast Nat.pow_sub_le_descFactorial (k + m) (2 * m)
    have h3 : (((k + m + 1 - 2 * m : ℕ)) : ℝ) = (k : ℝ) - m + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [Nat.cast_pow, h3] at h1
    have h4 : (k : ℝ) ^ (2 * m) ≤ (m + 1) ^ (2 * m) * ((k + m).descFactorial (2 * m) : ℝ) := by
      calc (k : ℝ) ^ (2 * m) ≤ ((m + 1) * ((k : ℝ) - m + 1)) ^ (2 * m) := pow_le_pow_left₀ hk0.le (by nlinarith) _
        _ = (m + 1) ^ (2 * m) * ((k : ℝ) - m + 1) ^ (2 * m) := mul_pow _ _ _
        _ ≤ _ := by gcongr
    calc (2 * (k : ℝ) + 1) * (k : ℝ) ^ (2 * m) ≤ (2 ^ 2 * k) * ((m + 1) ^ (2 * m) * ((k + m).descFactorial (2 * m) : ℝ)) := by
          gcongr; linarith
      _ = _ := by ring
  · rw [nu_lt (by omega)]; positivity

/-- The array of a sequence of rows. -/
noncomputable def Arr (m : ℕ) (G : ℕ → ℝ[X]) (i l : ℕ) : ℝ := nu m (i + l - 1) * (G (i + l - 1)).coeff i

lemma Arr_zero {m : ℕ} {G : ℕ → ℝ[X]} (hr : ∀ k, IsRow k (G k)) {i l : ℕ} (h : i = 0 ∨ l = 0 ∨ i + l ≤ m) : Arr m G i l = 0 := by
  unfold Arr
  rcases h with rfl | rfl | h
  · rw [(hr _).zero, mul_zero]
  · rcases i with _ | i
    · rw [(hr _).zero, mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hr _).deg (by omega)), mul_zero]
  · rcases Nat.eq_zero_or_pos (i + l) with h0 | h0
    · obtain rfl : i = 0 := by omega
      rw [(hr _).zero, mul_zero]
    · rw [nu_lt (by omega), zero_mul]

lemma Md_Arr {m : ℕ} {G : ℕ → ℝ[X]} (h0 : ∀ k < m, G k = 0) {i l : ℕ} (hp : m ≤ i + l) :
    Md m (Arr m G) i l = nu m (i + l) / (2 * (2 * ((i + l : ℕ) : ℝ) + 1)) *
      (C (2 * (((i + l : ℕ) : ℝ) - m + 1)) * G (i + l + 1) + C (2 * (((i + l : ℕ) : ℝ) + m)) * (X * G (i + l - 1)) -
        C (2 * ((i + l : ℕ) : ℝ) + 1) * ((1 + X) * G (i + l))).coeff (i + 1) := by
  have e1 : i + 1 + (l + 1) - 1 = i + l + 1 := by omega
  have e2 : i + (l + 1) - 1 = i + l := by omega
  have e3 : i + 1 + l - 1 = i + l := by omega
  have e4 : ((1 + X) * G (i + l)).coeff (i + 1) = (G (i + l)).coeff (i + 1) + (G (i + l)).coeff i := by
    rw [add_mul, one_mul, coeff_add, coeff_X_mul]
  unfold Md Arr
  rw [e1, e2, e3, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_mul, e4]
  have g1 := nu_up hp
  have g2 : Ak m ((i : ℝ) + l) * nu m (i + l - 1) * (G (i + l - 1)).coeff i =
      (((i + l : ℕ) : ℝ) + m) / (2 * ((i + l : ℕ) : ℝ) + 1) * nu m (i + l) * (G (i + l - 1)).coeff i := by
    rcases Nat.eq_or_lt_of_le hp with h | h
    · rw [show (i : ℝ) + l = m by exact_mod_cast h.symm, Ak_self, ← h]
      rcases m with _ | m
      · simp
      · rw [h0 (m + 1 - 1) (by omega)]; simp
    · obtain ⟨q, hq⟩ : ∃ q, i + l = q + 1 := ⟨i + l - 1, by omega⟩
      have g := nu_down (m := m) (k := q) (by omega)
      have hc : (i : ℝ) + l = q + 1 := by exact_mod_cast hq
      rw [hc, hq, Nat.add_sub_cancel, g]; push_cast; ring
  push_cast at g1 g2 ⊢
  have hd : (0 : ℝ) < 2 * ((i : ℝ) + l) + 1 := by positivity
  calc _ = Ak m ((i : ℝ) + l + 1) * nu m (i + l + 1) * (G (i + l + 1)).coeff (i + 1) +
        Ak m ((i : ℝ) + l) * nu m (i + l - 1) * (G (i + l - 1)).coeff i -
          (nu m (i + l) * (G (i + l)).coeff i + nu m (i + l) * (G (i + l)).coeff (i + 1)) / 2 := by ring
    _ = _ := by rw [g1, g2]; field_simp; ring

/-- **The right inverse of the model, Lemma (green)**, with a bound for each entry. -/
theorem kernel_arr (m : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ i₀ l₀ : ℕ, m ≤ i₀ + l₀ → ∃ g : ℕ → ℕ → ℝ,
    (∀ i l, i = 0 ∨ l = 0 ∨ i + l ≤ m → g i l = 0) ∧
    (∀ i l, m ≤ i + l → Md m g i l = if i = i₀ ∧ l = l₀ then 1 else 0) ∧
    ∀ i l : ℕ, 2 ≤ i + l → |g i l| ≤ A * (((i + l - 1 : ℕ) : ℝ) / ((i₀ : ℝ) + l₀ + 1)) ^ (3 / 8 : ℝ) := by
  obtain ⟨A, hA, h⟩ := kernel_poly m
  refine ⟨8 * A * (((m : ℝ) + 1) ^ m * 2 ^ m), by positivity, fun i₀ l₀ hp => ?_⟩
  obtain ⟨G, hr, h0, he, hb⟩ := h (i₀ + l₀) i₀ hp (by omega)
  set p₀ := i₀ + l₀ with hp₀
  have hν := nu_pos hp
  set c : ℝ := 2 * (2 * (p₀ : ℝ) + 1) / nu m p₀ with hc
  have hc0 : 0 < c := by positivity
  refine ⟨fun i l => c * Arr m G i l, fun i l hz => by dsimp only; rw [Arr_zero hr hz, mul_zero], fun i l hil => ?_,
    fun i l hil => ?_⟩
  · have e1 : Md m (fun i l => c * Arr m G i l) i l = c * Md m (Arr m G) i l := by unfold Md; ring
    rw [e1, Md_Arr h0 hil, he _ hil, add_sub_cancel_left]
    by_cases h1 : i + l = p₀
    · rw [ite_eq_left h1, h1, coeff_X_pow]
      by_cases h2 : i = i₀
      · rw [ite_eq_left (by omega), ite_eq_left (by omega), hc]; field_simp
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_right h1, coeff_zero, ite_eq_right (by omega)]; ring
  · dsimp only
    set k := i + l - 1 with hk
    have hk1 : 1 ≤ k := by omega
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hP0 : (0 : ℝ) < (p₀ : ℝ) + 1 := by positivity
    have hcp : (i₀ : ℝ) + l₀ + 1 = (p₀ : ℝ) + 1 := by rw [hp₀]; push_cast; ring
    have b1 := hb k i hk1
    have b2 := nu_le m hk1
    have b3 := nu_ge hp
    rw [hcp]
    unfold Arr
    rw [← hk, abs_mul, abs_mul, abs_of_pos hc0, abs_of_nonneg (nu_nonneg _ _), hc]
    have b4 : 2 * (2 * (p₀ : ℝ) + 1) / nu m p₀ ≤
        4 * ((p₀ : ℝ) + 1) * (2 ^ m * (((p₀ : ℝ) + 1) ^ ((1 / 2 : ℝ) - m))⁻¹) := by
      rw [div_le_iff₀ hν]
      have hz : 0 < ((p₀ : ℝ) + 1) ^ ((1 / 2 : ℝ) - m) := by positivity
      calc 2 * (2 * (p₀ : ℝ) + 1) ≤ 4 * ((p₀ : ℝ) + 1) := by linarith
        _ = 4 * ((p₀ : ℝ) + 1) * (2 ^ m * (((p₀ : ℝ) + 1) ^ ((1 / 2 : ℝ) - m))⁻¹) *
            ((1 / 2 : ℝ) ^ m * ((p₀ : ℝ) + 1) ^ ((1 / 2 : ℝ) - m)) := by
              rw [one_div, inv_pow]; field_simp
        _ ≤ _ := by gcongr
    have hexp : ((k : ℝ) / (p₀ + 1)) ^ ((1 / 2 : ℝ) - m) * ((k : ℝ) / (p₀ + 1)) ^ ((m : ℝ) - 1 / 8) =
        ((k : ℝ) / (p₀ + 1)) ^ (3 / 8 : ℝ) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hnk := nu_nonneg m k
    calc 2 * (2 * (p₀ : ℝ) + 1) / nu m p₀ * (nu m k * |(G k).coeff i|)
        ≤ 4 * ((p₀ : ℝ) + 1) * (2 ^ m * (((p₀ : ℝ) + 1) ^ ((1 / 2 : ℝ) - m))⁻¹) *
          (2 * ((m : ℝ) + 1) ^ m * (k : ℝ) ^ ((1 / 2 : ℝ) - m) *
            (A * (1 / ((p₀ : ℝ) + 1)) * ((k : ℝ) / (p₀ + 1)) ^ ((m : ℝ) - 1 / 8))) := by gcongr
      _ = 8 * A * (((m : ℝ) + 1) ^ m * 2 ^ m) * (((k : ℝ) / (p₀ + 1)) ^ ((1 / 2 : ℝ) - m) *
            ((k : ℝ) / (p₀ + 1)) ^ ((m : ℝ) - 1 / 8)) := by
          rw [Real.div_rpow hk0.le hP0.le ((1 / 2 : ℝ) - m)]; field_simp; ring
      _ = _ := by rw [hexp]

end SquareRootGrowth.Diam.First
