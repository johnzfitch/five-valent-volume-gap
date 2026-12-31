/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 6: the scale `N = 1/θ` of the statement, its
regularity (5) and (8), the links (6), and the comparison of `θ` with `ρ`.
-/
import LowerDegrees.EndsInput

namespace LowerDegrees

/-- `θ²` at `κ = K`, `R = B + (m + 1)/2`. -/
noncomputable def endsTh (m B n T K : ℝ) : ℝ :=
  √(1 - ((T - n) / 2) ^ 2 / (B + (m + 1) / 2) ^ 2 + ((K ^ 2 - n * T) / (2 * K)) ^ 2 / (B + (m + 1) / 2) ^ 2)

section
variable {m B s n T σ κ₀ : ℝ} {a : ℕ}

theorem EndsPar.R_bds (h : EndsPar m B s n T a) : 0 < B + (m + 1) / 2 ∧ B ≤ B + (m + 1) / 2 ∧
    B + (m + 1) / 2 ≤ (m + 2) * B := by
  obtain ⟨b, -, -, -⟩ := h.pos
  have := h.m1
  exact ⟨by linarith, by linarith, by nlinarith⟩

/-- `R θ = √(φ² + R² - a²)`. -/
theorem ends_th_eq (h : EndsPar m B s n T a) : ∃ M, 1 ≤ M ∧ M ≤ endsM m ∧
    ∀ K, endsTh m B n T K = endsP M B n T K / (B + (m + 1) / 2) := by
  obtain ⟨b, -, M1, -⟩ := h.pos
  have m1 := h.m1
  obtain ⟨R0, -, -⟩ := h.R_bds
  have t : (m + 1) ^ 2 / (4 * B) ≤ (m + 1) ^ 2 / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have t0 : 0 ≤ (m + 1) ^ 2 / (4 * B) := by positivity
  refine ⟨(m + 1) + (m + 1) ^ 2 / (4 * B), by linarith, ?_, fun K => ?_⟩
  · unfold endsM
    have h4 := one_le_pow₀ (n := 2) m1
    have h5 : m ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ m1 (by norm_num)
    have h6 : m ≤ m ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by positivity : 0 ≤ m ^ 4) (by linarith : 0 ≤ m)]
  · unfold endsTh endsP
    nth_rw 3 [← Real.sqrt_sq R0.le]
    rw [← Real.sqrt_div' _ (by positivity)]
    congr 1
    unfold endsE endsPhi
    have : B ≠ 0 := by linarith
    have e : B ^ 2 - ((T - n) / 2) ^ 2 + (m + 1 + (m + 1) ^ 2 / (4 * B)) * B = (B + (m + 1) / 2) ^ 2 - ((T - n) / 2) ^ 2 := by
      field_simp; ring
    rw [e]
    have := R0.ne'
    generalize B + (m + 1) / 2 = R at *
    field_simp; ring

theorem EndsPar.th_bds (h : EndsPar m B s n T a) (K : ℝ) : 0 < endsTh m B n T K ∧
    endsTh m B n T K ≤ endsRho m B n T K ∧ endsRho m B n T K ≤ endsM m * (m + 2) * endsTh m B n T K ∧
    1 ≤ (m + 2) ^ 2 * B * endsTh m B n T K ^ 2 := by
  obtain ⟨b, -, M1, -⟩ := h.pos
  have m1 := h.m1
  obtain ⟨R0, R1, R2⟩ := h.R_bds
  obtain ⟨M, hM, hM2, e⟩ := ends_th_eq h
  rw [e K]
  have aB := h.aB2
  have E0 : M * B ≤ endsE M B n T := by unfold endsE; linarith
  have MB : 0 < M * B := by positivity
  have p2 : endsP M B n T K ^ 2 = endsPhi n T K ^ 2 + endsE M B n T :=
    Real.sq_sqrt (by have := sq_nonneg (endsPhi n T K); linarith)
  have p0 : 0 < endsP M B n T K := Real.sqrt_pos.2 (by nlinarith [sq_nonneg (endsPhi n T K)])
  have mono : endsP M B n T K ≤ endsP (endsM m) B n T K := by
    refine Real.sqrt_le_sqrt ?_
    unfold endsE
    have := mul_le_mul_of_nonneg_right hM2 (by linarith : 0 ≤ B)
    linarith
  refine ⟨div_pos p0 R0, div_le_div₀ (p0.le.trans mono) mono (by linarith) R1, ?_, ?_⟩
  · have u : endsP (endsM m) B n T K ≤ endsM m * endsP M B n T K := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, p2]
      have x := sq_nonneg (endsPhi n T K)
      have a1 : endsPhi n T K ^ 2 + endsE (endsM m) B n T ≤ endsM m * (endsPhi n T K ^ 2 + endsE M B n T) := by
        unfold endsE
        have : endsM m * B ≤ endsM m * (M * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith); nlinarith
        nlinarith [mul_nonneg (by linarith : 0 ≤ endsM m - 1) x, mul_nonneg (by linarith : 0 ≤ endsM m - 1) aB]
      refine a1.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      nlinarith
    unfold endsRho
    rw [div_le_iff₀ (by linarith), mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ R0]
    calc _ ≤ endsM m * endsP M B n T K * ((m + 2) * B) := by gcongr
      _ = _ := by ring
  · rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity), one_mul, p2]
    have a1 : (B + (m + 1) / 2) ^ 2 ≤ ((m + 2) * B) ^ 2 := pow_le_pow_left₀ R0.le R2 2
    have a2 : B ≤ endsPhi n T K ^ 2 + endsE M B n T := by
      have := sq_nonneg (endsPhi n T K); nlinarith
    calc _ ≤ ((m + 2) * B) ^ 2 := a1
      _ = (m + 2) ^ 2 * B * B := by ring
      _ ≤ _ := by gcongr

theorem EndsPar.th_lip (h : EndsPar m B s n T a) {K K' : ℝ} (h1 : n ≤ K) (h1' : n ≤ K') (hd : (K - K') ^ 2 = 1) :
    |1 / endsTh m B n T K - 1 / endsTh m B n T K'| ≤ 6 * (m + 2) := by
  obtain ⟨b, -, M1, -⟩ := h.pos
  have m1 := h.m1
  obtain ⟨R0, R1, R2⟩ := h.R_bds
  obtain ⟨M, hM, hM2, e⟩ := ends_th_eq h
  rw [e K, e K']
  have l := h.lipM hM h1 h1' hd
  have B0 : 0 < B := by linarith
  have eq : 1 / (endsP M B n T K / (B + (m + 1) / 2)) - 1 / (endsP M B n T K' / (B + (m + 1) / 2)) =
      (B + (m + 1) / 2) / B * (1 / (endsP M B n T K / B) - 1 / (endsP M B n T K' / B)) := by
    simp only [one_div_div]; field_simp
  rw [eq, abs_mul, abs_of_pos (div_pos R0 B0)]
  have : (B + (m + 1) / 2) / B ≤ m + 2 := by rw [div_le_iff₀ B0]; exact R2
  calc _ ≤ (m + 2) * 6 := mul_le_mul this l (abs_nonneg _) (by linarith)
    _ = _ := by ring

theorem EndsPar.th_lip_sum (h : EndsPar m B s n T a) (hc : EndsCase n T σ κ₀) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ a) :
    |1 / endsTh m B n T (κ₀ + σ * i) - 1 / endsTh m B n T (κ₀ + σ * j)| ≤ 6 * (m + 2) * ((j : ℝ) - i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have i1 := ih (by omega)
    have l := h.th_lip (h.mem hc (by omega : j ≤ a + 1)).1 (h.mem hc (by omega : j + 1 ≤ a + 1)).1 (by
      push_cast; linear_combination hc.sq)
    refine (abs_sub_le _ _ _).trans ((add_le_add i1 l).trans (le_of_eq ?_))
    push_cast; ring

theorem EndsPar.th_lip' (h : EndsPar m B s n T a) (hc : EndsCase n T σ κ₀) {i j : ℕ} (hi : i ≤ a) (hj : j ≤ a) :
    |1 / endsTh m B n T (κ₀ + σ * i) - 1 / endsTh m B n T (κ₀ + σ * j)| ≤ 6 * (m + 2) * |(i : ℝ) - j| := by
  rcases le_total i j with h1 | h1
  · have c : (i : ℝ) ≤ j := by exact_mod_cast h1
    rw [abs_sub_comm (i : ℝ), abs_of_nonneg (by linarith : (0 : ℝ) ≤ j - i)]
    exact h.th_lip_sum hc h1 hj
  · have c : (j : ℝ) ≤ i := by exact_mod_cast h1
    rw [abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ i - j)]
    exact h.th_lip_sum hc h1 hi

theorem EndsPar.th_zero (h : EndsPar m B s n T a) (hc : EndsCase n T σ κ₀) :
    endsTh m B n T (κ₀ + σ * (0 : ℕ)) = 1 := by
  obtain ⟨b, hn, M1, hT⟩ := h.pos
  have e : ((κ₀ + σ * ((0 : ℕ) : ℝ)) ^ 2 - n * T) / (2 * (κ₀ + σ * ((0 : ℕ) : ℝ))) = (T - n) / 2 ∨
      ((κ₀ + σ * ((0 : ℕ) : ℝ)) ^ 2 - n * T) / (2 * (κ₀ + σ * ((0 : ℕ) : ℝ))) = -((T - n) / 2) := by
    rw [Nat.cast_zero, mul_zero, add_zero]
    rcases hc with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · right; field_simp; ring
    · left
      have : κ₀ ≠ 0 := by linarith
      field_simp
  unfold endsTh
  rcases e with e | e <;> rw [e] <;> simp

/-- **The links near the degree `r`.** `u` is the squared link in doubled units. -/
theorem EndsPar.links (h : EndsPar m B s n T a) (hc : EndsCase n T σ κ₀) {r j : ℕ} (hr : r ≤ a) (hj : j ≤ a)
    (hs : |(j : ℝ) - r| ≤ 1 / (12 * (m + 2)) * (1 / endsTh m B n T (κ₀ + σ * r))) {u : ℝ}
    (hu : u = (T ^ 2 - (κ₀ + σ * j) ^ 2) * ((κ₀ + σ * j) ^ 2 - n ^ 2) / (4 * (κ₀ + σ * j) ^ 2 - 1)) :
    |1 - √u / (B + (m + 1) / 2)| ≤ 4 / (1 / endsTh m B n T (κ₀ + σ * r)) ^ 2 := by
  obtain ⟨b, hn, M1, hT⟩ := h.pos
  have m1 := h.m1
  obtain ⟨R0, R1, R2⟩ := h.R_bds
  have t0 := (h.th_bds (κ₀ + σ * r)).1
  have t0' := (h.th_bds (κ₀ + σ * j)).1
  obtain ⟨k1, k2⟩ := h.mem hc (by omega : j ≤ a + 1)
  have hR : EndsPar m B (B + (m + 1) / 2) n T a :=
    ⟨h.m1, h.a1, h.T_eq, h.aB, by linarith, by linarith, h.n_ge, h.nT⟩
  obtain ⟨K, hK⟩ : ∃ K, K = κ₀ + σ * j := ⟨_, rfl⟩
  rw [← hK] at k1 k2 hu t0'
  have U1 := ends_U_mid hR (K := K) (by linarith)
  have U0 := ends_U_nonneg (s := B + (m + 1) / 2) (T := T) (K := K) (by linarith : 1 ≤ n) k1 k2
  have UL := ends_U_low (s := B + (m + 1) / 2) R0 (by linarith : 1 ≤ n) k1 k2
  have g := hR.g_ge
  have dv : 0 ≤ ((B + (m + 1) / 2) ^ 2 - ((T - n) / 2) ^ 2) / (2 * (B + (m + 1) / 2) ^ 2) :=
    div_nonneg (by linarith) (by positivity)
  have eU : u = endsU (B + (m + 1) / 2) n T K * (B + (m + 1) / 2) ^ 2 := by
    rw [hu]; unfold endsU
    have k3 : 4 * K ^ 2 - 1 ≠ 0 := by nlinarith
    have k4 : K ^ 2 - 1 / 4 ≠ 0 := by nlinarith
    have := R0.ne'
    generalize B + (m + 1) / 2 = R at *
    rw [show 4 * (K ^ 2 - 1 / 4) * R ^ 2 = (4 * K ^ 2 - 1) * R ^ 2 by ring]
    field_simp
  have et : endsTh m B n T K ^ 2 = ((B + (m + 1) / 2) ^ 2 - ((T - n) / 2) ^ 2 + ((K ^ 2 - n * T) / (2 * K)) ^ 2) /
      (B + (m + 1) / 2) ^ 2 := by
    have e1 : 1 - ((T - n) / 2) ^ 2 / (B + (m + 1) / 2) ^ 2 + ((K ^ 2 - n * T) / (2 * K)) ^ 2 / (B + (m + 1) / 2) ^ 2 =
        ((B + (m + 1) / 2) ^ 2 - ((T - n) / 2) ^ 2 + ((K ^ 2 - n * T) / (2 * K)) ^ 2) / (B + (m + 1) / 2) ^ 2 := by
      have := R0.ne'
      generalize B + (m + 1) / 2 = R at this ⊢
      field_simp
    unfold endsTh
    rw [Real.sq_sqrt, e1]
    rw [e1]; exact div_nonneg (by have := sq_nonneg ((K ^ 2 - n * T) / (2 * K)); linarith) (by positivity)
  rw [← et] at UL
  rw [eU, Real.sqrt_mul U0, Real.sqrt_sq R0.le, mul_div_cancel_right₀ _ R0.ne']
  obtain ⟨U, hU⟩ : ∃ U, U = endsU (B + (m + 1) / 2) n T K := ⟨_, rfl⟩
  rw [← hU] at U0 U1 UL ⊢
  have s1 : √U ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have s0 := Real.sqrt_nonneg U
  have s2 := Real.sq_sqrt U0
  rw [abs_of_nonneg (by linarith)]
  -- the scales at `j` and `r`
  have l := (abs_le.1 (h.th_lip' hc hj hr)).1
  rw [← hK] at l
  have l2 : 6 * (m + 2) * |(j : ℝ) - r| ≤ 1 / 2 * (1 / endsTh m B n T (κ₀ + σ * r)) := by
    have := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 6 * (m + 2))
    refine this.trans (le_of_eq ?_)
    have : m + 2 ≠ 0 := by linarith
    field_simp; norm_num
  have l3 : endsTh m B n T K ≤ 2 * endsTh m B n T (κ₀ + σ * r) := by
    have : 1 / (2 * endsTh m B n T (κ₀ + σ * r)) ≤ 1 / endsTh m B n T K := by
      have e2 : 1 / (2 * endsTh m B n T (κ₀ + σ * r)) = 1 / 2 * (1 / endsTh m B n T (κ₀ + σ * r)) := by field_simp
      rw [e2]; linarith
    exact (one_div_le_one_div (by positivity) t0').1 this
  have l4 := pow_le_pow_left₀ t0'.le l3 2
  have e3 : 4 / (1 / endsTh m B n T (κ₀ + σ * r)) ^ 2 = (2 * endsTh m B n T (κ₀ + σ * r)) ^ 2 := by field_simp; ring
  rw [e3]
  nlinarith

end

end LowerDegrees
