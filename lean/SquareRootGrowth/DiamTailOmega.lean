/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the residuals of all columns together,
for general links.
-/
import SquareRootGrowth.DiamTailCols

namespace SquareRootGrowth.Diam

open Finset UniformGap

section
variable {Γ q C F : ℝ} {K a R n₁ N : ℕ} {w : ℕ → ℕ → ℝ}
variable {J : ℕ} {nd : Finset (ℕ × ℕ)} {x : ℕ → ℝ} {y : ℤ → ℝ}

/-- The force part. -/
lemma om_force (h : Reg Γ K a R q) (hk : Lks Γ K a J nd x y) (hJR : J ≤ K * R) (hr : Rng K R q n₁ N) (hF : forceG x y K a J w ≤ a ^ 2 * F) (hF0 : 0 ≤ F) {m : ℕ}
    (hm : m ≤ 4 * Sz K R q) :
    (∑ j ∈ range N, √(9 * q ^ 24 * (K * R) / a ^ 2 * ∑ s ∈ range m, zc x y w (K * R + s) (K - 1 - (n₁ + j)) ^ 2)) ^ 2 ≤
      R * F / q ^ 4 := by
  have hK := h.K0; have hq := h.q0; have ha := h.a0; have hR := h.R1
  have hI : J ≤ K * R := hJR
  set c : ℕ → ℝ := fun n => 9 * q ^ 24 * (K * R) / a ^ 2 * ∑ s ∈ range m, zc x y w (K * R + s) (K - 1 - n) ^ 2
  have hc : ∀ n, 0 ≤ c n := fun n => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  refine (sum_sqrt_le (fun j => √(((n₁ + j : ℕ) : ℝ) + 1)) (fun j => c (n₁ + j))
    (fun j => Real.sqrt_pos.2 (by positivity)) fun j => hc _).trans ?_
  have hL : 2 * (n₁ + N) ≤ K := by have := hr.half; omega
  have h1 : ∑ j ∈ range N, 1 / √(((n₁ + j : ℕ) : ℝ) + 1) ≤ 2 * √((n₁ + N : ℕ) : ℝ) :=
    (shift_le (g := fun n => 1 / √((n : ℝ) + 1)) (fun n => by positivity) le_rfl).trans (sum_inv_sqrt_one _)
  have h2 : ∑ j ∈ range N, √(((n₁ + j : ℕ) : ℝ) + 1) * c (n₁ + j) ≤ 9 * q ^ 24 * F / √K := by
    refine (shift_le (g := fun n => √((n : ℝ) + 1) * c n) (fun n => mul_nonneg (Real.sqrt_nonneg _) (hc n)) le_rfl).trans ?_
    have h3 := col_force (x := x) (y := y) (J := J) (w := w) (a := a) (p := m) h.win.K1 hk.KJ hL hI fun s hs => h.V_a (by omega)
    have hI0 : (0 : ℝ) < (K * R : ℕ) * √K := by push_cast; have := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < K); positivity
    replace h3 := h3.trans (div_le_div_of_nonneg_right hF hI0.le)
    calc _ = 9 * q ^ 24 * (K * R) / a ^ 2 * ∑ n ∈ range (n₁ + N), √((n : ℝ) + 1) *
          ∑ s ∈ range m, zc x y w (K * R + s) (K - 1 - n) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun n _ => by simp only [c]; ring
      _ ≤ 9 * q ^ 24 * (K * R) / a ^ 2 * (a ^ 2 * F / ((K * R : ℕ) * √K)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by push_cast; field_simp
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by linarith)
  have h4 : √((n₁ + N : ℕ) : ℝ) ≤ 3 * q ^ 18 / R * √K := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, div_pow, Real.sq_sqrt (by linarith), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    push_cast
    have := hr.short
    have h5 : 0 ≤ (K : ℝ) * q ^ 36 := by positivity
    have h6 : (0 : ℝ) ≤ R ^ 2 := by positivity
    nlinarith
  calc _ ≤ (2 * √((n₁ + N : ℕ) : ℝ)) * (9 * q ^ 24 * F / √K) :=
        mul_le_mul h1 h2 (sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (hc _)) (by positivity)
    _ ≤ (2 * (3 * q ^ 18 / R * √K)) * (9 * q ^ 24 * F / √K) := by gcongr
    _ = 54 * q ^ 42 / R * F := by field_simp; ring
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by positivity)]
      have h5 : 54 * q ^ 46 ≤ (R : ℝ) * R := by
        calc 54 * q ^ 46 ≤ q * q ^ 46 := by gcongr; linarith [h.q1000]
          _ = q ^ 47 * 1 := by ring
          _ ≤ _ := mul_le_mul (h.qRn (by omega)) hR zero_le_one (by linarith)
      calc _ = 54 * q ^ 46 * F := by ring
        _ ≤ (R : ℝ) * R * F := by gcongr
        _ = _ := by ring

/-- The part of the increments and of the drift. -/
lemma om_drift (h : Reg Γ K a R q) (hJR : J ≤ K * R) (hr : Rng K R q n₁ N) (hC : 1 ≤ C) (hCq : C ≤ q) (hF0 : 0 ≤ F) {i₁ : ℕ}
    (hs : ShellG C q F K J i₁ w) {m : ℕ} (hi : K * R + (m + 1) ≤ i₁) :
    (∑ j ∈ range N, √(3 * q ^ 24 * (K * R) * (
      q ^ 122 * R ^ 4 / K ^ 4 * (∑ s ∈ range m, (fc K (K * R) w (n₁ + j) (s + 1) - fc K (K * R) w (n₁ + j) s) ^ 2 +
        ∑ s ∈ range m, (fc K (K * R) w (n₁ + j + 1) (s + 1) - fc K (K * R) w (n₁ + j + 1) s) ^ 2) +
      q ^ 4 / K ^ 4 * (∑ s ∈ range m, Me (fc K (K * R) w (n₁ + j)) s ^ 2 +
        ∑ s ∈ range m, Me (fc K (K * R) w (n₁ + j + 1)) s ^ 2)))) ^ 2 ≤ R * F / q ^ 4 := by
  have hK := h.K0; have hq := h.q0; have hR := h.R1
  have hI : J ≤ K * R := hJR
  have hC0 : 0 < C := by linarith
  set D : ℕ → ℝ := fun n => ∑ s ∈ range m, (fc K (K * R) w n (s + 1) - fc K (K * R) w n s) ^ 2
  set M : ℕ → ℝ := fun n => ∑ s ∈ range m, Me (fc K (K * R) w n) s ^ 2
  have hD : ∀ n, 0 ≤ D n := fun n => sum_nonneg fun _ _ => sq_nonneg _
  have hM : ∀ n, 0 ≤ M n := fun n => sum_nonneg fun _ _ => sq_nonneg _
  have hLK : n₁ + N + 1 ≤ K := by have := hr.half; omega
  have sD : ∑ n ∈ range (n₁ + N + 1), D n ≤ C * q ^ 2 * F := col_incr hs hLK hI (by omega)
  have sM : ∑ n ∈ range (n₁ + N + 1), M n ≤ C * q ^ 2 * K ^ 2 * F :=
    (sum_le_sum fun n _ => Me_sum _ le_rfl).trans (col_mass hs hLK hI hi)
  have s1 : ∀ g : ℕ → ℝ, (∀ n, 0 ≤ g n) → ∑ j ∈ range N, (g (n₁ + j) + g (n₁ + j + 1)) ≤ 2 * ∑ n ∈ range (n₁ + N + 1), g n := by
    intro g hg
    have t1 := shift_le (n₁ := n₁) (N := N) (L := n₁ + N + 1) hg (by omega)
    have t2 := shift_le (n₁ := n₁ + 1) (N := N) (L := n₁ + N + 1) hg (by omega)
    have e : ∑ j ∈ range N, g (n₁ + j + 1) = ∑ j ∈ range N, g (n₁ + 1 + j) :=
      sum_congr rfl fun j _ => by rw [show n₁ + j + 1 = n₁ + 1 + j by ring]
    rw [sum_add_distrib, e]; linarith
  set c : ℕ → ℝ := fun j => 3 * q ^ 24 * (K * R) * (q ^ 122 * R ^ 4 / K ^ 4 * (D (n₁ + j) + D (n₁ + j + 1)) +
    q ^ 4 / K ^ 4 * (M (n₁ + j) + M (n₁ + j + 1))) with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => by
    have := hD (n₁ + j); have := hD (n₁ + j + 1); have := hM (n₁ + j); have := hM (n₁ + j + 1)
    positivity
  have h1 := sum_sqrt_le (N := N) (fun _ => 1) c (fun _ => one_pos) hc0
  change (∑ j ∈ range N, √(c j)) ^ 2 ≤ _
  refine h1.trans ?_
  simp only [one_mul, div_one, sum_const, card_range, nsmul_eq_mul, mul_one]
  have h2 : ∑ j ∈ range N, c j ≤ 3 * q ^ 24 * (K * R) * (q ^ 122 * R ^ 4 / K ^ 4 * (2 * (C * q ^ 2 * F)) +
      q ^ 4 / K ^ 4 * (2 * (C * q ^ 2 * K ^ 2 * F))) := by
    rw [hc, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    have t1 := (s1 D hD).trans (mul_le_mul_of_nonneg_left sD two_pos.le)
    have t2 := (s1 M hM).trans (mul_le_mul_of_nonneg_left sM two_pos.le)
    gcongr
  have h3 : (N : ℝ) * R ^ 2 ≤ 8 * K * q ^ 36 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hr.short
    linarith [(Nat.cast_nonneg n₁ : (0 : ℝ) ≤ n₁)]
  have hr1 : (R : ℝ) ^ 2 / K ≤ q ^ 8 := by
    rw [div_le_iff₀ (by linarith), mul_comm]; exact h.RK
  have h4 : ∑ j ∈ range N, c j ≤ 12 * C * q ^ 164 * R * F / K := by
    refine h2.trans ?_
    have hX : 0 ≤ 6 * C * q ^ 26 * R * F / K := by positivity
    have e : 3 * q ^ 24 * (K * R) * (q ^ 122 * R ^ 4 / K ^ 4 * (2 * (C * q ^ 2 * F)) +
        q ^ 4 / K ^ 4 * (2 * (C * q ^ 2 * K ^ 2 * F))) =
        6 * C * q ^ 26 * R * F / K * (q ^ 122 * (R ^ 2 / K) ^ 2 + q ^ 4) := by field_simp; ring
    rw [e]
    have t : q ^ 122 * ((R : ℝ) ^ 2 / K) ^ 2 + q ^ 4 ≤ 2 * q ^ 138 := by
      have t1 : q ^ 122 * ((R : ℝ) ^ 2 / K) ^ 2 ≤ q ^ 122 * (q ^ 8) ^ 2 := by gcongr
      have t2 : q ^ 4 ≤ q ^ 138 := h.pw (by omega)
      have e2 : q ^ 122 * (q ^ 8) ^ 2 = q ^ 138 := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left t hX).trans (le_of_eq (by ring))
  have hN : (N : ℝ) ≤ 8 * K * q ^ 36 / R ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact h3
  calc _ ≤ 8 * K * q ^ 36 / R ^ 2 * (12 * C * q ^ 164 * R * F / K) :=
        mul_le_mul hN h4 (sum_nonneg fun j _ => hc0 j) (by positivity)
    _ = 96 * C * q ^ 200 * F / R := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      have h5 : 96 * C * q ^ 204 ≤ (R : ℝ) * R := by
        calc 96 * C * q ^ 204 ≤ q * q * q ^ 204 := by gcongr; linarith [h.q1000]
          _ = q ^ 103 * q ^ 103 := by ring
          _ ≤ _ := mul_le_mul (h.qRn (by omega)) (h.qRn (by omega)) (by positivity) (by linarith)
      calc _ = 96 * C * q ^ 204 * F := by ring
        _ ≤ (R : ℝ) * R * F := by gcongr
        _ = _ := by ring

/-- A good end row. -/
lemma end_row (h : Reg Γ K a R q) (hk : Lks Γ K a J nd x y) (hJR : J ≤ K * R) (hC : 1 ≤ C) {i₁ L : ℕ} (hs : ShellG C q F K J i₁ w)
    (hi : K * R + 4 * Sz K R q ≤ i₁) (hL : 2 * L ≤ K) : ∃ m, 2 * Sz K R q ≤ m ∧ m < 3 * Sz K R q ∧
      ∑ n ∈ range L, ((n : ℝ) + 1) * (fc K (K * R) w n m - fc K (K * R) w (n + 1) m) ^ 2 ≤
        400 * C * R * q ^ 32 * F := by
  have hK := h.K0; have hq := h.q0; have hR := h.R1
  have hI : J ≤ K * R := hJR
  have hS := h.S1
  set g : ℕ → ℝ := fun s => ∑ n ∈ range L, ((n : ℝ) + 1) * (fc K (K * R) w n s - fc K (K * R) w (n + 1) s) ^ 2
  have hg : ∀ s, 0 ≤ g s := fun s => sum_nonneg fun n _ => by positivity
  have h1 := col_edge hs h.win.K1 hk.KJ hL hI (p := 4 * Sz K R q) hi (v := 20 * (K * R * q ^ 30))
    fun s hs' => h.V_up hs'.le
  rw [sum_comm] at h1
  change ∑ s ∈ range (4 * Sz K R q), g s ≤ _ at h1
  obtain ⟨j, hj, hmin⟩ := (range (Sz K R q)).exists_min_image (fun j => g (2 * Sz K R q + j)) ⟨0, mem_range.2 hS⟩
  rw [mem_range] at hj
  refine ⟨2 * Sz K R q + j, by omega, by omega, ?_⟩
  change g _ ≤ _
  have h2 : (Sz K R q : ℝ) * g (2 * Sz K R q + j) ≤ ∑ s ∈ range (4 * Sz K R q), g s := by
    calc _ = ∑ i ∈ range (Sz K R q), g (2 * Sz K R q + j) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ range (Sz K R q), g (2 * Sz K R q + i) := sum_le_sum hmin
      _ ≤ _ := shift_le hg (by omega)
  have h3 : (K : ℝ) * R * q ^ 30 ≤ Sz K R q := Reg.S_low
  have h4 : 0 < (K : ℝ) * R * q ^ 30 := by positivity
  refine le_of_mul_le_mul_left ?_ h4
  calc _ ≤ (Sz K R q : ℝ) * g (2 * Sz K R q + j) := mul_le_mul_of_nonneg_right h3 (hg _)
    _ ≤ _ := h2.trans h1
    _ = _ := by field_simp; ring

/-- The part of the end row. -/
lemma om_end (h : Reg Γ K a R q) (hr : Rng K R q n₁ N) (hC : 1 ≤ C) (hCq : C ≤ q) (hF0 : 0 ≤ F) {m : ℕ}
    (hm : 2 * Sz K R q ≤ m)
    (he : ∑ n ∈ range (n₁ + N), ((n : ℝ) + 1) * (fc K (K * R) w n m - fc K (K * R) w (n + 1) m) ^ 2 ≤
        400 * C * R * q ^ 32 * F) :
    (∑ j ∈ range N, √(q ^ 12 * Real.exp (-(1 / q ^ 12 / 2 * ∑ i ∈ Ico (Sz K R q) m, SquareRootGrowth.et K R i)) *
      (fc K (K * R) w (n₁ + j) m - fc K (K * R) w (n₁ + j + 1) m) ^ 2)) ^ 2 ≤ R * F / q ^ 4 := by
  have hq := h.q0; have hR := h.R1
  set e := Real.exp (-(1 / q ^ 12 / 2 * ∑ i ∈ Ico (Sz K R q) m, SquareRootGrowth.et K R i))
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 / q ^ 96 := by
    have h1 : q ^ 48 ≤ 1 / q ^ 12 / 2 * ∑ i ∈ Ico (Sz K R q) m, SquareRootGrowth.et K R i := by
      have := mul_le_mul_of_nonneg_left (h.ta_gap hm) (by positivity : 0 ≤ 1 / q ^ 12 / 2)
      refine le_trans ?_ this
      have e1 : 1 / q ^ 12 / 2 * (4 * q ^ 60) = 2 * q ^ 48 := by field_simp; ring
      rw [e1]; linarith [pow_pos hq 48]
    have h2 : e ≤ Real.exp (-(q ^ 48)) := Real.exp_le_exp.2 (by linarith)
    refine h2.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h3 := Real.pow_div_factorial_le_exp (q ^ 48) (by positivity) 3
    refine le_trans ?_ h3
    rw [le_div_iff₀ (by positivity)]
    have h4 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h4]
    have h5 : 6 ≤ q ^ 48 := by have := h.pw (m := 1) (n := 48) (by omega); rw [pow_one] at this; linarith [h.q1000]
    calc q ^ 96 * 6 ≤ q ^ 96 * q ^ 48 := by gcongr
      _ = _ := by ring
  set d : ℕ → ℝ := fun n => (fc K (K * R) w n m - fc K (K * R) w (n + 1) m) ^ 2
  have hd : ∀ n, 0 ≤ d n := fun n => sq_nonneg _
  change (∑ j ∈ range N, √(q ^ 12 * e * d (n₁ + j))) ^ 2 ≤ _
  refine (sum_sqrt_le (fun j => (n₁ : ℝ) + j + 1) (fun j => q ^ 12 * e * d (n₁ + j)) (fun j => by positivity)
    fun j => mul_nonneg (by positivity) (hd _)).trans ?_
  have h2 : ∑ j ∈ range N, ((n₁ : ℝ) + j + 1) * (q ^ 12 * e * d (n₁ + j)) ≤
      q ^ 12 * e * (400 * C * R * q ^ 32 * F) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ((shift_le (n₁ := n₁) (N := N) (g := fun n =>
      ((n : ℝ) + 1) * d n) (fun n => mul_nonneg (by positivity) (hd n)) le_rfl).trans he) (by positivity))
    rw [mul_sum]; exact sum_congr rfl fun j _ => by push_cast; ring
  calc _ ≤ q ^ 43 * (q ^ 12 * e * (400 * C * R * q ^ 32 * F)) :=
        mul_le_mul hr.harm h2 (sum_nonneg fun j _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (hd _)))
          (by positivity)
    _ ≤ q ^ 43 * (q ^ 12 * (1 / q ^ 96) * (400 * q * R * q ^ 32 * F)) := by gcongr
    _ = 400 * (R * F / q ^ 8) := by field_simp
    _ ≤ q ^ 4 * (R * F / q ^ 8) := by
        gcongr
        have := h.pw (m := 1) (n := 4) (by omega); rw [pow_one] at this; linarith [h.q1000]
    _ = _ := by field_simp

/-- **The residuals together.** -/
lemma omega_le (h : Reg Γ K a R q) (hk : Lks Γ K a J nd x y) (hJR : J ≤ K * R) (hr : Rng K R q n₁ N) (hC : 1 ≤ C) (hCq : C ≤ q) (hF0 : 0 ≤ F)
    (hF : forceG x y K a J w ≤ a ^ 2 * F) (hs : ShellG C q F K J (K * R + 4 * Sz K R q) w) {m : ℕ}
    (hm : 2 * Sz K R q ≤ m) (hm3 : m < 3 * Sz K R q)
    (he : ∑ n ∈ range (n₁ + N), ((n : ℝ) + 1) * (fc K (K * R) w n m - fc K (K * R) w (n + 1) m) ^ 2 ≤
        400 * C * R * q ^ 32 * F) :
    ∑ j ∈ range N, nr m (Sz K R q) (SquareRootGrowth.et K R) (1 / q ^ 12) (fc K (K * R) w) (rh K a R w) (n₁ + j) ≤
      3 * √(R * F / q ^ 4) := by
  have hq := h.q0; have hK := h.K0; have hR := h.R1
  have g1 := Real.le_sqrt_of_sq_le (om_force h hk hJR hr hF hF0 (m := m) (by omega))
  have g2 := Real.le_sqrt_of_sq_le (om_drift h hJR hr hC hCq hF0 hs (m := m) (by omega))
  have g3 := Real.le_sqrt_of_sq_le (om_end h hr hC hCq hF0 hm he)
  refine le_trans ?_ (le_trans (add_le_add (add_le_add g1 g2) g3) (le_of_eq (by ring)))
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  rw [mem_range] at hj
  refine le_trans ?_ (sqrt_add_three (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _))) (mul_nonneg (by positivity) (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _))))) (by positivity))
  unfold nr
  refine Real.sqrt_le_sqrt ?_
  have hjN : ((n₁ + j : ℕ) : ℝ) + 1 ≤ (n₁ : ℝ) + N + 1 := by
    have : ((n₁ + j : ℕ) : ℝ) ≤ ((n₁ + N : ℕ) : ℝ) := by exact_mod_cast (by omega : n₁ + j ≤ n₁ + N)
    push_cast at this ⊢; linarith
  have h1 : ∑ i ∈ range m, SquareRootGrowth.et K R i * rh K a R w (n₁ + j) i ^ 2 ≤ K * R * (
      3 / a ^ 2 * ∑ s ∈ range m, zc x y w (K * R + s) (K - 1 - (n₁ + j)) ^ 2 + q ^ 122 * R ^ 4 / K ^ 4 *
        (∑ s ∈ range m, (fc K (K * R) w (n₁ + j) (s + 1) - fc K (K * R) w (n₁ + j) s) ^ 2 +
          ∑ s ∈ range m, (fc K (K * R) w (n₁ + j + 1) (s + 1) - fc K (K * R) w (n₁ + j + 1) s) ^ 2) +
      q ^ 4 / K ^ 4 * (∑ s ∈ range m, Me (fc K (K * R) w (n₁ + j)) s ^ 2 +
        ∑ s ∈ range m, Me (fc K (K * R) w (n₁ + j + 1)) s ^ 2)) := by
    refine (sum_le_sum fun s hs' => rhG_sq h hk hJR w (s := s) (n := n₁ + j) (by rw [mem_range] at hs'; omega)
      ((mul_le_mul_of_nonneg_right hjN (sq_nonneg _)).trans hr.short) (by have := hr.half; omega)).trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 / (1 / q ^ 12) ^ 2)
  have e2 : 3 / (1 / q ^ 12) ^ 2 = 3 * q ^ 24 := by field_simp
  rw [one_div_one_div]
  refine le_trans (add_le_add le_rfl h2) (le_of_eq ?_)
  rw [e2]; ring


end

end SquareRootGrowth.Diam
