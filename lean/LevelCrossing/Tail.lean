/-
The remainders of the series after the last computed term: with the ratio `3/4` the error of the sum is three times the last term.
-/
import LevelCrossing.Loops

namespace LevelCrossing.Ser

open PhaseRule.Connection Complex Ball

theorem tail_sums {x : ℕ → ℂ} {R : ℝ} (hc : Conv x R) {z : ℂ} (hz : ‖z‖ < R) {M : ℕ} {μ : ℝ}
    (h : ∀ j, ‖x (M + j) * z ^ (M + j)‖ ≤ μ * (3 / 4) ^ j) :
    ‖psum x z - ps x z M‖ ≤ 3 * μ ∧ ‖z * psum (dco x) z - ps1 x z M‖ ≤ (3 * M + 12) * μ := by
  have g0 : HasSum (fun j : ℕ => (3 / 4 : ℝ) ^ j) 4 := by
    have := hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
    norm_num at this; exact this
  have g1 : HasSum (fun j : ℕ => (j : ℝ) * (3 / 4 : ℝ) ^ j) 12 := by
    have := hasSum_coe_mul_geometric_of_norm_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
    norm_num at this; exact this
  have h0 := hc.hasSum hz
  have h1 : HasSum (fun n => n * (x n * z ^ n)) (z * psum (dco x) z) := by
    refine hasSum_congr' (hasSum_shift (hc.dco.hasSum hz) (b' := sh 0 (dco x)) rfl fun _ => rfl) fun n => ?_
    cases n <;> simp [sh, dco, mul_assoc]
  have t0 := (hasSum_nat_add_iff' (M + 1)).2 h0
  have t1 := (hasSum_nat_add_iff' (M + 1)).2 h1
  have e : ∀ j, ‖x (j + (M + 1)) * z ^ (j + (M + 1))‖ ≤ μ * (3 / 4) ^ (j + 1) := fun j => by
    have := h (j + 1); rwa [show M + (j + 1) = j + (M + 1) by omega] at this
  constructor
  · refine le_trans (le_of_eq_of_le (congrArg _ t0.tsum_eq.symm) (tsum_of_norm_bounded ((g0.mul_left (μ * (3 / 4)))) fun j => (e j).trans (le_of_eq ?_))) ?_
    · ring
    · linarith
  · refine le_trans (le_of_eq_of_le (congrArg _ t1.tsum_eq.symm)
      (tsum_of_norm_bounded (((g0.mul_left ((M : ℝ) + 1)).add g1).mul_left (μ * (3 / 4))) fun j => ?_)) ?_
    · rw [norm_mul, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left (e j) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      push_cast; ring
    · linarith

/-- The ball of a sum with its remainder. -/
theorem close {W : ℕ} {x : ℕ → ℂ} {R : ℝ} (hc : Conv x R) {z : ℂ} (hz : ‖z‖ < R) {M m : ℕ} {S S1 : B}
    (h : ∀ j, W * ‖x (M + j) * z ^ (M + j)‖ ≤ m * (3 / 4) ^ j) (hS : In W (ps x z M) S) (hS1 : In W (ps1 x z M) S1) :
    In W (psum x z) (wd S (3 * m)) ∧ In W (z * psum (dco x) z) (wd S1 ((3 * M + 12) * m)) := by
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp only [Nat.cast_zero, In, wd, zero_mul, ofReal_zero, zero_sub, norm_neg] at hS hS1 ⊢
    exact ⟨hS.trans (Nat.cast_le.2 (Nat.le_add_right _ _)), hS1.trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩
  have hW' : (0 : ℝ) < W := Nat.cast_pos.2 hW
  have h2 := tail_sums hc hz (M := M) (μ := m / W) fun j => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hW']; linarith [h j]
  have e : ∀ {y : ℂ} {r : ℝ}, ‖y‖ ≤ r → ‖((W : ℝ) : ℂ) * y‖ ≤ W * r := fun h => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hW'.le]; exact mul_le_mul_of_nonneg_left h hW'.le
  refine ⟨hS.wd ((e h2.1).trans (le_of_eq ?_)), hS1.wd ((e h2.2).trans (le_of_eq ?_))⟩
  · push_cast; field_simp
  · push_cast; field_simp

/-- the size of three terms -/
theorem sz3 {W : ℕ} {x1 x2 x3 : ℂ} {b1 b2 b3 : B} (h1 : In W x1 b1) (h2 : In W x2 b2) (h3 : In W x3 b3) :
    W * max ‖x1‖ (max ‖x2‖ ‖x3‖) ≤ (sz b1 + (sz b2 + sz b3) : ℕ) := by
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have a1 := h1.sz hW
  have a2 := h2.sz hW
  have a3 := h3.sz hW
  push_cast
  rw [mul_max_of_nonneg _ _ hW, mul_max_of_nonneg _ _ hW]
  have c1 : (0 : ℝ) ≤ sz b1 := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ sz b2 := Nat.cast_nonneg _
  have c3 : (0 : ℝ) ≤ sz b3 := Nat.cast_nonneg _
  refine max_le (by linarith) (max_le (by linarith) (by linarith))

/-- The terms after the index `M` in terms of the state, for a ratio `6/5` and `|z| = 1/2`. -/
theorem geo_half {x : ℕ → ℂ} {z : ℂ} (hz : ‖z‖ = 1 / 2) {M : ℕ} {X μ : ℝ} (h : ∀ j, ‖x (M + j)‖ ≤ (6 / 5) ^ j * X) (hμ : X * (1 / 2) ^ M ≤ μ) (j : ℕ) :
    ‖x (M + j) * z ^ (M + j)‖ ≤ μ * (3 / 4) ^ j := by
  rw [norm_mul, norm_pow, hz, pow_add]
  have hX : 0 ≤ X := by simpa using (norm_nonneg _).trans (h 0)
  calc _ ≤ (6 / 5) ^ j * X * ((1 / 2) ^ M * (1 / 2) ^ j) := mul_le_mul_of_nonneg_right (h j) (by positivity)
    _ = X * (1 / 2) ^ M * (3 / 5) ^ j := by rw [show (3 / 5 : ℝ) = 6 / 5 * (1 / 2) by norm_num, mul_pow]; ring
    _ ≤ μ * (3 / 4) ^ j := mul_le_mul hμ (pow_le_pow_left₀ (by norm_num) (by norm_num) j) (by positivity) ((by positivity : (0:ℝ) ≤ X * (1 / 2) ^ M).trans hμ)

/-- The sums of both series at `z = ± 1/2`. -/
theorem uv_close {W : ℕ} {a D H z : ℂ} (ha : ‖a‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hH : ‖H‖ ≤ 1) (hz : ‖z‖ = 1 / 2) {M : ℕ} (hM : 14 ≤ M)
    {u1 u2 u3 v1 v2 v3 S S1 R R1 : B} (h : UvInv W (uc a D H) (vc a D H) z M u1 u2 u3 v1 v2 v3 S S1 R R1) :
    let m := sz u1 + (sz u2 + sz u3) + (sz v1 + (sz v2 + sz v3))
    (In W (psum (uc a D H) z) (wd S (3 * m)) ∧ In W (z * psum (dco (uc a D H)) z) (wd S1 ((3 * M + 12) * m))) ∧
      In W (psum (vc a D H) z) (wd R (3 * m)) ∧ In W (z * psum (dco (vc a D H)) z) (wd R1 ((3 * M + 12) * m)) := by
  intro m
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hz5 : ‖z‖ < 5 / 6 := by rw [hz]; norm_num
  have p : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
  have hzM : ‖z ^ M‖ = (1 / 2) ^ M := by rw [norm_pow, hz]
  -- the state in terms of the scaled terms
  have n1 : ∀ y : ℂ, ‖y‖ * (1 / 2) ^ M = ‖y * z ^ M‖ := fun y => by rw [norm_mul, hzM]
  have n2 : ∀ y : ℂ, ‖y‖ * (1 / 2) ^ M ≤ ‖y * z ^ M / z‖ := fun y => by
    rw [norm_div, ← n1, hz, le_div_iff₀ (by norm_num)]; nlinarith [mul_nonneg (norm_nonneg y) p]
  have n3 : ∀ y : ℂ, ‖y‖ * (1 / 2) ^ M ≤ ‖y * z ^ M / z ^ 2‖ := fun y => by
    rw [norm_div, ← n1, norm_pow, hz, le_div_iff₀ (by norm_num)]; nlinarith [mul_nonneg (norm_nonneg y) p]
  have su := sz3 h.h1 h.h2 h.h3
  have sv := sz3 h.k1 h.k2 h.k3
  set mu := max ‖uc a D H M * z ^ M‖ (max ‖sh 0 (uc a D H) M * z ^ M / z‖ ‖sh 0 (sh 0 (uc a D H)) M * z ^ M / z ^ 2‖)
  set mv := max ‖vc a D H M * z ^ M‖ (max ‖sh (-1) (vc a D H) M * z ^ M / z‖ ‖sh 0 (sh (-1) (vc a D H)) M * z ^ M / z ^ 2‖)
  have X1 : ‖(us a D H M, vs a D H M)‖ * (1 / 2) ^ M ≤ max mu mv := by
    rw [us_eq, vs_eq]
    simp only [Prod.norm_def]
    rw [max_mul_of_nonneg _ _ p, max_mul_of_nonneg _ _ p, max_mul_of_nonneg _ _ p, max_mul_of_nonneg _ _ p, max_mul_of_nonneg _ _ p]
    exact max_le_max (max_le_max (n1 _).le (max_le_max (n2 _) (n3 _))) (max_le_max (n1 _).le (max_le_max (n2 _) (n3 _)))
  have X2 : W * max mu mv ≤ m := by
    rw [mul_max_of_nonneg _ _ hW]
    have : ((m : ℕ) : ℝ) = (sz u1 + (sz u2 + sz u3) : ℕ) + (sz v1 + (sz v2 + sz v3) : ℕ) := Nat.cast_add _ _
    rw [this]
    exact max_le (su.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) (sv.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have G := fun j => grow (X := fun n => ‖(us a D H n, vs a D H n)‖) (q := 6 / 5) (N := M) (fun n hn => (uv_step ha hD hH n).2 (hM.trans hn)) (by norm_num) j
  have gu : ∀ j, ‖uc a D H (M + j)‖ ≤ (6 / 5) ^ j * ‖(us a D H M, vs a D H M)‖ := fun j =>
    (norm_fst_le (us a D H (M + j))).trans ((norm_fst_le (us a D H (M + j), vs a D H (M + j))).trans (G j))
  have gv : ∀ j, ‖vc a D H (M + j)‖ ≤ (6 / 5) ^ j * ‖(us a D H M, vs a D H M)‖ := fun j =>
    (norm_fst_le (vs a D H (M + j))).trans ((norm_snd_le (us a D H (M + j), vs a D H (M + j))).trans (G j))
  have fin : ∀ x : ℕ → ℂ, (∀ j, ‖x (M + j)‖ ≤ (6 / 5) ^ j * ‖(us a D H M, vs a D H M)‖) →
      ∀ j, W * ‖x (M + j) * z ^ (M + j)‖ ≤ m * (3 / 4) ^ j := fun x hx j =>
    (mul_le_mul_of_nonneg_left (geo_half hz hx X1 j) hW).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right X2 (by positivity))
  exact ⟨close (conv_uc ha hD hH) hz5 (fin _ gu) h.hS h.hS1, close (conv_vc ha hD hH) hz5 (fin _ gv) h.hR h.hR1⟩

/-- The sums of the series at `z = -1`, at the distance `1/2`. -/
theorem wl_close {W : ℕ} {e a D H : ℂ} (he : e = 0 ∨ e = 1) (ha : ‖a‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hH : ‖H‖ ≤ 1) {M : ℕ} (hM : 14 ≤ M)
    {x1 x2 x3 S S1 : B} (h : WlInv W (wc e a D H) M x1 x2 x3 S S1) :
    let m := sz x1 + (sz x2 + sz x3)
    In W (psum (wc e a D H) (1 / 2)) (wd S (3 * m)) ∧ In W (1 / 2 * psum (dco (wc e a D H)) (1 / 2)) (wd S1 ((3 * M + 12) * m)) := by
  intro m
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hz : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have p : (0 : ℝ) ≤ (1 / 2) ^ M := by positivity
  have hzM : ‖(1 / 2 : ℂ) ^ M‖ = (1 / 2) ^ M := by rw [norm_pow, hz]
  have n1 : ∀ y : ℂ, ‖y‖ * (1 / 2) ^ M = ‖y * (1 / 2) ^ M‖ := fun y => by rw [norm_mul, hzM]
  have n2 : ∀ y : ℂ, ‖y‖ * (1 / 2) ^ M ≤ ‖y * (1 / 2) ^ M * 2‖ := fun y => by
    rw [norm_mul, ← n1, Complex.norm_ofNat]; nlinarith [mul_nonneg (norm_nonneg y) p]
  have n3 : ∀ y : ℂ, ‖y‖ * (1 / 2) ^ M ≤ ‖y * (1 / 2) ^ M * 4‖ := fun y => by
    rw [norm_mul, ← n1, Complex.norm_ofNat]; nlinarith [mul_nonneg (norm_nonneg y) p]
  have X2 := sz3 h.h1 h.h2 h.h3
  have X1 : ‖ws e a D H M‖ * (1 / 2) ^ M ≤ max ‖wc e a D H M * (1 / 2) ^ M‖ (max ‖sh 0 (wc e a D H) M * (1 / 2) ^ M * 2‖
      ‖sh 0 (sh 0 (wc e a D H)) M * (1 / 2) ^ M * 4‖) := by
    rw [ws_eq]
    simp only [Prod.norm_def]
    rw [max_mul_of_nonneg _ _ p, max_mul_of_nonneg _ _ p]
    exact max_le_max (n1 _).le (max_le_max (n2 _) (n3 _))
  have gu : ∀ j, ‖wc e a D H (M + j)‖ ≤ (6 / 5) ^ j * ‖ws e a D H M‖ := fun j =>
    (norm_fst_le (ws e a D H (M + j))).trans (grow (X := fun n => ‖ws e a D H n‖) (q := 6 / 5) (N := M) (fun n hn => (ws_step he ha hD hH n).2 (hM.trans hn)) (by norm_num) j)
  refine close (conv_wc he ha hD hH) (by rw [hz]; norm_num) (fun j => ?_) h.hS h.hS1
  exact (mul_le_mul_of_nonneg_left (geo_half hz gu X1 j) hW).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right X2 (by positivity))

/-- The sums of the Taylor series at the distance `1/4`. -/
theorem tay_close {W : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {q0 q1 q2 y0 y1 : ℂ} {M : ℕ}
    (hM : (9 * ‖q0‖ + 3 * ‖q1‖ + ‖q2‖) / 27 ≤ (3 - 7 / 3) * (((M : ℝ) + 1) * (M + 2)))
    {x1 x2 x3 x4 S S1 : B} (h : TayInv W (tc t q0 q1 q2 y0 y1) M x1 x2 x3 x4 S S1) :
    let m := sz x1 + (sz x2 + (sz x3 + sz x4))
    In W (psum (tc t q0 q1 q2 y0 y1) (1 / 4)) (wd S (3 * m)) ∧
      In W (1 / 4 * psum (dco (tc t q0 q1 q2 y0 y1)) (1 / 4)) (wd S1 ((3 * (M + 1) + 12) * m)) := by
  intro m
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hz : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  have p : (0 : ℝ) ≤ (1 / 4) ^ M := by positivity
  have hzM : ‖(1 / 4 : ℂ) ^ M‖ = (1 / 4) ^ M := by rw [norm_pow, hz]
  have a1 := h.h1.sz hW
  have a2 := h.h2.sz hW
  have a3 := h.h3.sz hW
  have a4 := h.h4.sz hW
  rw [pow_succ] at a1
  simp only [norm_mul, hzM, hz, Complex.norm_ofNat] at a1 a2 a3 a4
  have e1 : ((m : ℕ) : ℝ) = sz x1 + (sz x2 + (sz x3 + sz x4)) := by push_cast [m]; ring
  have c1 : (0 : ℝ) ≤ sz x1 := Nat.cast_nonneg _
  have c2 : (0 : ℝ) ≤ sz x2 := Nat.cast_nonneg _
  have c3 : (0 : ℝ) ≤ sz x3 := Nat.cast_nonneg _
  have c4 : (0 : ℝ) ≤ sz x4 := Nat.cast_nonneg _
  set b := tc t q0 q1 q2 y0 y1 with hb
  have X : (W * (1 / 4) ^ (M + 1)) * tn (ts t q0 q1 q2 y0 y1 M) ≤ m := by
    rcases (mul_nonneg hW (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (M + 1))).eq_or_lt with h5 | h5
    · rw [← h5, zero_mul]; exact Nat.cast_nonneg _
    · rw [mul_comm, ← le_div_iff₀ h5, tn_le, ts_eq]
      refine ⟨(le_div_iff₀ h5).2 ?_, (le_div_iff₀ h5).2 ?_, (le_div_iff₀ h5).2 ?_, (le_div_iff₀ h5).2 ?_⟩ <;> rw [e1, pow_succ] <;> linarith
  have G := fun j => grow (X := fun n => tn (ts t q0 q1 q2 y0 y1 n)) (N := M) (q := 3) (fun n hn => ts_step h0 h1 le_rfl n (hM.trans (by
    have : (M : ℝ) ≤ n := Nat.cast_le.2 hn
    gcongr))) (by norm_num) j
  refine close (R := 1 / 3) (conv_tc h0 h1 _ _ _ _ _) (by rw [hz]; norm_num) (M := M + 1) (fun j => ?_) h.hS h.hS1
  have h6 : ‖b (M + 1 + j)‖ ≤ 3 ^ j * tn (ts t q0 q1 q2 y0 y1 M) := by
    have := (tn_le.1 (G j)).1
    rw [ts_eq] at this
    rwa [show M + 1 + j = M + j + 1 by omega]
  rw [norm_mul, norm_pow, hz, pow_add _ (M + 1) j]
  calc _ ≤ W * (3 ^ j * tn (ts t q0 q1 q2 y0 y1 M) * ((1 / 4) ^ (M + 1) * (1 / 4) ^ j)) := by gcongr
    _ = (W * (1 / 4) ^ (M + 1)) * tn (ts t q0 q1 q2 y0 y1 M) * (3 / 4) ^ j := by
      rw [show (3 / 4 : ℝ) = 3 * (1 / 4) by norm_num, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right X (by positivity)

end LevelCrossing.Ser
