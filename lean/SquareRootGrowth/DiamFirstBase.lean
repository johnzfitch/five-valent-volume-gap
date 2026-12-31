/-
"Square-root growth for four outer spins of bounded diameter", Section 2 for the bottom label `0`: the variation of a
solution of the model equation grows at most like the power `3/8` in the normalized gauge. This is the elementary
Volterra argument: the coefficients differ from `1/2` by `1/(16 k²)`, a row has `k` sites and an entry is at most half
the variation of its row, so the growth is `(1 + 1/(4 k))` per row and the true exponent is `1/4`.
-/
import SquareRootGrowth.DiamFirstLadder

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

/-- The normalization at the bottom label `0`. -/
noncomputable def s0 (k : ℕ) : ℝ := √(2 * (k : ℝ) + 1)
/-- The deviation of twice the normalized coefficient from `1`. -/
noncomputable def ep (k : ℕ) : ℝ := 2 * (k : ℝ) / √(4 * (k : ℝ) ^ 2 - 1) - 1

lemma s0_pos (k : ℕ) : 0 < s0 k := Real.sqrt_pos.2 (by positivity)
lemma s0_sq (k : ℕ) : s0 k ^ 2 = 2 * k + 1 := Real.sq_sqrt (by positivity)
lemma s0_mul (k : ℕ) : s0 k * s0 (k + 1) = √(4 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1) := by
  unfold s0; rw [← Real.sqrt_mul (by positivity)]; congr 1; push_cast; ring

lemma ep_bounds {k : ℕ} (hk : 1 ≤ k) : 0 ≤ ep k ∧ ep k ≤ 1 / (8 * (k : ℝ) ^ 2 - 2) := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hy : 0 < 4 * (k : ℝ) ^ 2 - 1 := by nlinarith
  have hs := Real.sqrt_pos.2 hy
  have hs2 := Real.sq_sqrt hy.le
  set y := √(4 * (k : ℝ) ^ 2 - 1) with hyd
  constructor
  · unfold ep; rw [← hyd, sub_nonneg, one_le_div hs]; nlinarith
  · unfold ep; rw [← hyd, sub_le_iff_le_add, div_le_iff₀ hs]
    have e : 8 * (k : ℝ) ^ 2 - 2 = 2 * y ^ 2 := by rw [hs2]; ring
    have h4 : (2 * (k : ℝ)) ^ 2 = y ^ 2 + 1 := by rw [hs2]; ring
    rw [e, show (1 / (2 * y ^ 2) + 1) * y = 1 / (2 * y) + y by field_simp]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [h4]
    have : (1 / (2 * y) + y) ^ 2 = y ^ 2 + 1 + (1 / (2 * y)) ^ 2 := by field_simp; ring
    rw [this]; nlinarith [sq_nonneg (1 / (2 * y))]

/-- The variation in the two characteristic directions between the rows `k` and `k + 1`. -/
noncomputable def Qv (x : ℕ → ℝ[X]) (k : ℕ) : ℝ := nrm (x (k + 1) - X * x k) + nrm (x (k + 1) - x k)

lemma Qv_nonneg (x : ℕ → ℝ[X]) (k : ℕ) : 0 ≤ Qv x k := add_nonneg (nrm_nonneg _) (nrm_nonneg _)

lemma var_le_Qv (x : ℕ → ℝ[X]) (k : ℕ) : nrm ((1 - X) * x k) ≤ Qv x k := by
  rw [show (1 - X) * x k = (x (k + 1) - X * x k) - (x (k + 1) - x k) by ring]; exact nrm_sub_le _ _

lemma var_le_Qv' (x : ℕ → ℝ[X]) (k : ℕ) : nrm ((1 - X) * x (k + 1)) ≤ Qv x k := by
  rw [show (1 - X) * x (k + 1) = (x (k + 1) - X * x k) - X * (x (k + 1) - x k) by ring]
  refine (nrm_sub_le _ _).trans ?_
  rw [nrm_X_mul]; rfl

lemma pow_step {p : ℕ} (hp : 1 ≤ p) :
    1 + (p : ℝ) * (1 / (8 * ((p : ℝ)) ^ 2 - 2)) * (((p : ℝ) - 1) / p) ≤
      (1 - ((p : ℝ) + 1) * (1 / (8 * ((p : ℝ) + 1) ^ 2 - 2))) * (((p : ℝ) + 1) / p) ^ (3 / 8 : ℝ) := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hb : ((p : ℝ) / (p + 1)) ^ (3 / 8 : ℝ) ≤ 1 - 3 / 8 / (p + 1) := by
    have := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / ((p : ℝ) + 1))) (p := 3 / 8)
      (by rw [neg_le_neg_iff, div_le_one (by linarith)]; linarith) (by norm_num) (by norm_num)
    rw [show (p : ℝ) / (p + 1) = 1 + -(1 / ((p : ℝ) + 1)) by field_simp; ring]
    refine this.trans (le_of_eq (by ring))
  have hz : 0 < ((p : ℝ) / (p + 1)) ^ (3 / 8 : ℝ) := by positivity
  have hinv : (((p : ℝ) + 1) / p) ^ (3 / 8 : ℝ) = (((p : ℝ) / (p + 1)) ^ (3 / 8 : ℝ))⁻¹ := by
    rw [← Real.inv_rpow (by positivity), inv_div]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hz]
  have h8 : 0 < 8 * (p : ℝ) ^ 2 - 2 := by nlinarith
  have h9 : 0 < 8 * ((p : ℝ) + 1) ^ 2 - 2 := by nlinarith
  have hA : 0 ≤ (p : ℝ) * (1 / (8 * ((p : ℝ)) ^ 2 - 2)) * (((p : ℝ) - 1) / p) :=
    mul_nonneg (by positivity) (div_nonneg (by linarith) hp0.le)
  refine (mul_le_mul_of_nonneg_left hb (by linarith)).trans ?_
  have e1 : (p : ℝ) * (1 / (8 * ((p : ℝ)) ^ 2 - 2)) * (((p : ℝ) - 1) / p) = (p - 1) / (8 * (p : ℝ) ^ 2 - 2) := by
    field_simp
  have e2 : (p - 1) / (8 * (p : ℝ) ^ 2 - 2) ≤ 1 / (8 * (p + 1)) := by
    rw [div_le_div_iff₀ h8 (by positivity)]; nlinarith
  have e3 : ((p : ℝ) + 1) * (1 / (8 * ((p : ℝ) + 1) ^ 2 - 2)) ≤ 1 / (7 * (p + 1)) := by
    rw [mul_one_div, div_le_div_iff₀ h9 (by positivity)]; nlinarith
  rw [e1]
  have h38 : 0 ≤ 1 - 3 / 8 / ((p : ℝ) + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have e4 : (1 + 1 / (8 * ((p : ℝ) + 1))) * (1 - 3 / 8 / (p + 1)) ≤ 1 - 1 / (7 * (p + 1)) := by
    set t := 1 / ((p : ℝ) + 1) with ht
    have ht0 : 0 < t := by positivity
    rw [show 1 / (8 * ((p : ℝ) + 1)) = t / 8 by rw [ht]; field_simp,
      show 3 / 8 / ((p : ℝ) + 1) = 3 / 8 * t by rw [ht]; ring, show 1 / (7 * ((p : ℝ) + 1)) = t / 7 by rw [ht]; field_simp]
    nlinarith [sq_nonneg t]
  have := mul_le_mul_of_nonneg_right (by linarith : 1 + ((p : ℝ) - 1) / (8 * (p : ℝ) ^ 2 - 2) ≤ 1 + 1 / (8 * (p + 1))) h38
  linarith

/-- The normalized equation. -/
lemma Sol.norm0 {P : ℕ} {V : ℕ → ℝ[X]} (h : Sol 0 P V) (hP : 1 ≤ P) {p : ℕ} (hp : P ≤ p) :
    C (1 + ep (p + 1)) * (C (s0 (p + 1)) * V (p + 1)) + C (1 + ep p) * (X * (C (s0 (p - 1)) * V (p - 1))) =
      (1 + X) * (C (s0 p) * V p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have a0 := s0_pos q; have a1 := s0_pos (q + 1); have a2 := s0_pos (q + 1 + 1)
  have e1 : (1 + ep (q + 1 + 1)) * s0 (q + 1 + 1) = (s0 (q + 1))⁻¹ * (2 * (((q + 1 : ℕ) : ℝ) - (0 : ℕ) + 1)) := by
    unfold ep; rw [← s0_mul (q + 1)]; push_cast; field_simp; ring
  have e2 : (1 + ep (q + 1)) * s0 q = (s0 (q + 1))⁻¹ * (2 * (((q + 1 : ℕ) : ℝ) + (0 : ℕ))) := by
    unfold ep; rw [← s0_mul q]; push_cast; field_simp; ring
  have e3 : s0 (q + 1) = (s0 (q + 1))⁻¹ * (2 * ((q + 1 : ℕ) : ℝ) + 1) := by rw [← s0_sq]; field_simp
  have h1 := h (q + 1) hp
  rw [Nat.add_sub_cancel] at h1
  calc _ = C ((1 + ep (q + 1 + 1)) * s0 (q + 1 + 1)) * V (q + 1 + 1) + C ((1 + ep (q + 1)) * s0 q) * (X * V q) := by
        simp only [C_mul]; ring
    _ = C (s0 (q + 1))⁻¹ * (C (2 * (((q + 1 : ℕ) : ℝ) - (0 : ℕ) + 1)) * V (q + 1 + 1) +
          C (2 * (((q + 1 : ℕ) : ℝ) + (0 : ℕ))) * (X * V q)) := by rw [e1, e2]; simp only [C_mul]; ring
    _ = C ((s0 (q + 1))⁻¹ * (2 * ((q + 1 : ℕ) : ℝ) + 1)) * ((1 + X) * V (q + 1)) := by rw [h1]; simp only [C_mul]; ring
    _ = _ := by rw [← e3]; ring

/-- One row of the growth. -/
lemma Qv_step {P : ℕ} {V x : ℕ → ℝ[X]} (hr : ∀ k, IsRow k (V k)) (h : Sol 0 P V) (hP : 1 ≤ P)
    (hx : x = fun k => C (s0 k) * V k) {p : ℕ} (hp : P ≤ p) :
    Qv x (p + 1) ≤ (((p : ℝ) + 2) / (p + 1)) ^ (3 / 8 : ℝ) * Qv x p := by
  have h1 := h.norm0 hP (p := p + 1) (by omega)
  have hrx : ∀ k, IsRow k (x k) := fun k => by rw [hx]; exact (hr k).C_mul _
  rw [Nat.add_sub_cancel] at h1
  have h2 : C (1 + ep (p + 1 + 1)) * x (p + 1 + 1) + C (1 + ep (p + 1)) * (X * x p) = (1 + X) * x (p + 1) := by
    rw [hx]; exact h1
  obtain ⟨a1, a2⟩ := ep_bounds (k := p + 1) (by omega)
  obtain ⟨b1, b2⟩ := ep_bounds (k := p + 1 + 1) (by omega)
  have q0 := Qv_nonneg x p; have q1 := Qv_nonneg x (p + 1)
  have n1 : nrm (x (p + 1 + 1)) ≤ ((p + 1 + 1 : ℕ) : ℝ) * (Qv x (p + 1) / 2) :=
    (hrx _).nrm_le.trans (by have := var_le_Qv' x (p + 1); gcongr)
  have n2 : nrm (x p) ≤ (p : ℝ) * (Qv x p / 2) := (hrx _).nrm_le.trans (by have := var_le_Qv x p; gcongr)
  set M : ℝ[X] := C (ep (p + 1 + 1)) * x (p + 1 + 1) + C (ep (p + 1)) * (X * x p) with hM
  have hMn : nrm M ≤ ep (p + 1 + 1) * (((p + 1 + 1 : ℕ) : ℝ) * (Qv x (p + 1) / 2)) + ep (p + 1) * ((p : ℝ) * (Qv x p / 2)) := by
    refine (nrm_add_le _ _).trans ?_
    rw [nrm_C_mul, nrm_C_mul, nrm_X_mul, abs_of_nonneg a1, abs_of_nonneg b1]
    gcongr
  have r1 : x (p + 1 + 1) - X * x (p + 1) = (x (p + 1) - X * x p) - M := by
    rw [hM]; simp only [map_add, map_one] at h2; linear_combination h2
  have r2 : x (p + 1 + 1) - x (p + 1) = X * (x (p + 1) - x p) - M := by
    rw [hM]; simp only [map_add, map_one] at h2; linear_combination h2
  have hQ : Qv x (p + 1) ≤ Qv x p + 2 * nrm M := by
    have g1 := nrm_sub_le (x (p + 1) - X * x p) M
    have g2 := nrm_sub_le (X * (x (p + 1) - x p)) M
    rw [nrm_X_mul] at g2
    rw [← r1] at g1; rw [← r2] at g2
    unfold Qv at *; linarith
  have hs := pow_step (p := p + 1) (by omega)
  push_cast at *
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h5 : Qv x (p + 1) * (1 - ((p : ℝ) + 1 + 1) * (1 / (8 * ((p : ℝ) + 1 + 1) ^ 2 - 2))) ≤
      Qv x p * (1 + ((p : ℝ) + 1) * (1 / (8 * ((p : ℝ) + 1) ^ 2 - 2)) * (((p : ℝ) + 1 - 1) / (p + 1))) := by
    have t1 := mul_le_mul_of_nonneg_right b2 (show 0 ≤ ((p : ℝ) + 1 + 1) * Qv x (p + 1) by positivity)
    have t2 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ (p : ℝ) * Qv x p by positivity)
    have e : ((p : ℝ) + 1) * (1 / (8 * ((p : ℝ) + 1) ^ 2 - 2)) * (((p : ℝ) + 1 - 1) / (p + 1)) =
        1 / (8 * ((p : ℝ) + 1) ^ 2 - 2) * p := by
      generalize 1 / (8 * ((p : ℝ) + 1) ^ 2 - 2) = z
      field_simp; ring
    rw [e]; linarith
  have hd : 0 < 1 - ((p : ℝ) + 1 + 1) * (1 / (8 * ((p : ℝ) + 1 + 1) ^ 2 - 2)) := by
    rw [mul_one_div, sub_pos, div_lt_one (by nlinarith)]; nlinarith
  refine le_of_mul_le_mul_right (h5.trans ((mul_le_mul_of_nonneg_left hs q0).trans (le_of_eq ?_))) hd
  rw [show (p : ℝ) + 1 + 1 = p + 2 by ring]; ring

lemma Qv_growth {P : ℕ} {V x : ℕ → ℝ[X]} (hr : ∀ k, IsRow k (V k)) (h : Sol 0 P V) (hP : 1 ≤ P)
    (hx : x = fun k => C (s0 k) * V k) {p : ℕ} (hp : P ≤ p) :
    Qv x p ≤ (((p : ℝ) + 1) / (P + 1)) ^ (3 / 8 : ℝ) * Qv x P := by
  induction p, hp using Nat.le_induction with
  | base => rw [div_self (by positivity), Real.one_rpow, one_mul]
  | succ p hp ih =>
    refine (Qv_step hr h hP hx hp).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans (le_of_eq ?_))
    rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2; push_cast; field_simp; ring

lemma s0_step (k : ℕ) : s0 k ≤ s0 (k + 1) ∧ (s0 (k + 1) - s0 k) * s0 k ≤ 1 ∧ s0 (k + 1) ≤ 2 * s0 k := by
  have h0 := s0_pos k; have h1 := s0_pos (k + 1)
  have e0 := s0_sq k; have e1 := s0_sq (k + 1)
  push_cast at e1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : s0 k ≤ s0 (k + 1) := abs_le_of_sq_le_sq' (by nlinarith) h1.le |>.2
  refine ⟨h2, by nlinarith, abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2⟩

/-- The step to the next row in terms of the variation along the row and the double step. -/
lemma Sol.half0 {P : ℕ} {V : ℕ → ℝ[X]} (h : Sol 0 P V) {p : ℕ} (hp : P ≤ p) :
    V (p + 1) = C (1 / 2) * ((1 + X) * V p) + C ((p : ℝ) / (2 * p + 1)) * (V (p + 1) - X * V (p - 1)) := by
  have h1 := h p hp
  have hp0 : (0 : ℝ) < 2 * (p : ℝ) + 1 := by positivity
  refine mul_left_cancel₀ (C_ne (r := 2 * (2 * (p : ℝ) + 1)) (by positivity)) ?_
  have e1 : C (2 * (2 * (p : ℝ) + 1)) * C (1 / 2) = C (2 * (p : ℝ) + 1) := by rw [← C_mul]; congr 1; ring
  have e2 : C (2 * (2 * (p : ℝ) + 1)) * C ((p : ℝ) / (2 * p + 1)) = C (2 * (p : ℝ)) := by
    rw [← C_mul]; congr 1; field_simp
  simp only [map_add, map_mul, map_sub, map_ofNat, map_one, Nat.cast_zero, map_zero] at h1 e1 e2 ⊢
  linear_combination h1 - (1 + X) * V p * e1 - (V (p + 1) - X * V (p - 1)) * e2

/-- **The growth at the bottom label `0`**: the variations grow at most like `k ^ (-1/8)` in the rational gauge, that is
like `k ^ (3/8)` in the normalized one. -/
theorem growth_zero {P : ℕ} {N : ℝ} {V : ℕ → ℝ[X]} (hr : ∀ k, IsRow k (V k)) (h : Sol 0 P V) (hP : 1 ≤ P)
    (ha : nrm ((1 - X) * V P) ≤ N) (ht : nrm (V (P + 1) - X * V (P - 1)) ≤ N) {p : ℕ} (hp : P ≤ p) :
    nrm ((1 - X) * V p) ≤ 30 * N * ((p : ℝ) / P) ^ (-(1 / 8) : ℝ) ∧
      nrm (V (p + 1) - X * V (p - 1)) ≤ 30 * N * ((p : ℝ) / P) ^ (-(1 / 8) : ℝ) := by
  have hN : 0 ≤ N := (nrm_nonneg _).trans ha
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hpP : (P : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := hP1.trans hpP
  set x : ℕ → ℝ[X] := fun k => C (s0 k) * V k with hx
  have hxk : ∀ k, x k = C (s0 k) * V k := fun _ => rfl
  -- the step in the two gauges
  have conv : ∀ k (Y : ℝ[X]), x (k + 1) - Y * x k = C (s0 (k + 1)) * (V (k + 1) - Y * V k) +
      C (s0 (k + 1) - s0 k) * (Y * V k) := fun k Y => by rw [hxk, hxk, C_sub]; ring
  have hVn : ∀ k, nrm (V k) ≤ k * (nrm ((1 - X) * V k) / 2) := fun k => (hr k).nrm_le
  -- the start
  have hQP : Qv x P ≤ 5 * s0 P * N := by
    have hc := h.half0 le_rfl
    set T := V (P + 1) - X * V (P - 1) with hT
    have hq : (P : ℝ) / (2 * P + 1) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hq0 : 0 ≤ (P : ℝ) / (2 * P + 1) := by positivity
    have hC2 : C (1 / 2 : ℝ) * 2 = 1 := by rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]; norm_num
    have gT : nrm (C ((P : ℝ) / (2 * P + 1)) * T) ≤ N / 2 := by
      rw [nrm_C_mul, abs_of_nonneg hq0]
      calc _ ≤ 1 / 2 * N := mul_le_mul hq ht (nrm_nonneg _) (by norm_num)
        _ = _ := by ring
    have gV : nrm (C (1 / 2) * ((1 - X) * V P)) ≤ N / 2 := by
      rw [nrm_C_mul, abs_of_pos (by norm_num)]; linarith
    have g1 : nrm (V (P + 1) - X * V P) ≤ N := by
      rw [show V (P + 1) - X * V P = C (1 / 2) * ((1 - X) * V P) + C ((P : ℝ) / (2 * P + 1)) * T by
        linear_combination hc + X * V P * hC2]
      exact (nrm_add_le _ _).trans (by linarith)
    have g2 : nrm (V (P + 1) - 1 * V P) ≤ N := by
      rw [show V (P + 1) - 1 * V P = C ((P : ℝ) / (2 * P + 1)) * T - C (1 / 2) * ((1 - X) * V P) by
        linear_combination hc + V P * hC2]
      exact (nrm_sub_le _ _).trans (by linarith)
    obtain ⟨s1, s2, s3⟩ := s0_step P
    have sp := s0_pos P; have sp' := s0_pos (P + 1)
    have g3 : (s0 (P + 1) - s0 P) * nrm (V P) ≤ s0 P * N / 4 := by
      have e := s0_sq P
      have g4 : nrm (V P) ≤ P * (N / 2) := (hVn P).trans (by gcongr)
      calc _ ≤ (s0 (P + 1) - s0 P) * (s0 P ^ 2 / 4 * N) := by
            refine mul_le_mul_of_nonneg_left (g4.trans ?_) (by linarith)
            rw [e]; nlinarith
        _ = ((s0 (P + 1) - s0 P) * s0 P) * (s0 P * N / 4) := by ring
        _ ≤ 1 * (s0 P * N / 4) := by gcongr
        _ = _ := one_mul _
    have g5 : ∀ Y : ℝ[X], nrm (V (P + 1) - Y * V P) ≤ N → nrm (Y * V P) = nrm (V P) →
        nrm (x (P + 1) - Y * x P) ≤ 5 / 2 * s0 P * N := by
      intro Y hY hY2
      rw [conv]
      refine (nrm_add_le _ _).trans ?_
      rw [nrm_C_mul, nrm_C_mul, hY2, abs_of_pos sp', abs_of_nonneg (by linarith : 0 ≤ s0 (P + 1) - s0 P)]
      have : s0 (P + 1) * nrm (V (P + 1) - Y * V P) ≤ 2 * s0 P * N :=
        mul_le_mul s3 hY (nrm_nonneg _) (by positivity)
      nlinarith [mul_nonneg sp.le hN]
    have k1 := g5 X g1 (nrm_X_mul _)
    have k2 := g5 1 g2 (by rw [one_mul])
    rw [one_mul] at k2
    unfold Qv; linarith
  have hQ := (Qv_growth hr h hP hx hp).trans (mul_le_mul_of_nonneg_left hQP (by positivity))
  have sp := s0_pos p; have sP := s0_pos P
  -- the factor
  have hfac : (((p : ℝ) + 1) / (P + 1)) ^ (3 / 8 : ℝ) * (5 * s0 P * N) / s0 p ≤ 10 * N * ((p : ℝ) / P) ^ (-(1 / 8) : ℝ) := by
    have hy : 0 < (p : ℝ) / P := by positivity
    have f1 : (((p : ℝ) + 1) / (P + 1)) ^ (3 / 8 : ℝ) ≤ ((p : ℝ) / P) ^ (3 / 8 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have f2 : s0 P / s0 p ≤ 2 * ((p : ℝ) / P) ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg hy.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, inv_div]
      unfold s0
      rw [← Real.sqrt_div (by positivity), show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp,
        ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp, ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    calc _ = (((p : ℝ) + 1) / (P + 1)) ^ (3 / 8 : ℝ) * (s0 P / s0 p) * (5 * N) := by ring
      _ ≤ ((p : ℝ) / P) ^ (3 / 8 : ℝ) * (2 * ((p : ℝ) / P) ^ (-(1 / 2) : ℝ)) * (5 * N) := by gcongr
      _ = 10 * N * (((p : ℝ) / P) ^ (3 / 8 : ℝ) * ((p : ℝ) / P) ^ (-(1 / 2) : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add hy]; norm_num
  have hQs : Qv x p / s0 p ≤ 10 * N * ((p : ℝ) / P) ^ (-(1 / 8) : ℝ) := (div_le_div_of_nonneg_right hQ sp.le).trans hfac
  have hav : nrm ((1 - X) * V p) ≤ Qv x p / s0 p := by
    rw [le_div_iff₀ sp]
    refine le_trans (le_of_eq ?_) (var_le_Qv x p)
    rw [hxk, show (1 - X) * (C (s0 p) * V p) = C (s0 p) * ((1 - X) * V p) by ring, nrm_C_mul, abs_of_pos sp, mul_comm]
  have hQ0 : 0 ≤ Qv x p / s0 p := div_nonneg (Qv_nonneg _ _) sp.le
  refine ⟨by linarith, ?_⟩
  -- the double step
  have hc := h.half0 hp
  obtain ⟨s1, s2, s3⟩ := s0_step p
  have sp' := s0_pos (p + 1)
  set T := V (p + 1) - X * V (p - 1) with hT
  have eT : C ((p : ℝ) / (2 * p + 1)) * T = C (1 / 2) * ((V (p + 1) - X * V p) + (V (p + 1) - 1 * V p)) := by
    have hC2 : C (1 / 2 : ℝ) * 2 = 1 := by rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]; norm_num
    linear_combination -hc - V (p + 1) * hC2
  have e := s0_sq p
  have g3 : (s0 (p + 1) - s0 p) * nrm (V p) ≤ Qv x p / 4 := by
    have g4 : nrm (V p) ≤ p * (Qv x p / s0 p / 2) := (hVn p).trans (by gcongr)
    calc _ ≤ (s0 (p + 1) - s0 p) * (s0 p ^ 2 / 2 * (Qv x p / s0 p / 2)) := by
          refine mul_le_mul_of_nonneg_left (g4.trans ?_) (by linarith)
          rw [e]; gcongr; linarith
      _ = ((s0 (p + 1) - s0 p) * s0 p) * (Qv x p / 4) := by field_simp; ring
      _ ≤ 1 * (Qv x p / 4) := by have := Qv_nonneg x p; gcongr
      _ = _ := one_mul _
  have g5 : ∀ Y : ℝ[X], nrm (Y * V p) = nrm (V p) →
      s0 p * nrm (V (p + 1) - Y * V p) ≤ nrm (x (p + 1) - Y * x p) + Qv x p / 4 := by
    intro Y hY2
    have k1 : C (s0 (p + 1)) * (V (p + 1) - Y * V p) = (x (p + 1) - Y * x p) - C (s0 (p + 1) - s0 p) * (Y * V p) := by
      rw [conv]; ring
    have k2 := nrm_sub_le (x (p + 1) - Y * x p) (C (s0 (p + 1) - s0 p) * (Y * V p))
    rw [← k1, nrm_C_mul, nrm_C_mul, hY2, abs_of_pos sp', abs_of_nonneg (by linarith : 0 ≤ s0 (p + 1) - s0 p)] at k2
    have : s0 p * nrm (V (p + 1) - Y * V p) ≤ s0 (p + 1) * nrm (V (p + 1) - Y * V p) :=
      mul_le_mul_of_nonneg_right s1 (nrm_nonneg _)
    linarith
  have k1 := g5 X (nrm_X_mul _)
  have k2 := g5 1 (by rw [one_mul])
  have k3 := congrArg nrm eT
  rw [nrm_C_mul, nrm_C_mul, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) / (2 * p + 1)), abs_of_pos (by norm_num)] at k3
  have k4 := nrm_add_le (V (p + 1) - X * V p) (V (p + 1) - 1 * V p)
  have k5 : s0 p * (nrm (V (p + 1) - X * V p) + nrm (V (p + 1) - 1 * V p)) ≤ 3 / 2 * Qv x p := by
    have : Qv x p = nrm (x (p + 1) - X * x p) + nrm (x (p + 1) - 1 * x p) := by unfold Qv; rw [one_mul]
    linarith
  have k6 : (1 : ℝ) / 3 ≤ (p : ℝ) / (2 * p + 1) := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
  have k7 : nrm (V (p + 1) - X * V p) + nrm (V (p + 1) - 1 * V p) ≤ 3 / 2 * (Qv x p / s0 p) := by
    rw [← mul_div_assoc, le_div_iff₀ sp]; linarith
  have k8 := mul_le_mul_of_nonneg_right k6 (nrm_nonneg T)
  linarith

end SquareRootGrowth.Diam.First
