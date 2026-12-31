/-
Section 4, the analysis: the smallest vertical ratio suffices, and the uniform bound for the sum.
-/
import SharpSlope.Defs

namespace SharpSlope

open Finset

/-! ### The data of `firstU` -/

noncomputable def fQ (τ : ℝ) : ℝ := √(3 - 9 * τ ^ 4 / 4)
noncomputable def fd (τ : ℝ) : ℝ := τ ^ 2 * fQ τ
noncomputable def fρ (τ : ℝ) : ℝ := (1 - fd τ) / (1 + fd τ)
noncomputable def fR (τ : ℝ) (i : ℕ) : ℝ := (2 - (i + 1) * τ ^ 4) / (2 + i * τ ^ 4)
noncomputable def fP (τ : ℝ) (i : ℕ) : ℝ := ∏ j ∈ Icc 1 i, fρ τ * fR τ j
noncomputable def fb (τ : ℝ) (i : ℕ) : ℝ := 2 * (i + 1) / ((2 * i + 1) * (2 * i + 3)) +
    (i + 1) * τ ^ 4 * (3 / 2 - 1 / (2 * (2 * i + 1) * (2 * i + 3))) + (i + 2) * τ ^ 4
noncomputable def fL (τ : ℝ) (i : ℕ) : ℝ :=
  3 / 20 / ((i + 1) * (√(i + 2) + √(i + 1))) + τ / 2 * fb τ i
noncomputable def fT (τ : ℝ) : ℝ := 3 / 20 / 3 + (1 - fd τ) / (8 * √(8 * fQ τ)) +
    τ / 2 * (1 - fd τ) * (1 + (56 * fd τ + 3 * (1 + fd τ)) / (4 * fQ τ ^ 2))

theorem firstU_eq (τ : ℝ) : firstU τ = 3 / 20 * √2 + τ * ((1 + 2 * τ ^ 4) / 3 + (fd τ + τ ^ 4)) +
    ∑ i ∈ Icc 1 8, fP τ i * (fL τ i + τ * fd τ) + fP τ 8 * fT τ := rfl

theorem sum_Icc_one (f : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem fP_succ (τ : ℝ) (i : ℕ) : fP τ (i + 1) = fP τ i * (fρ τ * fR τ (i + 1)) := by
  unfold fP; rw [prod_Icc_succ_top (by omega)]

/-- The range of `τ = s^{-1/4}` for the grid `b = 2s - 2`. -/
structure FirstRange (τ : ℝ) (b : ℕ) : Prop where
  pos : 0 < τ
  b43 : 43 ≤ b
  eq : ((b : ℝ) + 2) * τ ^ 4 = 2

namespace FirstRange
variable {τ : ℝ} {b : ℕ}

theorem h0 (H : FirstRange τ b) : 0 < τ ^ 4 := pow_pos H.pos 4

theorem h1 (H : FirstRange τ b) : τ ^ 4 ≤ 2 / 45 := by
  have : (43 : ℝ) ≤ b := by exact_mod_cast H.b43
  rw [le_div_iff₀ (by norm_num)]
  nlinarith [H.eq, H.h0]

theorem τ1 (H : FirstRange τ b) : τ ≤ 59 / 128 := by
  by_contra hc
  have := pow_lt_pow_left₀ (not_le.1 hc) (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
  have h := H.h1
  norm_num at this; linarith

theorem Q2 (H : FirstRange τ b) : fQ τ ^ 2 = 3 - 9 * τ ^ 4 / 4 :=
  Real.sq_sqrt (by linarith [H.h1])

theorem Q0 (H : FirstRange τ b) : 0 < fQ τ := Real.sqrt_pos.2 (by linarith [H.h1])

theorem d2 (_H : FirstRange τ b) : fd τ ^ 2 = τ ^ 4 * fQ τ ^ 2 := by unfold fd; ring

theorem d0 (H : FirstRange τ b) : 0 < fd τ := mul_pos (pow_pos H.pos 2) H.Q0

theorem d1 (H : FirstRange τ b) : fd τ < 1 := by
  have h := H.d2
  rw [H.Q2] at h
  have h1 := H.h1
  have h0 := H.h0
  by_contra hc
  nlinarith [not_lt.1 hc]

theorem ρ0 (H : FirstRange τ b) : 0 < fρ τ := div_pos (by linarith [H.d1]) (by linarith [H.d0])

theorem ρ1 (H : FirstRange τ b) : fρ τ < 1 := by
  unfold fρ; rw [div_lt_one (by linarith [H.d0])]; linarith [H.d0]

theorem R0 (H : FirstRange τ b) {i : ℕ} (hi : i ≤ b + 1) : 0 ≤ fR τ i := by
  have h0 := H.h0
  refine div_nonneg ?_ (by positivity)
  have : (i : ℝ) + 1 ≤ b + 2 := by exact_mod_cast (by omega : i + 1 ≤ b + 2)
  nlinarith [H.eq]

theorem R_le (H : FirstRange τ b) (i : ℕ) : fR τ i ≤ 1 := by
  have h0 := H.h0
  have : 0 ≤ (i : ℝ) * τ ^ 4 := by positivity
  unfold fR
  rw [div_le_one (by linarith)]; linarith

theorem R_last (H : FirstRange τ b) : fR τ (b + 1) = 0 := by
  unfold fR
  rw [show (2 : ℝ) - (((b + 1 : ℕ) : ℝ) + 1) * τ ^ 4 = 0 by push_cast; linarith [H.eq], zero_div]

theorem P0 (H : FirstRange τ b) : ∀ {i : ℕ}, i ≤ b + 1 → 0 ≤ fP τ i
  | 0, _ => by simp [fP]
  | i + 1, hi => by
    rw [fP_succ]
    exact mul_nonneg (H.P0 (by omega)) (mul_nonneg H.ρ0.le (H.R0 hi))

theorem b_ge (H : FirstRange τ b) (i : ℕ) : (i + 2) * τ ^ 4 ≤ fb τ i := by
  have h0 := H.h0
  unfold fb
  have h1 : (1 : ℝ) / (2 * (2 * i + 1) * (2 * i + 3)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ i := by positivity
    nlinarith
  have h2 : 0 ≤ (i + 1) * τ ^ 4 * (3 / 2 - 1 / (2 * (2 * i + 1) * (2 * i + 3))) :=
    mul_nonneg (by positivity) (by linarith)
  have h3 : (0 : ℝ) ≤ 2 * (i + 1) / ((2 * i + 1) * (2 * i + 3)) := by positivity
  linarith

theorem b_le (H : FirstRange τ b) (i : ℕ) : fb τ i ≤ 1 / (2 * i + 1) + (3 * i + 4) * τ ^ 4 := by
  have h0 := H.h0
  unfold fb
  have h1 : (0 : ℝ) ≤ 1 / (2 * (2 * i + 1) * (2 * i + 3)) := by positivity
  have h2 : (2 : ℝ) * (i + 1) / ((2 * i + 1) * (2 * i + 3)) ≤ 1 / (2 * i + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(by positivity : (0 : ℝ) ≤ i)]
  have h3 : (i + 1) * τ ^ 4 * (3 / 2 - 1 / (2 * (2 * i + 1) * (2 * i + 3))) ≤
      (i + 1) * τ ^ 4 * (3 / 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 0 ≤ (i : ℝ) * τ ^ 4 := by positivity
  linarith

/-- The coefficient left at `P_i` after the summation by parts. -/
theorem coeff_nonneg (H : FirstRange τ b) (i : ℕ) :
    0 ≤ fL τ i - τ * (1 - fd τ) / 2 * (1 - fR τ (i + 1)) := by
  have h0 := H.h0
  have hτ := H.pos
  have hb := H.b_ge i
  have hi : (0 : ℝ) ≤ i := by positivity
  have h1 : 1 - fR τ (i + 1) ≤ (2 * i + 3) * τ ^ 4 / 2 := by
    unfold fR
    push_cast
    have hd : 0 < 2 + ((i : ℝ) + 1) * τ ^ 4 := by positivity
    have e : 1 - (2 - ((i : ℝ) + 1 + 1) * τ ^ 4) / (2 + (i + 1) * τ ^ 4) =
        (2 * i + 3) * τ ^ 4 / (2 + (i + 1) * τ ^ 4) := by field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (by have : 0 ≤ ((i : ℝ) + 1) * τ ^ 4 := by positivity
          linarith)
  have h2 : 0 ≤ 1 - fR τ (i + 1) := by linarith [H.R_le (i + 1)]
  have h3 : τ * (1 - fd τ) / 2 ≤ τ / 2 := by have := mul_pos hτ H.d0; linarith
  have h4 := mul_le_mul h3 h1 h2 (by positivity)
  have h5 : (0 : ℝ) ≤ 3 / 20 / ((i + 1) * (√(i + 2) + √(i + 1))) := by positivity
  have h6 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ τ / 2)
  have h7 : 0 ≤ τ * τ ^ 4 := by positivity
  unfold fL
  nlinarith

/-- Summation by parts, for any sequence with `P_0 = 1`. -/
theorem parts (τ K : ℝ) (P : ℕ → ℝ) (h0 : P 0 = 1) (n : ℕ) :
    ∑ i ∈ range n, (P (i + 1) * fL τ (i + 1) + K * (fR τ (i + 1) * P i - P (i + 1))) +
        K * (fR τ (n + 1) * P n) =
      K * fR τ 1 + ∑ i ∈ range n, P (i + 1) * (fL τ (i + 1) - K * (1 - fR τ (i + 1 + 1))) := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [sum_range_succ, sum_range_succ]; linear_combination ih

/-- **Why the smallest vertical ratio suffices.** -/
theorem abel (H : FirstRange τ b) {r : ℕ} (hr : r ≤ b) (P Z : ℕ → ℝ) (hP : P 0 = 1)
    (hZ : ∀ i < r, fd τ ≤ Z (i + 1) ∧ Z (i + 1) ≤ 1)
    (hrec : ∀ i < r, P (i + 1) * (1 + Z (i + 1)) = P i * (fR τ (i + 1) * (1 - Z (i + 1)))) :
    ∑ i ∈ range r, P (i + 1) * (fL τ (i + 1) + τ * Z (i + 1)) ≤
      ∑ i ∈ range b, fP τ (i + 1) * (fL τ (i + 1) + τ * fd τ) := by
  have hd0 := H.d0
  have hd1 := H.d1
  have hτ := H.pos
  set K := τ * (1 - fd τ) / 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; have := mul_nonneg hτ.le (sub_nonneg.2 hd1.le); linarith
  have hPle : ∀ i ≤ r, 0 ≤ P i ∧ P i ≤ fP τ i := by
    intro i
    induction i with
    | zero => intro _; rw [hP]; simp [fP]
    | succ i ih =>
      intro hi
      obtain ⟨p0, p1⟩ := ih (by omega)
      obtain ⟨z0, z1⟩ := hZ i (by omega)
      have hz : 0 < 1 + Z (i + 1) := by linarith
      have e : P (i + 1) = P i * (fR τ (i + 1) * ((1 - Z (i + 1)) / (1 + Z (i + 1)))) := by
        rw [eq_comm, ← mul_div_assoc, ← mul_div_assoc, div_eq_iff hz.ne', hrec i (by omega)]
      have q0 : 0 ≤ (1 - Z (i + 1)) / (1 + Z (i + 1)) := div_nonneg (by linarith) hz.le
      have q1 : (1 - Z (i + 1)) / (1 + Z (i + 1)) ≤ fρ τ := by
        unfold fρ
        rw [div_le_div_iff₀ hz (by linarith)]; nlinarith
      have R0 := H.R0 (i := i + 1) (by omega)
      rw [e, fP_succ]
      refine ⟨by positivity, ?_⟩
      rw [mul_comm (fρ τ)]
      exact mul_le_mul p1 (mul_le_mul_of_nonneg_left q1 R0) (mul_nonneg R0 q0)
        (H.P0 (by omega))
  have s1 : ∑ i ∈ range r, P (i + 1) * (fL τ (i + 1) + τ * Z (i + 1)) ≤
      ∑ i ∈ range r, (P (i + 1) * fL τ (i + 1) + K * (fR τ (i + 1) * P i - P (i + 1))) := by
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    obtain ⟨z0, z1⟩ := hZ i hi
    have h1 := hrec i hi
    obtain ⟨p0, -⟩ := hPle i (by omega)
    obtain ⟨p1, -⟩ := hPle (i + 1) (by omega)
    have R0 := H.R0 (i := i + 1) (by omega)
    have e : 2 * Z (i + 1) * P (i + 1) = (1 - Z (i + 1)) * (fR τ (i + 1) * P i - P (i + 1)) := by
      linear_combination h1
    have h2 : 0 ≤ fR τ (i + 1) * P i - P (i + 1) := by
      rcases z1.eq_or_lt with hz | hz
      · rw [hz] at h1
        have : P (i + 1) = 0 := by linarith
        rw [this]; have := mul_nonneg R0 p0; linarith
      · have h3 : 0 ≤ 2 * Z (i + 1) * P (i + 1) := by
          have : 0 ≤ Z (i + 1) := by linarith
          positivity
        rw [e] at h3
        exact nonneg_of_mul_nonneg_right h3 (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (by linarith : 1 - Z (i + 1) ≤ 1 - fd τ) h2
    have h4 := mul_le_mul_of_nonneg_left (e.le.trans h3) hτ.le
    rw [hK]; linarith
  have p1 := parts τ K P hP r
  have p2 := parts τ K (fP τ) (by simp [fP]) b
  rw [H.R_last] at p2
  have s2 : ∑ i ∈ range r, P (i + 1) * (fL τ (i + 1) - K * (1 - fR τ (i + 1 + 1))) ≤
      ∑ i ∈ range b, fP τ (i + 1) * (fL τ (i + 1) - K * (1 - fR τ (i + 1 + 1))) := by
    refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (range_subset_range.2 hr) fun i hi _ => ?_)
    · rw [mem_range] at hi
      exact mul_le_mul_of_nonneg_right (hPle (i + 1) (by omega)).2 (H.coeff_nonneg (i + 1))
    · rw [mem_range] at hi
      exact mul_nonneg (H.P0 (by omega)) (H.coeff_nonneg (i + 1))
  have s3 : ∑ i ∈ range b, (fP τ (i + 1) * fL τ (i + 1) + K * (fR τ (i + 1) * fP τ i - fP τ (i + 1))) =
      ∑ i ∈ range b, fP τ (i + 1) * (fL τ (i + 1) + τ * fd τ) := by
    refine sum_congr rfl fun i _ => ?_
    have h1 : fρ τ * (1 + fd τ) = 1 - fd τ := div_mul_cancel₀ _ (by linarith)
    rw [fP_succ, hK]
    linear_combination (-(τ / 2) * fP τ i * fR τ (i + 1)) * h1
  have s4 : 0 ≤ K * (fR τ (r + 1) * P r) :=
    mul_nonneg hK0 (mul_nonneg (H.R0 (by omega)) (hPle r le_rfl).1)
  rw [s3] at p2
  linarith

/-! ### The tail -/

theorem geom_one {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    ∑ j ∈ range n, ρ ^ (j + 1) ≤ ρ / (1 - ρ) := by
  have e : (∑ j ∈ range n, ρ ^ (j + 1)) * (1 - ρ) = ρ - ρ ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_mul, ih]; ring
  rw [le_div_iff₀ (by linarith), e]
  linarith [pow_nonneg h0 (n + 1)]

theorem geom_two {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (n : ℕ) :
    ∑ j ∈ range n, ((j : ℝ) + 1) * ρ ^ (j + 1) ≤ ρ / (1 - ρ) ^ 2 := by
  have e : (∑ j ∈ range n, ((j : ℝ) + 1) * ρ ^ (j + 1)) * (1 - ρ) ^ 2 =
      ρ - (n + 1) * ρ ^ (n + 1) + n * ρ ^ (n + 2) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring
  rw [le_div_iff₀ (pow_pos (by linarith) 2), e]
  have h2 : ρ ^ (n + 2) ≤ ρ ^ (n + 1) := pow_le_pow_of_le_one h0 h1.le (by omega)
  have h3 := pow_nonneg h0 (n + 1)
  have h4 : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem root_tail (n : ℕ) :
    ∑ j ∈ range n, 1 / (((j : ℝ) + 9 + 1) * (√(j + 9 + 2) + √(j + 9 + 1))) ≤ 1 / 3 := by
  have key : ∑ j ∈ range n, 1 / (((j : ℝ) + 9 + 1) * (√(j + 9 + 2) + √(j + 9 + 1))) ≤
      1 / 3 - 1 / √(n + 9) := by
    induction n with
    | zero =>
      have : √((0 : ℕ) + 9 : ℝ) = 3 := by
        rw [show ((0 : ℕ) + 9 : ℝ) = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [this]; simp
    | succ n ih =>
      rw [sum_range_succ]
      have a0 : (0 : ℝ) < n + 9 := by positivity
      have p := Real.sqrt_pos.2 a0
      have q := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < n + 9 + 1)
      have p2 := Real.sq_sqrt a0.le
      have q2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 9 + 1)
      have hpq : √((n : ℝ) + 9) ≤ √(n + 9 + 1) := Real.sqrt_le_sqrt (by linarith)
      have hqr : √((n : ℝ) + 9 + 1) ≤ √(n + 9 + 2) := Real.sqrt_le_sqrt (by linarith)
      have e : (((n + 1 : ℕ) : ℝ) + 9) = n + 9 + 1 := by push_cast; ring
      rw [e]
      have h1 : 1 / √((n : ℝ) + 9) - 1 / √(n + 9 + 1) =
          1 / (√(n + 9) * √(n + 9 + 1) * (√(n + 9 + 1) + √(n + 9))) := by
        field_simp
        linear_combination q2 - p2
      have h2 : 1 / (((n : ℝ) + 9 + 1) * (√(n + 9 + 2) + √(n + 9 + 1))) ≤
          1 / (√(n + 9) * √(n + 9 + 1) * (√(n + 9 + 1) + √(n + 9))) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        refine mul_le_mul ?_ (by linarith) (by positivity) (by positivity)
        nlinarith
      linarith
  have : (0 : ℝ) ≤ 1 / √(n + 9) := by positivity
  linarith

theorem sq_tail (n : ℕ) : ∑ j ∈ range n, (1 / (2 * ((j : ℝ) + 9) + 1)) ^ 2 ≤ 1 / 32 := by
  have key : ∑ j ∈ range n, (1 / (2 * ((j : ℝ) + 9) + 1)) ^ 2 ≤ 1 / 36 - 1 / (4 * ((n : ℝ) + 9)) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      have h : (1 / (2 * ((n : ℝ) + 9) + 1)) ^ 2 ≤ 1 / (4 * (n + 9)) - 1 / (4 * ((n + 1 : ℕ) + 9)) := by
        push_cast
        have e : 1 / (4 * ((n : ℝ) + 9)) - 1 / (4 * (n + 1 + 9)) = 1 / (4 * (n + 9) * (n + 1 + 9)) := by
          field_simp; ring
        rw [e, div_pow, one_pow]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [(by positivity : (0 : ℝ) ≤ n)])
      linarith
  have : (0 : ℝ) ≤ 1 / (4 * (n + 9)) := by positivity
  linarith

/-- Cauchy–Schwarz for the middle series. -/
theorem cs_tail {d : ℝ} (h0 : 0 < d) (h1 : d < 1) (n : ℕ) :
    ∑ j ∈ range n, ((1 - d) / (1 + d)) ^ (j + 1) * (1 / (2 * ((j : ℝ) + 9) + 1)) ≤
      (1 - d) / (4 * √(8 * d)) := by
  set ρ := (1 - d) / (1 + d) with hρ
  have r0 : 0 < ρ := div_pos (by linarith) (by linarith)
  have r1 : ρ < 1 := by rw [hρ, div_lt_one (by linarith)]; linarith
  have cs := sum_mul_sq_le_sq_mul_sq (range n) (fun j => ρ ^ (j + 1))
    (fun j : ℕ => 1 / (2 * ((j : ℝ) + 9) + 1))
  have g : ∑ j ∈ range n, (ρ ^ (j + 1)) ^ 2 ≤ (1 - d) ^ 2 / (4 * d) := by
    have := geom_one (sq_nonneg ρ) (by nlinarith : ρ ^ 2 < 1) n
    have e0 : ∑ j ∈ range n, (ρ ^ (j + 1)) ^ 2 = ∑ j ∈ range n, (ρ ^ 2) ^ (j + 1) :=
      sum_congr rfl fun j _ => by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e0]
    refine this.trans (le_of_eq ?_)
    have e : 1 - ρ ^ 2 = 4 * d / (1 + d) ^ 2 := by rw [hρ]; field_simp; ring
    rw [e, hρ]; field_simp
  have hs := Real.sqrt_pos.2 (by positivity : 0 < 8 * d)
  have hs2 := Real.sq_sqrt (by positivity : 0 ≤ 8 * d)
  refine abs_le_of_sq_le_sq' ?_ (div_nonneg (by linarith) (by positivity)) |>.2
  refine cs.trans ?_
  refine (mul_le_mul g (sq_tail n) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  rw [div_pow, mul_pow, hs2]
  refine le_of_eq ?_
  field_simp; norm_num

/-- **A short uniform bound for the sum.** -/
theorem tail (H : FirstRange τ b) {n : ℕ} (hn : 8 + n ≤ b) :
    ∑ j ∈ range n, fP τ (8 + j + 1) * (fL τ (8 + j + 1) + τ * fd τ) ≤ fP τ 8 * fT τ := by
  have hd0 := H.d0
  have hd1 := H.d1
  have hτ := H.pos
  have h0 := H.h0
  have r0 := H.ρ0
  have r1 := H.ρ1
  have hQ := H.Q0
  have P8 := H.P0 (i := 8) (by omega)
  have hP : ∀ j ≤ n, fP τ (8 + j) ≤ fP τ 8 * fρ τ ^ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have R0 := H.R0 (i := 8 + j + 1) (by omega)
      have R1 := H.R_le (8 + j + 1)
      have q := mul_le_mul a (mul_le_of_le_one_right r0.le R1) (mul_nonneg r0.le R0)
        (mul_nonneg P8 (pow_nonneg r0.le j))
      rw [show 8 + (j + 1) = 8 + j + 1 by ring, fP_succ, pow_succ]
      linarith
  have hL : ∀ j : ℕ, fL τ (8 + j + 1) ≤
      3 / 20 * (1 / (((j : ℝ) + 9 + 1) * (√(j + 9 + 2) + √(j + 9 + 1)))) +
        τ / 2 * (1 / (2 * ((j : ℝ) + 9) + 1)) + τ / 2 * τ ^ 4 * (28 + 3 * (j + 1)) := by
    intro j
    have := mul_le_mul_of_nonneg_left (H.b_le (8 + j + 1)) (by positivity : 0 ≤ τ / 2)
    have e : ((8 + j + 1 : ℕ) : ℝ) = j + 9 := by push_cast; ring
    unfold fL
    rw [e] at this ⊢
    rw [show (3 : ℝ) / 20 / (((j : ℝ) + 9 + 1) * (√(j + 9 + 2) + √(j + 9 + 1))) =
      3 / 20 * (1 / (((j : ℝ) + 9 + 1) * (√(j + 9 + 2) + √(j + 9 + 1)))) by ring]
    linarith
  have hL0 : ∀ i, 0 ≤ fL τ i := fun i => by
    have := mul_nonneg (by positivity : 0 ≤ τ / 2) ((by positivity : (0 : ℝ) ≤ (i + 2) * τ ^ 4).trans
      (H.b_ge i))
    unfold fL; positivity
  have step : ∀ j ∈ range n, fP τ (8 + j + 1) * (fL τ (8 + j + 1) + τ * fd τ) ≤
      fP τ 8 * (3 / 20 * (1 / (((j : ℝ) + 9 + 1) * (√(j + 9 + 2) + √(j + 9 + 1)))) +
        τ / 2 * (fρ τ ^ (j + 1) * (1 / (2 * ((j : ℝ) + 9) + 1))) +
        (14 * τ * τ ^ 4 + τ * fd τ) * fρ τ ^ (j + 1) +
        3 / 2 * τ * τ ^ 4 * (((j : ℝ) + 1) * fρ τ ^ (j + 1))) := by
    intro j hj
    rw [mem_range] at hj
    have a := hP (j + 1) hj
    have c0 : 0 ≤ fL τ (8 + j + 1) + τ * fd τ := by have := hL0 (8 + j + 1); positivity
    refine (mul_le_mul_of_nonneg_right a c0).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ P8
    have q0 := pow_pos r0 (j + 1)
    have q1 : fρ τ ^ (j + 1) ≤ 1 := pow_le_one₀ r0.le r1.le
    have b1 := mul_le_mul_of_nonneg_left (hL j) q0.le
    have b2 : fρ τ ^ (j + 1) * (3 / 20 * (1 / (((j : ℝ) + 9 + 1) * (√(j + 9 + 2) + √(j + 9 + 1))))) ≤
        3 / 20 * (1 / (((j : ℝ) + 9 + 1) * (√(j + 9 + 2) + √(j + 9 + 1)))) :=
      mul_le_of_le_one_left (by positivity) q1
    nlinarith
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ P8
  simp only [sum_add_distrib, ← mul_sum]
  have t1 := root_tail n
  have t2 : ∑ j ∈ range n, fρ τ ^ (j + 1) * (1 / (2 * ((j : ℝ) + 9) + 1)) ≤
      (1 - fd τ) / (4 * √(8 * fd τ)) := cs_tail hd0 hd1 n
  have t3 := geom_one r0.le r1 n
  have t4 := geom_two r0.le r1 n
  have e1 : 1 - fρ τ = 2 * fd τ / (1 + fd τ) := by unfold fρ; field_simp; ring
  have e3 : fρ τ / (1 - fρ τ) = (1 - fd τ) / (2 * fd τ) := by
    rw [e1]; unfold fρ; field_simp
  have e4 : fρ τ / (1 - fρ τ) ^ 2 = (1 - fd τ) * (1 + fd τ) / (4 * fd τ ^ 2) := by
    rw [e1]; unfold fρ; field_simp; norm_num
  rw [e3] at t3
  rw [e4] at t4
  have e2 : τ / 2 * ((1 - fd τ) / (4 * √(8 * fd τ))) = (1 - fd τ) / (8 * √(8 * fQ τ)) := by
    have : √(8 * fd τ) = τ * √(8 * fQ τ) := by
      unfold fd
      rw [show 8 * (τ ^ 2 * fQ τ) = τ ^ 2 * (8 * fQ τ) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hτ.le]
    have hq := Real.sqrt_pos.2 (by positivity : 0 < 8 * fQ τ)
    rw [this]; field_simp; norm_num
  have m1 := mul_le_mul_of_nonneg_left t1 (by norm_num : (0 : ℝ) ≤ 3 / 20)
  have m2 := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ τ / 2)
  have m3 := mul_le_mul_of_nonneg_left t3 (by positivity : (0 : ℝ) ≤ 14 * τ * τ ^ 4 + τ * fd τ)
  have m4 := mul_le_mul_of_nonneg_left t4 (by positivity : (0 : ℝ) ≤ 3 / 2 * τ * τ ^ 4)
  rw [e2] at m2
  have e5 : (14 * τ * τ ^ 4 + τ * fd τ) * ((1 - fd τ) / (2 * fd τ)) +
      3 / 2 * τ * τ ^ 4 * ((1 - fd τ) * (1 + fd τ) / (4 * fd τ ^ 2)) =
      τ / 2 * (1 - fd τ) * (1 + (56 * fd τ + 3 * (1 + fd τ)) / (4 * fQ τ ^ 2)) := by
    have hh : fQ τ ^ 2 = fd τ ^ 2 / τ ^ 4 := by rw [H.d2]; field_simp
    rw [hh]; field_simp; ring
  unfold fT
  rw [← e5]
  linarith

/-- (4.4) and (4.5): the bound by `firstU`. -/
theorem total (H : FirstRange τ b) {r : ℕ} (hr : r ≤ b) (P Z : ℕ → ℝ) (hP : P 0 = 1)
    (hZ : ∀ i < r, fd τ ≤ Z (i + 1) ∧ Z (i + 1) ≤ 1)
    (hrec : ∀ i < r, P (i + 1) * (1 + Z (i + 1)) = P i * (fR τ (i + 1) * (1 - Z (i + 1)))) :
    3 / 20 * √2 + τ * ((1 + 2 * τ ^ 4) / 3 + (fd τ + τ ^ 4)) +
      ∑ i ∈ range r, P (i + 1) * (fL τ (i + 1) + τ * Z (i + 1)) ≤ firstU τ := by
  have h1 := H.abel hr P Z hP hZ hrec
  obtain ⟨n, rfl⟩ : ∃ n, b = 8 + n := ⟨b - 8, by have := H.b43; omega⟩
  rw [sum_range_add] at h1
  have h2 := H.tail (n := n) le_rfl
  rw [firstU_eq, sum_Icc_one]
  linarith

end FirstRange

end SharpSlope
