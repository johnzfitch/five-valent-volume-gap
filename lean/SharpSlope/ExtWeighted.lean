/-
Theorem 1.3: the first transfer (Section 4), the propagation, and the final arithmetic.
-/
import SharpSlope.ExtEnergy
import SharpSlope.ExtFirst

namespace SharpSlope

open Finset VolumeGap ThreeSpin

section
variable {a b m r : ℕ}

/-- `A_i` at the first step. -/
theorem wA_first {τ s : ℝ} (hs : 0 < s) (h : τ ^ 4 = 1 / s) (i : ℕ) :
    wA 1 s (1 + i) = (1 + i * (i + 1) * τ ^ 4) / (2 * i + 1) := by
  rw [h]; unfold wA
  rw [show 2 * (1 + (i : ℝ)) - 1 = 2 * i + 1 by ring]
  field_simp; ring

/-- **(3.10), first part**, for the coefficients normalised by `√(2B + 1)`. -/
theorem energy_first (h1 : FirstStepCheck) (hab : a + 2 ≤ b) (hb : 43 ≤ b) (hm : 1 ≤ m) (hr : r ≤ a) :
    √((b : ℝ) / 2 + 1) * energy b m a r 1 * ((b + 1) / (b + 2)) ≤ 1158 / 1000 := by
  have hb1 : 1 ≤ b := by omega
  have hba : a ≤ b := by omega
  have hbR : (43 : ℝ) ≤ b := by exact_mod_cast hb
  set s : ℝ := b / 2 + 1 with hs
  have hs0 : 0 < s := by rw [hs]; linarith
  obtain ⟨c0, c2, c4⟩ := q4 hs0
  set τ : ℝ := 1 / √√s with hτ
  have hτ0 : 0 < τ := by positivity
  have h4 : τ ^ 4 = 1 / s := by rw [hτ, div_pow, one_pow, c4]
  have H : FirstRange τ b := ⟨hτ0, hb, by rw [h4, hs]; field_simp⟩
  have hrs := Real.sqrt_pos.2 hs0
  set z := zz b m a r 0 with hz
  have ec : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  have hD : ∀ i ≤ r + 1, stepD b m a r 1 i ^ 2 =
      (1 + wA 1 s (1 + i)) * (1 + stepP b m a 1 (r + 1 - i)) / 4 := fun i hi => by
    have := stepD_sq (r := r) hb1 hba (by omega : 0 < m) i (by omega)
    rwa [zero_add, ec] at this
  have hE : ∀ i ≤ r + 1, stepE b m a r 1 i ^ 2 =
      (1 - wA 1 s (1 + i)) * (1 - stepP b m a 1 (r + 1 - i)) / 4 := fun i hi => by
    have := stepE_sq (r := r) hb1 hba (by omega : 0 < m) i (by omega)
    rwa [zero_add, ec] at this
  have hZ : ∀ j ≤ a + 1, fd τ ≤ stepP b m a 1 j ∧ stepP b m a 1 j ≤ 1 := by
    intro j hj
    obtain ⟨p0, p1⟩ := stepP_bounds (m := m) hab (by omega : 0 < m) hj
    rw [zero_add, ec] at p0
    rw [zero_add] at p1
    refine ⟨le_trans (le_of_eq ?_) p0, p1⟩
    have h0 := H.h1
    have : 1 - ((b : ℝ) / 2 + 1 - 1 - 1 / 2) ^ 2 / (b / 2 + 1) ^ 2 = (τ ^ 2) ^ 2 * (3 - 9 * τ ^ 4 / 4) := by
      rw [show (τ ^ 2) ^ 2 = τ ^ 4 by ring, h4, hs]; field_simp; ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rfl
  set Z : ℕ → ℝ := fun i => stepP b m a 1 (r + 1 - i) with hZd
  have hDn : ∀ i, stepD b m a r 1 i ≠ 0 := fun i =>
    (stepD_pos (r := r) hb1 hba (by omega : 0 < m) i).ne'
  -- the auxiliary variables
  have z0 : stepD b m a r 1 0 * z 0 = 1 := by
    have := old_zz_zero (r := r) hb1 hba (by omega : 0 < m)
    rw [← this]; simp [transfer]
  have zs : ∀ i ≤ r, stepD b m a r 1 (i + 1) * z (i + 1) = stepE b m a r 1 (i + 1) * z i := by
    intro i hi
    rcases hi.lt_or_eq with h | rfl
    · have := old_zz (r := r) hb1 hba (by omega : 0 < m) h
      have e : transfer b m a r 0 (i + 1) = 0 := by simp [transfer]
      rw [e] at this; linarith
    · have := old_zz_last (m := m) (a := a) (r := i) hb1 0
      linarith
  have zl : z (r + 1) = 0 := by rw [hz]; unfold zz; exact ite_eq_right (by omega)
  have hV : ∀ i, vV b m a r 1 i = (wA 1 s (1 + i) + Z i) / 2 := fun i => by
    unfold vV; rw [ec]
  have hAp : ∀ i : ℕ, 0 < wA 1 s (1 + i) := fun i => by
    rw [wA_first hs0 h4]; have := H.h0; positivity
  have hVp : ∀ i ≤ r, 0 < vV b m a r 1 (i + 1) := fun i hi => by
    have := (hZ (r + 1 - (i + 1)) (by omega)).1
    have h0 := H.d0
    have h2 := hAp (i + 1)
    rw [hV]
    change 0 < (_ + stepP b m a 1 (r + 1 - (i + 1))) / 2
    linarith
  -- `n_{i}² = V_{i+1} (z_i² - z_{i+1}²)`
  have hn : ∀ i ≤ r, transfer b m a r 1 i ^ 2 = vV b m a r 1 (i + 1) * (z i ^ 2 - z (i + 1) ^ 2) := by
    intro i hi
    have t := transfer_zz (b := b) (m := m) (a := a) (k := 0) hi
    have o := zs i hi
    have d := hD (i + 1) (by omega)
    have e := hE (i + 1) (by omega)
    change transfer b m a r 1 i = stepD b m a r 1 (i + 1) * z i - stepE b m a r 1 (i + 1) * z (i + 1) at t
    have hde : stepD b m a r 1 (i + 1) ^ 2 - stepE b m a r 1 (i + 1) ^ 2 = vV b m a r 1 (i + 1) := by
      rw [d, e, hV]; ring
    rw [t, ← hde]
    linear_combination (stepD b m a r 1 (i + 1) * z (i + 1) - stepE b m a r 1 (i + 1) * z i) * o
  set f : ℕ → ℝ := fun i => 3 / 20 * √((i : ℝ) + 1) + i * (i + 1) * τ * vV b m a r 1 i with hf
  have hen : √s * energy b m a r 1 = ∑ i ∈ range (r + 1), f (i + 1) * (z i ^ 2 - z (i + 1) ^ 2) := by
    unfold energy
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hv := (hVp i (by omega)).ne'
    rw [hn i (by omega), ec]
    change √s * (eW 1 s _ _ * _) = _
    unfold eW wX wY
    simp only [Real.sqrt_one, one_pow, one_mul, div_one]
    rw [hf]; dsimp only
    rw [hτ, show (1 : ℝ) + (i + 1 : ℕ) = ((i + 1 : ℕ) : ℝ) + 1 by ring]
    field_simp; ring
  -- `P_i = (i + 1) D₀² z_i²`
  set D2 := stepD b m a r 1 0 ^ 2 with hD2
  set P : ℕ → ℝ := fun i => (i + 1) * (D2 * z i ^ 2) with hP
  have hP0 : P 0 = 1 := by
    have : D2 * z 0 ^ 2 = (stepD b m a r 1 0 * z 0) ^ 2 := by rw [hD2]; ring
    rw [hP]; dsimp only; rw [this, z0]; simp
  have hrec : ∀ i ≤ r, P (i + 1) * (1 + Z (i + 1)) = P i * (fR τ (i + 1) * (1 - Z (i + 1))) := by
    intro i hi
    have o := congrArg (fun x => x ^ 2) (zs i hi)
    simp only [mul_pow] at o
    rw [hD (i + 1) (by omega), hE (i + 1) (by omega), wA_first hs0 h4] at o
    change (1 + _) * (1 + Z (i + 1)) / 4 * _ = (1 - _) * (1 - Z (i + 1)) / 4 * _ at o
    rw [hP]; dsimp only
    unfold fR
    generalize Z (i + 1) = Y at *
    generalize z (i + 1) ^ 2 = z1 at *
    generalize z i ^ 2 = z2 at *
    have h0 := H.h0
    generalize τ ^ 4 = h at *
    push_cast at o ⊢
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have p1 : (0 : ℝ) < 2 * (i + 1) + 1 := by positivity
    have p2 : (0 : ℝ) < 2 + (i + 1) * h := by positivity
    have e1 : 1 + (1 + ((i : ℝ) + 1) * (i + 1 + 1) * h) / (2 * (i + 1) + 1) =
        (i + 2) * (2 + (i + 1) * h) / (2 * (i + 1) + 1) := by field_simp; ring
    have e2 : 1 - (1 + ((i : ℝ) + 1) * (i + 1 + 1) * h) / (2 * (i + 1) + 1) =
        (i + 1) * (2 - (i + 2) * h) / (2 * (i + 1) + 1) := by field_simp; ring
    rw [e1, e2] at o
    field_simp at o ⊢
    linear_combination D2 * o
  -- summation by parts
  have habel : D2 * (√s * energy b m a r 1) = f 1 + ∑ i ∈ range r, D2 * z (i + 1) ^ 2 * (f (i + 1 + 1) - f (i + 1)) := by
    rw [hen, mul_sum]
    have key : ∀ n, ∑ i ∈ range (n + 1), D2 * (f (i + 1) * (z i ^ 2 - z (i + 1) ^ 2)) =
        f 1 + ∑ i ∈ range n, D2 * z (i + 1) ^ 2 * (f (i + 1 + 1) - f (i + 1)) -
          D2 * z (n + 1) ^ 2 * f (n + 1) := by
      intro n
      induction n with
      | zero =>
        have : D2 * z 0 ^ 2 = 1 := by have := hP0; rw [hP] at this; simpa using this
        simp only [range_one, sum_singleton, range_zero, sum_empty, zero_add]
        linear_combination f 1 * this
      | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; ring
    rw [key r, zl]; ring
  have hD2n : 0 ≤ D2 := sq_nonneg _
  have hincr : ∀ i < r, D2 * z (i + 1) ^ 2 * (f (i + 1 + 1) - f (i + 1)) ≤
      P (i + 1) * (fL τ (i + 1) + τ * Z (i + 1)) := by
    intro i hi
    have hinc := stepP_incr (m := m) hab (by omega : 0 < m) (j := r + 1 - (i + 1 + 1)) (by omega)
    rw [zero_add, ec, show r + 1 - (i + 1 + 1) + 1 = r + 1 - (i + 1) by omega] at hinc
    change Z (i + 1 + 1) - 1 / s ≤ Z (i + 1) at hinc
    rw [← h4] at hinc
    have e : f (i + 1 + 1) - f (i + 1) ≤ (((i + 1 : ℕ) : ℝ) + 1) * (fL τ (i + 1) + τ * Z (i + 1)) := by
      rw [hf]; dsimp only
      rw [hV, hV, wA_first hs0 h4, wA_first hs0 h4]
      unfold fL fb
      have e0 : ((i + 1 + 1 : ℕ) : ℝ) = ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e0]
      have x0 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
      generalize ((i + 1 : ℕ) : ℝ) = x at *
      generalize Z (i + 1 + 1) = Y' at *
      generalize Z (i + 1) = Y at *
      have r1 := Real.sq_sqrt (by positivity : 0 ≤ x + 1)
      have r2 := Real.sq_sqrt (by positivity : 0 ≤ x + 2)
      have r3 := Real.sqrt_pos.2 (by positivity : 0 < x + 1)
      have r4 := Real.sqrt_pos.2 (by positivity : 0 < x + 2)
      have q1 : 3 / 20 * √(x + 1 + 1) - 3 / 20 * √(x + 1) =
          (x + 1) * (3 / 20 / ((x + 1) * (√(x + 2) + √(x + 1)))) := by
        rw [show x + 1 + 1 = x + 2 by ring]
        field_simp
        linear_combination r2 - r1
      have q2 : (x + 1) * (x + 1 + 1) * τ * (((1 + (x + 1) * (x + 1 + 1) * τ ^ 4) / (2 * (x + 1) + 1) +
          (Y + τ ^ 4)) / 2) - x * (x + 1) * τ * (((1 + x * (x + 1) * τ ^ 4) / (2 * x + 1) + Y) / 2) =
          (x + 1) * (τ / 2 * (2 * (x + 1) / ((2 * x + 1) * (2 * x + 3)) +
            (x + 1) * τ ^ 4 * (3 / 2 - 1 / (2 * (2 * x + 1) * (2 * x + 3))) + (x + 2) * τ ^ 4) + τ * Y) := by
        rw [show 2 * (x + 1) + 1 = 2 * x + 3 by ring]
        field_simp; ring
      have q3 : (x + 1) * (x + 1 + 1) * τ * (((1 + (x + 1) * (x + 1 + 1) * τ ^ 4) / (2 * (x + 1) + 1) +
          Y') / 2) ≤ (x + 1) * (x + 1 + 1) * τ * (((1 + (x + 1) * (x + 1 + 1) * τ ^ 4) /
            (2 * (x + 1) + 1) + (Y + τ ^ 4)) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left e (mul_nonneg hD2n (sq_nonneg (z (i + 1))))
    refine this.trans (le_of_eq ?_)
    rw [hP]; ring
  have htot := H.total (r := r) (by omega) P Z hP0
    (fun i hi => hZ _ (by omega)) (fun i hi => hrec i hi.le)
  have hsum := sum_le_sum fun i (hi : i ∈ range r) => hincr i (mem_range.1 hi)
  have hinc0 := stepP_incr (m := m) hab (by omega : 0 < m) (j := r + 1 - 1) (by omega)
  rw [zero_add, ec, show r + 1 - 1 + 1 = r + 1 - 0 by omega] at hinc0
  change Z 1 - 1 / s ≤ Z 0 at hinc0
  rw [← h4] at hinc0
  have hf1 : f 1 ≤ 3 / 20 * √2 + τ * ((1 + 2 * τ ^ 4) / 3 + (fd τ + τ ^ 4)) + τ * (Z 0 - fd τ) := by
    rw [hf]; dsimp only
    rw [hV, wA_first hs0 h4]
    push_cast
    have e1 : (1 : ℝ) + 1 = 2 := by norm_num
    have e2 : (2 : ℝ) * 1 + 1 = 3 := by norm_num
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hinc0 hτ0.le
    linarith
  have hbound : D2 * (√s * energy b m a r 1) ≤ τ * (Z 0 - fd τ) + firstU τ := by
    rw [habel]; linarith
  have hDZ : D2 = (1 + Z 0) / 2 := by
    rw [hD2, hD 0 (by omega), wA_first hs0 h4]
    change _ * (1 + Z 0) / 4 = _
    push_cast; ring
  have hZ0 := hZ (r + 1 - 0) (by omega)
  change fd τ ≤ Z 0 ∧ Z 0 ≤ 1 at hZ0
  have hck := h1 τ hτ0.le H.τ1
  change (1 - τ ^ 4 / 2) * firstU τ / (1 + fd τ) < 579 / 1000 at hck
  have hd0 := H.d0
  rw [div_lt_iff₀ (by linarith)] at hck
  have e3 : ((b : ℝ) + 1) / (b + 2) = 1 - τ ^ 4 / 2 := by
    rw [h4, hs]; field_simp; ring
  rw [e3]
  have hh := H.h1
  have hh0 := H.h0
  have hhτ : (1 - τ ^ 4 / 2) * τ ≤ 579 / 1000 := by
    have := H.τ1
    have := mul_nonneg hh0.le hτ0.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left hbound (by linarith : 0 ≤ 1 - τ ^ 4 / 2)
  have h6 := mul_le_mul_of_nonneg_right hhτ (sub_nonneg.2 hZ0.1)
  rw [hDZ] at h5
  have h7 : (1 + Z 0) * (√s * energy b m a r 1 * (1 - τ ^ 4 / 2)) ≤ (1 + Z 0) * (1158 / 1000) := by
    linarith
  exact le_of_mul_le_mul_left h7 (by linarith)

theorem energy_le_first (h2 : LaterStepsCheck) (hab : a + 2 ≤ b) (hb : 43 ≤ b) (hmb : m < b)
    (hr : r ≤ a) : ∀ k, k + 1 ≤ m → energy b m a r (k + 1) ≤ energy b m a r 1
  | 0, _ => le_rfl
  | k + 1, hk => (energy_step h2 hab hb hmb hr (by omega)).trans
      (energy_le_first h2 hab hb hmb hr k (by omega))

/-- `3125 β² C³ ≤ 108 (β + C)^5`. -/
theorem amgm {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C) : 3125 * β ^ 2 * C ^ 3 ≤ 108 * (β + C) ^ 5 := by
  have h : 108 * (β + C) ^ 5 - 3125 * β ^ 2 * C ^ 3 = 108 * ((β / 2 - C / 3) ^ 2 *
      (32 * (β / 2) ^ 3 + 304 * (β / 2) ^ 2 * (C / 3) + 1296 * (β / 2) * (C / 3) ^ 2 +
        243 * (C / 3) ^ 3)) := by ring
  have : 0 ≤ 108 * ((β / 2 - C / 3) ^ 2 *
      (32 * (β / 2) ^ 3 + 304 * (β / 2) ^ 2 * (C / 3) + 1296 * (β / 2) * (C / 3) ^ 2 +
        243 * (C / 3) ^ 3)) := by positivity
  linarith

/-- Theorem 1.3 from the two interval checks. -/
theorem weighted_aux (h1 : FirstStepCheck) (h2 : LaterStepsCheck) (hab : a + 2 ≤ b) (hb : 43 ≤ b)
    (hm : 1 ≤ m) (hmb : m < b) (hr : r ≤ a) :
    ((b : ℝ) + 1) * shellCost m r (transfer b m a r m) ≤
      ((m : ℝ) * (b + m + 1)) ^ ((5 : ℝ) / 4) * √m := by
  have hbR : (43 : ℝ) ≤ b := by exact_mod_cast hb
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have e1 := energy_first h1 hab hb hm hr
  have e2 : energy b m a r m ≤ energy b m a r 1 := by
    have := energy_le_first h2 hab hb hmb hr (m - 1) (by omega)
    rwa [Nat.sub_add_cancel hm] at this
  set β : ℝ := b / 2 + 1 with hβ
  set c : ℝ := b / 2 + m with hc
  have hβ0 : 0 < β := by rw [hβ]; linarith
  have hc0 : 0 < c := by rw [hc]; linarith
  obtain ⟨m1, m2, m4⟩ := q4 hm0
  obtain ⟨c1, c2, c4⟩ := q4 hc0
  have hS0 : 0 < β + c := by linarith
  obtain ⟨s1, s2, s4⟩ := q4 hS0
  have rb := Real.sqrt_pos.2 hβ0
  have rb2 := Real.sq_sqrt hβ0.le
  -- keep the second summand of the weight
  have e3 : shellCost m r (transfer b m a r m) / (√√(m : ℝ) ^ 7 * √√c ^ 3) ≤ energy b m a r m := by
    unfold shellCost energy
    rw [sum_div]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    change _ ≤ eW m c _ _
    have hv : 0 ≤ vV b m a r m (i + 1) := by
      obtain ⟨K, rfl⟩ : ∃ K, m = K + 1 := ⟨m - 1, by omega⟩
      have h3 := stepP_bounds (m := K + 1) hab (by omega : K < K + 1) (j := r + 1 - (i + 1)) (by omega)
      have h4 := (Real.sqrt_nonneg _).trans h3.1
      have h5 : 0 ≤ wA (K + 1 : ℕ) (b / 2 + (K + 1 : ℕ)) ((K + 1 : ℕ) + (i + 1 : ℕ)) := by
        unfold wA
        have hK : ((K + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hmb.le
        generalize ((K + 1 : ℕ) : ℝ) = κ at *
        have hi0 : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by positivity
        have hcκ : 0 ≤ (b : ℝ) / 2 + κ := by linarith
        refine div_nonneg ?_ (mul_nonneg hcκ (by linarith))
        have : 0 ≤ (κ + ((i + 1 : ℕ) : ℝ)) * (κ + ((i + 1 : ℕ) : ℝ) - 1) - κ * (κ - 1) := by
          have : 0 ≤ ((i + 1 : ℕ) : ℝ) * (2 * κ + (i + 1 : ℕ) - 1) := mul_nonneg hi0 (by linarith)
          linarith
        have := mul_nonneg (by linarith : 0 ≤ 2 * κ - 1) hcκ
        linarith
      unfold vV; linarith
    have hX : 0 ≤ wX m (m + (i + 1 : ℕ)) / vV b m a r m (i + 1) := by
      refine div_nonneg ?_ hv; unfold wX; positivity
    unfold eW
    have e4 : ((m : ℝ) + i) * (m + i + 1) / (√√(m : ℝ) ^ 7 * √√c ^ 3) =
        wY m c (m + (i + 1 : ℕ)) / √c := by
      unfold wY
      generalize √√c = σ at *
      rw [← c2]
      generalize √√(m : ℝ) = μ at *
      have e5 : (m : ℝ) + (i + 1 : ℕ) - 1 = m + i := by push_cast; ring
      rw [e5, div_div]
      push_cast
      congr 1 <;> ring
    rw [e4]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have h3 := e3.trans e2
  rw [div_le_iff₀ (by positivity)] at h3
  have hcst : 0 ≤ shellCost m r (transfer b m a r m) := by unfold shellCost; positivity
  -- `(b + 1) 𝒞 ≤ 2.316 √β m^{7/4} C^{3/4}`
  have h4 : ((b : ℝ) + 1) * shellCost m r (transfer b m a r m) ≤
      2316 / 1000 * √β * (√√(m : ℝ) ^ 7 * √√c ^ 3) := by
    have e5 : energy b m a r 1 * (b + 1) ≤ 2316 / 1000 * √β := by
      have hb2 : (b : ℝ) + 2 = 2 * √β ^ 2 := by rw [rb2, hβ]; ring
      rw [hb2, ← mul_div_assoc, div_le_iff₀ (by positivity)] at e1
      refine le_of_mul_le_mul_left ?_ rb
      linarith
    have := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ b + 1)
    have := mul_le_mul_of_nonneg_right e5 (by positivity : 0 ≤ √√(m : ℝ) ^ 7 * √√c ^ 3)
    linarith
  -- the last inequality
  have h5 : 2316 / 1000 * √β * √√c ^ 3 ≤ √√(β + c) ^ 5 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
    have l1 : (2316 / 1000 * √β * √√c ^ 3) ^ 4 = (2316 / 1000) ^ 4 * (√β ^ 2) ^ 2 * (√√c ^ 4) ^ 3 := by
      ring
    have l2 : (√√(β + c) ^ 5) ^ 4 = (√√(β + c) ^ 4) ^ 5 := by ring
    rw [l1, l2, rb2, c4, s4]
    have := amgm hβ0.le hc0.le
    have hp : 0 ≤ β ^ 2 * c ^ 3 := by positivity
    have hn : ((2316 : ℝ) / 1000) ^ 4 * 108 ≤ 3125 := by norm_num
    have := mul_le_mul_of_nonneg_right hn hp
    linarith
  have h6 : ((m : ℝ) * (b + m + 1)) ^ ((5 : ℝ) / 4) * √m = √√(m : ℝ) ^ 7 * √√(β + c) ^ 5 := by
    have e6 : (m : ℝ) * (b + m + 1) = (√√(m : ℝ) * √√(β + c)) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, m4, s4, hβ, hc]; ring
    rw [e6, ← Real.rpow_mul (by positivity), show (4 : ℝ) * (5 / 4) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    generalize √√(m : ℝ) = μ at *
    rw [← m2]
    ring
  rw [h6]
  have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ √√(m : ℝ) ^ 7)
  linarith

end

end SharpSlope
