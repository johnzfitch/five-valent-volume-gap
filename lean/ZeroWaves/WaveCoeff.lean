/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the coefficients of the two solutions `e^{-zω/2} ∑ c_j ξ^j`, `ξ = e^{-ω}`, of `f'' = (z²/4 + a(ξ)) f`:
`j (j + z) c_j = ∑_{i<j} a_{j-i} c_i`. The bounds, and the coefficients multiplied by the energy, which have no pole at zero energy.
-/
import Mathlib

namespace ZeroWaves.Coeff

open Finset

/-- The denominators. -/
def den (z : ℂ) (j : ℕ) : ℂ := j * (j + z)

/-- The coefficients with `c₀ = 1`. -/
noncomputable def cc (a : ℕ → ℂ) (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => (∑ i : Fin (j + 1), a (j + 1 - i) * cc a z i) / den z (j + 1)
decreasing_by exact i.2

theorem cc_zero (a : ℕ → ℂ) (z : ℂ) : cc a z 0 = 1 := by rw [cc]

theorem cc_succ (a : ℕ → ℂ) (z : ℂ) (j : ℕ) : cc a z (j + 1) = (∑ i ∈ range (j + 1), a (j + 1 - i) * cc a z i) / den z (j + 1) := by
  rw [cc, Fin.sum_univ_eq_sum_range (fun i => a (j + 1 - i) * cc a z i)]

/-- `z = -κ`, `κ = R/2 + iζ/R`. -/
noncomputable def zm (R : ℕ) (ζ : ℂ) : ℂ := -(R / 2 + ζ / R * Complex.I)

/-- `z = R/2 - iζ/R`, for real `ζ` the conjugate of `κ`. -/
noncomputable def zp (R : ℕ) (ζ : ℂ) : ℂ := R / 2 - ζ / R * Complex.I

/-- The coefficients for `z = -κ`, multiplied by `ζ`. At `2j = R` the factor `ζ` is cancelled. -/
noncomputable def ee (a : ℕ → ℂ) (R : ℕ) (ζ : ℂ) : ℕ → ℂ
  | 0 => ζ
  | j + 1 => if 2 * (j + 1) = R then Complex.I * R / ((j : ℂ) + 1) * ∑ i ∈ range (j + 1), a (j + 1 - i) * cc a (zm R ζ) i
      else (∑ i : Fin (j + 1), a (j + 1 - i) * ee a R ζ i) / den (zm R ζ) (j + 1)
decreasing_by exact i.2

theorem ee_zero (a : ℕ → ℂ) (R : ℕ) (ζ : ℂ) : ee a R ζ 0 = ζ := by rw [ee]

theorem ee_succ (a : ℕ → ℂ) (R : ℕ) (ζ : ℂ) (j : ℕ) : ee a R ζ (j + 1) =
    if 2 * (j + 1) = R then Complex.I * R / ((j : ℂ) + 1) * ∑ i ∈ range (j + 1), a (j + 1 - i) * cc a (zm R ζ) i
      else (∑ i ∈ range (j + 1), a (j + 1 - i) * ee a R ζ i) / den (zm R ζ) (j + 1) := by
  rw [ee, Fin.sum_univ_eq_sum_range (fun i => a (j + 1 - i) * ee a R ζ i)]

variable {a : ℕ → ℂ} {R : ℕ}

theorem norm_den (z : ℂ) (j : ℕ) : ‖den z j‖ = j * ‖(j : ℂ) + z‖ := by rw [den, norm_mul, Complex.norm_natCast]

theorem re_div_I (R : ℕ) (ζ : ℂ) : (ζ / R * Complex.I).re = -ζ.im / R := by
  rw [← Complex.ofReal_natCast, Complex.mul_I_re, Complex.div_ofReal_im, neg_div]

/-- The denominators for `z = -κ` near the real axis. -/
theorem den_zm {ζ : ℂ} (hR : 0 < R) (hζ : |ζ.im| ≤ 1 / 4) {j : ℕ} (hj : 2 * j ≠ R) : (j : ℝ) ^ 2 / (2 * (1 + R)) ≤ ‖den (zm R ζ) j‖ := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : ((j : ℂ) + zm R ζ).re = j - R / 2 + ζ.im / R := by
    rw [zm, Complex.add_re, Complex.neg_re, Complex.add_re, re_div_I]
    simp only [Complex.natCast_re, ← Complex.ofReal_natCast R, ← Complex.ofReal_ofNat, Complex.div_ofReal_re, Complex.ofReal_re]
    ring
  have h2 : |ζ.im / R| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < R)]
    exact (div_le_self (abs_nonneg _) hR').trans hζ
  have h3 : (1 : ℝ) / 2 ≤ |(j : ℝ) - R / 2| := by
    have h4 : (1 : ℤ) ≤ |2 * (j : ℤ) - R| := Int.one_le_abs (by omega)
    have h5 : (1 : ℝ) ≤ |2 * (j : ℝ) - R| := by exact_mod_cast h4
    rw [show 2 * (j : ℝ) - R = 2 * (j - R / 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h5
    linarith
  have h6 : |(j : ℝ) - R / 2| / 2 ≤ ‖(j : ℂ) + zm R ζ‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [h1]
    have := abs_sub_abs_le_abs_sub ((j : ℝ) - R / 2) (-(ζ.im / R))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  have h7 : (j : ℝ) ≤ |(j : ℝ) - R / 2| * (1 + R) := by
    have := le_abs_self ((j : ℝ) - R / 2)
    nlinarith
  rw [norm_den, div_le_iff₀ (by positivity)]
  have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
  calc (j : ℝ) ^ 2 = j * j := by ring
    _ ≤ j * (|(j : ℝ) - R / 2| * (1 + R)) := by gcongr
    _ = j * (|(j : ℝ) - R / 2| / 2) * (2 * (1 + R)) := by ring
    _ ≤ _ := by gcongr

/-- The denominators for `z = κ̄`. -/
theorem den_zp {ζ : ℂ} (hR : 0 < R) (hζ : |ζ.im| ≤ 1 / 4) (j : ℕ) : (j : ℝ) ^ 2 / (2 * (1 + R)) ≤ ‖den (zp R ζ) j‖ := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : ((j : ℂ) + zp R ζ).re = j + R / 2 + ζ.im / R := by
    rw [zp, Complex.add_re, Complex.sub_re, re_div_I]
    simp only [Complex.natCast_re, ← Complex.ofReal_natCast R, ← Complex.ofReal_ofNat, Complex.div_ofReal_re, Complex.ofReal_re]
    ring
  have h2 : |ζ.im / R| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < R)]
    exact (div_le_self (abs_nonneg _) hR').trans hζ
  have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have h6 : (j : ℝ) ≤ ‖(j : ℂ) + zp R ζ‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [h1]
    linarith [neg_le_of_abs_le h2]
  rw [norm_den, div_le_iff₀ (by positivity)]
  calc (j : ℝ) ^ 2 = j * j * 1 := by ring
    _ ≤ j * ‖(j : ℂ) + zp R ζ‖ * (2 * (1 + R)) := by gcongr; linarith

theorem den_ne {z : ℂ} {j : ℕ} {c : ℝ} (hc : 0 < c) (h : (j : ℝ) ^ 2 / c ≤ ‖den z j‖) (hj : 0 < j) : den z j ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h
  have : (0 : ℝ) < j := by exact_mod_cast hj
  exact absurd h (not_le.2 (by positivity))

/-- For `ζ ≠ 0` nothing has changed. -/
theorem ee_eq {ζ : ℂ} : ∀ j, (ζ ≠ 0 ∨ 2 * j < R) → ee a R ζ j = ζ * cc a (zm R ζ) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro h
    cases j with
    | zero => rw [ee_zero, cc_zero, mul_one]
    | succ j =>
      have hs : ∑ i ∈ range (j + 1), a (j + 1 - i) * ee a R ζ i = ζ * ∑ i ∈ range (j + 1), a (j + 1 - i) * cc a (zm R ζ) i := by
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hi := mem_range.1 hi
        rw [ih i hi (h.imp id fun h => by omega)]; ring
      rw [ee_succ, cc_succ]
      split_ifs with h1
      · have h2 : ζ ≠ 0 := h.resolve_right (by omega)
        have h3 : (R : ℂ) = 2 * (j + 1) := by rw [← h1]; push_cast; ring
        have h4 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
        rw [den, zm, h3]
        push_cast
        field_simp
        ring_nf
        rw [Complex.I_sq]; ring
      · rw [hs, mul_div_assoc]

/-- The recursion for all energies near the real axis. -/
theorem ee_rec (hR : 0 < R) {ζ : ℂ} (hζ : |ζ.im| ≤ 1 / 4) (j : ℕ) :
    den (zm R ζ) (j + 1) * ee a R ζ (j + 1) = ∑ i ∈ range (j + 1), a (j + 1 - i) * ee a R ζ i := by
  by_cases h1 : 2 * (j + 1) = R
  · have hs : ∑ i ∈ range (j + 1), a (j + 1 - i) * ee a R ζ i = ζ * ∑ i ∈ range (j + 1), a (j + 1 - i) * cc a (zm R ζ) i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      rw [ee_eq i (Or.inr (by omega))]; ring
    rw [hs, ee_succ, ite_eq_left h1]
    have h3 : (R : ℂ) = 2 * (j + 1) := by rw [← h1]; push_cast; ring
    have h4 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
    rw [den, zm, h3]
    generalize ∑ i ∈ range (j + 1), a (j + 1 - i) * cc a (-(2 * ((j : ℂ) + 1) / 2 + ζ / (2 * (j + 1)) * Complex.I)) i = S
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]; ring
  · rw [ee_succ, ite_eq_right h1, mul_div_cancel₀]
    exact den_ne (by positivity) (den_zm hR hζ h1) j.succ_pos

theorem cc_rec {z : ℂ} {j : ℕ} (h : den z (j + 1) ≠ 0) : den z (j + 1) * cc a z (j + 1) = ∑ i ∈ range (j + 1), a (j + 1 - i) * cc a z i := by
  rw [cc_succ, mul_div_cancel₀ _ h]

/-! ### The growth -/

theorem sum_inv_sq (J N : ℕ) : ∑ j ∈ Ico (J + 1) (N + 1), ((j : ℝ) ^ 2)⁻¹ ≤ 2 := by
  calc _ ≤ ∑ j ∈ Ioc 0 N, ((j : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => by positivity
        simp only [mem_Ico, mem_Ioc] at hj ⊢; omega
    _ ≤ 2 := by
        rcases N.eq_zero_or_pos with h | h
        · subst h; norm_num
        · have h0 := sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero h
          rw [← Finset.sum_Ioc_consecutive _ zero_le_one h]
          have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
          rw [show Ioc 0 1 = {1} from rfl, sum_singleton]
          norm_num at h0 ⊢
          linarith

/-- The coefficients grow at most like the powers of `K`, if `a` does. -/
theorem growth {e D : ℕ → ℂ} {M K c B : ℝ} {J N : ℕ} (hK : 0 < K) (hM : 0 ≤ M) (hc : 0 < c) (hB : 0 ≤ B) (ha : ∀ j, ‖a j‖ ≤ M * K ^ j)
    (hD : ∀ j, J < j → j ≤ N → (j : ℝ) ^ 2 / c ≤ ‖D j‖) (h : ∀ j, J < j → j ≤ N → D j * e j = ∑ i ∈ range j, a (j - i) * e i) (h0 : ∀ j ≤ J, ‖e j‖ ≤ B * K ^ j) :
    ∀ j ≤ N, ‖e j‖ ≤ (J + 1) * B * Real.exp (2 * M * c) * K ^ j := by
  set S : ℕ → ℝ := fun n => ∑ i ∈ range (n + 1), ‖e i‖ / K ^ i with hS
  have hS0 : ∀ n, 0 ≤ S n := fun n => sum_nonneg fun _ _ => by positivity
  have h1 : S J ≤ (J + 1) * B := by
    calc S J ≤ ∑ i ∈ range (J + 1), B := sum_le_sum fun i hi => by
          rw [div_le_iff₀ (by positivity)]; exact h0 i (by have := mem_range.1 hi; omega)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have step : ∀ n, J ≤ n → n + 1 ≤ N → S (n + 1) ≤ S n * (1 + M * c * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)  := fun n hn hN => by
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : ‖D (n + 1)‖ * ‖e (n + 1)‖ ≤ M * K ^ (n + 1) * S n := by
      rw [← norm_mul, h _ (by omega) hN, hS]
      simp only [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      have hi := mem_range.1 hi
      rw [norm_mul]
      calc ‖a (n + 1 - i)‖ * ‖e i‖ ≤ M * K ^ (n + 1 - i) * ‖e i‖ := by gcongr; exact ha _
        _ = _ := by rw [show K ^ (n + 1) = K ^ (n + 1 - i) * K ^ i by rw [← pow_add]; congr 1; omega]; field_simp
    have h3 := hD (n + 1) (by omega) hN
    have h4 : ((n + 1 : ℕ) : ℝ) ^ 2 / c * ‖e (n + 1)‖ ≤ M * K ^ (n + 1) * S n := (by gcongr : _ ≤ ‖D (n + 1)‖ * ‖e (n + 1)‖).trans h2
    have h5 : ‖e (n + 1)‖ / K ^ (n + 1) ≤ S n * (M * c * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
      rw [div_le_iff₀ (by positivity)]
      calc ‖e (n + 1)‖ = ((n + 1 : ℕ) : ℝ) ^ 2 / c * ‖e (n + 1)‖ * (c * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by field_simp
        _ ≤ M * K ^ (n + 1) * S n * (c * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by gcongr
        _ = _ := by ring
    calc S (n + 1) = S n + ‖e (n + 1)‖ / K ^ (n + 1) := by simp only [hS]; rw [sum_range_succ]
      _ ≤ _ := by linarith
  have h2 : ∀ n, J ≤ n → n ≤ N → S n ≤ S J * Real.exp (M * c * ∑ j ∈ Ico (J + 1) (n + 1), ((j : ℝ) ^ 2)⁻¹) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      intro hN
      rw [Finset.sum_Ico_succ_top (by omega), mul_add, Real.exp_add, ← mul_assoc]
      refine (step n hn hN).trans (mul_le_mul (ih (by omega)) ?_ (by positivity) (mul_nonneg (hS0 J) (Real.exp_pos _).le))
      rw [add_comm]; exact Real.add_one_le_exp _
  have h3 : ∀ n ≤ N, S n ≤ (J + 1) * B * Real.exp (2 * M * c) := fun n hn => by
    have hle : (J + 1) * B ≤ (J + 1) * B * Real.exp (2 * M * c) := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    rcases le_total n J with h4 | h4
    · have h5 : S n ≤ S J := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => by positivity
      exact h5.trans (h1.trans hle)
    · refine (h2 _ h4 hn).trans (mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity))
      calc M * c * _ ≤ M * c * 2 := by gcongr; exact sum_inv_sq _ _
        _ = _ := by ring
  intro j hj
  have h4 : ‖e j‖ / K ^ j ≤ S j := single_le_sum (f := fun i => ‖e i‖ / K ^ i) (fun _ _ => by positivity) (self_mem_range_succ j)
  exact (div_le_iff₀ (by positivity)).1 (h4.trans (h3 j hj))

/-- The coefficients for `z = κ̄`. -/
theorem cc_bound (hR : 0 < R) {M K : ℝ} (hK : 0 < K) (hM : 0 ≤ M) (ha : ∀ j, ‖a j‖ ≤ M * K ^ j) :
    ∃ C, 0 ≤ C ∧ ∀ ζ : ℂ, |ζ.im| ≤ 1 / 4 → ∀ j, ‖cc a (zp R ζ) j‖ ≤ C * K ^ j := by
  refine ⟨((0 : ℕ) + 1) * 1 * Real.exp (2 * M * (2 * (1 + R))), by positivity, fun ζ hζ j => ?_⟩
  refine growth (D := den (zp R ζ)) (N := j) hK hM (by positivity) zero_le_one ha (fun j _ _ => den_zp hR hζ j) (fun j hj _ => ?_) (fun j hj => ?_) j le_rfl
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    exact cc_rec (den_ne (by positivity) (den_zp hR hζ _) j.succ_pos)
  · obtain rfl : j = 0 := by omega
    simp [cc_zero]

/-- Finitely many coefficients, before the pole. -/
theorem cm_bound (hR : 0 < R) {M K : ℝ} (hK : 0 < K) (hM : 0 ≤ M) (ha : ∀ j, ‖a j‖ ≤ M * K ^ j) :
    ∃ C, 0 ≤ C ∧ ∀ ζ : ℂ, |ζ.im| ≤ 1 / 4 → ∀ j, 2 * j < R → ‖cc a (zm R ζ) j‖ ≤ C * K ^ j := by
  refine ⟨((0 : ℕ) + 1) * 1 * Real.exp (2 * M * (2 * (1 + R))), by positivity, fun ζ hζ j hj => ?_⟩
  refine growth (D := den (zm R ζ)) (N := j) hK hM (by positivity) zero_le_one ha (fun i _ hi => den_zm hR hζ (by omega)) (fun i hi hi' => ?_) (fun i hi => ?_) j le_rfl
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact cc_rec (den_ne (by positivity) (den_zm hR hζ (by omega)) i.succ_pos)
  · obtain rfl : i = 0 := by omega
    simp [cc_zero]

/-- The coefficients for `z = -κ`, multiplied by the energy. -/
theorem ee_bound (hR : 0 < R) {M K : ℝ} (hK : 0 < K) (hM : 0 ≤ M) (ha : ∀ j, ‖a j‖ ≤ M * K ^ j) :
    ∃ C, 0 ≤ C ∧ ∀ ζ : ℂ, |ζ.im| ≤ 1 / 4 → ∀ j, ‖ee a R ζ j‖ ≤ C * (1 + ‖ζ‖) * K ^ j := by
  obtain ⟨C, hC, h1⟩ := cm_bound (a := a) hR hK hM ha
  refine ⟨((R / 2 : ℕ) + 1) * (C + M * C * (2 * R)) * Real.exp (2 * M * (2 * (1 + R))), by positivity, fun ζ hζ j => ?_⟩
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have key := growth (D := den (zm R ζ)) (N := j) (J := R / 2) (e := ee a R ζ) (B := (C + M * C * (2 * R)) * (1 + ‖ζ‖)) (c := 2 * (1 + R)) hK hM (by positivity) (by positivity) ha
    (fun i hi _ => den_zm hR hζ (by omega)) (fun i hi _ => ?_) (fun i hi => ?_) j le_rfl
  · refine key.trans (le_of_eq ?_); ring
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact ee_rec hR hζ i
  · by_cases h2 : 2 * i < R
    · rw [ee_eq i (Or.inr h2), norm_mul]
      calc ‖ζ‖ * ‖cc a (zm R ζ) i‖ ≤ (1 + ‖ζ‖) * (C * K ^ i) := by
            gcongr
            · linarith
            · exact h1 ζ hζ i h2
        _ ≤ _ := by
            have : 0 ≤ M * C * (2 * R) * (1 + ‖ζ‖) * K ^ i := by positivity
            linarith
    · have h3 : 2 * i = R := by omega
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      rw [Nat.succ_eq_add_one, ee_succ, ite_eq_left h3, norm_mul]
      have h4 : ‖Complex.I * R / ((i : ℂ) + 1)‖ = 2 := by
        have h5 : (R : ℂ) = 2 * (i + 1) := by rw [← h3]; push_cast; ring
        have h6 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
        rw [h5, show Complex.I * (2 * ((i : ℂ) + 1)) / (i + 1) = 2 * Complex.I by field_simp]; simp
      have h5 : ‖∑ k ∈ range (i + 1), a (i + 1 - k) * cc a (zm R ζ) k‖ ≤ (i + 1 : ℕ) * (M * C * K ^ (i + 1)) := by
        refine (norm_sum_le _ _).trans ?_
        rw [← card_range (i + 1), ← nsmul_eq_mul, ← sum_const, card_range]
        refine sum_le_sum fun k hk => ?_
        have hk := mem_range.1 hk
        rw [norm_mul]
        calc _ ≤ M * K ^ (i + 1 - k) * (C * K ^ k) := by
              gcongr
              · exact ha _
              · exact h1 ζ hζ k (by omega)
          _ = _ := by rw [show K ^ (i + 1) = K ^ (i + 1 - k) * K ^ k by rw [← pow_add]; congr 1; omega]; ring
      have h6 : ((i + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast (by omega : i + 1 ≤ R)
      rw [h4]
      calc _ ≤ 2 * (((i + 1 : ℕ) : ℝ) * (M * C * K ^ (i + 1))) := by gcongr
        _ ≤ 2 * (R * (M * C * K ^ (i + 1))) := by gcongr
        _ = M * C * (2 * R) * 1 * K ^ (i + 1) := by ring
        _ ≤ (C + M * C * (2 * R)) * (1 + ‖ζ‖) * K ^ (i + 1) := by
            gcongr
            · linarith
            · linarith [norm_nonneg ζ]

/-! ### Holomorphy in the energy -/

/-- The strip of energies. -/
def St : Set ℂ := {ζ | |ζ.im| < 1 / 4}

theorem isOpen_St : IsOpen St := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem ofReal_mem_St (σ : ℝ) : (σ : ℂ) ∈ St := by simp [St]

theorem diff_zm (R : ℕ) : Differentiable ℂ (zm R) := by unfold zm; fun_prop

theorem diff_zp (R : ℕ) : Differentiable ℂ (zp R) := by unfold zp; fun_prop

theorem diff_den {z : ℂ → ℂ} (hz : Differentiable ℂ z) (j : ℕ) : Differentiable ℂ fun ζ => den (z ζ) j := by unfold den; fun_prop

theorem cc_diff (hR : 0 < R) (j : ℕ) : DifferentiableOn ℂ (fun ζ => cc a (zp R ζ) j) St := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp only [cc_zero]; exact differentiableOn_const _
    | succ j =>
      simp only [cc_succ]
      refine DifferentiableOn.fun_div (DifferentiableOn.fun_sum fun i hi => (ih i (mem_range.1 hi)).const_mul _) (diff_den (diff_zp R) _).differentiableOn fun ζ hζ => ?_
      exact den_ne (by positivity) (den_zp hR (le_of_lt hζ) _) j.succ_pos

theorem cm_diff (hR : 0 < R) (j : ℕ) (hj : 2 * j < R) : DifferentiableOn ℂ (fun ζ => cc a (zm R ζ) j) St := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp only [cc_zero]; exact differentiableOn_const _
    | succ j =>
      simp only [cc_succ]
      refine DifferentiableOn.fun_div (DifferentiableOn.fun_sum fun i hi => (ih i (mem_range.1 hi) (by have := mem_range.1 hi; omega)).const_mul _)
        (diff_den (diff_zm R) _).differentiableOn fun ζ hζ => ?_
      exact den_ne (by positivity) (den_zm hR (le_of_lt hζ) (by omega)) j.succ_pos

theorem ee_diff (hR : 0 < R) (j : ℕ) : DifferentiableOn ℂ (fun ζ => ee a R ζ j) St := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    cases j with
    | zero => simp only [ee_zero]; exact differentiableOn_id
    | succ j =>
      simp only [ee_succ]
      split_ifs with h
      · exact (DifferentiableOn.fun_sum fun i hi => (cm_diff hR i (by have := mem_range.1 hi; omega)).const_mul _).const_mul _
      · refine DifferentiableOn.fun_div (DifferentiableOn.fun_sum fun i hi => (ih i (mem_range.1 hi)).const_mul _) (diff_den (diff_zm R) _).differentiableOn fun ζ hζ => ?_
        exact den_ne (by positivity) (den_zm hR (le_of_lt hζ) h) j.succ_pos

end ZeroWaves.Coeff
