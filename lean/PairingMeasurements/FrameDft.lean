/-
The discrete Fourier and sine transforms: Parseval, and the high frequencies of a sequence with small differences.
-/
import Mathlib

namespace PairingMeasurements.Frame

open Finset

/-- `Σ_r e^{± iπ s r / R} x_r`. -/
noncomputable def E (R : ℕ) (ε : ℝ) (x : ℕ → ℂ) (s : ℕ) : ℂ := ∑ r ∈ range (2 * R), Complex.exp (Complex.I * ((ε * (Real.pi * s * r / R) : ℝ) : ℂ)) * x r

lemma orth {R : ℕ} (hR : 0 < R) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {r r' : ℕ} (h : r < 2 * R) (h' : r' < 2 * R) :
    ∑ s ∈ range (2 * R), Complex.exp (Complex.I * ((ε * (Real.pi * s * r / R) : ℝ) : ℂ)) * star (Complex.exp (Complex.I * ((ε * (Real.pi * s * r' / R) : ℝ) : ℂ))) = if r = r' then ((2 * R : ℕ) : ℂ) else 0 := by
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let ω : ℂ := Complex.exp (Complex.I * ((ε * (Real.pi * ((r : ℝ) - r') / R) : ℝ) : ℂ))
  have e : ∀ s : ℕ, Complex.exp (Complex.I * ((ε * (Real.pi * s * r / R) : ℝ) : ℂ)) * star (Complex.exp (Complex.I * ((ε * (Real.pi * s * r' / R) : ℝ) : ℂ))) = ω ^ s := fun s => by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  simp only [e]
  by_cases hr : r = r'
  · subst hr; simp [ω]
  rw [ite_eq_right hr]
  have h1 : ω ^ (2 * R) = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    rcases hε with rfl | rfl
    · exact ⟨(r : ℤ) - r', by push_cast; field_simp⟩
    · exact ⟨-((r : ℤ) - r'), by push_cast; field_simp⟩
  have h2 : ω ≠ 1 := fun h2 => by
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h2
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h3 : (ε : ℂ) * ((r : ℂ) - r') = 2 * R * m := by
      push_cast at hm
      have h4 : Complex.I * (Real.pi * ((ε : ℂ) * ((r : ℂ) - r'))) = Complex.I * (Real.pi * (2 * R * m)) := by
        field_simp at hm; linear_combination (Complex.I * Real.pi) * hm
      exact mul_left_cancel₀ hpi (mul_left_cancel₀ Complex.I_ne_zero h4)
    have h5 : ((r : ℤ) - r' = 2 * R * m) ∨ (-((r : ℤ) - r') = 2 * R * m) := by
      rcases hε with rfl | rfl
      · left; have : ((r : ℂ) - r') = 2 * R * m := by simpa using h3
        exact_mod_cast this
      · right; have : -((r : ℂ) - r') = 2 * R * m := by simpa using h3
        exact_mod_cast this
    have h6 : m = 0 := by
      by_contra h7
      have h8 : (2 * R : ℤ) ≤ |2 * R * m| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * R)]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs h7)
      have h9 : |2 * (R : ℤ) * m| < 2 * R := by
        rcases h5 with h5 | h5 <;> rw [← h5, abs_lt] <;> constructor <;> omega
      omega
    rw [h6] at h5
    omega
  have h3 := geom_sum_mul ω (2 * R)
  rw [h1, sub_self] at h3
  exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h2)

lemma sq_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Parseval. -/
theorem parseval {R : ℕ} (hR : 0 < R) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x : ℕ → ℂ) : ∑ s ∈ range (2 * R), ‖E R ε x s‖ ^ 2 = 2 * R * ∑ r ∈ range (2 * R), ‖x r‖ ^ 2 := by
  have h : ((∑ s ∈ range (2 * R), ‖E R ε x s‖ ^ 2 : ℝ) : ℂ) = ((2 * R * ∑ r ∈ range (2 * R), ‖x r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [sq_eq, E, star_sum, sum_mul_sum]
    rw [sum_comm, show ((2 * R * ∑ r ∈ range (2 * R), ‖x r‖ ^ 2 : ℝ) : ℂ) = 2 * R * ∑ r ∈ range (2 * R), ((‖x r‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [sum_comm]
    have : ∀ r' ∈ range (2 * R), ∑ s ∈ range (2 * R), Complex.exp (Complex.I * ((ε * (Real.pi * s * r / R) : ℝ) : ℂ)) * x r * star (Complex.exp (Complex.I * ((ε * (Real.pi * s * r' / R) : ℝ) : ℂ)) * x r') =
        if r = r' then 2 * R * (x r * star (x r')) else 0 := fun r' hr' => by
      have h1 := orth hR hε (mem_range.1 hr) (mem_range.1 hr')
      rw [sum_congr rfl fun (s : ℕ) _ => show Complex.exp (Complex.I * ((ε * (Real.pi * s * r / R) : ℝ) : ℂ)) * x r * star (Complex.exp (Complex.I * ((ε * (Real.pi * s * r' / R) : ℝ) : ℂ)) * x r') =
        Complex.exp (Complex.I * ((ε * (Real.pi * s * r / R) : ℝ) : ℂ)) * star (Complex.exp (Complex.I * ((ε * (Real.pi * s * r' / R) : ℝ) : ℂ))) * (x r * star (x r')) by rw [star_mul']; ring, ← sum_mul, h1]
      split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq, ite_eq_left hr, sq_eq]
  exact_mod_cast h

/-- Bessel for the first frequencies. -/
lemma bessel {R S : ℕ} (hR : 0 < R) (hS : S ≤ 2 * R) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (x : ℕ → ℂ) : ∑ s ∈ range S, ‖E R ε x s‖ ^ 2 ≤ 2 * R * ∑ r ∈ range (2 * R), ‖x r‖ ^ 2 := by
  rw [← parseval hR hε]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hS) fun _ _ _ => sq_nonneg _

/-- The sine transform. -/
noncomputable def Sn (R : ℕ) (x : ℕ → ℂ) (s : ℕ) : ℂ := ∑ r ∈ range R, (Real.sin (Real.pi * s * r / R) : ℂ) * x r

/-- The odd extension. -/
def odd (R : ℕ) (x : ℕ → ℂ) (r : ℕ) : ℂ := if r < R then x r else -x (2 * R - r)

lemma sum_double (R : ℕ) (f : ℕ → ℂ) : ∑ r ∈ range (2 * R), f r = ∑ r ∈ range R, (f r + f (R + r)) := by
  rw [two_mul, sum_range_add, sum_add_distrib]

lemma E_odd {R : ℕ} (hR : 0 < R) {x : ℕ → ℂ} (h0 : x 0 = 0) (h1 : x R = 0) (s : ℕ) : E R 1 (odd R x) s = 2 * Complex.I * Sn R x s := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  let e : ℕ → ℂ := fun r => Complex.exp (Complex.I * ((1 * (Real.pi * s * r / R) : ℝ) : ℂ))
  have a1 : ∑ r ∈ range R, e r * odd R x r = ∑ r ∈ range R, e r * x r := sum_congr rfl fun r hr => by unfold odd; rw [ite_eq_left (mem_range.1 hr)]
  have a2 : ∑ r ∈ range R, e (R + r) * odd R x (R + r) = ∑ r ∈ range R, -(star (e r) * x r) := by
    have b1 : ∀ r ∈ range (R + 1), e (R + r) * odd R x (R + r) = -(star (e (R - r)) * x (R - r)) := fun r hr => by
      have hr := mem_range.1 hr
      have : e (R + r) = star (e (R - r)) := by
        simp only [e]
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.exp_eq_exp_iff_exists_int]
        refine ⟨s, ?_⟩
        have hR1 : (R : ℂ) ≠ 0 := by exact_mod_cast hR0
        push_cast [Nat.cast_sub (by omega : r ≤ R)]
        field_simp; ring
      unfold odd
      rw [this, ite_eq_right (by omega), show 2 * R - (R + r) = R - r by omega]; ring
    have b2 := sum_range_succ (fun r => e (R + r) * odd R x (R + r)) R
    rw [b1 R (by simp)] at b2
    rw [Nat.sub_self, h0, mul_zero, neg_zero, add_zero] at b2
    rw [← b2, sum_congr rfl b1]
    have b3 := sum_range_reflect (fun r => -(star (e r) * x r)) (R + 1)
    simp only [Nat.add_sub_cancel] at b3
    rw [b3, sum_range_succ, h1, mul_zero, neg_zero, add_zero]
  unfold E
  rw [sum_double, sum_add_distrib]
  change ∑ r ∈ range R, e r * odd R x r + ∑ r ∈ range R, e (R + r) * odd R x (R + r) = _
  rw [a1, a2, ← sum_add_distrib]
  unfold Sn
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h3 : e r - star (e r) = 2 * Complex.I * (Real.sin (Real.pi * s * r / R) : ℂ) := by
    have : e r = Complex.exp (((Real.pi * s * r / R : ℝ) : ℂ) * Complex.I) := by simp only [e]; rw [one_mul, mul_comm]
    rw [this, Complex.star_def, Complex.sub_conj, Complex.exp_ofReal_mul_I_im]; push_cast; ring
  linear_combination x r * h3

lemma sum_odd {R : ℕ} {x : ℕ → ℂ} (h0 : x 0 = 0) (h1 : x R = 0) : ∑ r ∈ range (2 * R), ‖odd R x r‖ ^ 2 = 2 * ∑ r ∈ range R, ‖x r‖ ^ 2 := by
  have a : ∑ r ∈ range R, ‖odd R x (R + r)‖ ^ 2 = ∑ r ∈ range R, ‖x r‖ ^ 2 := by
    have b1 : ∀ r ∈ range (R + 1), ‖odd R x (R + r)‖ ^ 2 = ‖x (R - r)‖ ^ 2 := fun r _ => by
      unfold odd; rw [ite_eq_right (by omega), show 2 * R - (R + r) = R - r by omega, norm_neg]
    have b2 := sum_range_succ (fun r => ‖odd R x (R + r)‖ ^ 2) R
    rw [b1 R (by simp), Nat.sub_self, h0, norm_zero, zero_pow two_ne_zero, add_zero] at b2
    have b3 := sum_range_reflect (fun r => ‖x r‖ ^ 2) (R + 1)
    simp only [Nat.add_sub_cancel] at b3
    rw [← b2, sum_congr rfl b1, b3, sum_range_succ, h1, norm_zero, zero_pow two_ne_zero, add_zero]
  rw [two_mul R, sum_range_add, a, two_mul]
  congr 1
  exact sum_congr rfl fun r hr => by unfold odd; rw [ite_eq_left (mem_range.1 hr)]

lemma Sn_reflect {R : ℕ} (hR : 0 < R) (x : ℕ → ℂ) {s : ℕ} (hs : s ≤ 2 * R) : ‖Sn R x (2 * R - s)‖ = ‖Sn R x s‖ := by
  have : Sn R x (2 * R - s) = -Sn R x s := by
    unfold Sn
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
    have : Real.pi * ((2 * R - s : ℕ) : ℝ) * r / R = r * (2 * Real.pi) - Real.pi * s * r / R := by
      rw [Nat.cast_sub hs]; push_cast; field_simp
    rw [this, Real.sin_nat_mul_two_pi_sub]; push_cast; ring
  rw [this, norm_neg]

/-- **Parseval for the sine transform.** -/
theorem parseval_sin {R : ℕ} (hR : 0 < R) {x : ℕ → ℂ} (h0 : x 0 = 0) (h1 : x R = 0) : 2 * ∑ s ∈ range R, ‖Sn R x s‖ ^ 2 = R * ∑ r ∈ range R, ‖x r‖ ^ 2 := by
  have h := parseval hR (Or.inl rfl) (odd R x)
  rw [sum_odd h0 h1] at h
  have e : ∀ s, ‖E R 1 (odd R x) s‖ ^ 2 = 4 * ‖Sn R x s‖ ^ 2 := fun s => by
    rw [E_odd hR h0 h1, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat]; ring
  simp only [e] at h
  rw [← mul_sum] at h
  have s0 : Sn R x 0 = 0 := by unfold Sn; simp
  have h2 : ∑ s ∈ range (2 * R), ‖Sn R x s‖ ^ 2 = 2 * ∑ s ∈ range R, ‖Sn R x s‖ ^ 2 := by
    have hR' : Sn R x R = 0 := by
      have := Sn_reflect hR x (s := R) (by omega)
      unfold Sn
      refine sum_eq_zero fun r _ => ?_
      have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
      rw [show Real.pi * (R : ℝ) * r / R = r * Real.pi by field_simp, Real.sin_nat_mul_pi]; simp
    have b1 : ∀ s ∈ range (R + 1), ‖Sn R x (R + s)‖ ^ 2 = ‖Sn R x (R - s)‖ ^ 2 := fun s hs => by
      have hs := mem_range.1 hs
      rw [← Sn_reflect hR x (s := R - s) (by omega), show 2 * R - (R - s) = R + s by omega]
    have b2 := sum_range_succ (fun s => ‖Sn R x (R + s)‖ ^ 2) R
    rw [b1 R (by simp), Nat.sub_self, s0, norm_zero, zero_pow two_ne_zero, add_zero] at b2
    have b3 := sum_range_reflect (fun s => ‖Sn R x s‖ ^ 2) (R + 1)
    simp only [Nat.add_sub_cancel] at b3
    rw [two_mul R, sum_range_add, ← b2, sum_congr rfl b1, b3, sum_range_succ, hR', norm_zero, zero_pow two_ne_zero, add_zero, two_mul]
  rw [h2] at h
  linarith

/-- The transform of the differences. -/
lemma E_diff {R : ℕ} (hR : 0 < R) {z : ℕ → ℂ} (hz : z (2 * R) = z 0) (s : ℕ) :
    E R 1 (fun r => z (r + 1) - z r) s = (Complex.exp (-(Complex.I * ((Real.pi * s / R : ℝ) : ℂ))) - 1) * E R 1 z s := by
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  let e : ℕ → ℂ := fun r => Complex.exp (Complex.I * ((1 * (Real.pi * s * r / R) : ℝ) : ℂ))
  let q : ℂ := Complex.exp (-(Complex.I * ((Real.pi * s / R : ℝ) : ℂ)))
  have h1 : ∀ r, e r = q * e (r + 1) := fun r => by
    simp only [e, q]; rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
  have h2 : e (2 * R) = e 0 := by
    simp only [e]; rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨s, by push_cast; field_simp; ring⟩
  have h3 := (sum_range_succ (fun r => e r * z r) (2 * R)).symm.trans (sum_range_succ' (fun r => e r * z r) (2 * R))
  rw [h2, hz] at h3
  change ∑ r ∈ range (2 * R), e r * (z (r + 1) - z r) = (q - 1) * ∑ r ∈ range (2 * R), e r * z r
  have h4 : ∑ r ∈ range (2 * R), e r * z (r + 1) = q * ∑ r ∈ range (2 * R), e (r + 1) * z (r + 1) := by
    rw [mul_sum]; exact sum_congr rfl fun r _ => by rw [h1 r]; ring
  simp only [mul_sub]
  rw [sum_sub_distrib, h4]
  linear_combination -q * h3

/-- **The high frequencies** of a sequence with small differences. -/
theorem high {R S : ℕ} (hS : 0 < S) (hSR : S ≤ R) {x : ℕ → ℂ} (h0 : x 0 = 0) (h1 : x R = 0) :
    ∑ s ∈ Ico S R, ‖Sn R x s‖ ^ 2 ≤ R ^ 3 / (4 * S ^ 2) * ∑ r ∈ range R, ‖x (r + 1) - x r‖ ^ 2 := by
  have hR : 0 < R := by omega
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hz : odd R x (2 * R) = odd R x 0 := by unfold odd; rw [ite_eq_right (by omega), ite_eq_left hR, Nat.sub_self, h0, neg_zero]
  have p := parseval hR (Or.inl rfl) fun r => odd R x (r + 1) - odd R x r
  have d : ∑ r ∈ range (2 * R), ‖odd R x (r + 1) - odd R x r‖ ^ 2 = 2 * ∑ r ∈ range R, ‖x (r + 1) - x r‖ ^ 2 := by
    have a1 : ∀ r ∈ range R, ‖odd R x (r + 1) - odd R x r‖ ^ 2 = ‖x (r + 1) - x r‖ ^ 2 := fun r hr => by
      have hr := mem_range.1 hr
      unfold odd
      rw [ite_eq_left hr]
      split_ifs with h
      · rfl
      · have : r + 1 = R := by omega
        rw [this, show 2 * R - R = R by omega, h1, neg_zero]
    have a2 : ∀ r ∈ range R, ‖odd R x (R + r + 1) - odd R x (R + r)‖ ^ 2 = ‖x (R - 1 - r + 1) - x (R - 1 - r)‖ ^ 2 := fun r hr => by
      have hr := mem_range.1 hr
      unfold odd
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show 2 * R - (R + r + 1) = R - 1 - r by omega, show 2 * R - (R + r) = R - 1 - r + 1 by omega]
      congr 2; ring
    rw [two_mul R, sum_range_add, sum_congr rfl a1, sum_congr rfl a2, sum_range_reflect (fun r => ‖x (r + 1) - x r‖ ^ 2) R]; ring
  rw [d] at p
  have h2 : ∀ s ∈ Ico S R, 16 * S ^ 2 / R ^ 2 * ‖Sn R x s‖ ^ 2 ≤ ‖E R 1 (fun r => odd R x (r + 1) - odd R x r) s‖ ^ 2 := fun s hs => by
    obtain ⟨hs1, hs2⟩ := mem_Ico.1 hs
    have hs1' : (S : ℝ) ≤ s := by exact_mod_cast hs1
    have hs2' : (s : ℝ) ≤ R := by exact_mod_cast hs2.le
    rw [E_diff hR hz, E_odd hR h0 h1, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat]
    have h3 : 2 * S / R ≤ ‖Complex.exp (-(Complex.I * ((Real.pi * s / R : ℝ) : ℂ))) - 1‖ := by
      rw [show -(Complex.I * ((Real.pi * s / R : ℝ) : ℂ)) = Complex.I * ((-(Real.pi * s / R) : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_ofNat, Real.norm_eq_abs, neg_div, Real.sin_neg, abs_neg]
      have h4 := Real.mul_le_sin (x := Real.pi * s / R / 2) (by positivity) (by
        have : Real.pi * s / R ≤ Real.pi := by rw [div_le_iff₀ hR0]; exact mul_le_mul_of_nonneg_left hs2' Real.pi_pos.le
        linarith)
      have h5 : 2 / Real.pi * (Real.pi * s / R / 2) = s / R := by field_simp
      rw [h5] at h4
      have h6 : 0 ≤ (s : ℝ) / R := by positivity
      rw [abs_of_nonneg (h6.trans h4)]
      calc 2 * (S : ℝ) / R ≤ 2 * (s / R) := by rw [mul_div_assoc]; gcongr
        _ ≤ _ := by linarith
    calc 16 * (S : ℝ) ^ 2 / R ^ 2 * ‖Sn R x s‖ ^ 2 = (2 * S / R) ^ 2 * (2 * 1 * ‖Sn R x s‖) ^ 2 := by ring
      _ ≤ _ := by rw [mul_pow (‖_‖ : ℝ)]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h3 2) (sq_nonneg _)
  have h3 : 16 * (S : ℝ) ^ 2 / R ^ 2 * ∑ s ∈ Ico S R, ‖Sn R x s‖ ^ 2 ≤ 2 * R * (2 * ∑ r ∈ range R, ‖x (r + 1) - x r‖ ^ 2) := by
    rw [mul_sum, ← p]
    exact (sum_le_sum h2).trans (sum_le_sum_of_subset_of_nonneg (fun s hs => mem_range.2 (by have := (mem_Ico.1 hs).2; omega)) fun _ _ _ => sq_nonneg _)
  have e : (R : ℝ) ^ 3 / (4 * S ^ 2) * ∑ r ∈ range R, ‖x (r + 1) - x r‖ ^ 2 = R ^ 2 / (16 * S ^ 2) * (2 * R * (2 * ∑ r ∈ range R, ‖x (r + 1) - x r‖ ^ 2)) := by field_simp; ring
  rw [e]
  calc _ = R ^ 2 / (16 * S ^ 2) * (16 * (S : ℝ) ^ 2 / R ^ 2 * ∑ s ∈ Ico S R, ‖Sn R x s‖ ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

end PairingMeasurements.Frame
