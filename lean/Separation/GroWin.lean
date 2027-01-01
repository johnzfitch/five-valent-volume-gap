/-
The trace condition for a joint pair: `sin 2πx sinh 2πy` (or `cos 2πx cosh 2πy`) is a part of the difference between the trace and its limit. First consequences.
-/
import Separation.GroStrip
import Separation.GroReal
import Separation.GroLab

namespace Separation.Win

open Complex Filter Topology PhaseRule Separation.Lab Separation.Gro

/-- The part of a number that the symmetry of the trace fixes. -/
noncomputable def part (j : ℕ) (w : ℂ) : ℝ := if j = 0 then w.im else -w.re

lemma part_le (j : ℕ) (w : ℂ) : |part j w| ≤ ‖w‖ := by
  unfold part; split_ifs
  · exact abs_im_le_norm w
  · rw [abs_neg]; exact abs_re_le_norm w

lemma part_sub (j : ℕ) (w w' : ℂ) : part j (w - w') = part j w - part j w' := by
  unfold part; split_ifs
  · exact sub_im _ _
  · rw [sub_re]; ring

lemma cos_parts (z : ℂ) : (2 * Complex.cos (2 * Real.pi * z)).re = 2 * (Real.cos (2 * Real.pi * z.re) * Real.cosh (2 * Real.pi * z.im)) ∧
    (2 * Complex.cos (2 * Real.pi * z)).im = -(2 * (Real.sin (2 * Real.pi * z.re) * Real.sinh (2 * Real.pi * z.im))) := by
  have e : 2 * Real.pi * z = ((2 * Real.pi * z.re : ℝ) : ℂ) + ((2 * Real.pi * z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← re_add_im z]
    push_cast; ring
  rw [e]
  generalize 2 * Real.pi * z.re = a
  generalize 2 * Real.pi * z.im = b
  rw [cos_add_mul_I, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh]
  simp only [mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  constructor <;> ring

variable {m dn : ℕ} {lam : ℤ}

/-- The root of the parameter. -/
noncomputable def zz (m dn : ℕ) (lam : ℤ) (L σ μ : ℝ) : ℂ := EE m dn lam L σ μ ^ (1 / 2 : ℂ)

/-- The difference between the trace and its limit. -/
noncomputable def dd (m dn : ℕ) (lam : ℤ) (L σ μ : ℝ) : ℂ := Volt.DD m (dn / 2) lam one_pos (Real.exp (-L)) (zz m dn lam L σ μ)

lemma zz_sq (L σ μ : ℝ) : zz m dn lam L σ μ ^ 2 = EE m dn lam L σ μ := by
  unfold zz
  rw [← cpow_nat_mul]; norm_num

lemma zz_spec {L σ μ : ℝ} (hσ : 0 < σ) : 0 < (zz m dn lam L σ μ).re ∧ 0 < (zz m dn lam L σ μ).im ∧ (zz m dn lam L σ μ).re * (zz m dn lam L σ μ).im = σ / 8 ∧
    (zz m dn lam L σ μ).re ^ 2 - (zz m dn lam L σ μ).im ^ 2 = (μ - Tst.c0 m (dn / 2) lam (Gro.cL L)) / 4 := by
  have h := zz_sq (m := m) (dn := dn) (lam := lam) L σ μ
  have h1 : 2 * ((zz m dn lam L σ μ).re * (zz m dn lam L σ μ).im) = σ / 4 := by
    rw [← EE_im (m := m) (dn := dn) (lam := lam) L σ μ, ← h, pow_two, mul_im]; ring
  have h2 : (zz m dn lam L σ μ).re ^ 2 - (zz m dn lam L σ μ).im ^ 2 = (μ - Tst.c0 m (dn / 2) lam (Gro.cL L)) / 4 := by
    have : (EE m dn lam L σ μ).re = (μ - Tst.c0 m (dn / 2) lam (Gro.cL L)) / 4 := by simp [EE]
    rw [← this, ← h, pow_two (zz m dn lam L σ μ), mul_re]; ring
  have h3 : 0 ≤ (zz m dn lam L σ μ).re := by
    have := cpow_inv_two_re (EE m dn lam L σ μ)
    unfold zz
    rw [one_div, this]; positivity
  have h4 : 0 < (zz m dn lam L σ μ).re := h3.lt_of_ne fun h0 => by rw [← h0, zero_mul] at h1; linarith
  exact ⟨h4, pos_of_mul_pos_right (by linarith : 0 < (zz m dn lam L σ μ).re * (zz m dn lam L σ μ).im) h3, by linarith, h2⟩

lemma Tr0_eq {L σ μ : ℝ} (hσ : 0 < σ) : Tr0 m dn lam L σ μ = 2 * Complex.cos (2 * Real.pi * zz m dn lam L σ μ) + dd m dn lam L σ μ := by
  unfold Tr0 dd Volt.DD
  rw [← Volt.TR_zero m (dn / 2) lam one_pos (z := zz m dn lam L σ μ) (zz_spec hσ).2.1.ne', zz_sq]; ring

/-- **The trace condition in real form.** -/
theorem cond (hpar : (lam - dn) % 2 = 0) {L σ μ : ℝ} (hσ : 0 < σ) (h : JP m dn lam L σ μ) :
    2 * (SS (dn % 2) (zz m dn lam L σ μ).re * HH (dn % 2) (zz m dn lam L σ μ).im) = part (dn % 2) (dd m dn lam L σ μ) ∧ (dn % 2 = 1 → (Tr0 m dn lam L σ μ).re = 0) := by
  have h1 := Tr0_conj hpar hσ h
  obtain ⟨c1, c2⟩ := cos_parts (zz m dn lam L σ μ)
  have h2 := Tr0_eq (m := m) (dn := dn) (lam := lam) (L := L) (μ := μ) hσ
  have r := congrArg re h2
  have i := congrArg im h2
  rw [add_re, c1] at r
  rw [add_im, c2] at i
  rcases Nat.mod_two_eq_zero_or_one dn with h0 | h0
  · have e : ((-1 : ℝ) ^ dn) = 1 := (Nat.even_iff.2 h0).neg_one_pow
    rw [e, ofReal_one, one_mul] at h1
    have := congrArg im h1
    rw [conj_im] at this
    rw [h0]
    refine ⟨?_, fun h => by omega⟩
    rw [SS_zero]; simp only [HH, part, ite_true]
    linarith
  · have e : ((-1 : ℝ) ^ dn) = -1 := (Nat.odd_iff.2 h0).neg_one_pow
    rw [e] at h1
    have := congrArg re h1
    rw [conj_re, re_ofReal_mul] at this
    rw [h0]
    refine ⟨?_, fun _ => by linarith⟩
    rw [SS_one]; simp only [HH, part, one_ne_zero, ite_false]
    linarith

/-- The first estimate. -/
lemma first {j : ℕ} {C ρ x y N : ℝ} {d : ℂ} (hy : 0 < y) (hN : 0 ≤ N) (h : 2 * (SS j x * HH j y) = part j d) (hd : ‖d‖ ≤ C * ρ / (1 + N) * Real.exp (2 * Real.pi * y)) :
    |SS j x| * (min 1 y * (1 + N)) ≤ 2 * (C * ρ) := by
  have h1 := HH_low j hy
  have he := Real.exp_pos (2 * Real.pi * y)
  have hm : 0 < min 1 y := lt_min one_pos hy
  have h0 : 0 < HH j y := lt_of_lt_of_le (by positivity) h1
  have h2 : 2 * (|SS j x| * HH j y) ≤ C * ρ / (1 + N) * Real.exp (2 * Real.pi * y) := by
    rw [← abs_of_pos h0, ← abs_mul, ← abs_two, ← abs_mul, abs_two, h]; exact (part_le j d).trans hd
  have h3 : |SS j x| * (min 1 y * Real.exp (2 * Real.pi * y) / 4) ≤ |SS j x| * HH j y := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have h4 : (|SS j x| * min 1 y / 2) * Real.exp (2 * Real.pi * y) ≤ C * ρ / (1 + N) * Real.exp (2 * Real.pi * y) := by linarith
  have h5 := le_of_mul_le_mul_right h4 he
  rw [le_div_iff₀ (by positivity)] at h5
  linarith

lemma min_low {y N : ℝ} (hy : 0 < y) (h : y ≤ N) : y ≤ min 1 y * (1 + N) := by
  rcases le_total 1 y with h1 | h1
  · rw [min_eq_left h1]; linarith
  · rw [min_eq_right h1]; nlinarith

end Separation.Win
