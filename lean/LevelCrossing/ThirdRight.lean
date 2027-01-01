/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the exact system of the right end.
-/
import LevelCrossing.ThirdTrace
import LevelCrossing.ThirdIdent
import LevelCrossing.ThirdInfK

namespace LevelCrossing.ThirdRight

open Complex Filter Topology Set ComplexConjugate PhaseRule PhaseRule.Connection PhaseRule.LinearTest ThirdBasis ThirdSer ThirdFin ThirdKey ThirdTrace ThirdEnd ThirdMode ThirdPot
  ThirdIdent

/-- A rotated series. -/
theorem turn_sum {c : ℕ × ℕ → ℂ} {m : ℕ × ℕ → ℝ} {w : ℕ × ℕ → ℝ} {a θ τ : ℝ} {E : ℂ}
    (h : HasSum (fun p => ((m p * w p : ℝ) : ℂ) * (c p * exp ((a + m p * τ : ℝ) * I))) E) :
    HasSum (fun p => m p * w p * (c p * exp ((a + θ + m p * τ : ℝ) * I)).re) (exp ((θ : ℝ) * I) * E).re := by
  refine (hasSum_re (h.mul_left (exp ((θ : ℝ) * I)))).congr_fun fun p => ?_
  rw [← re_ofReal_mul]
  congr 1
  rw [show ((a + θ + m p * τ : ℝ) * I : ℂ) = (θ : ℝ) * I + (a + m p * τ : ℝ) * I by push_cast; ring, exp_add]; ring

/-- A translated and rotated solution. -/
theorem shift_sol {q f : ℂ → ℂ} (h : Sol univ q f) (C a : ℂ) (Ω : Set ℂ) (hΩ : IsOpen Ω) : Sol Ω (fun w => q (w - a)) (fun w => C * f (w - a)) ∧
    ∀ w, deriv (fun w => C * f (w - a)) w = C * deriv f (w - a) := by
  have h1 : ∀ w, HasDerivAt (fun w => C * f (w - a)) (C * deriv f (w - a)) w := fun w => ((h.hasDerivAt isOpen_univ (mem_univ (w - a))).comp_sub_const w a).const_mul C
  refine ⟨Sol.of_hasDerivAt hΩ (fun w _ => h1 w) fun w _ => ?_, fun w => (h1 w).deriv⟩
  refine (((h.hasDerivAt' isOpen_univ (mem_univ (w - a))).comp_sub_const w a).const_mul C).congr_deriv ?_
  ring

theorem sq_kap (σ : ℝ) (j : ℕ) : (kap σ j ^ 2 / 4).im = σ / 4 := by
  have h := fr_ge j
  have h1 : fr j ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
  have h2 : (kap σ j ^ 2).im = 2 * ((kap σ j).re * (kap σ j).im) := by rw [_root_.sq, mul_im]; ring
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, div_ofReal_im, h2, kap_re, kap_im]
  field_simp

theorem im_R (w : ℂ) : (ThirdInf.cR (-1) 1 w).im = Real.exp w.re * Real.sin w.im * (-1 + Real.exp w.re / 2 * Real.cos w.im) / 16 := by
  have : ThirdInf.cR (-1) 1 w = ((1 / 64 : ℝ) : ℂ) * (exp w * exp w) + ((-1 / 16 : ℝ) : ℂ) * exp w := by unfold ThirdInf.cR; push_cast; ring
  rw [this, add_im, im_ofReal_mul, im_ofReal_mul, mul_im, exp_re, exp_im]; ring

/-- The two multipliers. -/
theorem mult_conj (σ : ℝ) (j : ℕ) : exp (Real.pi * I * kap σ j) * conj (exp (Real.pi * I * -kap σ j)) = -1 := by
  rw [← exp_conj, ← exp_add]
  have h : (Real.pi * I * kap σ j + conj (Real.pi * I * -kap σ j) : ℂ) = Real.pi * I + (j : ℤ) * (2 * Real.pi * I) := by
    have h1 : conj (Real.pi * I * -kap σ j : ℂ) = Real.pi * I * conj (kap σ j) := by simp only [map_mul, map_neg, conj_ofReal, conj_I]; ring
    have h2 : kap σ j + conj (kap σ j) = 2 * fr j := by rw [add_conj, kap_re]; push_cast; rfl
    rw [h1, ← mul_add, h2]; unfold fr; push_cast; ring
  rw [h, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_pi_mul_I]

theorem gz_ne {z : ℂ} (hz : z.im ≠ 0) : gz (-1 / 2) z ≠ 0 := by
  unfold gz
  refine mul_ne_zero (exp_ne_zero _) (div_ne_zero (Gamma_ne_zero fun n h => hz ?_) (Gamma_ne_zero fun n h => hz ?_))
  · have := congrArg im h; simpa using this
  · have h1 : z = -(2 * n) - 1 - ((-1 / 2 : ℝ) : ℂ) := by linear_combination 2 * h
    rw [h1]; simp

/-- A rotation that makes a number positive. -/
theorem rot {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : ((exp ((arg (b / a) : ℝ) * I) * a) * conj b).im = 0 := by
  have h1 := norm_mul_exp_arg_mul_I (b / a)
  have hn : ((‖b / a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 (div_ne_zero hb ha)).ne'
  have h2 : exp ((arg (b / a) : ℝ) * I) = (b / a) / (‖b / a‖ : ℝ) := by rw [eq_div_iff hn, mul_comm]; exact h1
  have h3 : exp ((arg (b / a) : ℝ) * I) * a * conj b = ((normSq b / ‖b / a‖ : ℝ) : ℂ) := by
    rw [h2]; push_cast; rw [← mul_conj]; field_simp
  rw [h3, ofReal_im]

section
variable {σ : ℝ}

theorem kap_im_pos (hσ : 0 < σ) (j : ℕ) : 0 < (kap σ j).im := by
  rw [kap_im]; have := fr_ge j; positivity

theorem im_ne (hσ : 0 < σ) (j : ℕ) : (kap σ j).im ≠ 0 ∧ (-kap σ j).im ≠ 0 := by
  have := kap_im_pos hσ j
  exact ⟨this.ne', by rw [neg_im]; linarith⟩

/-- The Wronskian of the two solutions is not zero. -/
theorem wr_ne (hσ : 0 < σ) (j : ℕ) (w : ℂ) : wr (ks (-1 / 2) (kap σ j)) (ks (-1 / 2) (-kap σ j)) w ≠ 0 := by
  obtain ⟨i1, i2⟩ := im_ne hσ j
  obtain ⟨f1, f2⟩ := far_kap σ j
  have s1 := ks_sol i1 univ isOpen_univ
  have s2 : Sol univ (fun w => ThirdInf.cR (-1) 1 w + kap σ j ^ 2 / 4) (ks (-1 / 2) (-kap σ j)) := (ks_sol i2 univ isOpen_univ).congr_coeff fun w _ => by rw [neg_sq]
  have hq : DifferentiableOn ℂ (fun w => ThirdInf.cR (-1) 1 w + kap σ j ^ 2 / 4) univ := by unfold ThirdInf.cR; fun_prop
  have ne : ∀ {z : ℂ}, Far z → z.im ≠ 0 → ∃ x : ℂ, ks (-1 / 2) z x ≠ 0 := fun {z} hf hz => by
    obtain ⟨x, hx1, hx2⟩ := ((to_low one_pos).and ((sol_limit sized_R hf).eventually_ne one_ne_zero)).exists
    exact ⟨_, by rw [ks_eq hf hz hx1]; exact left_ne_zero_of_mul hx2⟩
  intro h0
  obtain ⟨x, hx⟩ := ne f2 i2
  obtain ⟨y, hy⟩ := ne f1 i1
  have h1 : wr (ks (-1 / 2) (kap σ j)) (ks (-1 / 2) (-kap σ j)) x = 0 := by rw [← h0]; exact s1.wr_const s2 isOpen_univ isPreconnected_univ (mem_univ w) (mem_univ x)
  have h2 := s1.prop_of_wr s2 isOpen_univ isPreconnected_univ hq (mem_univ x) hx h1
  have a1 := h2 (mem_univ y)
  have a2 := h2 (mem_univ (y + 2 * Real.pi * I))
  simp only at a1 a2
  rw [ks_period, ks_period] at a2
  set r := ks (-1 / 2) (kap σ j) x / ks (-1 / 2) (-kap σ j) x
  have h3 : (exp (Real.pi * I * kap σ j) - exp (Real.pi * I * -kap σ j)) * ks (-1 / 2) (kap σ j) y = 0 := by linear_combination a2 - exp (Real.pi * I * -kap σ j) * a1
  have h4 := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hy)
  refine mult_ne i1 ?_
  nth_rw 1 [h4]
  rw [← exp_add, ← exp_zero]; congr 1; ring

end

end LevelCrossing.ThirdRight
