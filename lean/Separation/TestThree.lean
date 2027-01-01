/-
The forward half of "Completeness of Separation", the test: the conditions on the walls give the relations of the matrix.
-/
import Separation.TestLine

namespace Separation.TestLine

open Set Filter Topology Complex PhaseRule PhaseRule.LinearTest ComplexConjugate Separation.Herm Separation.Ext Separation.Line Separation.Rep Matrix

variable {m n lam c : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {C C' : Matrix (Fin 2) (Fin 2) ℂ}

lemma fm_add (C C' : Matrix (Fin 2) (Fin 2) ℂ) (w : ℂ) : fm (C + C') F w = fm C F w + fm C' F w := by
  unfold fm; rw [bf_eq, bf_eq, bf_eq]; simp only [Matrix.add_apply]; ring

/-- **The wall `t = 0`**: the matrices of the two strips are equal. -/
theorem eq_of_low (hF : Basis m n lam (c ^ 2) E F) (hE : E.im ≠ 0) (h : ∀ s : ℝ, 0 < s → fm C F s = fm C' F s) : C = C' := by
  refine sub_eq_zero.1 (zero_line hF hE isOpen_Ioi ⟨1, mem_Ioi.2 one_pos⟩ (I := Ioi 0) (p := 0) (d := 1) (ε := 1) (by simp) one_ne_zero (fun s hs => ?_) (fun s _ => real_axis s) fun s hs => ?_)
  · exact Rp_sub (by simpa [Rp] using hs)
  · rw [zero_add, mul_one, fm_sub, h s hs, sub_self]

lemma neg_im_mem {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : (0 + t * -I : ℂ) ∈ Lo := by simp only [Lo, mem_ofPred_eq]; simp; exact ⟨ht.2, ht.1⟩

/-- The half-turn of the basis. -/
theorem exists_turn (hF : Basis m n lam (c ^ 2) E F) : ∃ R : Matrix (Fin 2) (Fin 2) ℂ, ∀ w ∈ Lo, ∀ a, F a (-w) = R.mulVec (fun b => F b w) a :=
  hF.matrix isOpen_Lo convex_Lo.isPreconnected Lo_sub lo_pt.2 fun a => (hF.sol a).turn fun w => by simp only [coeff_neg]

/-- **The wall `s = 0`**: the half-turn preserves the matrix. -/
theorem half_of_left (hF : Basis m n lam (c ^ 2) E F) (hE : E.im ≠ 0) {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : ∀ w ∈ Lo, ∀ a, F a (-w) = R.mulVec (fun b => F b w) a)
    (h : ∀ t ∈ Ioo 0 Real.pi, fm C F (t * I) = fm C F (-(t * I))) : R.conjTranspose * C * R = C := by
  refine sub_eq_zero.1 (zero_line hF hE isOpen_Ioo ⟨1, one_pos, by linarith [Real.pi_gt_three]⟩ (I := Ioo 0 Real.pi) (p := 0) (d := -I) (ε := -1) (by simp) (by norm_num) (fun s hs => Lo_sub (neg_im_mem hs))
    (fun s _ => real_im s) fun s hs => ?_)
  rw [fm_sub, ← fm_map (hR _ (neg_im_mem hs)), show (0 + s * -I : ℂ) = -(s * I) by ring, neg_neg, h s hs, sub_self]

/-- The translation of the basis. -/
theorem exists_trans (hF : Basis m n lam (c ^ 2) E F) : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec (fun b => F b w) a :=
  hF.matrix isOpen_Rp convex_Rp.isPreconnected Rp_sub up_pt.1 fun a =>
    (((hF.sol a).shift (2 * Real.pi * I)).mono fun w hw => Rp_sub (by simpa [Rp] using hw)).congr_coeff fun w _ => by simp only [coeff_period]

lemma pi_mem {s : ℝ} (hs : 0 < s) : (-(Real.pi * I) + s * 1 : ℂ) ∈ Rp := by simpa [Rp] using hs

/-- **The wall `t = π`**, with a constant. -/
theorem turn_of_high (hF : Basis m n lam (c ^ 2) E F) (hc : 0 < c) (hE : E.im ≠ 0) {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec (fun b => F b w) a)
    {e κ : ℂ} (h : ∀ s : ℝ, 0 < s → fm C F (s + Real.pi * I) = e * fm C F (s - Real.pi * I) + κ) : M.conjTranspose * C * M = e • C := by
  have hs1 : ∀ s : ℝ, 0 < s → fm (M.conjTranspose * C * M - e • C) F (-(Real.pi * I) + s * 1) = κ := fun s hs => by
    rw [fm_sub, ← fm_map (hM _ (pi_mem hs)), show (-(Real.pi * I) + s * 1 + 2 * Real.pi * I : ℂ) = s + Real.pi * I by ring, h s hs, show (-(Real.pi * I) + s * 1 : ℂ) = s - Real.pi * I by ring]
    unfold fm; rw [bf_smul]; ring
  obtain ⟨h1, h2⟩ := two_line hF (I := Ioi 0) (p := -(Real.pi * I)) (d := 1) (ε := 1) (by simp) one_ne_zero (fun s hs => Rp_sub (pi_mem hs)) (fun s _ => real_pi s)
  have hκ : κ = 0 := by
    by_contra hne
    obtain ⟨A, B, hq⟩ := quadratic isOpen_Ioi (convex_Ioi 0).isPreconnected h2 h1 ⟨1, mem_Ioi.2 one_pos⟩ hne fun s hs => by rw [← fm_bs]; exact hs1 s hs
    -- the growth of the coefficient
    have hpow : ∀ k : ℕ, Tendsto (fun s : ℝ => ((s : ℂ) ^ k / (Real.cosh s : ℂ) ^ 2)) atTop (𝓝 0) := fun k => by
      have a1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul 4
      rw [mul_zero] at a1
      refine squeeze_zero_norm' ?_ a1
      filter_upwards [eventually_ge_atTop 0] with s hs
      have b1 : Real.exp s ≤ 2 * Real.cosh s := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]
      have b2 := Real.one_le_cosh s
      have b3 : Real.exp s ≤ 4 * Real.cosh s ^ 2 := by nlinarith
      rw [norm_div, norm_pow, norm_pow, norm_real, norm_real, Real.norm_of_nonneg hs, Real.norm_of_nonneg (by linarith), Real.exp_neg, div_le_iff₀ (by positivity)]
      have b4 : 0 < Real.exp s := Real.exp_pos s
      calc s ^ k = s ^ k * (Real.exp s)⁻¹ * Real.exp s := by field_simp
        _ ≤ s ^ k * (Real.exp s)⁻¹ * (4 * Real.cosh s ^ 2) := by gcongr
        _ = _ := by ring
    have a2 := (((hpow 0).const_mul A).add ((hpow 1).const_mul B)).add ((hpow 2).const_mul (((1 : ℝ) * conj E - (1 : ℝ) * E) ^ 2 / 4))
    have a3 := tendsto_nhds_unique (coeff_grow (m := m) (n := n) (lam := lam) (c := c)) (a2.congr' (by
      filter_upwards [eventually_gt_atTop 0] with s hs
      have := hq s hs
      rw [ofReal_one, one_mul] at this
      rw [this]; push_cast; ring))
    simp only [mul_zero, add_zero, ofReal_eq_zero] at a3
    have : 0 < (c ^ 2) ^ 2 / 16 := by positivity
    linarith
  refine sub_eq_zero.1 (zero_line hF hE isOpen_Ioi ⟨1, mem_Ioi.2 one_pos⟩ (I := Ioi 0) (p := -(Real.pi * I)) (d := 1) (ε := 1) (by simp) one_ne_zero (fun s hs => Rp_sub (pi_mem hs)) (fun s _ => real_pi s) fun s hs => ?_)
  rw [hs1 s hs, hκ]

end Separation.TestLine
