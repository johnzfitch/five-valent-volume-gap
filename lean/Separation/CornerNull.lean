/-
The forward half of "Completeness of Separation", the corners: the coefficients of the singular solution exist, and the half-turn makes their column null for the index zero and
for half-odd indices.
-/
import Separation.CornerAsy
import Separation.Herm
import Separation.Copy

namespace Separation.CornerZ

open Complex Filter Topology Set Metric PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm ComplexConjugate

variable {m δ L : ℝ} {q Y Z h : ℂ → ℂ}

/-- The two solutions of a corner. -/
structure Pair (m : ℝ) (q Y h Z : ℂ → ℂ) (δ L : ℝ) : Prop where
  reg : IsReg m q Y h δ
  sol : Sol Om q Z
  wr : ∀ w ∈ Om, LinearTest.wr Y Z w = 1
  lin : ∀ w : ℂ, ‖w‖ < δ → ‖h w - 1‖ ≤ L * ‖w‖

theorem exists_pair (hm : 0 ≤ m) (n lam ρ : ℝ) (E : ℂ) : ∃ Y h Z δ L, Pair m (fun w => coeff m n lam ρ w + E) Y h Z δ L := by
  obtain ⟨Y, h, δ, a1, a2, a3, _, a5, a6, ⟨L, _, a7⟩, a8⟩ := exists_corner hm n lam ρ E
  have hY : IsReg m (fun w => coeff m n lam ρ w + E) Y h δ := ⟨a1, a2, a3, a5, a6, a8⟩
  have h0 : ((δ / 2 : ℝ) : ℂ) ∈ Om := Rp_sub (by simp only [Rp, mem_ofPred_eq, ofReal_re]; positivity)
  obtain ⟨Z, hZ, hW⟩ := exists_second a3 h0 (hY.ne h0 (by rw [norm_real, Real.norm_of_nonneg (by positivity)]; linarith))
  exact ⟨Y, h, Z, δ, L, hY, hZ, hW, a7⟩

variable (T : Pair m q Y h Z δ L)
include T

lemma h_lim : Tendsto (fun x : ℝ => h x) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => L * x) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => L * x) (𝓝 0) (𝓝 (L * 0)) := (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1)
  filter_upwards [Ioo_mem_nhdsGT T.reg.pos] with x hx
  have := T.lin (x : ℂ) (by rw [norm_real, Real.norm_of_nonneg hx.1.le]; exact hx.2)
  rwa [norm_real, Real.norm_of_nonneg hx.1.le] at this

omit T in
lemma pow_lim {a : ℝ} (ha : 0 < a) : Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  rw [Real.zero_rpow ha.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

omit T in
lemma cpow_real {x : ℝ} (hx : 0 < x) (a : ℝ) : (x : ℂ) ^ (a : ℂ) = ((x ^ a : ℝ) : ℂ) := (ofReal_cpow hx.le a).symm

/-- The coefficient of `Y` is zero. -/
lemma coeff_Y (hm : 0 ≤ m) : SingularCoeff m (fun x => Y x) 0 := by
  have hh := h_lim T
  have key : Tendsto (fun x : ℝ => ((if m = 0 then (Real.log x)⁻¹ else x ^ (2 * m) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => (if m = 0 then (Real.log x)⁻¹ else x ^ (2 * m) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      by_cases h0 : m = 0
      · simp only [h0, ite_true]; exact tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
      · simp only [h0, ite_false]; exact pow_lim (by have := lt_of_le_of_ne hm (Ne.symm h0); linarith)
    have h2 := (continuous_ofReal.tendsto 0).comp this
    rwa [ofReal_zero] at h2
  have h1 := key.mul hh
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT T.reg.pos] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2.trans_le T.reg.le
  rw [T.reg.eq x (Rp_sub (by simpa [Rp] using hx0)) (by rw [norm_real, Real.norm_of_nonneg hx0.le]; exact hx.2),
    show (1 / 2 + m : ℂ) = ((1 / 2 + m : ℝ) : ℂ) by push_cast; ring, cpow_real hx0]
  have p1 : 0 < x ^ (1 / 2 - m) := by positivity
  have e : x ^ (1 / 2 + m) = x ^ (2 * m) * x ^ (1 / 2 - m) := by rw [← Real.rpow_add hx0]; congr 1; ring
  have p1' : ((x ^ (1 / 2 - m) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 p1.ne'
  rw [e, ofReal_mul, ofReal_mul]
  generalize ((x ^ (1 / 2 - m) : ℝ) : ℂ) = W at *
  by_cases h0 : m = 0
  · have hl : ((Real.log x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_neg hx0 hx1).ne
    simp only [h0, ite_true, mul_zero, Real.rpow_zero, ofReal_one, one_mul, ofReal_inv]
    field_simp
  · simp only [h0, ite_false, ofReal_one, one_mul]
    field_simp

/-- The coefficient of `Z`. -/
noncomputable def bz (m : ℝ) : ℂ := if m = 0 then 1 else -(1 / (2 * m))

omit T in
lemma bz_ne : bz m ≠ 0 := by
  unfold bz
  split_ifs with h
  · exact one_ne_zero
  · have : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 h
    exact neg_ne_zero.2 (one_div_ne_zero (mul_ne_zero two_ne_zero this))

lemma coeff_Z (hm : 0 ≤ m) : SingularCoeff m (fun x => Z x) (bz m) := by
  have hh := h_lim T
  obtain ⟨A, hA, hE⟩ := EE_size T.reg T.sol T.wr T.lin
  -- the scale
  set S : ℝ → ℝ := fun x => if m = 0 then (Real.log x)⁻¹ else x ^ (2 * m) with hS
  have small : Tendsto (fun x : ℝ => (S x : ℂ) * EE m Y Z x) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => A * (|S x| + |S x| * x ^ (1 / 2 - 2 * m))) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun x : ℝ => |S x| + |S x| * x ^ (1 / 2 - 2 * m)) (𝓝[>] 0) (𝓝 (0 + 0)) := by
        by_cases h0 : m = 0
        · have k : Tendsto (fun x => |S x|) (𝓝[>] 0) (𝓝 0) := by
            simp only [hS, h0, ite_true]
            have := (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero).abs
            rwa [abs_zero] at this
          refine k.add ?_
          have := k.mul (pow_lim (a := 1 / 2 - 2 * m) (by rw [h0]; norm_num))
          rwa [mul_zero] at this
        · have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm h0)
          refine Tendsto.add ?_ ?_
          · simp only [hS, h0, ite_false]
            have := (pow_lim (a := 2 * m) (by positivity)).abs
            rwa [abs_zero] at this
          · refine (pow_lim (a := 1 / 2) (by norm_num)).congr' ?_
            filter_upwards [self_mem_nhdsWithin] with x hx
            have hx0 : 0 < x := hx
            simp only [hS, h0, ite_false]
            rw [abs_of_pos (by positivity), ← Real.rpow_add hx0]; congr 1; ring
      simpa using this.const_mul A
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [Ioo_mem_nhdsGT (half_pos T.reg.pos)] with x hx
    have hx0 : 0 < x := hx.1
    have := hE (x : ℂ) (by simpa using hx0.le) (ofReal_ne_zero.2 hx0.ne') (by rw [norm_real, Real.norm_of_nonneg hx0.le]; exact hx.2.le)
    rw [norm_real x, Real.norm_of_nonneg hx0.le] at this
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    calc _ ≤ |S x| * (A * (1 + x ^ (1 / 2 - 2 * m))) := by gcongr
      _ = _ := by ring
  have h2 := hh.mul (small.const_add (bz m))
  rw [one_mul, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT T.reg.pos] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2.trans_le T.reg.le
  have hOm : (x : ℂ) ∈ Om := Rp_sub (by simpa [Rp] using hx0)
  have hn : ‖(x : ℂ)‖ < δ := by rw [norm_real, Real.norm_of_nonneg hx0.le]; exact hx.2
  have hYne := T.reg.ne hOm hn
  have hY := T.reg.eq x hOm hn
  rw [show (1 / 2 + m : ℂ) = ((1 / 2 + m : ℝ) : ℂ) by push_cast; ring, cpow_real hx0] at hY
  have p1 : 0 < x ^ (1 / 2 - m) := by positivity
  have p1' : ((x ^ (1 / 2 - m) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 p1.ne'
  have p2 : ((x ^ (2 * m) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have e : x ^ (1 / 2 + m) = x ^ (2 * m) * x ^ (1 / 2 - m) := by rw [← Real.rpow_add hx0]; congr 1; ring
  have hZ : Z x = Y x * (SS m x + EE m Y Z x) := by unfold EE; field_simp; ring
  rw [e, ofReal_mul] at hY
  rw [hZ, hY, ofReal_mul]
  generalize ((x ^ (1 / 2 - m) : ℝ) : ℂ) = W at *
  generalize EE m Y Z x = G at *
  by_cases h0 : m = 0
  · have hl : ((Real.log x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.log_neg hx0 hx1).ne
    simp only [hS, SS, bz, h0, ite_true, mul_zero, Real.rpow_zero, ofReal_one, one_mul, ofReal_inv]
    rw [← ofReal_log hx0.le]
    field_simp
  · have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
    have e2 : (x : ℂ) ^ (-2 * m : ℂ) = (((x ^ (2 * m) : ℝ)) : ℂ)⁻¹ := by
      rw [show (-2 * m : ℂ) = ((-(2 * m) : ℝ) : ℂ) by push_cast; ring, cpow_real hx0, Real.rpow_neg hx0.le, ofReal_inv]
    simp only [hS, SS, bz, h0, ite_false, ofReal_one, one_mul]
    rw [e2]
    generalize ((x ^ (2 * m) : ℝ) : ℂ) = V at *
    field_simp

end Separation.CornerZ
