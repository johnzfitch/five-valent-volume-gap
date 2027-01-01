/-
The forward half of "Completeness of Separation", the corners: the size of the quotient of the second solution by the regular one.
-/
import Separation.CornerReg

namespace Separation.CornerZ

open Complex Filter Topology Set Metric PhaseRule PhaseRule.LinearTest

variable {m δ L : ℝ} {q Y Z h : ℂ → ℂ}

/-- The leading term of `Z / Y`. -/
noncomputable def SS (m : ℝ) (w : ℂ) : ℂ := if m = 0 then log w else -(w ^ (-2 * m : ℂ)) / (2 * m)

lemma SS_deriv {w : ℂ} (hw : w ∈ slitPlane) : HasDerivAt (SS m) (w ^ (-1 - 2 * m : ℂ)) w := by
  have h0 := slitPlane_ne_zero hw
  by_cases hm : m = 0
  · subst hm
    have : SS 0 = log := funext fun w => by simp [SS]
    rw [this]
    refine (hasDerivAt_log hw).congr_deriv ?_
    rw [ofReal_zero, mul_zero, sub_zero, cpow_neg_one]
  · have hm' : (m : ℂ) ≠ 0 := ofReal_ne_zero.2 hm
    have e : SS m = fun w => -(w ^ (-2 * m : ℂ)) / (2 * m : ℂ) := funext fun w => by unfold SS; rw [ite_eq_right hm]
    rw [e]
    refine (((hasDerivAt_id' w).cpow_const (c := (-2 * m : ℂ)) hw).fun_neg.div_const (2 * m : ℂ)).congr_deriv ?_
    rw [show (-2 * m - 1 : ℂ) = -1 - 2 * m by ring]
    field_simp

/-- The quotient without its leading term. -/
noncomputable def EE (m : ℝ) (Y Z : ℂ → ℂ) (w : ℂ) : ℂ := Z w / Y w - SS m w

lemma EE_deriv (hY : IsReg m q Y h δ) (hZ : Sol Om q Z) (hW : ∀ w ∈ Om, wr Y Z w = 1) {w : ℂ} (hw : w ∈ Om) (h1 : ‖w‖ < δ) :
    HasDerivAt (EE m Y Z) (w ^ (-1 - 2 * m : ℂ) * ((h w ^ 2)⁻¹ - 1)) w := by
  have hs := slit_of_Om hw
  have h0 := slitPlane_ne_zero hs
  refine ((hasDerivAt_quot hZ hY.sol hw (hY.ne hw h1)).fun_sub (SS_deriv hs)).congr_deriv ?_
  have e : (w ^ (1 / 2 + m : ℂ)) ^ 2 = (w ^ (-1 - 2 * m : ℂ))⁻¹ := by
    rw [pow_two, ← cpow_add _ _ h0, ← cpow_neg]; congr 1; ring
  rw [hW w hw, hY.eq w hw h1, mul_pow, e]
  have : w ^ (-1 - 2 * m : ℂ) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; tauto
  field_simp

lemma EE_bound (hY : IsReg m q Y h δ) (hL : ∀ w : ℂ, ‖w‖ < δ → ‖h w - 1‖ ≤ L * ‖w‖) {w : ℂ} (h0 : w ≠ 0) (h1 : ‖w‖ < δ) :
    ‖w ^ (-1 - 2 * m : ℂ) * ((h w ^ 2)⁻¹ - 1)‖ ≤ 10 * L * ‖w‖ ^ (-(2 * m)) := by
  have hr := norm_pos_iff.2 h0
  have a1 := hY.near w h1
  have a2 : 1 / 2 ≤ ‖h w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - h w)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
  have a3 : ‖1 + h w‖ ≤ 5 / 2 := by
    have := norm_add_le (2 : ℂ) (h w - 1)
    rw [show (2 : ℂ) + (h w - 1) = 1 + h w by ring] at this
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have hh : h w ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : (h w ^ 2)⁻¹ - 1 = -((h w - 1) * (1 + h w) * (h w ^ 2)⁻¹) := by field_simp; ring
  have a4 : ‖(h w ^ 2)⁻¹‖ ≤ 4 := by
    rw [norm_inv, norm_pow]
    exact (inv_le_comm₀ (by norm_num) (pow_pos (by linarith) 2)).1 (by nlinarith)
  have hL0 := hL w h1
  have hL1 : 0 ≤ L * ‖w‖ := (norm_nonneg _).trans hL0
  rw [e, norm_mul, norm_neg, norm_mul, norm_mul, show (-1 - 2 * m : ℂ) = ((-1 - 2 * m : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  have e2 : ‖w‖ ^ (-(2 * m)) = ‖w‖ ^ (-1 - 2 * m) * ‖w‖ := by
    rw [show -(2 * m) = (-1 - 2 * m) + 1 by ring, Real.rpow_add_one hr.ne']
  rw [e2]
  have hp : 0 ≤ ‖w‖ ^ (-1 - 2 * m) := by positivity
  calc ‖w‖ ^ (-1 - 2 * m) * (‖h w - 1‖ * ‖1 + h w‖ * ‖(h w ^ 2)⁻¹‖) ≤ ‖w‖ ^ (-1 - 2 * m) * (L * ‖w‖ * (5 / 2) * 4) := by gcongr
    _ = _ := by ring

/-- **The size of the rest.** -/
theorem EE_size (hY : IsReg m q Y h δ) (hZ : Sol Om q Z) (hW : ∀ w ∈ Om, wr Y Z w = 1) (hL : ∀ w : ℂ, ‖w‖ < δ → ‖h w - 1‖ ≤ L * ‖w‖) :
    ∃ A, 0 ≤ A ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ / 2 → ‖EE m Y Z w‖ ≤ A * (1 + ‖w‖ ^ (1 / 2 - 2 * m)) := by
  have hδ := hY.pos
  have hδ1 := hY.le
  obtain ⟨r₁, hr1⟩ : ∃ r₁, r₁ = δ / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r₁ := by rw [hr1]; positivity
  have hL0 : 0 ≤ L := by
    have := (norm_nonneg _).trans (hL (r₁ : ℂ) (by rw [norm_real, Real.norm_of_nonneg hr0.le]; linarith))
    rw [norm_real, Real.norm_of_nonneg hr0.le] at this
    exact nonneg_of_mul_nonneg_left this hr0
  have hK : IsCompact (sphere (0 : ℂ) r₁ ∩ {w | 0 ≤ w.re}) := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const continuous_re)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := EE m Y Z) fun w hw => by
    have h1 : ‖w‖ = r₁ := by simpa using hw.1
    have h2 : w ∈ Om := half_mem hw.2 (fun h => by rw [h, norm_zero] at h1; linarith) (by linarith)
    exact (EE_deriv hY hZ hW h2 (by linarith)).continuousAt.continuousWithinAt
  refine ⟨|B| + 20 * L, by positivity, fun w b1 b2 b3 => ?_⟩
  have hr := norm_pos_iff.2 b2
  have hr' : ‖w‖ ≤ r₁ := by rw [hr1]; exact b3
  set r := ‖w‖ with hrdef
  set e : ℂ := w / r with he
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have hen : ‖e‖ = 1 := by rw [he, norm_div, norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  have hew : (r : ℂ) * e = w := by rw [he]; field_simp
  have her : 0 ≤ e.re := by rw [he, div_ofReal_re]; positivity
  have hnorm : ∀ x : ℝ, 0 < x → ‖(x : ℂ) * e‖ = x := fun x hx => by rw [norm_mul, hen, mul_one, norm_real, Real.norm_of_nonneg hx.le]
  have hre : ∀ x : ℝ, 0 < x → 0 ≤ ((x : ℂ) * e).re := fun x hx => by rw [re_ofReal_mul]; positivity
  have hne : ∀ x : ℝ, 0 < x → (x : ℂ) * e ≠ 0 := fun x hx => norm_pos_iff.1 (by rw [hnorm x hx]; exact hx)
  have hd : ∀ x ∈ Icc r r₁, HasDerivAt (fun x : ℝ => EE m Y Z (x * e)) ((x * e) ^ (-1 - 2 * m : ℂ) * ((h (x * e) ^ 2)⁻¹ - 1) * e) x := fun x hx => by
    have hx0 : 0 < x := hr.trans_le hx.1
    have h2 := hnorm x hx0
    have h3 : HasDerivAt (fun x : ℝ => (x * e : ℂ)) e x := by simpa using (ofRealCLM.hasDerivAt (x := x)).mul_const e
    exact (EE_deriv hY hZ hW (half_mem (hre x hx0) (hne x hx0) (by rw [h2]; linarith [hx.2])) (by rw [h2]; linarith [hx.2])).comp x h3
  set κ : ℝ := 1 + r ^ (1 / 2 - 2 * m) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hb : ∀ x ∈ Icc r r₁, ‖(x * e) ^ (-1 - 2 * m : ℂ) * ((h (x * e) ^ 2)⁻¹ - 1) * e‖ ≤ 10 * L * κ * (1 / √x) := fun x hx => by
    have hx0 : 0 < x := hr.trans_le hx.1
    have h2 := EE_bound hY hL (hne x hx0) (by rw [hnorm x hx0]; linarith [hx.2])
    rw [hnorm x hx0] at h2
    rw [norm_mul, hen, mul_one]
    refine h2.trans ?_
    rw [mul_assoc (10 * L)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e1 : x ^ (-(2 * m)) = x ^ (1 / 2 - 2 * m) * (1 / √x) := by
      rw [Real.sqrt_eq_rpow, one_div (x ^ (1 / 2 : ℝ)), ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]; congr 1; ring
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rcases le_total 0 (1 / 2 - 2 * m) with h3 | h3
    · have := Real.rpow_le_one hx0.le (by linarith [hx.2] : x ≤ 1) h3
      have h4 : 0 ≤ r ^ (1 / 2 - 2 * m) := by positivity
      linarith
    · have := Real.rpow_le_rpow_of_nonpos hr hx.1 h3
      linarith
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun x : ℝ => EE m Y Z (x * e) - EE m Y Z (r * e)) (a := r) (b := r₁)
    (f' := fun x => (x * e) ^ (-1 - 2 * m : ℂ) * ((h (x * e) ^ 2)⁻¹ - 1) * e) (B := fun x => 10 * L * κ * (2 * √x - 2 * √r)) (B' := fun x => 10 * L * κ * (1 / √x))
    (fun x hx => ((hd x hx).continuousAt.sub continuousAt_const).continuousWithinAt) (fun x hx => ((hd x ⟨hx.1, hx.2.le⟩).sub_const _).hasDerivWithinAt)
    (by simp) (by fun_prop) (fun x hx => ?_) (fun x hx => hb x ⟨hx.1, hx.2.le⟩) (right_mem_Icc.2 hr')
  rotate_left
  · have h5 := ((((Real.hasDerivAt_sqrt (hr.trans_le hx.1).ne').const_mul 2).sub_const (2 * √r)).const_mul (10 * L * κ))
    exact (h5.congr_deriv (by field_simp)).hasDerivWithinAt
  · have h5 : ‖EE m Y Z (r₁ * e)‖ ≤ |B| := (hB _ ⟨by rw [mem_sphere_zero_iff_norm, hnorm _ hr0], hre _ hr0⟩).trans (le_abs_self B)
    have h6 : √r₁ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have h7 := norm_sub_norm_le (EE m Y Z w) (EE m Y Z (r₁ * e))
    rw [norm_sub_rev] at h7
    rw [hew] at key
    have h8 : 10 * L * κ * (2 * √r₁ - 2 * √r) ≤ 10 * L * κ * 2 := mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg r]) (by positivity)
    have h9 : 0 ≤ r ^ (1 / 2 - 2 * m) := by positivity
    have h10 : |B| ≤ |B| * κ := le_mul_of_one_le_right (abs_nonneg B) (by rw [hκ]; linarith)
    calc ‖EE m Y Z w‖ ≤ |B| + 10 * L * κ * 2 := by linarith
      _ ≤ |B| * κ + 10 * L * κ * 2 := by linarith
      _ = _ := by ring

end Separation.CornerZ
