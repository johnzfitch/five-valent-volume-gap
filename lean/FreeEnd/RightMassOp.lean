/-
The mass at the right end, part 1: the operator `ℒ' F = 2 F_{st} + W F` without the potential `V₀`, the bound of `V₀` for large `cosh s`, and
the square integrability of the images of test functions.
-/
import FreeEnd.PartsDefs
import HalfStrip.FamilyTest

namespace FreeEnd.RightMass

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The regular part of the potential. -/
noncomputable def W (lam c : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sinh p.1 * Real.sin p.2 / 2 * (lam * c ^ 2 + c ^ 4 * (Real.cosh p.1 * Real.cos p.2))

/-- The operator without `V₀`. -/
noncomputable def lop (lam c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 2 * mixed F p + W lam c p * F p

theorem stripL_eq_lop (m n lam c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stripL m n lam c F p = lop lam c F p + potential m n 0 0 p * F p := by
  simp only [stripL, lop, W, potential, mixed]; ring

theorem continuous_W (lam c : ℝ) : Continuous (W lam c) := by
  unfold W; fun_prop

theorem continuous_lop (lam c : ℝ) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) : Continuous (lop lam c F) :=
  ((mixed_continuous hF).const_mul 2 |>.add ((continuous_W lam c).mul hF.continuous))

/-- The constant of `V₀`. -/
noncomputable def cV (m n : ℝ) : ℝ := 2 * (|1 - 4 * m ^ 2| + |4 * n ^ 2 - 1|)

theorem cV_nonneg (m n : ℝ) : 0 ≤ cV m n := by unfold cV; positivity

theorem abs_V0 (m n : ℝ) {p : ℝ × ℝ} (h0 : 0 ≤ p.1) (h : 2 ≤ Real.cosh p.1) : |potential m n 0 0 p| ≤ cV m n / Real.cosh p.1 := by
  have key : ∀ X S s Y a b : ℝ, 2 ≤ X → 0 ≤ S → S ≤ X → |s| ≤ 1 → |Y| ≤ 1 →
      |S * s / 2 * (a / (X - Y) ^ 2 + b / (X + Y) ^ 2)| ≤ 2 * (|a| + |b|) / X := by
    intro X S s Y a b hX hS hSX hs hY
    obtain ⟨y1, y2⟩ := abs_le.1 hY
    have e : ∀ a Z : ℝ, X / 2 ≤ Z → |a / Z ^ 2| ≤ |a| * (4 / X ^ 2) := fun a Z hZ => by
      rw [abs_div, abs_of_nonneg (sq_nonneg Z), div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [inv_eq_one_div, div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    have e1 : |S * s / 2| ≤ X / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg hS, abs_two]
      nlinarith [abs_nonneg s]
    calc _ = |S * s / 2| * |a / (X - Y) ^ 2 + b / (X + Y) ^ 2| := abs_mul _ _
      _ ≤ X / 2 * (|a| * (4 / X ^ 2) + |b| * (4 / X ^ 2)) :=
          mul_le_mul e1 ((abs_add_le _ _).trans (add_le_add (e a _ (by linarith)) (e b _ (by linarith)))) (abs_nonneg _) (by linarith)
      _ = _ := by field_simp; ring
  have h1 := key (Real.cosh p.1) (Real.sinh p.1) (Real.sin p.2) (Real.cos p.2) (1 - 4 * m ^ 2) (4 * n ^ 2 - 1) h (Real.sinh_nonneg_iff.2 h0)
    (Real.sinh_lt_cosh _).le (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  refine le_trans (le_of_eq ?_) h1
  simp only [potential]; congr 1; ring

/-- A bounded measurable function with bounded support is square integrable on the strip. -/
theorem memLp_of_bdd {f : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict strip)) {S B : ℝ} (h0 : ∀ p ∈ strip, S < p.1 → f p = 0)
    (hB : ∀ p ∈ strip, p.1 ≤ S → |f p| ≤ B) : MemLp f 2 (volume.restrict strip) := by
  have hB' : MemLp ((box S Real.pi).indicator fun _ => |B|) 2 (volume.restrict strip) :=
    memLp_indicator_const 2 (measurableSet_box _ _).nullMeasurableSet _ (.inr ((Measure.restrict_apply_le _ _).trans_lt (volume_box_lt_top _ _)).ne)
  refine hB'.mono hf ?_
  filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
  rcases le_or_gt p.1 S with h | h
  · rw [indicator_of_mem (show p ∈ box S Real.pi from ⟨⟨hp.1, h⟩, hp.2.1, hp.2.2.le⟩), Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    exact (hB p hp h).trans (le_abs_self B)
  · rw [h0 p hp h, norm_zero]; exact norm_nonneg _

theorem mixed_zero {F : ℝ × ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S) (h : ∀ p ∈ strip, S < p.1 → F p = 0) {p : ℝ × ℝ} (hp : p ∈ strip) (hp1 : S < p.1) :
    mixed F p = 0 := by
  have h3 : (fun s => deriv (fun t => F (s, t)) p.2) =ᶠ[𝓝 p.1] fun _ => 0 := by
    filter_upwards [lt_mem_nhds hp1] with s hs'
    have h4 : (fun t => F (s, t)) =ᶠ[𝓝 p.2] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hp.2.1 hp.2.2] with t ht
      exact h (s, t) ⟨hS.trans_lt hs', ht⟩ hs'
    rw [h4.deriv_eq, deriv_const]
  unfold mixed
  rw [h3.deriv_eq, deriv_const]

/-- A continuous function with bounded support is square integrable on the strip. -/
theorem memLp_of_cont {f : ℝ × ℝ → ℝ} (hf : Continuous f) {S : ℝ} (h0 : ∀ p ∈ strip, S < p.1 → f p = 0) : MemLp f 2 (volume.restrict strip) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc 0 S ×ˢ Icc 0 Real.pi) hf.continuousOn
  exact memLp_of_bdd hf.aestronglyMeasurable h0 fun p hp h => hB p ⟨⟨le_of_lt hp.1, h⟩, hp.2.1.le, hp.2.2.le⟩

section Core

variable {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F)
include hF

theorem core_two : ContDiff ℝ 2 F := by exact_mod_cast contDiff_infty.1 hF.1 2

theorem core_supp : ∃ S, 0 < S ∧ ∀ p ∈ strip, S < p.1 → F p = 0 := by
  obtain ⟨s₀, h⟩ := hF.2.1
  exact ⟨max s₀ 1, lt_max_of_lt_right one_pos, fun p hp h1 => h p (strip_subset_closedStrip hp) ((le_max_left _ _).trans h1.le)⟩

theorem core_memLp : MemLp F 2 (volume.restrict strip) :=
  let ⟨_, _, h⟩ := core_supp hF
  memLp_of_cont hF.1.continuous h

theorem lop_memLp (lam c : ℝ) : MemLp (lop lam c F) 2 (volume.restrict strip) := by
  obtain ⟨S, hS, h⟩ := core_supp hF
  refine memLp_of_cont (S := S) (continuous_lop lam c (core_two hF)) fun p hp h1 => ?_
  rw [lop, mixed_zero hS.le h hp h1, h p hp h1]; ring

theorem stripL_memLp (m n lam c : ℝ) : MemLp (stripL m n lam c F) 2 (volume.restrict strip) := by
  have h1 : stripL m n lam c F = fun p => lop lam c F p + potential m n 0 0 p * F p := funext (stripL_eq_lop m n lam c F)
  rw [h1]
  refine (lop_memLp hF lam c).add ?_
  obtain ⟨S, hS, h⟩ := core_supp hF
  obtain ⟨r, hr, h3⟩ := hF.2.2.1
  set K := (Icc 0 S ×ˢ Icc 0 Real.pi) ∩ ({p | r ≤ dist p (0, 0)} ∩ {p | r ≤ dist p (0, Real.pi)}) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))
  have hc : ContinuousOn (potential m n 0 0) K := by
    intro p hp
    obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5, a6⟩ := hp
    have hY1 := Real.cos_le_one p.2
    have hY2 := Real.neg_one_le_cos p.2
    have hX := Real.one_le_cosh p.1
    have b1 : Real.cosh p.1 - Real.cos p.2 ≠ 0 := fun h0 => by
      have e1 : p.1 = 0 := by
        by_contra hne; have := Real.one_lt_cosh.2 hne; linarith
      have e2 : p.2 = 0 := by
        have : Real.cos p.2 = Real.cos 0 := by rw [Real.cos_zero]; linarith
        exact Real.injOn_cos ⟨a3, a4⟩ ⟨le_rfl, Real.pi_pos.le⟩ this
      have : dist p (0, 0) = 0 := by rw [dist_eq_zero]; exact Prod.ext e1 e2
      simp only [mem_ofPred_eq] at a5; linarith
    have b2 : Real.cosh p.1 + Real.cos p.2 ≠ 0 := fun h0 => by
      have e1 : p.1 = 0 := by
        by_contra hne; have := Real.one_lt_cosh.2 hne; linarith
      have e2 : p.2 = Real.pi := by
        have : Real.cos p.2 = Real.cos Real.pi := by rw [Real.cos_pi]; linarith
        exact Real.injOn_cos ⟨a3, a4⟩ ⟨Real.pi_pos.le, le_rfl⟩ this
      have : dist p (0, Real.pi) = 0 := by rw [dist_eq_zero]; exact Prod.ext e1 e2
      simp only [mem_ofPred_eq] at a6; linarith
    refine ContinuousAt.continuousWithinAt ?_
    unfold potential
    have c1 : ContinuousAt (fun p : ℝ × ℝ => Real.cosh p.1) p := by fun_prop
    have c2 : ContinuousAt (fun p : ℝ × ℝ => Real.cos p.2) p := by fun_prop
    exact (by fun_prop : ContinuousAt (fun p : ℝ × ℝ => Real.sinh p.1 * Real.sin p.2 / 2) p).mul
      ((ContinuousAt.add (by fun_prop) (continuousAt_const.div ((c1.sub c2).pow 2) (pow_ne_zero 2 b1))).add
        (continuousAt_const.div ((c1.add c2).pow 2) (pow_ne_zero 2 b2)))
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hc.mul hF.1.continuous.continuousOn)
  refine memLp_of_bdd (S := S) (B := max B 0) ?_ (fun p hp h1 => by rw [h p hp h1, mul_zero]) fun p hp h1 => ?_
  · have hV : ContinuousOn (potential m n 0 0) strip := fun p hp => (Op.potential_continuousAt _ _ _ _ hp).continuousWithinAt
    exact (hV.mul hF.1.continuous.continuousOn).aestronglyMeasurable measurableSet_strip
  · by_cases hk : p ∈ K
    · exact (hB p hk).trans (le_max_left _ _)
    · have : F p = 0 := by
        refine h3 p (strip_subset_closedStrip hp) ?_
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        exact hk ⟨⟨⟨le_of_lt hp.1, h1⟩, hp.2.1.le, hp.2.2.le⟩, hcon⟩
      rw [this, mul_zero, abs_zero]; exact le_max_right _ _

end Core

end FreeEnd.RightMass
