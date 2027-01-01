/-
The displacement `s ↦ s + η χ(s)` with `χ = 0` for `s ≤ 1` and `χ = 1` for `s ≥ 2`: it maps test functions to test functions.
-/
import HalfStrip.Defs

namespace Separation.Shift

open Set Filter Topology HalfStrip
open scoped ContDiff

/-- The profile of the displacement. -/
noncomputable def chi (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

lemma chi_smooth : ContDiff ℝ ∞ chi := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
lemma chi_zero {s : ℝ} (h : s ≤ 1) : chi s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
lemma chi_one {s : ℝ} (h : 2 ≤ s) : chi s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma chi_nonneg (s : ℝ) : 0 ≤ chi s := Real.smoothTransition.nonneg _
lemma chi_le (s : ℝ) : chi s ≤ 1 := Real.smoothTransition.le_one _
lemma chi_diff (s : ℝ) : HasDerivAt chi (deriv chi s) s := (chi_smooth.differentiable (by simp) s).hasDerivAt
lemma chi'_cont : Continuous (deriv chi) := chi_smooth.continuous_deriv (by simp)

lemma chi'_out {s : ℝ} (h : s < 1 ∨ 2 < s) : deriv chi s = 0 := by
  rcases h with h | h
  · have : chi =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [Iio_mem_nhds h] with x hx using chi_zero (le_of_lt hx)
    rw [this.deriv_eq]; simp
  · have : chi =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [Ioi_mem_nhds h] with x hx using chi_one (le_of_lt hx)
    rw [this.deriv_eq]; simp

lemma exists_bound : ∃ K, 0 < K ∧ ∀ s, |deriv chi s| ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (1 : ℝ) 2) chi'_cont.continuousOn
  refine ⟨max K 1, by positivity, fun s => ?_⟩
  by_cases h : s ∈ Icc (1 : ℝ) 2
  · exact (hK s h).trans (le_max_left _ _)
  · rw [chi'_out (by rw [mem_Icc, not_and_or, not_le, not_le] at h; exact h)]; simp

/-- The bound of the derivative of the profile. -/
noncomputable def kk : ℝ := exists_bound.choose
lemma kk_pos : 0 < kk := exists_bound.choose_spec.1
lemma chi'_le (s : ℝ) : |deriv chi s| ≤ kk := exists_bound.choose_spec.2 s

/-- The displacement. -/
noncomputable def ph (η s : ℝ) : ℝ := s + η * chi s

lemma ph_smooth (η : ℝ) : ContDiff ℝ ∞ (ph η) := contDiff_id.add (contDiff_const.mul chi_smooth)
lemma ph_deriv (η s : ℝ) : HasDerivAt (ph η) (1 + η * deriv chi s) s := (hasDerivAt_id s).add ((chi_diff s).const_mul η)
lemma ph_low {η s : ℝ} (h : s ≤ 1) : ph η s = s := by rw [ph, chi_zero h, mul_zero, add_zero]
lemma ph_near (η s : ℝ) : |ph η s - s| ≤ |η| := by
  rw [ph, add_sub_cancel_left, abs_mul, abs_of_nonneg (chi_nonneg s)]
  exact mul_le_of_le_one_right (abs_nonneg _) (chi_le s)

/-- The displacements that we use. -/
def Small (η : ℝ) : Prop := |η| * kk ≤ 1 / 2 ∧ |η| ≤ 1 / 2

lemma small_ev : ∀ᶠ η in 𝓝 0, Small η := by
  have h1 : Tendsto (fun η : ℝ => |η| * kk) (𝓝 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => |η| * kk := by fun_prop
    simpa using this.tendsto 0
  have h2 : Tendsto (fun η : ℝ => |η|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs (G := ℝ)).tendsto 0
  exact (h1.eventually_le_const (by norm_num)).and (h2.eventually_le_const (by norm_num))

variable {η : ℝ} (hη : Small η)
include hη

lemma ph'_mem (s : ℝ) : 1 / 2 ≤ 1 + η * deriv chi s ∧ 1 + η * deriv chi s ≤ 2 := by
  have h1 : |η * deriv chi s| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (chi'_le s) (abs_nonneg _)).trans hη.1
  rw [abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

lemma ph_mono : StrictMono (ph η) := strictMono_of_deriv_pos fun s => by
  rw [(ph_deriv η s).deriv]; linarith [(ph'_mem hη s).1]

omit hη in
lemma ph_surj (η : ℝ) : Function.Surjective (ph η) := by
  refine (ph_smooth η).continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono (f := fun s => s - |η|) (fun s => ?_) (tendsto_atTop_add_const_right _ _ tendsto_id)
    linarith [(abs_le.1 (ph_near η s)).1]
  · refine tendsto_atBot_mono (f := fun s => s + |η|) (fun s => ?_) (tendsto_atBot_add_const_right _ _ tendsto_id)
    linarith [(abs_le.1 (ph_near η s)).2]

/-- The displacement as a homeomorphism of the line. -/
noncomputable def hom : ℝ ≃ₜ ℝ := ((ph_mono hη).orderIsoOfSurjective _ (ph_surj η)).toHomeomorph

lemma hom_apply (s : ℝ) : hom hη s = ph η s := rfl

lemma hom_smooth : ContDiff ℝ ∞ (hom hη).symm :=
  (hom hη).contDiff_symm_deriv (f' := fun s => 1 + η * deriv chi s) (fun s => by linarith [(ph'_mem hη s).1]) (fun s => ph_deriv η s) (ph_smooth η)

omit hη in
/-- The functions of `s` that keep the test functions. -/
structure Keep (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  low : ∀ s ≤ 1, g s = s
  far : ∀ s, s - 1 ≤ g s
  nonneg : ∀ s, 0 ≤ s → 0 ≤ g s

lemma keep_ph : Keep (ph η) := by
  refine ⟨ph_smooth η, fun s h => ph_low h, fun s => ?_, fun s hs => ?_⟩
  · linarith [(abs_le.1 (ph_near η s)).1, hη.2]
  · have := (ph_mono hη).monotone hs
    rwa [ph_low (by norm_num)] at this

lemma keep_symm : Keep (hom hη).symm := by
  have inv : ∀ s, ph η ((hom hη).symm s) = s := fun s => (hom hη).apply_symm_apply s
  have low : ∀ s ≤ 1, (hom hη).symm s = s := fun s h => (ph_mono hη).injective (by rw [inv, ph_low h])
  refine ⟨hom_smooth hη, low, fun s => ?_, fun s hs => ?_⟩
  · have := (abs_le.1 (ph_near η ((hom hη).symm s))).2
    rw [inv] at this; linarith [hη.2]
  · refine (ph_mono hη).le_iff_le.1 ?_
    rwa [inv, ph_low (by norm_num)]

omit hη in
/-- A test function stays a test function. -/
theorem Keep.core {g : ℝ → ℝ} (hg : Keep g) {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F) : IsCore closed fun p => F (g p.1, p.2) := by
  obtain ⟨h1, ⟨s₀, h2⟩, ⟨r, hr, h3⟩, h4, h5, h6⟩ := hF
  have mem : ∀ p ∈ closedStrip, (g p.1, p.2) ∈ closedStrip := fun p hp => ⟨hg.nonneg _ hp.1, hp.2⟩
  refine ⟨h1.comp ((hg.smooth.comp contDiff_fst).prodMk contDiff_snd), ⟨s₀ + 1, fun p hp hs => h2 _ (mem p hp) (by show s₀ ≤ g p.1; linarith [hg.far p.1])⟩,
    ⟨min r 1, by positivity, fun p hp hd => ?_⟩, fun t ht => ?_, fun s hs => h5 _ (hg.nonneg s hs), fun hc s hs => h6 hc _ (hg.nonneg s hs)⟩
  · have hp1 : p.1 ≤ 1 := by
      have : dist p.1 0 < 1 := by
        rcases hd with hd | hd <;> exact (le_max_left _ _).trans_lt (hd.trans_le (min_le_right _ _))
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans this.le
    show F (g p.1, p.2) = 0
    rw [hg.low _ hp1]
    exact h3 p hp (hd.imp (fun h => h.trans_le (min_le_left _ _)) fun h => h.trans_le (min_le_left _ _))
  · show F (g 0, t) = 0
    rw [hg.low 0 (by norm_num)]; exact h4 t ht

omit hη in
/-- The mixed derivative of the moved function. -/
theorem mixed {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (η s t : ℝ) : deriv (fun s => deriv (fun t => F (ph η s, t)) t) s =
    (1 + η * deriv chi s) * deriv (fun s => deriv (fun t => F (s, t)) t) (ph η s) := by
  have h1 : ContDiff ℝ 1 fun s => deriv (fun t => F (s, t)) t := by
    have e : (fun s => deriv (fun t => F (s, t)) t) = fun s => fderiv ℝ F (s, t) (0, 1) := funext fun s => by
      have h2 : HasDerivAt (fun t : ℝ => (s, t)) ((0 : ℝ), (1 : ℝ)) t := (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
      exact ((hF.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t h2).deriv
    rw [e]
    exact ((hF.fderiv_right (m := 1) (by norm_cast)).comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
  have h2 := (h1.differentiable (by norm_num) (ph η s)).hasDerivAt
  have h3 : HasDerivAt (fun s => deriv (fun t => F (ph η s, t)) t) (deriv (fun s => deriv (fun t => F (s, t)) t) (ph η s) * (1 + η * deriv chi s)) s := h2.comp s (ph_deriv η s)
  rw [h3.deriv, mul_comm]

end Separation.Shift
