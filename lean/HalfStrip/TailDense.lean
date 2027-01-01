/-
The products `α(s) β(t)` of smooth functions with compact support span a dense subspace of `H`, with a version for the constraint
`∫ h dt = 0`.
-/
import HalfStrip.TailBasic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff

/-- A smooth function with compact support in `U`. -/
def IsBump (U : Set ℝ) (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U

theorem IsBump.zero {U : Set ℝ} {f : ℝ → ℝ} (hf : IsBump U f) {x : ℝ} (hx : x ∉ U) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hf.2.2 h)

theorem IsBump.memLp {U V : Set ℝ} {f g : ℝ → ℝ} (hf : IsBump U f) (hg : IsBump V g) : MemLp (fun p : ℝ × ℝ => f p.1 * g p.2) 2 mu := by
  have hc : Continuous fun p : ℝ × ℝ => f p.1 * g p.2 :=
    (hf.1.continuous.comp continuous_fst).mul (hg.1.continuous.comp continuous_snd)
  refine (hc.memLp_of_hasCompactSupport (μ := volume) ?_).restrict _
  refine HasCompactSupport.of_support_subset_isCompact (hf.2.1.isCompact.prod hg.2.1.isCompact) fun p hp => ?_
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩

theorem box_le_mu (S : ℝ) {T : ℝ} (hT : T ≤ Real.pi) : volume.restrict (box S T) ≤ mu :=
  (Measure.restrict_mono (box_mono le_rfl hT) le_rfl).trans (restrict_box_le S)

theorem integrableOn_box (u : H) (S : ℝ) : IntegrableOn u (box S Real.pi) :=
  ((Lp.memLp u).mono_measure (box_le_mu S le_rfl)).integrable one_le_two

theorem dprim_iter {u : ℝ × ℝ → ℝ} {S T : ℝ} (hu : IntegrableOn u (box S T)) :
    dprim u (S, T) = ∫ x in Ioc 0 S, ∫ y in Ioc 0 T, u (x, y) := by
  unfold dprim box; exact setIntegral_prod _ hu

theorem dprim_iter' {u : ℝ × ℝ → ℝ} {S T : ℝ} (hu : IntegrableOn u (box S T)) :
    dprim u (S, T) = ∫ y in Ioc 0 T, ∫ x in Ioc 0 S, u (x, y) := by
  rw [dprim_iter hu]
  refine integral_integral_swap (f := fun x y => u (x, y)) ?_
  rw [Measure.prod_restrict]; exact hu

theorem fib_ae {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂mu, P p) : ∀ᵐ p ∂mu, ∀ᵐ y ∂nu, P (p.1, y) := by
  rw [mu_eq] at h ⊢
  exact Measure.quasiMeasurePreserving_fst.ae (p := fun x => ∀ᵐ y ∂nu, P (x, y)) (Measure.ae_ae_of_ae_prod h)

theorem ae_zero_of_bump {a b : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b))
    (h : ∀ g, IsBump (Ioo a b) g → ∫ x in Ioo a b, g x * f x = 0) : ∀ᵐ x, x ∈ Ioo a b → f x = 0 := by
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrableOn fun g h1 h2 h3 => ?_
  rw [← h g ⟨h1, h2, h3⟩]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  rw [IsBump.zero ⟨h1, h2, h3⟩ hx, zero_smul]

/-- A vector that is orthogonal to all products vanishes. -/
theorem ae_zero_of_orth {a S : ℝ} (ha : 0 ≤ a) (hS : a ≤ S) {y : H}
    (h : ∀ α β, IsBump (Ioo a S) α → IsBump (Ioo 0 Real.pi) β → ∫ p, α p.1 * β p.2 * y p ∂mu = 0) :
    ∀ᵐ p ∂mu, p.1 ∈ Ioo a S → y p = 0 := by
  have hpi := Real.pi_pos
  have hr : volume.restrict (Ioo a S ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) = (volume.restrict (Ioo a S)).prod nu :=
    (Measure.prod_restrict _ _).symm
  have hle : volume.restrict (Ioo a S ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ≤ volume.restrict (box S Real.pi) :=
    Measure.restrict_mono (Set.prod_mono (fun x (hx : x ∈ Ioo a S) => (⟨ha.trans_lt hx.1, hx.2.le⟩ : x ∈ Ioc 0 S)) Ioo_subset_Ioc_self) le_rfl
  have hy : Integrable y ((volume.restrict (Ioo a S)).prod nu) := by
    rw [← hr]; exact (show Integrable y (volume.restrict (box S Real.pi)) from integrableOn_box y S).mono_measure hle
  -- the integrals over `t` up to `T` vanish
  have key : ∀ T ∈ Icc 0 Real.pi, ∀ᵐ x, x ∈ Ioo a S → ∫ t in Ioo 0 T, y (x, t) = 0 := by
    intro T hT
    have hyT : Integrable y ((volume.restrict (Ioo a S)).prod (volume.restrict (Ioo 0 T))) :=
      hy.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hT.2) le_rfl))
    refine ae_zero_of_bump hyT.integral_prod_left fun α hα => ?_
    obtain ⟨M, hM⟩ := hα.1.continuous.bounded_above_of_compact_support hα.2.1
    have hαy : Integrable (fun p : ℝ × ℝ => α p.1 * y p) ((volume.restrict (Ioo a S)).prod nu) :=
      hy.bdd_mul (c := M) (hα.1.continuous.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => hM _)
    have hφ : ∀ᵐ t, t ∈ Ioo 0 Real.pi → ∫ x in Ioo a S, α x * y (x, t) = 0 := by
      refine ae_zero_of_bump hαy.integral_prod_right fun β hβ => ?_
      obtain ⟨M', hM'⟩ := hβ.1.continuous.bounded_above_of_compact_support hβ.2.1
      have hi : Integrable (fun p : ℝ × ℝ => β p.2 * (α p.1 * y p)) ((volume.restrict (Ioo a S)).prod nu) :=
        hαy.bdd_mul (c := M') (hβ.1.continuous.comp continuous_snd).aestronglyMeasurable (.of_forall fun p => hM' _)
      have h1 := h α β hα hβ
      simp_rw [← integral_const_mul]
      rw [← integral_prod_symm _ hi, ← hr]
      refine Eq.trans ?_ h1
      have : (Ioo a S ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ strip := Set.prod_mono (fun x hx => ha.trans_lt hx.1) le_rfl
      rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_strip this fun p hp => ?_]
      · exact integral_congr_ae (.of_forall fun p => by simp only; ring)
      · have : p.1 ∉ Ioo a S := fun h' => hp.2 ⟨h', hp.1.2⟩
        simp [hα.zero this]
    have hαyT : Integrable (fun p : ℝ × ℝ => α p.1 * y p) ((volume.restrict (Ioo a S)).prod (volume.restrict (Ioo 0 T))) :=
      hαy.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioo_subset_Ioo_right hT.2) le_rfl))
    simp_rw [← integral_const_mul]
    rw [integral_integral_swap (f := fun x t => α x * y (x, t)) hαyT]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hφ, ae_restrict_mem measurableSet_Ioo] with t h1 h2
    exact h1 (Ioo_subset_Ioo_right hT.2 h2)
  have hz : IntegrableOn ((Ioo a S ×ˢ univ).indicator y) (box S Real.pi) :=
    (integrableOn_box y S).indicator (measurableSet_Ioo.prod .univ)
  have h0 := ae_eq_zero_of_dprim (ha.trans hS) hpi.le hz fun s hs T hT => by
    rw [dprim_iter (hz.mono_set (box_mono hs.2 hT.2))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae (key T hT)] with x hx
    by_cases h' : x ∈ Ioo a S
    · rw [integral_Ioc_eq_integral_Ioo]
      refine Eq.trans ?_ (hx h')
      exact integral_congr_ae (.of_forall fun t => indicator_of_mem (show (x, t) ∈ Ioo a S ×ˢ univ from ⟨h', trivial⟩) _)
    · refine integral_eq_zero_of_ae (.of_forall fun t => indicator_of_notMem (fun h'' => h' h''.1) _)
  have h1 := (ae_restrict_iff' (measurableSet_box _ _)).1 h0
  filter_upwards [ae_restrict_of_ae h1, ae_mem_strip] with p hp hs h'
  have := hp ⟨⟨hs.1, h'.2.le⟩, hs.2.1, hs.2.2.le⟩
  rwa [indicator_of_mem (show p ∈ Ioo a S ×ˢ univ from ⟨h', trivial⟩)] at this

/-- The products are dense among the functions that vanish outside `a < s < S`. -/
theorem dense_prod {a S : ℝ} (ha : 0 ≤ a) (hS : a ≤ S) {N : Submodule ℝ H} (hN : IsClosed (N : Set H))
    (hP : ∀ α β, IsBump (Ioo a S) α → IsBump (Ioo 0 Real.pi) β → ∀ w : H, w =ᵐ[mu] (fun p => α p.1 * β p.2) → w ∈ N) {h : H}
    (h0 : ∀ᵐ p ∂mu, p.1 ∉ Ioo a S → h p = 0) : h ∈ N := by
  have : CompleteSpace N := hN.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal N, Submodule.mem_orthogonal]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy
  have h1 := ae_zero_of_orth ha hS (y := y) fun α β hα hβ => by
    have h2 := hy _ (hP α β hα hβ ((hα.memLp hβ).toLp _) (hα.memLp hβ).coeFn_toLp)
    rw [inner_eq] at h2
    rw [← h2]
    exact integral_congr_ae ((hα.memLp hβ).coeFn_toLp.mono fun p hp => by simp only [hp])
  rw [inner_eq]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h0, h1] with p h2 h3
  by_cases h' : p.1 ∈ Ioo a S
  · simp [h3 h']
  · simp [h2 h']

theorem exists_bump : ∃ β, IsBump (Ioo 0 Real.pi) β ∧ ∫ t in Ioo 0 Real.pi, β t = 1 := by
  have hpi := Real.pi_gt_three
  let f : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hs : tsupport (f.normed volume) ⊆ Ioo 0 Real.pi := by
    rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx; simp only [f] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨f.normed volume, ⟨f.contDiff_normed, f.hasCompactSupport_normed, hs⟩, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, f.integral_normed]
  exact fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hs h)

/-- The same with the constraint `∫ h dt = 0`, if the wall `t = π` is closed. -/
theorem dense_closed {a S : ℝ} (ha : 0 ≤ a) (hS : a ≤ S) {closed : Prop} {N : Submodule ℝ H} (hN : IsClosed (N : Set H))
    (hP : ∀ α β, IsBump (Ioo a S) α → IsBump (Ioo 0 Real.pi) β → (closed → ∫ t in Ioo 0 Real.pi, β t = 0) →
      ∀ w : H, w =ᵐ[mu] (fun p => α p.1 * β p.2) → w ∈ N) {h : H}
    (h0 : ∀ᵐ p ∂mu, p.1 ∉ Ioo a S → h p = 0) (h1 : closed → ∀ s ∈ Icc 0 S, dprim h (s, Real.pi) = 0) : h ∈ N := by
  by_cases hc : closed
  swap
  · exact dense_prod ha hS hN (fun α β hα hβ => hP α β hα hβ fun h => absurd h hc) h0
  have hpi := Real.pi_pos
  obtain ⟨b, hb, hb1⟩ := exists_bump
  obtain ⟨M, hM⟩ := hb.1.continuous.bounded_above_of_compact_support hb.2.1
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hv : volume (Ioo 0 Real.pi) = ENNReal.ofReal Real.pi := by rw [Real.volume_Ioo, sub_zero]
  have hbd : ∀ f : ℝ → ℝ, (∀ x, |f x| ≤ M) → ∫⁻ y, ENNReal.ofReal |f y| ∂nu ≤ ENNReal.ofReal (M * Real.pi) := fun f hf => by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf x)).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, hv, ENNReal.ofReal_mul hM0]
  have hP' := exists_fib (ρ := volume.restrict (Ioi (0 : ℝ))) (τ := nu) (k := fun x => b x.1.2)
    (hb.1.continuous.measurable.comp (by fun_prop)) (A := M * Real.pi) (B := M * Real.pi) (by positivity) (by positivity)
    (.of_forall fun p => hbd _ fun _ => hM _) (.of_forall fun x => .of_forall fun y => hbd _ fun t => hM t)
  rw [← mu_eq] at hP'
  obtain ⟨P, hP1, -⟩ := hP'
  -- `P h = 0`
  have hPh : P h = 0 := by
    refine Lp.ext ?_
    have e1 : P h =ᵐ[volume.restrict (box S Real.pi)] 0 := by
      refine ae_eq_zero_of_dprim (ha.trans hS) hpi.le (integrableOn_box _ S) fun s hs t ht => ?_
      have e2 := ae_mono (box_le_mu S le_rfl) (hP1 h)
      rw [dprim_congr e2 hs.2 ht.2]
      have hi : IntegrableOn h (box s Real.pi) := (integrableOn_box h S).mono_set (box_mono hs.2 le_rfl)
      have e3 : ∀ p : ℝ × ℝ, ∫ y, b p.2 * h (p.1, y) ∂nu = (∫ y, h (p.1, y) ∂nu) * b p.2 := fun p => by
        rw [integral_const_mul, mul_comm]
      simp_rw [e3]
      refine (setIntegral_prod_mul (μ := volume) (ν := volume) (fun x => ∫ y, h (x, y) ∂nu) b (Ioc 0 s) (Ioc 0 t)).trans ?_
      have e4 := h1 hc s hs
      rw [dprim_iter hi] at e4
      simp only [integral_Ioc_eq_integral_Ioo] at e4 ⊢
      rw [e4, zero_mul]
    have h3 := (ae_restrict_iff' (measurableSet_box _ _)).1 e1
    have h5 : ∀ᵐ p ∂mu, p.1 ∉ Ioo a S → ∀ᵐ y ∂nu, h (p.1, y) = 0 := by
      filter_upwards [fib_ae h0] with p hp h'
      exact hp.mono fun y hy => hy h'
    filter_upwards [ae_restrict_of_ae h3, h5, hP1 h, ae_mem_strip, Lp.coeFn_zero ℝ 2 mu] with p h3 h5 h6 h7 h8
    rw [h8]
    by_cases h' : p.1 ∈ Ioo a S
    · exact h3 ⟨⟨h7.1, h'.2.le⟩, h7.2.1, h7.2.2.le⟩
    · rw [h6, integral_eq_zero_of_ae ((h5 h').mono fun y hy => by simp [hy])]; rfl
  have h2 : h ∈ N.comap ((ContinuousLinearMap.id ℝ H - P : H →L[ℝ] H) : H →ₗ[ℝ] H) := by
    refine dense_prod ha hS (hN.preimage (ContinuousLinearMap.id ℝ H - P).continuous) (fun α β hα hβ w hw => ?_) h0
    change w - P w ∈ N
    have hβ' : IsBump (Ioo 0 Real.pi) fun t => β t - (∫ x in Ioo 0 Real.pi, β x) * b t :=
      ⟨hβ.1.sub (contDiff_const.mul hb.1), hβ.2.1.sub hb.2.1.mul_left,
        (tsupport_sub _ _).trans (union_subset hβ.2.2 ((tsupport_mul_subset_right).trans hb.2.2))⟩
    refine hP α _ hα hβ' (fun _ => ?_) _ ?_
    · rw [integral_sub, integral_const_mul, hb1, mul_one, sub_self]
      · exact (hβ.1.continuous.integrable_of_hasCompactSupport hβ.2.1).integrableOn
      · exact ((hb.1.continuous.integrable_of_hasCompactSupport hb.2.1).const_mul _).integrableOn
    · have hs := fib_ae hw
      filter_upwards [Lp.coeFn_sub w (P w), hw, hP1 w, hs] with p h1 h2 h3 h4
      have h5 : ∫ y, b (p, y).1.2 * w (p.1, y) ∂nu = b p.2 * (α p.1 * ∫ y, β y ∂nu) := by
        rw [← integral_const_mul, ← integral_const_mul]
        exact integral_congr_ae (h4.mono fun y hy => by simp only [hy])
      rw [h1, Pi.sub_apply, h2, h3, h5]
      ring
  have h3 : h - P h ∈ N := h2
  rwa [hPh, sub_zero] at h3

end HalfStrip.Tail
