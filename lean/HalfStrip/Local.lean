/-
The local part of the density of the test functions for the half-step family (`m = 0`, `n = 1/2`, free wall at `t = π`): Lemma 3.1 of
"The Spectrum on the Half-Strip" (`strip.tex`) and the smooth cutoff in `s`. The statements are those of `HalfStrip/Density.lean`.
-/
import HalfStrip.LocalApprox
import HalfStrip.LocalDense

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology

/-- For each square integrable `h` on a bounded strip the pair `(χ I h, ℒ(χ I h))` is a graph limit of test functions. -/
theorem graph_op_mem {lam c a : ℝ} (ha : 0 ≤ a) {Ψ : Lp ℝ 2 (volume.restrict (box (a + 1) Real.pi)) →L[ℝ] H × H}
    (hΨ : ∀ u : Lp ℝ 2 (volume.restrict (box (a + 1) Real.pi)), (Ψ u).1 =ᵐ[volume.restrict strip] (fun p => cutoff a p.1 * dprim u p) ∧
      (Ψ u).2 =ᵐ[volume.restrict strip] fun p => 2 * (cutoff a p.1 * u p + deriv (cutoff a) p.1 * sprim u p) +
        potential 0 (1 / 2) lam c p * (cutoff a p.1 * dprim u p)) (u : Lp ℝ 2 (volume.restrict (box (a + 1) Real.pi))) :
    Ψ u ∈ stripGraph 0 (1 / 2) lam c False := by
  set K := (stripGraph 0 (1 / 2) lam c False).comap Ψ.toLinearMap with hK
  have hcl : IsClosed (K : Set (Lp ℝ 2 (volume.restrict (box (a + 1) Real.pi)))) :=
    (Submodule.isClosed_topologicalClosure _).preimage Ψ.continuous
  have : CompleteSpace K := hcl.completeSpace_coe
  have hbot : Kᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    refine (Lp.eq_zero_iff_ae_eq_zero).2 (ae_eq_zero_of_products (by linarith) Real.pi_pos.le ((Lp.memLp v).integrable one_le_two) ?_)
    intro δ hδ A B hA hB hA0 hB0
    have hm : MemLp (fun p : ℝ × ℝ => deriv A p.1 * deriv B p.2) 2 (volume.restrict (box (a + 1) Real.pi)) :=
      memLp_fst_mul (hA.continuous_deriv (by simp)) (h := fun p => deriv B p.2) (by
        obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := Real.pi)).exists_bound_of_continuousOn (hB.continuous_deriv (by simp)).continuousOn
        exact MemLp.of_bound ((hB.continuous_deriv (by simp)).comp continuous_snd).aestronglyMeasurable C
          ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp => hC p.2 (Ioc_subset_Icc_self hp.2)))
    have hmem : hm.toLp _ ∈ K := graph_op_product hδ hA hB hA0 hB0 hm.coeFn_toLp (hΨ _).1 (hΨ _).2
    have h0 := (Submodule.mem_orthogonal _ _).1 hv _ hmem
    rw [L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae (hm.coeFn_toLp.mono fun p hp => ?_)
    simp only [hp, RCLike.inner_apply, conj_trivial]; ring
  have htop : K = ⊤ := (Submodule.orthogonal_eq_bot_iff).1 hbot
  have : u ∈ K := htop ▸ Submodule.mem_top
  exact this

end HalfStrip.Corner

namespace HalfStrip

open MeasureTheory Set Corner

-- The hypothesis `0 < c` belongs to the frozen statements; the local part does not need it.
set_option linter.unusedVariables false

/-- **Lemma 3.1**, the corner: on bounded strips the mixed derivative `F_{st} = (G - V F) / 2` is square integrable. -/
theorem half_mixed {lam c : ℝ} (hc : 0 < c) {q : H × H} (hq : InDomain 0 (1 / 2) lam c False q) (s₀ : ℝ) :
    MemLp (fun p => q.2 p - potential 0 (1 / 2) lam c p * q.1 p) 2 (volume.restrict (Ioo 0 s₀ ×ˢ Ioo 0 Real.pi)) := by
  obtain ⟨F, hF, hqF, -, -, -, -, hI⟩ := hq
  have h1 := (exists_mixed hF (le_max_right s₀ 0) hI).const_mul 2
  rw [restrict_box]
  refine (h1.mono_measure (Measure.restrict_mono (box_mono (le_max_left s₀ 0) le_rfl) le_rfl)).ae_eq ?_
  filter_upwards [ae_mono (restrict_box_le s₀) hqF] with p hp
  rw [hp]; ring

/-- **Lemma 3.1**: a pair of the domain with support in bounded `s` is a graph limit of test functions, even of those that vanish near
both corners. -/
theorem half_local {lam c : ℝ} (hc : 0 < c) {q : H × H} (hq : InDomain 0 (1 / 2) lam c False q) {s₀ : ℝ}
    (h0 : ∀ᵐ p ∂volume.restrict strip, s₀ ≤ p.1 → q.1 p = 0) : q ∈ stripGraph 0 (1 / 2) lam c False := by
  obtain ⟨F, hF, hqF, hd, hL, -⟩ := exists_cut hq
  set V := potential 0 (1 / 2) lam c
  set h : ℝ × ℝ → ℝ := fun p => (q.2 p - V p * F p) / 2 with hh
  set a := max s₀ 0
  have ha : 0 ≤ a := le_max_right _ _
  have hpi := Real.pi_pos
  have hU : EqOn F (fun _ => 0) (Ioi a ×ˢ Ioo 0 Real.pi) := by
    have hsub : Ioi a ×ˢ Ioo 0 Real.pi ⊆ strip := prod_mono (Ioi_subset_Ioi ha) le_rfl
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_Ioi.prod isOpen_Ioo) (hF.mono (hsub.trans strip_subset_closedStrip))
      continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hqF.and h0),
      ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p h1 h2
    rw [← h1.1]; exact h1.2 ((le_max_left _ _).trans h2.1.le)
  have hz : ∀ s t, a < s → t ∈ Icc 0 Real.pi → F (s, t) = 0 := fun s t hs ht =>
    hU.of_subset_closure (hF.mono (prod_mono (Ici_subset_Ici.2 ha) le_rfl)) continuousOn_const
      (prod_mono Ioi_subset_Ici_self Ioo_subset_Icc_self)
      (by rw [closure_prod_eq, closure_Ioi, closure_Ioo hpi.ne]) (show (s, t) ∈ Ici a ×ˢ Icc 0 Real.pi from ⟨hs.le, ht⟩)
  have hχF : ∀ s t, t ∈ Icc 0 Real.pi → cutoff a s * F (s, t) = F (s, t) := fun s t ht => by
    rcases le_or_gt s a with h1 | h1
    · rw [cutoff_one h1, one_mul]
    · rw [hz s t h1 ht, mul_zero]
  have hχ : ContDiff ℝ 1 (cutoff a) := contDiff_cutoff a (n := 1)
  have hd' : Continuous (deriv (cutoff a)) := hχ.continuous_deriv le_rfl
  -- the double primitive determines `h`, so the commutator with the cutoff vanishes
  have hS : ∀ S, 0 ≤ S → h =ᵐ[volume.restrict (box S Real.pi)] fun p => cutoff a p.1 * h p + deriv (cutoff a) p.1 * sprim h p := by
    intro S hS
    refine ae_eq_of_dprim hS hpi.le ((hL S hS).integrable one_le_two)
      (((memLp_fst_mul hχ.continuous (hL S hS)).add (memLp_fst_mul hd' (memLp_sprim hS (hL S hS)))).integrable one_le_two)
      fun s hs t ht => ?_
    rw [dprim_cutoff hχ hs.1 ((hL s hs.1).mono_measure (Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl)), ← hd s t hs.1 ht, hχF s t ht]
  have hae : ∀ᵐ p ∂volume.restrict strip, h p = cutoff a p.1 * h p + deriv (cutoff a) p.1 * sprim h p := by
    have h1 : ∀ᵐ p : ℝ × ℝ, ∀ n : ℕ, p ∈ box n Real.pi → h p = cutoff a p.1 * h p + deriv (cutoff a) p.1 * sprim h p :=
      ae_all_iff.2 fun n => (ae_restrict_iff' (measurableSet_box _ _)).1 (hS n n.cast_nonneg)
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_strip] with p h2 h3
    obtain ⟨n, hn⟩ := exists_nat_ge p.1
    exact h2 n ⟨⟨h3.1, hn⟩, h3.2.1, h3.2.2.le⟩
  obtain ⟨Ψ, hΨ⟩ := exists_graph_op lam c ha
  have hLa := hL (a + 1) (by linarith)
  have hu := hLa.coeFn_toLp
  have hmem := graph_op_mem ha hΨ (hLa.toLp h)
  have hbox : ∀ {P : ℝ × ℝ → Prop}, (∀ᵐ p ∂volume.restrict (box (a + 1) Real.pi), P p) →
      ∀ᵐ p ∂volume.restrict strip, p.1 ≤ a + 1 → P p := fun {P} hP => by
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' (measurableSet_box _ _)).1 hP), ae_restrict_mem measurableSet_strip] with p h3 h4 h5
    exact h3 ⟨⟨h4.1, h5⟩, h4.2.1, h4.2.2.le⟩
  have hdF : ∀ᵐ p ∂volume.restrict strip, cutoff a p.1 * dprim (hLa.toLp h) p = F p := by
    filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
    have ht : p.2 ∈ Icc 0 Real.pi := ⟨hp.2.1.le, hp.2.2.le⟩
    have hs : 0 < p.1 := hp.1
    rcases le_or_gt p.1 (a + 1) with h1 | h1
    · rw [dprim_congr hu h1 ht.2, ← hχF p.1 p.2 ht, hd p.1 p.2 hs.le ht]
    · rw [cutoff_zero h1.le, zero_mul]; exact (hz p.1 p.2 (by linarith) ht).symm
  have : Ψ (hLa.toLp h) = q := by
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [(hΨ (hLa.toLp h)).1, hdF, hqF] with p h1 h2 h3
      rw [h1, h2, h3]
    · filter_upwards [(hΨ (hLa.toLp h)).2, hdF, hae, hbox hu, hbox (sprim_congr hu)] with p h1 h2 h3 h4 h5
      have e : q.2 p = 2 * h p + V p * F p := by simp only [hh]; ring
      rw [h1, h2, e, h3]
      rcases le_or_gt p.1 (a + 1) with h6 | h6
      · rw [h4 h6, h5 h6]
      · rw [cutoff_zero h6.le, deriv_cutoff_zero h6]; simp only [zero_mul]; rfl
  rwa [this] at hmem

/-- A pair of the domain is the sum of one with support in bounded `s` and one with support in `s ≥ s₁`, both in the domain. -/
theorem half_split {lam c : ℝ} (hc : 0 < c) {q : H × H} (hq : InDomain 0 (1 / 2) lam c False q) {s₁ : ℝ} (hs : 0 < s₁) :
    ∃ q₁ q₂ : H × H, q = q₁ + q₂ ∧ InDomain 0 (1 / 2) lam c False q₁ ∧ InDomain 0 (1 / 2) lam c False q₂ ∧
      (∃ s₀, ∀ᵐ p ∂volume.restrict strip, s₀ ≤ p.1 → q₁.1 p = 0) ∧ ∀ᵐ p ∂volume.restrict strip, p.1 < s₁ → q₂.1 p = 0 := by
  obtain ⟨F, -, hqF, -, -, hcut⟩ := exists_cut hq
  obtain ⟨q₁, h1, h2, -⟩ := hcut s₁ hs.le
  refine ⟨q₁, q - q₁, (add_sub_cancel _ _).symm, h1, InDomain.sub hq h1, ⟨s₁ + 1, ?_⟩, ?_⟩
  · filter_upwards [h2] with p h3 h4
    rw [h3, cutoff_zero h4, zero_mul]
  · filter_upwards [h2, hqF, Lp.coeFn_sub q.1 q₁.1] with p h3 h4 h5 h6
    rw [Prod.fst_sub, h5, Pi.sub_apply, h3, h4, cutoff_one h6.le, one_mul, sub_self]

end HalfStrip
