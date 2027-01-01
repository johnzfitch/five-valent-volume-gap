/-
Step 3 of `HalfStrip/TAIL.md`: the density of the test functions at infinity if both walls are closed. The smoothed pairs are in the closed
graph for each `δ` (first limit: the cutoff goes to infinity), and they converge weakly to a positive multiple of the pair for `δ → 0`.
-/
import HalfStrip.TailLimit

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff

variable {m n lam c : ℝ} {closed : Prop}

/-- The products span a dense subspace of the functions that vanish for `s < a`. -/
theorem dense_far {a : ℝ} (ha : 0 < a) {N : Submodule ℝ H} (hN : IsClosed (N : Set H))
    (hP : ∀ S α β, 0 < S → IsBump (Ioo a S) α → IsBump (Ioo 0 Real.pi) β → ∀ w : H, w =ᵐ[mu] (fun p => α p.1 * β p.2) → w ∈ N) {v : H}
    (h0 : ∀ᵐ p ∂mu, p.1 < a → v p = 0) : v ∈ N := by
  have hc : CompleteSpace N := hN.completeSpace_coe
  have hms : ∀ k : ℕ, Measurable ({p : ℝ × ℝ | p.1 < a + k}.indicator fun _ => (1 : ℝ)) := fun k =>
    measurable_const.indicator (measurableSet_lt measurable_fst measurable_const)
  have hM := fun k : ℕ => exists_mul (a := {p : ℝ × ℝ | p.1 < a + k}.indicator fun _ => (1 : ℝ)) zero_le_one (hms k).aestronglyMeasurable
    (.of_forall fun p => by by_cases h : p ∈ {p : ℝ × ℝ | p.1 < a + k} <;> simp [indicator, h])
  choose M hM _ using hM
  have h1 : ∀ k, M k v ∈ N := fun k => by
    refine dense_prod (S := a + k) ha.le (by simp) hN (fun α β hα hβ w hw => hP _ α β (by positivity) hα hβ w hw) ?_
    filter_upwards [hM k v, h0, ae_restrict_of_ae (s := strip) (ae_fst_ne a)] with p e1 e2 e3 e4
    rw [e1]
    rcases lt_or_ge p.1 a with h | h
    · rw [e2 h, mul_zero]
    · rw [indicator_of_notMem (s := {p : ℝ × ℝ | p.1 < a + k}) (fun h' : p.1 < a + k => e4 ⟨lt_of_le_of_ne h (Ne.symm e3), h'⟩), zero_mul]
  rw [← Submodule.orthogonal_orthogonal N, Submodule.mem_orthogonal]
  intro y hy
  rw [Submodule.mem_orthogonal] at hy
  have h2 : Tendsto (fun k => inner ℝ y (M k v)) atTop (𝓝 (inner ℝ y v)) := by
    refine tendsto_inner_mul (a := fun k => {p : ℝ × ℝ | p.1 < a + k}.indicator fun _ => (1 : ℝ)) (b := fun _ => (1 : ℝ)) (C := 1)
      (fun k => .of_forall fun p => by by_cases h : p ∈ {p : ℝ × ℝ | p.1 < a + k} <;> simp [indicator, h]) (.of_forall fun p => ?_)
      (fun k => hM k v) (.of_forall fun p => (one_mul _).symm) y
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (p.1 - a)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop k₀).mono fun k hk => ?_)
    have : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : p.1 < a + k := by linarith
    exact (indicator_of_mem (s := {p : ℝ × ℝ | p.1 < a + k}) h4 fun _ => (1 : ℝ)).symm
  have h3 : ∀ k, inner ℝ y (M k v) = 0 := fun k => by rw [real_inner_comm]; exact hy _ (h1 k)
  simp_rw [h3] at h2
  exact (tendsto_nhds_unique h2 tendsto_const_nhds)

/-- The closed graph for `m = n = 1/2` and the one for general parameters differ by a bounded operator. -/
theorem far_to_strip {a : ℝ} {W : H →L[ℝ] H}
    (hW : ∀ u : H, W u =ᵐ[mu] fun p => (Ici a ×ˢ univ).indicator (wpot m n) p * u p) {q : H × H}
    (hq : q ∈ farGraph (1 / 2) (1 / 2) lam c a) : (q.1, q.2 + W q.1) ∈ stripGraph m n lam c closed := by
  let Ψ : H × H →L[ℝ] H × H := (ContinuousLinearMap.fst ℝ H H).prod
    (ContinuousLinearMap.snd ℝ H H + W.comp (ContinuousLinearMap.fst ℝ H H))
  change q ∈ (stripGraph m n lam c closed).comap (Ψ : H × H →ₗ[ℝ] H × H)
  refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (isClosed_stripGraph.preimage Ψ.continuous)) hq
  rintro x ⟨F, ⟨hF, hF0⟩, e1, e2⟩
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1,
    fun _ => hF.2.2.2.2.2 trivial⟩, e1, ?_⟩)
  change (x.2 + W x.1 : H) =ᵐ[mu] _
  filter_upwards [Lp.coeFn_add x.2 (W x.1), hW x.1, e1, e2, ae_mem_strip] with p f1 f2 f3 f4 f5
  rw [f1, Pi.add_apply, f2, f3, f4]
  unfold stripL
  rw [potential_eq m n]
  by_cases h : a ≤ p.1
  · rw [indicator_of_mem (show p ∈ (Ici a ×ˢ univ : Set (ℝ × ℝ)) from ⟨h, trivial⟩)]; ring
  · rw [hF0 p (le_of_lt f5.1) (not_le.1 h).le]; ring

/-- The first limit: the smoothed pair without cutoff. -/
theorem smooth_mem {q : H × H} (hq : InDomain m n lam c closed q) (hcl : closed) {s₁ : ℝ} (hs : 0 < s₁)
    (hl : ∀ᵐ p ∂mu, p.1 < s₁ → q.1 p = 0) {g : H}
    (hg : g =ᵐ[mu] fun p => q.2 p - (Ici (s₁ / 2) ×ˢ univ).indicator (wpot m n) p * q.1 p) {δ : ℝ} (h1 : 0 < δ) (h2 : δ ≤ 1 / 4)
    {S₀ O T : H →L[ℝ] H} (hO : ∀ (u : H) (f : ℝ × ℝ → ℝ), u =ᵐ[mu] f →
      (S₀ u =ᵐ[mu] fun p => (dilSet (s₁ / 2) δ ×ˢ univ).indicator (fun p =>
        ∫ t', ker (cosker disc) δ (δ * c ^ 2 / 2) (p, t') * Real.sin t' * f (dil δ p.1, t') ∂nu) p) ∧
      (O u =ᵐ[mu] fun p => (dilSet (s₁ / 2) δ ×ˢ univ).indicator (fun p => Real.sinh p.1 / Real.sinh (dil δ p.1) *
        ∫ t', ker (cosker disc) δ (δ * c ^ 2 / 2) (p, t') * Real.sin p.2 * f (dil δ p.1, t') ∂nu) p) ∧
      (T u =ᵐ[mu] fun p => (dilSet (s₁ / 2) δ ×ˢ univ).indicator (fun p => Real.sinh p.1 / Real.sinh (dil δ p.1) * Real.sin p.2 *
        ∫ t', ker (cosker disc1) δ (δ * c ^ 2 / 2) (p, t') * Real.sin t' * f (dil δ p.1, t') ∂nu) p)) :
    (S₀ q.1, O g) ∈ farGraph (1 / 2) (1 / 2) lam c (s₁ / 2) := by
  obtain ⟨χ, k0, k1, k2, k3, ⟨D, hD, k4⟩, k5, -⟩ := exists_cut
  set R : ℕ → ℝ := fun j => s₁ + j with hR
  have hRt : Tendsto R atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have key : ∀ j, ∃ x y z : H, (x =ᵐ[mu] fun p => χ (p.1 - R j) * q.1 p) ∧ (y =ᵐ[mu] fun p => χ (p.1 - R j) * g p) ∧
      (z =ᵐ[mu] fun p => deriv χ (p.1 - R j) * q.1 p) ∧
      (S₀ x, O y + (2 * ((1 - 2 * δ) / δ)) • T z) ∈ farGraph (1 / 2) (1 / 2) lam c (s₁ / 2) := fun j => by
    have hj : s₁ ≤ R j := by simp [hR]
    have hS : s₁ / 2 ≤ R j + 1 := by linarith
    obtain ⟨h, e1, e2, e3, e4, -, -⟩ := exists_mixed hq hs hl (S := R j + 1) (by linarith)
    have hd : ∀ s, deriv (fun s => χ (s - R j)) s = deriv χ (s - R j) := fun s => deriv_comp_sub_const _ _ _
    have hχR : ContDiff ℝ ∞ fun s => χ (s - R j) := k0.comp (contDiff_id.sub contDiff_const)
    have f2 : ∀ s, R j + 1 ≤ s → χ (s - R j) = 0 := fun s hs => k2 _ (by linarith)
    have f3 : ∀ s, R j + 1 ≤ s → deriv (fun s => χ (s - R j)) s = 0 := fun s hs => by rw [hd]; exact k5 _ fun h => by linarith [h.2]
    obtain ⟨A₁, A₂, A₃, A₄, hA⟩ := exists_cut_ops (1 / 2) (1 / 2) lam c (half_pos hs) (by linarith : 0 ≤ R j + 1) hχR (fun s => k3 _) hD
      (fun s => by rw [hd]; exact k4 _) f2 f3
    refine ⟨A₁ h, A₂ h, A₃ h, ?_, ?_, ?_, comm_mem (half_pos hs) hS h1 h2 hχR f2 hA hO e2 (e4 hcl)⟩
    · filter_upwards [(hA h).1, e3] with p g1 g2
      rw [g1]
      rcases le_or_gt (R j + 1) p.1 with g3 | g3
      · rw [f2 _ g3]; ring
      · rw [g2 g3.le]
    · filter_upwards [(hA h).2.1, e3, e1, hg, hl] with p g1 g2 g4 g5 g6
      rw [g1]
      rcases le_or_gt (R j + 1) p.1 with g3 | g3
      · rw [f2 _ g3]; ring
      · rw [g5, ← g4 g3.le, g2 g3.le, potential_eq m n]
        congr 1
        split_ifs with g7
        · rw [indicator_of_mem (show p ∈ (Ici (s₁ / 2) ×ˢ univ : Set (ℝ × ℝ)) from ⟨g7, trivial⟩)]; ring
        · rw [g6 (by linarith)]; ring
    · filter_upwards [(hA h).2.2.1, e3] with p g1 g2
      rw [g1, hd]
      rcases le_or_gt (R j + 1) p.1 with g3 | g3
      · rw [← hd, f3 _ g3]; ring
      · rw [g2 g3.le]
  choose x y z hx hy hz hmem using key
  have hc1 : ∀ v : H, ∀ w : ℕ → H, (∀ j, w j =ᵐ[mu] fun p => χ (p.1 - R j) * v p) → ∀ u : H,
      Tendsto (fun j => inner ℝ u (w j)) atTop (𝓝 (inner ℝ u v)) := fun v w hw u => by
    refine tendsto_inner_mul (a := fun j p => χ (p.1 - R j)) (b := fun _ => 1) (C := 1) (fun k => .of_forall fun p => k3 _)
      (.of_forall fun p => ?_) hw (.of_forall fun p => (one_mul _).symm) u
    exact tendsto_const_nhds.congr' ((hRt.eventually_ge_atTop p.1).mono fun k hk => (k1 _ (by linarith)).symm)
  have hc2 : ∀ u : H, Tendsto (fun j => inner ℝ u (z j)) atTop (𝓝 (inner ℝ u (0 : H))) := fun u => by
    refine tendsto_inner_mul (a := fun j p => deriv χ (p.1 - R j)) (b := fun _ => 0) (C := D) (fun k => .of_forall fun p => k4 _)
      (.of_forall fun p => ?_) hz ((Lp.coeFn_zero ℝ 2 mu).mono fun p hp => by rw [hp]; simp) u
    exact tendsto_const_nhds.congr' ((hRt.eventually_ge_atTop p.1).mono fun k hk => (k5 _ fun h => by linarith [h.1]).symm)
  have hadj : ∀ (P : H →L[ℝ] H) (u v : H), inner ℝ u (P v) = inner ℝ (P.adjoint u) v := fun P u v =>
    (ContinuousLinearMap.adjoint_inner_left P v u).symm
  refine mem_of_weak isClosed_farGraph (p := fun j => (S₀ (x j), O (y j) + (2 * ((1 - 2 * δ) / δ)) • T (z j))) (.of_forall hmem)
    (fun u => ?_) fun u => ?_
  · simp only [hadj]; exact hc1 _ _ hx _
  · simp only [inner_add_right, inner_smul_right, hadj]
    have := (hc1 _ _ hy (O.adjoint u)).add ((hc2 (T.adjoint u)).const_mul (2 * ((1 - 2 * δ) / δ)))
    simpa only [inner_zero_right, mul_zero, add_zero] using this

theorem closed_main {q : H × H} (hq : InDomain m n lam c closed q) (hcl : closed) {s₁ : ℝ} (hs : 0 < s₁)
    (hl : ∀ᵐ p ∂mu, p.1 < s₁ → q.1 p = 0) : q ∈ stripGraph m n lam c closed := by
  have ha := half_pos hs
  set a := s₁ / 2 with had
  obtain ⟨C, hC, hWb⟩ := wpot_bound m n ha
  have hms : MeasurableSet (Ici a ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Ici.prod .univ
  obtain ⟨W, hW, -⟩ := exists_mul (a := (Ici a ×ˢ univ).indicator (wpot m n)) hC ((measurable_wpot m n).indicator hms).aestronglyMeasurable
    (.of_forall fun p => by
      by_cases h : p ∈ (Ici a ×ˢ univ : Set (ℝ × ℝ))
      · rw [indicator_of_mem h]; exact hWb p h.1
      · rw [indicator_of_notMem h, abs_zero]; exact hC)
  set g : H := q.2 - W q.1 with hgd
  have hg : g =ᵐ[mu] fun p => q.2 p - (Ici a ×ˢ univ).indicator (wpot m n) p * q.1 p := by
    filter_upwards [Lp.coeFn_sub q.2 (W q.1), hW q.1] with p e1 e2
    rw [hgd, e1, Pi.sub_apply, e2]
  -- both components vanish for `s < a`
  have hq1 : ∀ᵐ p ∂mu, p.1 < a → q.1 p = 0 := hl.mono fun p h h' => h (by linarith)
  have hq2 : ∀ᵐ p ∂mu, p.1 < a → g p = 0 := by
    obtain ⟨h, e1, e2, -⟩ := exists_mixed hq hs hl le_rfl
    filter_upwards [e1, e2, hq1, hg] with p f1 f2 f3 f4 f5
    rw [f4, ← f1 (by linarith), f2 (fun h' => absurd h'.1 (not_lt.2 f5.le)), f3 f5]; ring
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 4) with hδd
  have hδ : ∀ k, 0 < δ k ∧ δ k ≤ 1 / 4 := fun k => by
    have := k.cast_nonneg (α := ℝ)
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  have hlim : Tendsto δ atTop (𝓝 0) := by
    simp only [hδd, one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨B, hB⟩ := exists_ops ha isDisc_disc isDisc_disc1 c
  choose S₀ O T hS₀ hOb hf using fun k => hB (δ k) (hδ k).1 (hδ k).2
  set Z := ∫ w, disc w with hZ
  have hZ0 : 0 < Z := integral_disc_pos
  -- the weak limits
  have lim1 : ∀ v : H, (∀ᵐ p ∂mu, p.1 < a → v p = 0) → ∀ u : H, Tendsto (fun k => inner ℝ u (S₀ k v)) atTop (𝓝 (inner ℝ u (Z • v))) := by
    obtain ⟨N, hN, hN'⟩ := weak_closed hS₀ Z
    refine fun v hv => (hN' v).1 (dense_far ha hN (fun S α β hS hα hβ w hw => (hN' w).2 fun u => ?_) hv)
    refine tendsto_smoothed (c := c) ha hS hα hβ (e := fun _ => 1) continuous_const hδ hlim (fun k => ?_) (hw.trans (.of_forall fun p => (one_mul _).symm)) u
    exact ((hf k) _ _ hw).1.trans (.of_forall fun p => (one_mul _).symm)
  have lim2 : ∀ v : H, (∀ᵐ p ∂mu, p.1 < a → v p = 0) → ∀ u : H, Tendsto (fun k => inner ℝ u (O k v)) atTop (𝓝 (inner ℝ u (Z • v))) := by
    obtain ⟨N, hN, hN'⟩ := weak_closed hOb Z
    refine fun v hv => (hN' v).1 (dense_far ha hN (fun S α β hS hα hβ w hw => (hN' w).2 fun u => ?_) hv)
    have hα' : IsBump (Ioo a S) fun s => α s / Real.sinh s :=
      hα.div Real.contDiff_sinh fun s hs => (Real.sinh_pos_iff.2 (ha.trans hs.1)).ne'
    have hβ' : IsBump (Ioo 0 Real.pi) fun t => β t / Real.sin t :=
      hβ.div Real.contDiff_sin fun t ht => (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
    refine tendsto_smoothed (c := c) ha hS hα' hβ' (e := fun p => Real.sinh p.1 * Real.sin p.2) (by fun_prop) hδ hlim (fun k => ?_) ?_ u
    · refine ((hf k) _ _ hw).2.1.trans (.of_forall fun p => ?_)
      simp only [smoothed]
      by_cases h : p ∈ (dilSet a (δ k) ×ˢ univ : Set (ℝ × ℝ))
      · rw [indicator_of_mem h, indicator_of_mem h]
        rw [← integral_const_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have h3 := (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'
        have h4 := (Real.sinh_pos_iff.2 (ha.trans_le (le_dil ha h.1))).ne'
        field_simp
      · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
    · filter_upwards [hw, ae_mem_strip] with p e1 hp
      have h3 := (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne'
      have h4 := (Real.sinh_pos_iff.2 hp.1).ne'
      rw [e1]; field_simp
  have h3 : (Z • q.1, Z • g) ∈ farGraph (1 / 2) (1 / 2) lam c a :=
    mem_of_weak isClosed_farGraph (p := fun k => (S₀ k q.1, O k g))
      (.of_forall fun k => smooth_mem hq hcl hs hl hg (hδ k).1 (hδ k).2 (hf k)) (lim1 _ hq1) (lim2 _ hq2)
  have h4 : (q.1, g) ∈ farGraph (1 / 2) (1 / 2) lam c a := by
    have := Submodule.smul_mem _ Z⁻¹ h3
    rwa [Prod.smul_mk, inv_smul_smul₀ hZ0.ne', inv_smul_smul₀ hZ0.ne'] at this
  have h5 := far_to_strip (closed := closed) hW h4
  simp only [hgd, sub_add_cancel] at h5
  exact h5

end HalfStrip.Tail
