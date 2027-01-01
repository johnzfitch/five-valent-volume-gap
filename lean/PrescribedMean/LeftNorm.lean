/-
The left end, part 14: the normalised pair of an image, orthogonal to the products on `1 < s < 2`; the closure of the range of `H` is the set of the images
of the pairs; for `n = 1/2` with a free wall every function is an image.
-/
import PrescribedMean.LeftHom

namespace PrescribedMean.LeftNorm

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom
open FreeEnd.LeftEnd (fam)

variable {m dn : ℕ}

theorem Sol.sum (hd : Even dn ∨ dn = 1) (hmn : Even dn → 2 * m ≤ dn) {F G : ℝ × ℝ → ℝ} (h : Sol m dn F G) (c : ℕ → ℝ) :
    Sol m dn (fun p => F p + ∑ j ∈ Finset.range m, c j * fam m dn j p) G := by
  have key : ∀ N ≤ m, Sol m dn (fun p => F p + ∑ j ∈ Finset.range N, c j * fam m dn j p) G := fun N => by
    induction N with
    | zero => intro _; simpa using h
    | succ N ih =>
      intro hN
      have h1 := LeftApri.Sol.add_smul hd (ih (by omega)) (fam_sol hd hmn (show N < m by omega)) (c N)
      have e1 : (fun p => F p + ∑ j ∈ Finset.range (N + 1), c j * fam m dn j p) = fun p => F p + ∑ j ∈ Finset.range N, c j * fam m dn j p + c N * fam m dn N p := by
        funext p; rw [Finset.sum_range_succ]; ring
      rw [e1]
      simpa using h1
  exact key m le_rfl

/-- The combination of the products that makes a function orthogonal to them on the band. -/
theorem exists_proj (m dn : ℕ) {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) :
    ∃ c : ℕ → ℝ, ∀ j < m, ∫ p in Bn, (F p + ∑ i ∈ Finset.range m, c i * fam m dn i p) * fam m dn j p = 0 := by
  set v : Fin m → Lp ℝ 2 (volume.restrict Bn) := fun j => (memLp_bn (fam_cont m dn j)).toLp _ with hv
  set S := Submodule.span ℝ (range v) with hS
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range v)
  set x := (memLp_bn hF).toLp _ with hx
  have h1 : S.starProjection x ∈ S := Submodule.starProjection_apply_mem _ _
  obtain ⟨a, ha⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.1 h1
  refine ⟨fun j => if h : j < m then -a ⟨j, h⟩ else 0, fun j hj => ?_⟩
  have h2 : inner ℝ (x - S.starProjection x) (v ⟨j, hj⟩) = 0 := Submodule.starProjection_inner_eq_zero (K := S) x _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [← ha, L2.inner_def] at h2
  rw [← h2]
  refine integral_congr_ae ?_
  have h3 : (∑ i, a i • v i : Lp ℝ 2 (volume.restrict Bn)) =ᵐ[volume.restrict Bn] fun p => ∑ i, a i * fam m dn i p := by
    have h4 : (∑ i, a i • v i : Lp ℝ 2 (volume.restrict Bn)) =ᵐ[volume.restrict Bn] ∑ i, ⇑(a i • v i) := Lp.coeFn_finsetSum _ _
    refine h4.trans ?_
    have h5 : ∀ᵐ p ∂volume.restrict Bn, ∀ i, (a i • v i : Lp ℝ 2 (volume.restrict Bn)) p = a i * fam m dn i p := ae_all_iff.2 fun i => by
      filter_upwards [Lp.coeFn_smul (a i) (v i), (memLp_bn (fam_cont m dn i)).coeFn_toLp] with p a1 a2
      rw [a1, Pi.smul_apply, smul_eq_mul, a2]
    filter_upwards [h5] with p hp
    rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun i _ => hp i
  filter_upwards [Lp.coeFn_sub x (∑ i, a i • v i), h3, (memLp_bn hF).coeFn_toLp, (memLp_bn (fam_cont m dn j)).coeFn_toLp] with p a1 a2 a3 a4
  rw [a1, Pi.sub_apply, a2, a3, a4, Finset.sum_range]
  simp only [Fin.is_lt, dite_true, neg_mul, Finset.sum_neg_distrib, RCLike.inner_apply, conj_trivial]
  ring

/-- **The normalised pair.** -/
theorem exists_norm (hd : Even dn ∨ dn = 1) (hmn : Even dn → 2 * m ≤ dn) : ∃ C, 0 ≤ C ∧ ∀ F G, Sol m dn F G → ∃ (F' : ℝ × ℝ → ℝ) (c : ℕ → ℝ), Sol m dn F' G ∧
    eg F' G ≤ C * (∫ p in strip, G p ^ 2) ∧ (∀ j < m, ∫ p in Bn, F' p * fam m dn j p = 0) ∧ ∀ p, F' p = F p + ∑ j ∈ Finset.range m, c j * fam m dn j p := by
  obtain ⟨C, hC, h⟩ := mass hd hmn
  refine ⟨1 + C, by positivity, fun F G hS => ?_⟩
  obtain ⟨c, hc⟩ := exists_proj m dn hS.1.cont
  have h1 := Sol.sum hd hmn hS c
  refine ⟨_, c, h1, ?_, hc, fun p => rfl⟩
  have := h _ _ h1 hc
  rw [eg]; linarith

/-- Two normalised pairs with the same image agree. -/
theorem norm_unique (hd : Even dn ∨ dn = 1) (hmn : Even dn → 2 * m ≤ dn) {F F' G G' : ℝ × ℝ → ℝ} (h : Sol m dn F G) (h' : Sol m dn F' G')
    (e : G =ᵐ[volume.restrict strip] G') (hF : ∀ j < m, ∫ p in Bn, F p * fam m dn j p = 0) (hF' : ∀ j < m, ∫ p in Bn, F' p * fam m dn j p = 0) :
    ∀ p ∈ closedStrip, F p = F' p := by
  have h1 := LeftApri.Sol.add_smul hd h h' (-1)
  have h0 : (fun p => G p + -1 * G' p) =ᵐ[volume.restrict strip] 0 := e.mono fun p hp => by simp [hp]
  obtain ⟨c, hc⟩ := hom_span hmn h1 h0
  obtain ⟨C, hC, hm⟩ := mass hd hmn
  have hj : ∀ j < m, ∫ p in Bn, (F p + -1 * F' p) * fam m dn j p = 0 := fun j hj => by
    have i1 := (memLp_bn h.1.cont).integrable_mul (memLp_bn (fam_cont m dn j))
    have i2 := (memLp_bn h'.1.cont).integrable_mul (memLp_bn (fam_cont m dn j))
    calc _ = ∫ p in Bn, (F p * fam m dn j p + -1 * (F' p * fam m dn j p)) := by congr 1; funext p; ring
      _ = _ := by
        rw [integral_add (f := fun p => F p * fam m dn j p) (g := fun p => -1 * (F' p * fam m dn j p)) i1 (i2.const_mul (-1)), integral_const_mul, hF j hj, hF' j hj]; ring
  obtain ⟨A, hA, hap⟩ := apri_sol m dn hd
  have h2 : ∫ p in strip, (G p + -1 * G' p) ^ 2 = 0 := by
    rw [integral_congr_ae (h0.mono fun p hp => by change (G p + -1 * G' p) ^ 2 = 0; rw [show G p + -1 * G' p = 0 from hp]; ring :
      (fun p => (G p + -1 * G' p) ^ 2) =ᵐ[volume.restrict strip] fun _ => 0)]
    simp
  have h3 : eg (fun p => F p + -1 * F' p) (fun p => G p + -1 * G' p) ≤ 0 := by
    have := hm _ _ h1 hj
    rw [h2, mul_zero] at this
    rw [eg, h2]; linarith
  intro p hp
  have h4 := Est.mono (hap _ _ h1 (max p.1 2) (le_max_right _ _)) (mul_nonpos_of_nonneg_of_nonpos hA h3)
  have h5 := h4.hol p.1 ⟨hp.1, le_max_left _ _⟩ p.2 hp.2 0 ⟨le_rfl, Real.pi_pos.le⟩
  rw [h4.z p.1 ⟨hp.1, le_max_left _ _⟩, mul_zero, zero_mul, sub_zero] at h5
  have h6 : F p + -1 * F' p = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
  linarith

/-- The test functions give pairs. -/
theorem core_sol {F : ℝ × ℝ → ℝ} (hF : IsCore (Even dn) F) (hG : MemLp (stripL m (dn / 2) 0 0 F) 2 (volume.restrict strip)) :
    Sol m dn F (stripL m (dn / 2) 0 0 F) := by
  have e : mix m (dn / 2) F (stripL m (dn / 2) 0 0 F) = FreeEnd.LeftEnd.mx F := by
    funext p; rw [mix, FreeEnd.LeftEnd.stripL_eq]; ring
  obtain ⟨C, hC, h⟩ := core_est m dn
  refine ⟨⟨hG, hF.1.continuous.continuousOn, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2, ?_, fun s t hs ht => ?_, fun s t hs ht => ?_⟩,
    C * eg F (stripL m (dn / 2) 0 0 F), fun S hS => Est.mono (h F hF S hS) (mul_le_mul_of_nonneg_left (en_le hG) hC)⟩
  · obtain ⟨r, hr, h3⟩ := hF.2.2.1
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc 0 1 ×ˢ Icc 0 Real.pi) hF.1.continuous.continuousOn
    refine ⟨1, one_pos, |M| / r, fun p hp => ?_⟩
    have key : ∀ y : ℝ, (dist p (0, y) < r → F p = 0) → dist p (0, y) ≤ 1 → |F p| ≤ |M| / r * dist p (0, y) ^ (1 : ℝ) := fun y h0 hy => by
      rw [Real.rpow_one]
      have h2 : p.1 ≤ dist p (0, y) := by
        rw [Prod.dist_eq, Real.dist_eq]; exact le_max_of_le_left (by rw [sub_zero]; exact le_abs_self _)
      rcases lt_or_ge (dist p (0, y)) r with h4 | h4
      · rw [h0 h4, abs_zero]; positivity
      · have h5 := (hM p ⟨⟨hp.1, h2.trans hy⟩, hp.2⟩).trans (le_abs_self M)
        rw [Real.norm_eq_abs] at h5
        refine h5.trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]
        exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
    exact ⟨key 0 fun h => h3 p hp (Or.inl h), key Real.pi fun h => h3 p hp (Or.inr h)⟩
  · rw [e]
    exact ((FreeEnd.LeftEnd.mx_smooth hF.1).continuous.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  · rw [e, FreeEnd.LeftEnd.dprim_mx hF.1 hF.2.2.2.1 hF.2.2.2.2.1 hs ht]

/-- **The closure of the range of `H`** is the set of the images of the pairs. -/
theorem mem_rng_iff (hd : Even dn ∨ dn = 1) (hmn : Even dn → 2 * m ≤ dn) {g : H} : g ∈ rng m dn ↔ ∃ F, Sol m dn F g := by
  refine ⟨fun hg => ?_, fun ⟨F, h⟩ => by simpa using LeftApri.Sol.img_mem hd h⟩
  obtain ⟨C, hC, hno⟩ := exists_norm hd hmn
  have hcl : ∀ (x : ℕ → H) (g : H), (∀ k, ∃ F, Sol m dn F (x k)) → Tendsto x atTop (𝓝 g) → ∃ F, Sol m dn F g := fun x g hx hl => by
    choose F hF using hx
    choose F' c h1 h2 h3 h4 using fun k => hno _ _ (hF k)
    obtain ⟨M, hM⟩ := (hl.norm.pow 2).bddAbove_range
    have h5 : ∀ k, ∫ p in strip, x k p ^ 2 = ‖x k‖ ^ 2 := fun k => by rw [← norm_toLp_sq (Lp.memLp (x k)), Lp.toLp_coeFn]
    obtain ⟨ψ, -, P, hP, -⟩ := limit hd h1 (M := C * M) (fun k => (h2 k).trans (mul_le_mul_of_nonneg_left ((h5 k).le.trans (hM ⟨k, rfl⟩)) hC)) (g := g)
      (fun z => by simp_rw [Lp.toLp_coeFn]; exact hl.inner tendsto_const_nhds)
    exact ⟨P, hP⟩
  have hgr : ∀ q : H × H, q ∈ leftGraph m dn → ∃ F, Sol m dn F q.2 := fun q hq => by
    obtain ⟨F, x, h1, h2, h3, h4⟩ := exists_seq hq
    refine hcl (fun k => (x k).2) q.2 (fun k => ⟨F k, ?_⟩) ((continuous_snd.tendsto _).comp h4)
    exact LeftHom.Sol.congr (core_sol (h1 k) ((Lp.memLp (x k).2).ae_eq (h3 k))) (h3 k).symm
  replace hg : g ∈ (((leftGraph m dn).map (LinearMap.snd ℝ H H)).topologicalClosure : Set H) := hg
  rw [Submodule.topologicalClosure_coe] at hg
  obtain ⟨x, h1, h2⟩ := mem_closure_iff_seq_limit.1 hg
  refine hcl x g (fun k => ?_) h2
  obtain ⟨q, hq, hq2⟩ := h1 k
  rw [← hq2]; exact hgr q hq

/-- For half-odd common spin every function is an image. -/
theorem free_onto (m : ℕ) (g : H) : ∃ F, Sol m 1 F g := by
  refine (mem_rng_iff (Or.inr rfl) (fun h => absurd h (by decide))).1 ?_
  have h1 : (rng m 1)ᗮ = ⊥ := (Submodule.eq_bot_iff _).2 fun Z hZ => by
    have h2 := LeftDense.mem_zeroModes.2 hZ
    rw [LeftDense.no_zeroModes (by decide)] at h2
    exact (Submodule.mem_bot ℝ).1 h2
  have hc : IsClosed (rng m 1 : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace (rng m 1) := hc.completeSpace_coe
  rw [Submodule.orthogonal_eq_bot_iff.1 h1]; trivial

end PrescribedMean.LeftNorm
