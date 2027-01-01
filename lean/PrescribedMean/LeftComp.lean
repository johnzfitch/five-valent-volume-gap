/-
The left end, part 17: for a closed wall the mean over `t` is a compact operator on the closure of the range of `H`.
-/
import PrescribedMean.LeftSeq

namespace PrescribedMean.LeftComp

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom LeftNorm LeftSeq LeftFred

variable {m dn : ℕ}

instance : CompleteSpace (rng m dn) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

theorem rng_closed (m dn : ℕ) : IsClosed (rng m dn : Set H) := Submodule.isClosed_topologicalClosure _

/-- A bounded choice of the pairs. -/
theorem exists_pair (hd : Even dn ∨ dn = 1) (hmn : Even dn → 2 * m ≤ dn) : ∃ C, 0 ≤ C ∧ ∀ g ∈ rng m dn, ∃ F, Sol m dn F g ∧ eg F g ≤ C * ‖g‖ ^ 2 ∧
    ∀ j < m, ∫ p in Bn, F p * FreeEnd.LeftEnd.fam m dn j p = 0 := by
  obtain ⟨C, hC, h⟩ := exists_norm hd hmn
  refine ⟨C, hC, fun g hg => ?_⟩
  obtain ⟨F, hF⟩ := (mem_rng_iff hd hmn).1 hg
  obtain ⟨F', c, h1, h2, h3, -⟩ := h F g hF
  exact ⟨F', h1, by rwa [← norm_toLp_sq (Lp.memLp g), Lp.toLp_coeFn] at h2, h3⟩

/-- **Compactness of the mean on the range.** -/
theorem mean_cpt (he : Even dn) (hmn : 2 * m ≤ dn) (x : ℕ → H) (hx : ∀ k, x k ∈ rng m dn) {M : ℝ} (hM : ∀ k, ‖x k‖ ≤ M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ y, Tendsto (fun k => LeftMean.tm (x (ψ k))) atTop (𝓝 y) := by
  obtain ⟨C, hC, h⟩ := exists_pair (m := m) (Or.inl he) fun _ => hmn
  choose F h1 h2 h3 using fun k => h (x k) (hx k)
  have hE : ∀ k, eg (F k) (x k) ≤ C * M ^ 2 := fun k => (h2 k).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM k) 2) hC)
  obtain ⟨ψ, hψ, g, P, hP, hl, -⟩ := seqc (Or.inl he) h1 hE
  obtain ⟨K, hK, hp⟩ := ptw m dn (Or.inl he)
  obtain ⟨h₀, hlim⟩ := mn_dct (u := fun k p => V m (dn / 2) p * F (ψ k) p) (u₀ := fun p => V m (dn / 2) p * P p)
    (fun k => (measurable_potential _ _ _ _).aestronglyMeasurable.mul (cont_aesm (h1 (ψ k)).1.cont))
    (c := K * √(C * M ^ 2)) (fun k => (ae_restrict_mem measurableSet_strip).mono fun p hp' => (hp _ _ _ (h1 (ψ k)) (hE (ψ k))).1 p hp')
    ((ae_restrict_mem measurableSet_strip).mono fun p hp' => (hl p (strip_subset_closedStrip hp')).const_mul _)
  refine ⟨ψ, hψ, (√Real.pi)⁻¹ • h₀.toLp _, (hlim.const_smul (√Real.pi)⁻¹).congr fun k => ?_⟩
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_smul (√Real.pi)⁻¹ ((mn_memLp ((measurable_potential _ _ _ _).aestronglyMeasurable.mul (cont_aesm (h1 (ψ k)).1.cont))
    ((ae_restrict_mem measurableSet_strip).mono fun p hp' => (hp _ _ _ (h1 (ψ k)) (hE (ψ k))).1 p hp')).toLp _),
    MemLp.coeFn_toLp (mn_memLp ((measurable_potential _ _ _ _).aestronglyMeasurable.mul (cont_aesm (h1 (ψ k)).1.cont))
    ((ae_restrict_mem measurableSet_strip).mono fun p hp' => (hp _ _ _ (h1 (ψ k)) (hE (ψ k))).1 p hp')), LeftMean.tm_ae (x (ψ k)), mn_img he (h1 (ψ k))] with s a1 a2 a3 a4
  rw [a3]
  refine a1.trans ?_
  rw [Pi.smul_apply, smul_eq_mul]
  refine (congrArg _ a2).trans ?_
  refine Eq.trans ?_ (div_eq_inv_mul _ _).symm
  exact congrArg (fun z => (√Real.pi)⁻¹ * z) a4.symm

theorem tmq_cpt (he : Even dn) (hmn : 2 * m ≤ dn) : Cpt fun x : H => LeftMean.tm ((rng m dn).starProjection x) := fun x ⟨M, hM⟩ =>
  mean_cpt he hmn (fun k => (rng m dn).starProjection (x k)) (fun _ => Submodule.starProjection_apply_mem _ _) (M := M)
    fun k => (Submodule.norm_starProjection_apply_le _ _).trans (hM k)

end PrescribedMean.LeftComp
