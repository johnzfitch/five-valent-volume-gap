/-
The left end, part 27: the codimension of the means on the whole end, and the case `n = 0`.
-/
import PrescribedMean.LeftCost

namespace PrescribedMean.LeftWhole

open MeasureTheory Set HalfStrip Filter Topology LeftRange LeftCount LeftCost
open scoped ENNReal

variable {m n : ℕ}

theorem codimension (hmn : m ≤ n) :
    ∃ W : Submodule ℝ (Rad (Ioi 0)), means (leftGraph m (2 * n)) (Ioi 0) = W ∧ IsClosed (W : Set (Rad (Ioi 0))) ∧ Module.rank ℝ Wᗮ = n := by
  obtain ⟨h1, h2⟩ := finrank_Nn hmn
  refine ⟨_, means_eq hmn, Submodule.isClosed_orthogonal _, ?_⟩
  have : CompleteSpace (Nn m (2 * n)) := FiniteDimensional.complete ℝ _
  rw [Submodule.orthogonal_orthogonal, ← Module.finrank_eq_rank, h2]

/-- The functions orthogonal to all means. -/
theorem mem_Nn_of (hmn : m ≤ n) {h : Rad (Ioi 0)} (hh : ∀ f ∈ means (leftGraph m (2 * n)) (Ioi 0), inner ℝ f h = 0) : h ∈ Nn m (2 * n) := by
  have : FiniteDimensional ℝ (Nn m (2 * n)) := (finrank_Nn hmn).1
  have : CompleteSpace (Nn m (2 * n)) := FiniteDimensional.complete ℝ _
  rw [← Submodule.orthogonal_orthogonal (Nn m (2 * n)), Submodule.mem_orthogonal]
  intro f hf
  exact hh f (by rw [means_eq hmn]; exact hf)

theorem orth_of_mem (hmn : m ≤ n) {h : Rad (Ioi 0)} (hh : h ∈ Nn m (2 * n)) : ∀ f ∈ means (leftGraph m (2 * n)) (Ioi 0), inner ℝ f h = 0 := fun f hf => by
  rw [means_eq hmn] at hf
  rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hf h hh

/-- The bounds for a set on which no obstruction is supported. -/
theorem finite_of (hmn : m ≤ n) {K : Set ℝ} (hm : MeasurableSet K) (hK : K ⊆ Ioi 0)
    (h0 : ∀ h ∈ Nn m (2 * n), (∀ᵐ s ∂volume.restrict (Ioi 0), s ∉ K → h s = 0) → h = 0) :
    means (leftGraph m (2 * n)) K = univ ∧ cost (leftGraph m (2 * n)) K < ⊤ := by
  obtain ⟨E, h1, h2, -⟩ := exists_ex hm hK
  set S : Submodule ℝ (Rad (Ioi 0)) := LinearMap.range (E : Rad K →ₗ[ℝ] Rad (Ioi 0)) with hS
  have hi : Isometry E := AddMonoidHomClass.isometry_of_norm E h2
  have hc : IsClosed (S : Set (Rad (Ioi 0))) := hi.isClosedEmbedding.isClosed_range
  obtain ⟨c, hc0, h3⟩ := lower_bd hmn S hc (by
    rintro _ ⟨y, rfl⟩ hy
    refine h0 _ hy ((h1 y).mono fun s hs hsK => ?_)
    exact hs.trans (indicator_of_notMem hsK _))
  obtain ⟨h4, h5⟩ := cost_le (m := m) (dn := 2 * n) hm hK h1 hc0 fun y => by rw [← h2 y]; exact h3 _ ⟨y, rfl⟩
  exact ⟨h4, h5.trans_lt ENNReal.ofReal_lt_top⟩

theorem cost_mono {G : Submodule ℝ (Cyl (Ioi 0) × Cyl (Ioi 0))} {K : Set ℝ} (hm : MeasurableSet K) (hK : K ⊆ Ioi 0) : cost G K ≤ cost G (Ioi 0) := by
  obtain ⟨E, h1, h2, -⟩ := exists_ex hm hK
  refine iSup₂_le fun y hy => ?_
  refine le_trans ?_ (le_iSup₂ (f := fun (h : Rad (Ioi 0)) (_ : h ∈ {h : Rad (Ioi 0) | ‖h‖ = 1}) => leastNorm G (Ioi 0) h) (E y) ((h2 y).trans hy))
  refine le_iInf₂ fun Z hZ => iInf₂_le (f := fun (Z : Cyl (Ioi 0)) (_ : Z ∈ {Z | Z ∈ zeroModes G ∧ IsMean K Z y}) => ‖Z‖ₑ) Z ⟨hZ.1, ?_⟩
  have hle : (volume.restrict K : Measure ℝ) ≤ volume.restrict (Ioi 0) := Measure.restrict_mono hK le_rfl
  have h3 : E y =ᵐ[volume.restrict (Ioi 0)] _ := hZ.2
  filter_upwards [ae_mono hle h3, ae_mono hle (h1 y), ae_restrict_mem hm] with s a1 a2 a3
  rw [← a1, a2, indicator_of_mem a3]

theorem zero : cost (leftGraph 0 0) (Ioi 0) < ⊤ ∧ ∀ Y > 0, cost (leftGraph 0 0) (Ioo 0 Y) ≤ cost (leftGraph 0 0) (Ioi 0) := by
  refine ⟨?_, fun Y _ => cost_mono measurableSet_Ioo fun x hx => hx.1⟩
  obtain ⟨h1, h2⟩ := finrank_Nn (m := 0) (n := 0) le_rfl
  have h3 : Nn 0 (2 * 0) = ⊥ := Submodule.finrank_eq_zero.1 h2
  exact (finite_of (m := 0) (n := 0) le_rfl measurableSet_Ioi Subset.rfl fun h hh _ => by rw [h3] at hh; exact (Submodule.mem_bot ℝ).1 hh).2

end PrescribedMean.LeftWhole
