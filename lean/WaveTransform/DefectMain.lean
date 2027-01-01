/-
The defect of the mean map, part 7: both ends.
-/
import WaveTransform.DefectLeft
import WaveTransform.DefectCompact
import PrescribedMean.Main
import ZeroWaves.WaveDefs

namespace WaveTransform.Defect

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves

/-- The conclusion, for one end. -/
def Concl {I : Set ℝ} (G : Submodule ℝ (Cyl I × Cyl I)) (K : Set ℝ) : Prop :=
  ∃ B : Rad K →L[ℝ] Rad K, B.IsPositive ∧ IsCompactOperator B ∧ ‖B‖ < 1 ∧
    ∀ (h : Rad K) (L : Cyl I), L =ᵐ[volume.restrict (cyl I)] K.indicator (fun y => h y / √Real.pi) ∘ Prod.fst →
      inner ℝ h (B h) = Metric.infDist L (zeroModes G : Set (Cyl I)) ^ 2

theorem zeroModes_proj {I : Set ℝ} (G : Submodule ℝ (Cyl I × Cyl I)) : (zeroModes G).HasOrthogonalProjection := by
  have h : IsClosed (zeroModes G : Set (Cyl I)) := Submodule.isClosed_orthogonal _
  have : CompleteSpace (zeroModes G) := h.completeSpace_coe
  infer_instance

/-- The right end. -/
theorem right_defect (k : ℤ) {a b : ℝ} (hab : a < b) : Concl (rightGraph (2 * k)) (Icc a b) := by
  have hc := (PrescribedMean.Right.right_interior k hab).2
  obtain ⟨σ, n, hσ, rfl⟩ := PrescribedMean.Right.exists_sign k
  have := zeroModes_proj (rightGraph (2 * (σ * n)))
  exact defect_of_compact measurableSet_Icc (subset_univ _) hc (right_compact hσ hab measurableSet_Icc subset_rfl)

/-- The left end, from a finite cost. -/
theorem left_defect_of_cost {m n : ℕ} (hmn : m ≤ n) {a b : ℝ} (ha : 0 < a) (hc : cost (leftGraph m (2 * n)) (Icc a b) < ⊤) :
    Concl (leftGraph m (2 * n)) (Icc a b) := by
  have hK : Icc a b ⊆ Ioi 0 := fun s hs => ha.trans_le hs.1
  have := zeroModes_proj (leftGraph m (2 * n))
  exact defect_of_compact measurableSet_Icc hK hc (left_compact ⟨n, two_mul n⟩ (by omega) measurableSet_Icc hK)

/-- Both ends. -/
theorem defect {E : End} (hE : E.Adm) (hI : E.Integral) {a b : ℝ} (ha : a ∈ E.rad) (hab : a < b) : Concl E.graph (Icc a b) := by
  cases E with
  | left m dn =>
    obtain ⟨n, rfl⟩ : ∃ n, dn = 2 * n := (even_iff_exists_two_mul).1 hI
    have hmn : m ≤ n := by have := hE hI; omega
    exact left_defect_of_cost hmn ha (left_interior hmn ha hab).2
  | right lam =>
    obtain ⟨k, rfl⟩ : ∃ k, lam = 2 * k := (even_iff_exists_two_mul).1 hI
    exact right_defect k hab

end WaveTransform.Defect
