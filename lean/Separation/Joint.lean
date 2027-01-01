/-
The forward half of "Completeness of Separation": the finite operator has a complete orthonormal system of singular vectors that are also eigenvectors of `Q`.
-/
import Separation.Grid
import Separation.Pick
import HalfStrip.OperatorCells
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

namespace Separation.Joint

open Finset VolumeGap HalfStrip HalfStrip.Op Separation.Grid MeasureTheory

/-- Two commuting symmetric operators have a joint orthonormal eigenbasis. -/
theorem exists_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A B : V →ₗ[ℝ] V} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (h : ∀ x, A (B x) = B (A x)) : ∃ (N : ℕ) (b : OrthonormalBasis (Fin N) ℝ V) (s μ : Fin N → ℝ), ∀ j, A (b j) = s j • b j ∧ B (b j) = μ j • b j := by
  classical
  have hAB : Commute A B := LinearMap.ext h
  have hI := (DirectSum.isInternal_ne_bot_iff).2 (LinearMap.IsSymmetric.directSum_isInternal_of_commute hA hB hAB)
  have hO := (LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hA hB).comp
    (Subtype.val_injective (p := fun i : ℝ × ℝ => Module.End.eigenspace A i.2 ⊓ Module.End.eigenspace B i.1 ≠ ⊥))
  have hfin : Fintype {i : ℝ × ℝ // Module.End.eigenspace A i.2 ⊓ Module.End.eigenspace B i.1 ≠ ⊥} :=
    (WellFoundedGT.finite_ne_bot_of_iSupIndep (LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hA hB).independent).fintype
  refine ⟨_, hI.subordinateOrthonormalBasis rfl hO, fun j => (hI.subordinateOrthonormalBasisIndex rfl j hO).1.2, fun j => (hI.subordinateOrthonormalBasisIndex rfl j hO).1.1, fun j => ?_⟩
  have := hI.subordinateOrthonormalBasis_subordinate rfl j hO
  exact ⟨Module.End.mem_eigenspace_iff.1 this.1, Module.End.mem_eigenspace_iff.1 this.2⟩

variable (S o₂ o₃ o₄ o₅ : ℕ) (b : Bool)

/-- The sites of one colour. -/
abbrev Col : Type := {p // p ∈ (gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = b}

/-- An array on one colour, continued by zero. -/
noncomputable def ext : EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ b) →ₗ[ℝ] (ℤ × ℤ → ℝ) where
  toFun x p := if h : p ∈ (gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = b then x ⟨p, h⟩ else 0
  map_add' x y := by funext p; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r x := by funext p; dsimp only [Pi.smul_apply]; split_ifs <;> simp

/-- The restriction of an array to one colour. -/
noncomputable def res : (ℤ × ℤ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ b) where
  toFun ξ := WithLp.toLp 2 fun p => ξ p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {S o₂ o₃ o₄ o₅ b}

lemma ext_coe (x : EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ b)) (p : Col S o₂ o₃ o₄ o₅ b) : ext S o₂ o₃ o₄ o₅ b x p.1 = x p := by
  change (if h : _ then _ else _) = _
  rw [dite_eq_left p.2]

lemma ext_res {ξ : ℤ × ℤ → ℝ} {p : ℤ × ℤ} (hp : p ∈ gridSite S o₂ o₃ o₄ o₅) (h : isSource S p = b) : ext S o₂ o₃ o₄ o₅ b (res S o₂ o₃ o₄ o₅ b ξ) p = ξ p :=
  ext_coe _ ⟨p, mem_filter.2 ⟨hp, h⟩⟩

lemma res_ext (x : EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ b)) : res S o₂ o₃ o₄ o₅ b (ext S o₂ o₃ o₄ o₅ b x) = x := by
  ext p; exact ext_coe x p

/-- The step functions depend only on the colour. -/
lemma stepCls_congr {ξ η : ℤ × ℤ → ℝ} (h : ∀ p ∈ gridSite S o₂ o₃ o₄ o₅, isSource S p = b → ξ p = η p) :
    stepCls S (gridSite S o₂ o₃ o₄ o₅) b ξ = stepCls S (gridSite S o₂ o₃ o₄ o₅) b η := by
  refine Lp.ext ((stepCls_coe _ _ _ _).trans (Filter.EventuallyEq.trans (Filter.EventuallyEq.of_eq ?_) (stepCls_coe _ _ _ _).symm))
  funext x
  unfold stepFun
  refine sum_congr rfl fun p hp => ?_
  rw [h p (mem_filter.1 hp).1 (mem_filter.1 hp).2]

variable (S o₂ o₃ o₄ o₅ b) in
/-- The arrays of one colour in `L²`. -/
noncomputable def em : EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ b) →ₗᵢ[ℝ] H where
  toLinearMap := (stepCls S (gridSite S o₂ o₃ o₄ o₅) b).comp (ext S o₂ o₃ o₄ o₅ b)
  norm_map' x := by
    have h := stepFun_norm_sq b _ (stepCls_coe S (gridSite S o₂ o₃ o₄ o₅) b (ext S o₂ o₃ o₄ o₅ b x))
    rw [← sum_coe_sort] at h
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h.trans ?_)
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun p _ => by rw [ext_coe, Real.norm_eq_abs, sq_abs]

lemma em_res (ξ : ℤ × ℤ → ℝ) : em S o₂ o₃ o₄ o₅ b (res S o₂ o₃ o₄ o₅ b ξ) = stepCls S (gridSite S o₂ o₃ o₄ o₅) b ξ :=
  stepCls_congr fun _ hp h => ext_res hp h

lemma finiteOp_congr {ξ η : ℤ × ℤ → ℝ} (h : ∀ p ∈ gridSite S o₂ o₃ o₄ o₅, isSource S p = true → ξ p = η p) :
    finiteOp S o₂ o₃ o₄ o₅ ξ = finiteOp S o₂ o₃ o₄ o₅ η := by
  funext p
  exact sum_congr rfl fun q hq => by rw [h q (mem_filter.1 hq).1 (mem_filter.1 hq).2]

lemma qOp_congr {ξ η : ℤ × ℤ → ℝ} (h : ∀ p ∈ gridSite S o₂ o₃ o₄ o₅, isSource S p = b → ξ p = η p) {p : ℤ × ℤ} (hp : isSource S p = b) :
    qOp S o₂ o₃ o₄ o₅ ξ p = qOp S o₂ o₃ o₄ o₅ η p := by
  refine sum_congr rfl fun q hq => ?_
  by_cases h' : isSource S q = b
  · rw [h q hq h']
  · rw [qEntry_colour (by rw [hp]; exact Ne.symm h')]; ring

lemma qOp_smul (r : ℝ) (ξ : ℤ × ℤ → ℝ) : qOp S o₂ o₃ o₄ o₅ (r • ξ) = r • qOp S o₂ o₃ o₄ o₅ ξ := by
  funext p
  simp only [qOp, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun q _ => by ring

lemma qOp_add (ξ η : ℤ × ℤ → ℝ) : qOp S o₂ o₃ o₄ o₅ (ξ + η) = qOp S o₂ o₃ o₄ o₅ ξ + qOp S o₂ o₃ o₄ o₅ η := by
  funext p
  simp only [qOp, Pi.add_apply, mul_add, sum_add_distrib]

variable (S o₂ o₃ o₄ o₅ b) in
/-- `Q` on one colour. -/
noncomputable def qL : EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ b) →ₗ[ℝ] EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ b) where
  toFun x := res S o₂ o₃ o₄ o₅ b (qOp S o₂ o₃ o₄ o₅ (ext S o₂ o₃ o₄ o₅ b x))
  map_add' x y := by rw [map_add, qOp_add, map_add]
  map_smul' r x := by rw [map_smul, qOp_smul, map_smul]; rfl

variable (S o₂ o₃ o₄ o₅) in
/-- The finite operator between the colours. -/
noncomputable def aL : EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ true) →ₗ[ℝ] EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ false) where
  toFun x := res S o₂ o₃ o₄ o₅ false (finiteOp S o₂ o₃ o₄ o₅ (ext S o₂ o₃ o₄ o₅ true x))
  map_add' x y := by rw [map_add, finiteOp_add, map_add]
  map_smul' r x := by rw [map_smul, finiteOp_smul, map_smul]; rfl

lemma qOp_sum (x : EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ b)) (p : Col S o₂ o₃ o₄ o₅ b) :
    qL S o₂ o₃ o₄ o₅ b x p = ∑ q : Col S o₂ o₃ o₄ o₅ b, gam S p.1 * gam S q.1 * qEntry S o₂ o₃ o₄ o₅ p.1 q.1 * x q := by
  change qOp S o₂ o₃ o₄ o₅ (ext S o₂ o₃ o₄ o₅ b x) p.1 = _
  unfold qOp
  simp_rw [← ext_coe x]
  rw [sum_coe_sort ((gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = b) fun q => gam S p.1 * gam S q * qEntry S o₂ o₃ o₄ o₅ p.1 q * ext S o₂ o₃ o₄ o₅ b x q, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  split_ifs with h
  · rfl
  · rw [qEntry_colour (by rw [(mem_filter.1 p.2).2]; exact Ne.symm h)]; ring

lemma qL_symm : (qL S o₂ o₃ o₄ o₅ b).IsSymmetric := fun x y => by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, qOp_sum, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [qEntry_symm]; ring

lemma a_q (x : EuclideanSpace ℝ (Col S o₂ o₃ o₄ o₅ true)) : aL S o₂ o₃ o₄ o₅ (qL S o₂ o₃ o₄ o₅ true x) = qL S o₂ o₃ o₄ o₅ false (aL S o₂ o₃ o₄ o₅ x) := by
  ext p
  have hp := mem_filter.1 p.2
  change finiteOp S o₂ o₃ o₄ o₅ (ext S o₂ o₃ o₄ o₅ true (res S o₂ o₃ o₄ o₅ true _)) p.1 = qOp S o₂ o₃ o₄ o₅ (ext S o₂ o₃ o₄ o₅ false (res S o₂ o₃ o₄ o₅ false _)) p.1
  rw [finiteOp_congr fun q h1 h2 => ext_res h1 h2, qOp_congr (fun q h1 h2 => ext_res h1 h2) hp.2, finiteOp_qOp _ hp.1 hp.2]

/-- **The joint system.** -/
theorem exists_sys (S o₂ o₃ o₄ o₅ : ℕ) : ∃ (N : ℕ) (ξ : Fin N → ℤ × ℤ → ℝ) (s μ : Fin N → ℝ),
    Pick.Sys (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) (fun j => stepCls S (gridSite S o₂ o₃ o₄ o₅) true (ξ j))
      (fun j => stepCls S (gridSite S o₂ o₃ o₄ o₅) false (finiteOp S o₂ o₃ o₄ o₅ (ξ j))) s ∧
    (∀ j, ∀ p ∈ gridSite S o₂ o₃ o₄ o₅, isSource S p = true → qOp S o₂ o₃ o₄ o₅ (ξ j) p = μ j * ξ j p) ∧
    ∀ j, ∀ p ∈ gridSite S o₂ o₃ o₄ o₅, isSource S p = false → qOp S o₂ o₃ o₄ o₅ (finiteOp S o₂ o₃ o₄ o₅ (ξ j)) p = μ j * finiteOp S o₂ o₃ o₄ o₅ (ξ j) p := by
  set A := aL S o₂ o₃ o₄ o₅
  set Q := qL S o₂ o₃ o₄ o₅ true
  have hAA : (A.adjoint ∘ₗ A).IsSymmetric := fun x y => by
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  have hcomm : ∀ x, (A.adjoint ∘ₗ A) (Q x) = Q ((A.adjoint ∘ₗ A) x) := fun x => by
    refine ext_inner_right ℝ fun y => ?_
    rw [qL_symm, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left, a_q, a_q, qL_symm]
  obtain ⟨N, e, s, μ, h⟩ := exists_basis hAA qL_symm hcomm
  have hem : ∀ j, stepCls S (gridSite S o₂ o₃ o₄ o₅) true (ext S o₂ o₃ o₄ o₅ true (e j)) = em S o₂ o₃ o₄ o₅ true (e j) := fun j => rfl
  have hem' : ∀ x, stepCls S (gridSite S o₂ o₃ o₄ o₅) false (finiteOp S o₂ o₃ o₄ o₅ (ext S o₂ o₃ o₄ o₅ true x)) = em S o₂ o₃ o₄ o₅ false (A x) := fun x => (em_res _).symm
  have hform : ∀ p ∈ Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅), ∃ x, p = (em S o₂ o₃ o₄ o₅ true x, em S o₂ o₃ o₄ o₅ false (A x)) := fun p hp => by
    obtain ⟨η, rfl⟩ := mem_finiteGraph.1 (mem_span_finiteGraph.1 hp)
    refine ⟨res S o₂ o₃ o₄ o₅ true η, Prod.ext (em_res η).symm ?_⟩
    rw [← hem']
    exact congrArg (stepCls S (gridSite S o₂ o₃ o₄ o₅) false) (finiteOp_congr fun q h1 h2 => (ext_res (ξ := η) h1 h2).symm)
  refine ⟨N, fun j => ext S o₂ o₃ o₄ o₅ true (e j), s, μ, ⟨?_, fun j => ?_, fun j p hp => ?_, fun p hp => ?_⟩, fun j p hp hs => ?_, fun j p hp hs => ?_⟩
  · exact e.orthonormal.comp_linearIsometry (em S o₂ o₃ o₄ o₅ true)
  · exact Submodule.subset_span (mem_finiteGraph.2 ⟨_, rfl⟩)
  · obtain ⟨x, rfl⟩ := hform p hp
    dsimp only
    rw [hem, hem', LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, (h j).1, inner_smul_right]
  · obtain ⟨x, rfl⟩ := hform p hp
    dsimp only
    rw [← e.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · have h1 := congrFun (congrArg WithLp.ofLp (h j).2) ⟨p, mem_filter.2 ⟨hp, hs⟩⟩
    change qOp S o₂ o₃ o₄ o₅ (ext S o₂ o₃ o₄ o₅ true (e j)) p = μ j * e j ⟨p, _⟩ at h1
    rw [h1, ← ext_coe (e j)]
  · rw [← finiteOp_qOp _ hp hs]
    have h1 : finiteOp S o₂ o₃ o₄ o₅ (qOp S o₂ o₃ o₄ o₅ (ext S o₂ o₃ o₄ o₅ true (e j))) = finiteOp S o₂ o₃ o₄ o₅ (μ j • ext S o₂ o₃ o₄ o₅ true (e j)) :=
      finiteOp_congr fun q h1 h2 => by
        have h3 := congrFun (congrArg WithLp.ofLp (h j).2) ⟨q, mem_filter.2 ⟨h1, h2⟩⟩
        change qOp S o₂ o₃ o₄ o₅ (ext S o₂ o₃ o₄ o₅ true (e j)) q = μ j * e j ⟨q, _⟩ at h3
        rw [h3, ← ext_coe (e j)]; rfl
    rw [h1, finiteOp_smul]; rfl

end Separation.Joint
