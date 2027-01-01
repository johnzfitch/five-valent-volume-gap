/-
The step functions on the cells of one colour have the Euclidean norm of their arrays in `L²` of the half-strip. No hypothesis on the
parity of the spins is needed: the parity of `2ℓ` is the same at all sites.
-/
import HalfStrip.SamplingStep
import HalfStrip.FiniteGraph

namespace HalfStrip.Op

open MeasureTheory Set VolumeGap HalfStrip.Sampling SquareRootGrowth.Trial

variable {S o₂ o₃ o₄ o₅ : ℕ}

/-- Sites of one colour with the same indices are equal. -/
lemma site_inj {p q : ℤ × ℤ} (hp : p ∈ gridSite S o₂ o₃ o₄ o₅) (hq : q ∈ gridSite S o₂ o₃ o₄ o₅) (h : isSource S p = isSource S q)
    (hr : rowIndex S p = rowIndex S q) (hc : colIndex S p = colIndex S q) : p = q := by
  obtain ⟨⟨-, -, -, a1⟩, -, -, a2, a3, a4⟩ := mem_gridSite.1 hp
  obtain ⟨⟨-, -, -, b1⟩, -, -, b2, b3, b4⟩ := mem_gridSite.1 hq
  unfold isSource at h
  rw [decide_eq_decide] at h
  unfold rowIndex at hr
  unfold colIndex at hc
  have hu : (p.1 + p.2 - S) / 2 = (q.1 + q.2 - S) / 2 := by
    clear a1 b1 a2 b2 a4 b4 hc
    have h0 : 0 ≤ (p.1 + p.2 - S) / 2 := by omega
    have h1 : 0 ≤ (q.1 + q.2 - S) / 2 := by omega
    generalize (p.1 + p.2 - S) / 2 = u at *
    generalize (q.1 + q.2 - S) / 2 = u' at *
    omega
  have h1 : p.1 + p.2 = q.1 + q.2 := by clear a1 b1 a2 b2 hc hr h; omega
  clear hr h hu
  have h2 : (p.1 - p.2 + S) / 2 / 2 = (q.1 - q.2 + S) / 2 / 2 := by clear a1 b1; omega
  have h3 : p.1 = q.1 := by clear hc; omega
  exact Prod.ext h3 (by omega)

lemma cell_subset {p : ℤ × ℤ} (_hp : p ∈ gridSite S o₂ o₃ o₄ o₅) : cell S p ⊆ strip := by
  rintro x ⟨h1, h2⟩
  exact ⟨(rs_nonneg (kk_pos S) (rowIndex S p)).trans_lt h1.1, (mt_mem (mm S) (colIndex S p)).1.trans_lt h2.1,
    h2.2.trans_le (mt_mem (mm S) (colIndex S p + 1)).2⟩

lemma index_of_mem {p : ℤ × ℤ} (hp : p ∈ gridSite S o₂ o₃ o₄ o₅) {x : ℝ × ℝ} (hx : x ∈ cell S p) :
    rowIndex S p = jx (kk S) x.1 ∧ colIndex S p = iy (mm S) x.2 := by
  obtain ⟨h1, h2, h3⟩ : 0 < x.1 ∧ 0 < x.2 ∧ x.2 < Real.pi := cell_subset hp hx
  exact ⟨((jx_iff (kk_pos S) h1 _).2 (Ioo_subset_Ico_self hx.1)).symm,
    ((iy_iff (mm_pos S) h2 h3 (col_lt hp)).2 (Ioo_subset_Ico_self hx.2)).symm⟩

lemma cellArea_pos {p : ℤ × ℤ} (hp : p ∈ gridSite S o₂ o₃ o₄ o₅) : 0 < cellArea S p := ar_pos (rowIndex S p) (col_lt hp)

lemma measurableSet_cell (S : ℕ) (p : ℤ × ℤ) : MeasurableSet (cell S p) := measurableSet_Ioo.prod measurableSet_Ioo

lemma volume_cell {p : ℤ × ℤ} (hp : p ∈ gridSite S o₂ o₃ o₄ o₅) : volume.real (cell S p) = cellArea S p := by
  have h1 : 0 ≤ meshS S (rowIndex S p + 1) - meshS S (rowIndex S p) := (sub_pos.2 (rs_lt (kk_pos S) _)).le
  have h2 : 0 ≤ meshT S (colIndex S p + 1) - meshT S (colIndex S p) := (sub_pos.2 (mt_lt (mm_pos S) (col_lt hp))).le
  unfold cell cellArea Measure.real
  rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_ofReal h1,
    ENNReal.toReal_ofReal h2]

/-- The square of a step function. -/
lemma stepFun_sq (b : Bool) (ξ : ℤ × ℤ → ℝ) (x : ℝ × ℝ) : stepFun S (gridSite S o₂ o₃ o₄ o₅) b ξ x ^ 2 =
    ∑ p ∈ gridSite S o₂ o₃ o₄ o₅ with isSource S p = b, (cell S p).indicator (fun _ => ξ p ^ 2 / cellArea S p) x := by
  classical
  unfold stepFun
  by_cases h : ∃ p ∈ (gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = b, x ∈ cell S p
  · obtain ⟨p, hp, hx⟩ := h
    have hp' := Finset.mem_filter.1 hp
    have key : ∀ q ∈ (gridSite S o₂ o₃ o₄ o₅).filter fun p => isSource S p = b, q ≠ p → x ∉ cell S q := fun q hq hne hxq => by
      have hq' := Finset.mem_filter.1 hq
      have h1 := index_of_mem hp'.1 hx
      have h2 := index_of_mem hq'.1 hxq
      exact hne (site_inj hq'.1 hp'.1 (hq'.2.trans hp'.2.symm) (h2.1.trans h1.1.symm) (h2.2.trans h1.2.symm))
    rw [Finset.sum_eq_single_of_mem p hp fun q hq hne => indicator_of_notMem (key q hq hne) _,
      Finset.sum_eq_single_of_mem p hp fun q hq hne => indicator_of_notMem (key q hq hne) _, indicator_of_mem hx, indicator_of_mem hx,
      div_pow, Real.sq_sqrt (cellArea_pos hp'.1).le]
  · push Not at h
    rw [Finset.sum_eq_zero fun p hp => indicator_of_notMem (h p hp) _, Finset.sum_eq_zero fun p hp => indicator_of_notMem (h p hp) _]
    simp

/-- The norm of a step function. -/
theorem stepFun_norm_sq (b : Bool) (ξ : ℤ × ℤ → ℝ) {f : H}
    (hf : f =ᵐ[volume.restrict strip] stepFun S (gridSite S o₂ o₃ o₄ o₅) b ξ) :
    ‖f‖ ^ 2 = ∑ p ∈ gridSite S o₂ o₃ o₄ o₅ with isSource S p = b, ξ p ^ 2 := by
  have h1 : ‖f‖ ^ 2 = ∫ x in strip, stepFun S (gridSite S o₂ o₃ o₄ o₅) b ξ x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]; simp [pow_two]
  have hfin : ∀ p, (volume.restrict strip) (cell S p) ≠ ⊤ := fun p => by
    refine ne_top_of_le_ne_top ?_ (Measure.restrict_apply_le _ _)
    unfold cell
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne
  rw [h1]
  simp only [stepFun_sq]
  rw [integral_finsetSum _ fun p _ => (integrable_indicator_iff (measurableSet_cell S p)).2 (integrableOn_const (hfin p))]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := (Finset.mem_filter.1 hp).1
  rw [integral_indicator_const _ (measurableSet_cell S p), measureReal_restrict_apply (measurableSet_cell S p),
    inter_eq_self_of_subset_left (cell_subset hp'), volume_cell hp', smul_eq_mul, mul_div_cancel₀ _ (cellArea_pos hp').ne']

/-- The class of a step function, as a linear map. -/
noncomputable def stepCls (S : ℕ) (A : Finset (ℤ × ℤ)) (b : Bool) : (ℤ × ℤ → ℝ) →ₗ[ℝ] H where
  toFun ξ := (stepFun_memLp A b ξ).toLp (stepFun S A b ξ)
  map_add' ξ η := by
    rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ ((stepFun_memLp A b ξ).add (stepFun_memLp A b η)) (by rw [stepFun_add])
  map_smul' r ξ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; exact MemLp.toLp_congr _ ((stepFun_memLp A b ξ).const_smul r) (by rw [stepFun_smul])

lemma stepCls_coe (S : ℕ) (A : Finset (ℤ × ℤ)) (b : Bool) (ξ : ℤ × ℤ → ℝ) :
    stepCls S A b ξ =ᵐ[volume.restrict strip] stepFun S A b ξ := MemLp.coeFn_toLp (stepFun_memLp A b ξ)

/-- The finite graph as a set of pairs of classes. -/
theorem mem_finiteGraph {q : H × H} : q ∈ finiteGraph S o₂ o₃ o₄ o₅ ↔ ∃ ξ : ℤ × ℤ → ℝ,
    q = (stepCls S (gridSite S o₂ o₃ o₄ o₅) true ξ, stepCls S (gridSite S o₂ o₃ o₄ o₅) false (finiteOp S o₂ o₃ o₄ o₅ ξ)) := by
  refine exists_congr fun ξ => ⟨fun h => Prod.ext ?_ ?_, ?_⟩
  · exact Lp.ext (h.1.trans (stepCls_coe _ _ _ _).symm)
  · exact Lp.ext (h.2.trans (stepCls_coe _ _ _ _).symm)
  · rintro rfl
    exact ⟨stepCls_coe _ _ _ _, stepCls_coe _ _ _ _⟩

end HalfStrip.Op
