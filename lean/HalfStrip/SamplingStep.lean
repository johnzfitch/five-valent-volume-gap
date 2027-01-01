/-
"Four Outer Spins at Fixed Differences", Section 2: the step functions of the cells. Off the lines of the mesh a step function has the value
of the one cell that contains the point. And dominated convergence in `L²` of the half-strip.
-/
import HalfStrip.SamplingMesh
import SquareRootGrowth.TrialMain

namespace HalfStrip.Sampling

open MeasureTheory Set Filter Topology SquareRootGrowth.Trial VolumeGap

/-- `K = J + 1/2`. -/
noncomputable def kk (S : ℕ) : ℝ := ((S : ℝ) + 1) / 2
/-- `M = ⌊J⌋ + 1`. -/
def mm (S : ℕ) : ℕ := S / 2 + 1

lemma kk_pos (S : ℕ) : 0 < kk S := by unfold kk; positivity
lemma mm_pos (S : ℕ) : 1 ≤ mm S := Nat.le_add_left 1 _
lemma kk_le (S : ℕ) : kk S ≤ mm S ∧ (mm S : ℝ) ≤ kk S + 1 / 2 := by
  have h1 : (S : ℝ) + 1 ≤ 2 * (mm S : ℝ) := by exact_mod_cast (show S + 1 ≤ 2 * mm S by unfold mm; omega)
  have h2 : 2 * (mm S : ℝ) ≤ S + 2 := by exact_mod_cast (show 2 * mm S ≤ S + 2 by unfold mm; omega)
  unfold kk; constructor <;> linarith

/-- The site of colour `ε` with the indices `(i, l)`: `ε = 1` for the sources and `ε = 0` for the outputs. -/
def sit (S ε i l : ℕ) : ℤ × ℤ := (2 * i + 2 * l + 2 * ε, S + 2 * i - 2 * l)

/-- The area of the cell `(i, l)`. -/
noncomputable def ar (S i l : ℕ) : ℝ := (rs (kk S) (i + 1) - rs (kk S) i) * (mt (mm S) (l + 1) - mt (mm S) l)

lemma ar_pos {S l : ℕ} (i : ℕ) (hl : l < mm S) : 0 < ar S i l :=
  mul_pos (sub_pos.2 (rs_lt (kk_pos S) i)) (sub_pos.2 (mt_lt (mm_pos S) hl))

lemma sit_index {S ε i l : ℕ} (hε : ε ≤ 1) : rowIndex S (sit S ε i l) = i ∧ colIndex S (sit S ε i l) = l ∧
    isSource S (sit S ε i l) = decide (ε = 1) := by
  unfold rowIndex colIndex isSource sit
  refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
  dsimp only
  congr 1
  rw [eq_iff_iff]; omega

lemma cellArea_sit {S ε i l : ℕ} (hε : ε ≤ 1) : cellArea S (sit S ε i l) = ar S i l := by
  unfold cellArea
  rw [(sit_index hε).1, (sit_index hε).2.1]; rfl

section
variable {S o₂ o₃ o₄ o₅ : ℕ}

lemma site_eq (h23 : (o₂ + o₃) % 2 = 0) {ε : ℕ} (hε : ε ≤ 1) {p : ℤ × ℤ} (hp : p ∈ gridSite S o₂ o₃ o₄ o₅) (h : isSource S p = decide (ε = 1)) :
    p = sit S ε (rowIndex S p) (colIndex S p) := by
  have h' := mem_gridSite.1 hp
  unfold isSource at h
  rw [decide_eq_decide] at h
  unfold rowIndex colIndex sit
  ext <;> dsimp only <;> omega

/-- The points off the lines of the mesh. -/
def OffMesh (S : ℕ) (x : ℝ × ℝ) : Prop := (∀ i, x.1 ≠ rs (kk S) i) ∧ ∀ l, x.2 ≠ mt (mm S) l

lemma offMesh_ae : ∀ᵐ x ∂(volume.restrict strip), ∀ S, OffMesh S x := by
  refine ae_restrict_of_ae (ae_all_iff.2 fun S => ?_)
  have h1 : ∀ a : ℝ, ∀ᵐ x : ℝ × ℝ, x.1 ≠ a := fun a => by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ y : ℝ, y ≠ a from measure_eq_zero_iff_ae_notMem.1 (measure_singleton a))
  have h2 : ∀ a : ℝ, ∀ᵐ x : ℝ × ℝ, x.2 ≠ a := fun a => by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ y : ℝ, y ≠ a from measure_eq_zero_iff_ae_notMem.1 (measure_singleton a))
  exact (ae_all_iff.2 fun i => h1 _).and (ae_all_iff.2 fun l => h2 _)

lemma mem_cell_iff {p : ℤ × ℤ} (hl : colIndex S p < mm S) {x : ℝ × ℝ} (hx : x ∈ strip) (ho : OffMesh S x) :
    x ∈ cell S p ↔ rowIndex S p = jx (kk S) x.1 ∧ colIndex S p = iy (mm S) x.2 := by
  obtain ⟨h1, h2, h3⟩ : 0 < x.1 ∧ 0 < x.2 ∧ x.2 < Real.pi := hx
  rw [eq_comm (b := jx _ _), eq_comm (b := iy _ _), jx_iff (kk_pos S) h1, iy_iff (mm_pos S) h2 h3 hl]
  change (_ ∈ Ioo (rs (kk S) _) (rs (kk S) _) ∧ _ ∈ Ioo (mt (mm S) _) (mt (mm S) _)) ↔ _
  constructor
  · exact fun h => ⟨Ioo_subset_Ico_self h.1, Ioo_subset_Ico_self h.2⟩
  · exact fun h => ⟨⟨lt_of_le_of_ne h.1.1 (ho.1 _).symm, h.1.2⟩, ⟨lt_of_le_of_ne h.2.1 (ho.2 _).symm, h.2.2⟩⟩

lemma col_lt {p : ℤ × ℤ} (hp : p ∈ gridSite S o₂ o₃ o₄ o₅) : colIndex S p < mm S := by
  have h' := mem_gridSite.1 hp
  unfold colIndex mm; omega

/-- The value of a step function at a point off the mesh. -/
lemma stepFun_eq (h23 : (o₂ + o₃) % 2 = 0) {ε : ℕ} (hε : ε ≤ 1) (ξ : ℤ × ℤ → ℝ) {x : ℝ × ℝ} (hx : x ∈ strip) (ho : OffMesh S x) :
    stepFun S (gridSite S o₂ o₃ o₄ o₅) (decide (ε = 1)) ξ x =
      if sit S ε (jx (kk S) x.1) (iy (mm S) x.2) ∈ gridSite S o₂ o₃ o₄ o₅ then
        ξ (sit S ε (jx (kk S) x.1) (iy (mm S) x.2)) / √(ar S (jx (kk S) x.1) (iy (mm S) x.2)) else 0 := by
  classical
  unfold stepFun
  have key : ∀ p ∈ gridSite S o₂ o₃ o₄ o₅, isSource S p = decide (ε = 1) →
      p ≠ sit S ε (jx (kk S) x.1) (iy (mm S) x.2) → (cell S p).indicator (fun _ => ξ p / √(cellArea S p)) x = 0 := by
    intro p hp hs hne
    refine indicator_of_notMem (fun h => hne ?_) _
    obtain ⟨h1, h2⟩ := (mem_cell_iff (col_lt hp) hx ho).1 h
    rw [← h1, ← h2]; exact site_eq h23 hε hp hs
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem _ (Finset.mem_filter.2 ⟨h, (sit_index hε).2.2⟩) fun p hp hne =>
      key p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2 hne,
      indicator_of_mem ((mem_cell_iff (col_lt h) hx ho).2 ⟨(sit_index hε).1, (sit_index hε).2.1⟩), cellArea_sit hε]
  · exact Finset.sum_eq_zero fun p hp => key p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      fun e => h (e ▸ (Finset.mem_filter.1 hp).1)

lemma stepFun_memLp (A : Finset (ℤ × ℤ)) (b : Bool) (ξ : ℤ × ℤ → ℝ) : MemLp (stepFun S A b ξ) 2 (volume.restrict strip) := by
  unfold stepFun
  refine memLp_finsetSum _ fun p _ => ?_
  have hm : MeasurableSet (cell S p) := measurableSet_Ioo.prod measurableSet_Ioo
  refine memLp_indicator_const 2 hm.nullMeasurableSet _ (Or.inr ?_)
  refine ne_top_of_le_ne_top ?_ (Measure.restrict_apply_le _ _)
  unfold cell
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_Ioo_lt_top.ne

/-- Dominated convergence in `L²` of the half-strip. -/
lemma tendsto_L2 {f : ℕ → ℝ × ℝ → ℝ} (hf : ∀ k, MemLp (f k) 2 (volume.restrict strip)) (q : H) {X B : ℝ}
    (hb : ∀ᶠ k in atTop, ∀ᵐ x ∂(volume.restrict strip), |f k x| ≤ if x.1 ≤ X then B else 0)
    (hl : ∀ᵐ x ∂(volume.restrict strip), Tendsto (fun k => f k x) atTop (𝓝 (q x))) :
    Tendsto (fun k => (hf k).toLp (f k)) atTop (𝓝 q) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hq := Lp.memLp q
  have e : ∀ k, ‖(hf k).toLp (f k) - q‖ ^ 2 = ∫ x in strip, (f k x - q x) ^ 2 := fun k => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((hf k).toLp (f k)) q, (hf k).coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
    simp [pow_two]
  have hlim : Tendsto (fun k => ∫ x in strip, (f k x - q x) ^ 2) atTop (𝓝 (∫ _ in strip, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ × ℝ => (if x.1 ≤ X then 2 * B ^ 2 else 0) + 2 * q x ^ 2)
      (Eventually.of_forall fun k => (((hf k).aestronglyMeasurable.sub hq.aestronglyMeasurable).pow 2)) ?_ ((bound_integrable X _).add (hq.integrable_sq.const_mul 2)) ?_
    · filter_upwards [hb] with k hk
      filter_upwards [hk] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h2 : f k x ^ 2 ≤ if x.1 ≤ X then B ^ 2 else 0 := by
        split_ifs at hx ⊢
        · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
        · rw [abs_nonpos_iff.1 hx]; simp
      split_ifs at h2 ⊢ <;> nlinarith [sq_nonneg (f k x + q x)]
    · filter_upwards [hl] with x hx
      have := (hx.sub_const (q x)).pow 2
      simpa using this
  rw [integral_zero] at hlim
  have h := hlim.sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr fun k => by rw [← e k, Real.sqrt_sq (norm_nonneg _)]

end

end HalfStrip.Sampling
