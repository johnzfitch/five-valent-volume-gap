/-
Compactness of the finite operators in the half-strip, part 2: the mesh of the cells, the widths from below, and sums over the
cells as integrals. The radial mesh has the real constant `K = J + 1/2`.
-/
import HalfStrip.DomainDefs
import SquareRootGrowth.TrialMesh

namespace HalfStrip

open MeasureTheory Set

/-- `K = J + 1/2`. -/
noncomputable def kp (S : ℕ) : ℝ := ((S : ℝ) + 1) / 2
/-- `M = ⌊J⌋ + 1`, the number of the columns. -/
def MM (S : ℕ) : ℕ := S / 2 + 1
/-- The radial index of a point. -/
noncomputable def iS (S : ℕ) (s : ℝ) : ℕ := ⌊kp S * (Real.cosh s - 1) / 2⌋₊
/-- The angular index of a point. -/
noncomputable def iT (S : ℕ) (t : ℝ) : ℕ := SquareRootGrowth.Trial.iy (MM S) t

lemma kp_pos (S : ℕ) : 0 < kp S := by unfold kp; positivity
lemma MM_pos (S : ℕ) : 1 ≤ MM S := by unfold MM; omega
lemma kp_le_MM (S : ℕ) : kp S ≤ MM S := by
  have : (S : ℝ) + 1 ≤ 2 * (MM S : ℕ) := by exact_mod_cast (by unfold MM; omega : S + 1 ≤ 2 * MM S)
  unfold kp; linarith
lemma MM_le_kp (S : ℕ) : (MM S : ℝ) ≤ kp S + 1 / 2 := by
  have : 2 * ((MM S : ℕ) : ℝ) ≤ S + 2 := by exact_mod_cast (by unfold MM; omega : 2 * MM S ≤ S + 2)
  unfold kp; linarith

lemma meshT_eq (S l : ℕ) : meshT S l = SquareRootGrowth.Trial.mt (MM S) l := rfl

lemma mesh_arg (S i : ℕ) : (1 : ℝ) ≤ 1 + 2 * i / kp S := by
  have := kp_pos S
  have : (0 : ℝ) ≤ 2 * i / kp S := by positivity
  linarith

lemma cosh_mesh (S i : ℕ) : Real.cosh (meshS S i) = 1 + 2 * i / kp S := Real.cosh_arcosh (mesh_arg S i)
lemma mesh_nonneg (S i : ℕ) : 0 ≤ meshS S i := Real.arcosh_nonneg (mesh_arg S i)

lemma mesh_step (S i : ℕ) : Real.cosh (meshS S (i + 1)) - Real.cosh (meshS S i) = 2 / kp S := by
  rw [cosh_mesh, cosh_mesh]; push_cast; ring

lemma mesh_lt (S i : ℕ) : meshS S i < meshS S (i + 1) := by
  have h1 := kp_pos S
  have h := mesh_step S i
  have : 0 < 2 / kp S := by positivity
  rw [← abs_of_nonneg (mesh_nonneg S i), ← abs_of_nonneg (mesh_nonneg S (i + 1)), ← Real.cosh_lt_cosh]
  linarith

lemma iS_iff (S : ℕ) {s : ℝ} (hs : 0 < s) (i : ℕ) : iS S s = i ↔ s ∈ Ico (meshS S i) (meshS S (i + 1)) := by
  have h1 := kp_pos S
  have h2 : 0 ≤ kp S * (Real.cosh s - 1) / 2 := by
    have := Real.one_le_cosh s
    have : 0 ≤ Real.cosh s - 1 := by linarith
    positivity
  unfold iS
  rw [Nat.floor_eq_iff h2, mem_Ico]
  have e1 : meshS S i ≤ s ↔ (i : ℝ) ≤ kp S * (Real.cosh s - 1) / 2 := by
    rw [← abs_of_nonneg (mesh_nonneg S i), ← abs_of_pos hs, ← Real.cosh_le_cosh, abs_of_pos hs, cosh_mesh]
    rw [show 1 + 2 * (i : ℝ) / kp S ≤ Real.cosh s ↔ 2 * (i : ℝ) / kp S ≤ Real.cosh s - 1 by
      constructor <;> intro h <;> linarith, div_le_iff₀ h1]
    constructor <;> intro h <;> linarith
  have e2 : s < meshS S (i + 1) ↔ kp S * (Real.cosh s - 1) / 2 < (i : ℝ) + 1 := by
    rw [← abs_of_nonneg (mesh_nonneg S (i + 1)), ← abs_of_pos hs, ← Real.cosh_lt_cosh, abs_of_pos hs, cosh_mesh]
    rw [show Real.cosh s < 1 + 2 * ((i + 1 : ℕ) : ℝ) / kp S ↔ Real.cosh s - 1 < 2 * ((i + 1 : ℕ) : ℝ) / kp S by
      constructor <;> intro h <;> linarith, lt_div_iff₀ h1]
    push_cast
    constructor <;> intro h <;> linarith
  rw [e1, e2]

lemma iT_lt (S : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : iT S t < MM S :=
  SquareRootGrowth.Trial.iy_lt (MM_pos S) h0 h1

lemma iT_iff (S : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) {l : ℕ} (hl : l < MM S) :
    iT S t = l ↔ t ∈ Ico (meshT S l) (meshT S (l + 1)) :=
  SquareRootGrowth.Trial.iy_iff (MM_pos S) h0 h1 hl

/-! ### The widths from below -/

lemma sinh_mesh (S i : ℕ) : Real.sinh (meshS S i) = 2 / kp S * √((i : ℝ) * (kp S + i)) := by
  have h1 := kp_pos S
  rw [← Real.sqrt_sq (show 0 ≤ Real.sinh (meshS S i) from Real.sinh_nonneg_iff.2 (mesh_nonneg S i)), Real.sinh_sq, cosh_mesh,
    ← Real.sqrt_sq (show 0 ≤ 2 / kp S by positivity), ← Real.sqrt_mul (by positivity)]
  congr 1; field_simp; ring

/-- The radial width from below. -/
lemma width_s (S i : ℕ) : 1 / √(((i : ℝ) + 1) * (kp S + (i + 1))) ≤ meshS S (i + 1) - meshS S i := by
  have h1 := kp_pos S
  have hlt := mesh_lt S i
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope Real.cosh Real.sinh hlt Real.continuous_cosh.continuousOn
    fun x _ => Real.hasDerivAt_cosh x
  rw [mesh_step, eq_div_iff (sub_pos.2 hlt).ne'] at e
  have h2 := sinh_mesh S (i + 1)
  have h3 : Real.sinh ξ ≤ Real.sinh (meshS S (i + 1)) := Real.sinh_le_sinh.2 hξ.2.le
  push_cast at h2
  set Q := √(((i : ℝ) + 1) * (kp S + (i + 1))) with hQ
  have hQ0 : 0 < Q := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hQ0]
  have h4 : 2 / kp S ≤ 2 / kp S * ((meshS S (i + 1) - meshS S i) * Q) := by
    calc 2 / kp S = _ := e.symm
      _ ≤ 2 / kp S * Q * (meshS S (i + 1) - meshS S i) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_right h3 (sub_pos.2 hlt).le
      _ = _ := by ring
  have h5 : 0 < 2 / kp S := by positivity
  nlinarith

/-- The angular width from below. -/
lemma width_t (S : ℕ) {l : ℕ} (hl : l < MM S) :
    1 / √(((l : ℝ) + 1) * (MM S - l)) ≤ meshT S (l + 1) - meshT S l := by
  have h1 : (0 : ℝ) < MM S := by exact_mod_cast MM_pos S
  have hl' : (l : ℝ) + 1 ≤ MM S := by exact_mod_cast hl
  have hlt := SquareRootGrowth.Trial.mt_lt (MM_pos S) hl
  have hst := SquareRootGrowth.Trial.cos_step (MM_pos S) hl
  have c1 := SquareRootGrowth.Trial.cos_mt (MM_pos S) hl.le
  have c2 := SquareRootGrowth.Trial.cos_mt (MM_pos S) hl
  have r1 := SquareRootGrowth.Trial.mt_mem (MM S) l
  have r2 := SquareRootGrowth.Trial.mt_mem (MM S) (l + 1)
  rw [meshT_eq, meshT_eq]
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope Real.cos (fun x => -Real.sin x) hlt Real.continuous_cos.continuousOn
    fun x _ => Real.hasDerivAt_cos x
  rw [eq_div_iff (sub_pos.2 hlt).ne'] at e
  have hξ0 : 0 ≤ ξ := r1.1.trans hξ.1.le
  have hξp : ξ ≤ Real.pi := hξ.2.le.trans r2.2
  have q1 : Real.cos ξ ≤ 1 - 2 * l / MM S := by rw [← c1]; exact Real.cos_le_cos_of_nonneg_of_le_pi r1.1 hξp hξ.1.le
  have q2 : 1 - 2 * ((l + 1 : ℕ) : ℝ) / MM S ≤ Real.cos ξ := by
    rw [← c2]; exact Real.cos_le_cos_of_nonneg_of_le_pi hξ0 r2.2 hξ.2.le
  set Q := √(((l : ℝ) + 1) * (MM S - l)) with hQ
  have hQ0 : 0 < Q := Real.sqrt_pos.2 (mul_pos (by positivity) (by linarith))
  have h3 : Real.sin ξ ≤ 2 / MM S * Q := by
    rw [← Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi hξ0 hξp), Real.sin_sq, hQ,
      show 2 / (MM S : ℝ) = √((2 / MM S) ^ 2) from (Real.sqrt_sq (by positivity)).symm, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have p1 : 1 - Real.cos ξ ≤ 2 / MM S * (l + 1) := by
      push_cast at q2
      have : 2 * ((l : ℝ) + 1) / MM S = 2 / MM S * (l + 1) := by ring
      linarith
    have p2 : 1 + Real.cos ξ ≤ 2 / MM S * (MM S - l) := by
      have : 2 / (MM S : ℝ) * (MM S - l) = 2 - 2 * l / MM S := by field_simp
      linarith
    have p3 := Real.neg_one_le_cos ξ
    calc 1 - Real.cos ξ ^ 2 = (1 - Real.cos ξ) * (1 + Real.cos ξ) := by ring
      _ ≤ 2 / MM S * (l + 1) * (2 / MM S * (MM S - l)) :=
          mul_le_mul p1 p2 (by linarith) (by positivity)
      _ = _ := by ring
  rw [div_le_iff₀ hQ0]
  have h5 : 0 < 2 / (MM S : ℝ) := by positivity
  have h6 := mul_le_mul_of_nonneg_right h3 (sub_pos.2 hlt).le
  nlinarith

/-- The area of a cell by its indices. -/
noncomputable def ar (S j m : ℕ) : ℝ := (meshS S (j + 1) - meshS S j) * (meshT S (m + 1) - meshT S m)

lemma ar_ge (S j : ℕ) {m : ℕ} (hm : m < MM S) :
    1 / √(((j : ℝ) + 1) * (kp S + (j + 1)) * (((m : ℝ) + 1) * (MM S - m))) ≤ ar S j m := by
  have hm' : (m : ℝ) + 1 ≤ MM S := by exact_mod_cast hm
  have h1 := width_s S j
  have h2 := width_t S hm
  have h3 := kp_pos S
  rw [Real.sqrt_mul (by positivity), ← one_div_mul_one_div]
  exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

lemma ar_pos (S j : ℕ) {m : ℕ} (hm : m < MM S) : 0 < ar S j m :=
  mul_pos (sub_pos.2 (mesh_lt S j)) (sub_pos.2 (SquareRootGrowth.Trial.mt_lt (MM_pos S) hm))

/-! ### Step functions -/

lemma meas_strip : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo

lemma meas_iS (S : ℕ) : Measurable (iS S) :=
  Nat.measurable_floor.comp (((Real.measurable_cosh.sub_const 1).const_mul (kp S)).div_const 2)

lemma meas_iT (S : ℕ) : Measurable (iT S) :=
  Nat.measurable_floor.comp (((measurable_const.sub Real.measurable_cos).const_mul (MM S : ℝ)).div_const 2)

/-- Every function of the two indices is measurable. -/
lemma meas_step (S : ℕ) (f : ℕ → ℕ → ℝ) : Measurable fun p : ℝ × ℝ => f (iS S p.1) (iT S p.2) :=
  (measurable_of_countable (fun q : ℕ × ℕ => f q.1 q.2)).comp
    (((meas_iS S).comp measurable_fst).prodMk ((meas_iT S).comp measurable_snd))

/-- A cell with its lower sides. -/
def cel (S j m : ℕ) : Set (ℝ × ℝ) := Ico (meshS S j) (meshS S (j + 1)) ×ˢ Ico (meshT S m) (meshT S (m + 1))

lemma cel_vol (S j : ℕ) {m : ℕ} (hm : m < MM S) : (volume.restrict strip).real (cel S j m) = ar S j m ∧
    (volume.restrict strip) (cel S j m) ≠ ⊤ := by
  have h1 := mesh_lt S j
  have h2 := SquareRootGrowth.Trial.mt_lt (MM_pos S) hm
  have r1 := SquareRootGrowth.Trial.mt_mem (MM S) m
  have r2 := SquareRootGrowth.Trial.mt_mem (MM S) (m + 1)
  have hv : volume (cel S j m) = ENNReal.ofReal (ar S j m) := by
    unfold cel ar
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul (sub_pos.2 h1).le]
  have hI : Ioo (meshS S j) (meshS S (j + 1)) ×ˢ Ioo (meshT S m) (meshT S (m + 1)) ⊆ cel S j m ∩ strip := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨⟨hx.1.le, hx.2⟩, ⟨hy.1.le, hy.2⟩⟩, (mesh_nonneg S j).trans_lt hx.1, r1.1.trans_lt hy.1, hy.2.trans_le r2.2⟩
  have hv2 : volume (Ioo (meshS S j) (meshS S (j + 1)) ×ˢ Ioo (meshT S m) (meshT S (m + 1))) = ENNReal.ofReal (ar S j m) := by
    unfold ar
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_pos.2 h1).le]
  have hm : MeasurableSet (cel S j m) := measurableSet_Ico.prod measurableSet_Ico
  have e : (volume.restrict strip) (cel S j m) = ENNReal.ofReal (ar S j m) := by
    rw [Measure.restrict_apply hm]
    exact le_antisymm (hv ▸ measure_mono inter_subset_left) (hv2 ▸ measure_mono hI)
  refine ⟨?_, by rw [e]; exact ENNReal.ofReal_ne_top⟩
  rw [measureReal_def, e, ENNReal.toReal_ofReal]
  exact mul_nonneg (sub_pos.2 h1).le (sub_pos.2 h2).le

/-- **A sum over the cells is an integral over the half-strip.** -/
theorem step_integral (S : ℕ) (f : ℕ → ℕ → ℝ) (I : ℕ) (hf : ∀ j m, I ≤ j → m < MM S → f j m = 0) :
    IntegrableOn (fun p => f (iS S p.1) (iT S p.2)) strip ∧
      ∫ p in strip, f (iS S p.1) (iT S p.2) = ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range (MM S), f j m * ar S j m := by
  have e : ∀ p ∈ strip, f (iS S p.1) (iT S p.2) =
      ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range (MM S), (cel S j m).indicator (fun _ => f j m) p := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hl := iT_lt S ht.1 ht.2
    have key : ∀ j m, m < MM S → (cel S j m).indicator (fun _ => f j m) (s, t) =
        if iS S s = j ∧ iT S t = m then f j m else 0 := by
      intro j m hm
      have h : (s, t) ∈ cel S j m ↔ iS S s = j ∧ iT S t = m := by rw [iS_iff S hs, iT_iff S ht.1 ht.2 hm]; rfl
      by_cases h' : (s, t) ∈ cel S j m
      · rw [indicator_of_mem h', ite_eq_left (h.1 h')]
      · rw [indicator_of_notMem h', ite_eq_right (mt h.2 h')]
    dsimp only
    by_cases hi : iS S s < I
    · rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 hi) fun i _ hne =>
          Finset.sum_eq_zero fun l hl => by rw [key _ _ (Finset.mem_range.1 hl), ite_eq_right fun h => hne h.1.symm],
        Finset.sum_eq_single_of_mem _ (Finset.mem_range.2 hl) fun l hl hne => by
          rw [key _ _ (Finset.mem_range.1 hl), ite_eq_right fun h => hne h.2.symm], key _ _ hl, ite_eq_left ⟨rfl, rfl⟩]
    · rw [hf _ _ (not_lt.1 hi) hl, Finset.sum_eq_zero fun i hi' => Finset.sum_eq_zero fun l hl => ?_]
      rw [key _ _ (Finset.mem_range.1 hl), ite_eq_right]
      exact fun h => hi (h.1 ▸ Finset.mem_range.1 hi')
  have hm : ∀ j m, MeasurableSet (cel S j m) := fun _ _ => measurableSet_Ico.prod measurableSet_Ico
  have hint : ∀ j, ∀ m < MM S, Integrable ((cel S j m).indicator fun _ => f j m) (volume.restrict strip) := fun j m hl =>
    (integrable_indicator_iff (hm j m)).2 (integrableOn_const (cel_vol S j hl).2)
  constructor
  · refine IntegrableOn.congr_fun ?_ (fun p hp => (e p hp).symm) meas_strip
    exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun m hl => hint j m (Finset.mem_range.1 hl)
  rw [setIntegral_congr_fun meas_strip e,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun m hl => hint j m (Finset.mem_range.1 hl)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun m hl => hint j m (Finset.mem_range.1 hl)]
  refine Finset.sum_congr rfl fun m hl => ?_
  rw [integral_indicator_const _ (hm j m), (cel_vol S j (Finset.mem_range.1 hl)).1, smul_eq_mul, mul_comm]

end HalfStrip
