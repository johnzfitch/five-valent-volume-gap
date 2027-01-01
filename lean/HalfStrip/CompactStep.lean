/-
Compactness of the finite operators in the half-strip, part 3: a pair of the finite graph as two step functions of an array, and
its norms.
-/
import HalfStrip.CompactLinks
import HalfStrip.CompactMesh
import SquareRootGrowth.DiamCore

namespace HalfStrip

open MeasureTheory Set VolumeGap UniformGap SquareRootGrowth.Diam

/-- The value of the input on a cell. -/
noncomputable def inF (S : ℕ) (w : ℕ → ℕ → ℝ) (j m : ℕ) : ℝ := w (j + 1) (m + 1) / √(Ds S (j + 1) (m + 1) * ar S j m)
/-- The value of the output on a cell. -/
noncomputable def outF (c : Spins) (w : ℕ → ℕ → ℝ) (j m : ℕ) : ℝ :=
  if (j, m) ∈ cls c then √(Do c.S j m) * czZ c w j m / (c.b * √(ar c.S j m)) else 0

/-- Almost every point lies on no line of the mesh. -/
lemma ae_mesh (S : ℕ) : ∀ᵐ p ∂(volume.restrict strip), p ∈ strip ∧ (∀ j, p.1 ≠ meshS S j) ∧ ∀ m, p.2 ≠ meshT S m := by
  refine (ae_restrict_mem meas_strip).and (ae_restrict_of_ae ((ae_all_iff.2 fun j => ?_).and (ae_all_iff.2 fun m => ?_)))
  · exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (meshS S j))
  · exact Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (meshT S m))

section
variable {S o₂ o₃ o₄ o₅ : ℕ}

/-- A step function in terms of the indices of the cell. -/
lemma stepFun_ae (src : Bool) (P : ℕ × ℕ → ℤ × ℤ)
    (h1 : ∀ p, isSource S (P p) = src ∧ rowIndex S (P p) = p.1 ∧ colIndex S (P p) = p.2)
    (h2 : ∀ q ∈ gridSite S o₂ o₃ o₄ o₅, isSource S q = src → P (rowIndex S q, colIndex S q) = q) (ξ : ℤ × ℤ → ℝ) :
    stepFun S (gridSite S o₂ o₃ o₄ o₅) src ξ =ᵐ[volume.restrict strip] fun p =>
      if P (iS S p.1, iT S p.2) ∈ gridSite S o₂ o₃ o₄ o₅ then
        ξ (P (iS S p.1, iT S p.2)) / √(ar S (iS S p.1) (iT S p.2)) else 0 := by
  filter_upwards [ae_mesh S] with p ⟨hp, hs, ht⟩
  have hl := iT_lt S hp.2.1 hp.2.2
  have key : ∀ q ∈ gridSite S o₂ o₃ o₄ o₅, isSource S q = src → (p ∈ cell S q ↔ P (iS S p.1, iT S p.2) = q) := by
    intro q hq hc
    have hm : colIndex S q < MM S := by
      rw [mem_gridSite] at hq; unfold colIndex MM; omega
    have e : p ∈ cell S q ↔ iS S p.1 = rowIndex S q ∧ iT S p.2 = colIndex S q := by
      rw [iS_iff S hp.1, iT_iff S hp.2.1 hp.2.2 hm]
      unfold cell
      constructor
      · rintro ⟨⟨a1, a2⟩, a3, a4⟩; exact ⟨⟨a1.le, a2⟩, a3.le, a4⟩
      · rintro ⟨⟨a1, a2⟩, a3, a4⟩
        exact ⟨⟨lt_of_le_of_ne a1 (hs _).symm, a2⟩, lt_of_le_of_ne a3 (ht _).symm, a4⟩
    rw [e]
    constructor
    · rintro ⟨a, b⟩; rw [a, b, h2 q hq hc]
    · intro h; obtain ⟨-, a, b⟩ := h1 (iS S p.1, iT S p.2); rw [h] at a b; exact ⟨a.symm, b.symm⟩
  unfold stepFun
  obtain ⟨a1, a2, a3⟩ := h1 (iS S p.1, iT S p.2)
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem (P (iS S p.1, iT S p.2)) (Finset.mem_filter.2 ⟨h, a1⟩), indicator_of_mem ((key _ h a1).2 rfl)]
    · unfold cellArea ar; rw [a2, a3]
    · intro q hq hne
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hq
      exact indicator_of_notMem (fun h' => hne ((key q b1 b2).1 h').symm) _
  · refine Finset.sum_eq_zero fun q hq => ?_
    obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hq
    exact indicator_of_notMem (fun h' => h (by rw [(key q b1 b2).1 h']; exact b1)) _

lemma spn_b : (spn S o₂ o₃ o₄ o₅).b = pairSum o₂ o₃ := rfl

/-- **A pair of the finite graph as two step functions of an array.** -/
theorem graph_arr (hc : Fit (spn S o₂ o₃ o₄ o₅)) {q : H × H} (hq : q ∈ finiteGraph S o₂ o₃ o₄ o₅) :
    ∃ w, OnNds (spn S o₂ o₃ o₄ o₅) w ∧ q.1 =ᵐ[volume.restrict strip] (fun p => inF S w (iS S p.1) (iT S p.2)) ∧
      q.2 =ᵐ[volume.restrict strip] fun p => outF (spn S o₂ o₃ o₄ o₅) w (iS S p.1) (iT S p.2) := by
  obtain ⟨ξ, h1, h2⟩ := hq
  refine ⟨arr (spn S o₂ o₃ o₄ o₅) ξ, arr_on _ _, h1.trans ((stepFun_ae true (srcP S) (src_col S)
    (fun q hq h => src_surj hc hq h) ξ).trans (Filter.Eventually.of_forall fun p => ?_)), h2.trans ((stepFun_ae false (outP S)
      (out_col S) (fun q hq h => out_surj hc hq h) _).trans (Filter.Eventually.of_forall fun p => ?_))⟩
  · dsimp only [inF]
    split_ifs with h
    · rw [arr_succ hc ξ h, Real.sqrt_mul (Ds_pos _ _ _).le]
      have := Real.sqrt_pos.2 (Ds_pos S (iS S p.1 + 1) (iT S p.2 + 1))
      field_simp
    · rw [arr_on _ _ _ _ (mt (src_mem hc _ _).2 h), zero_div]
  · dsimp only [outF]
    by_cases h : (iS S p.1, iT S p.2) ∈ cls (spn S o₂ o₃ o₄ o₅)
    · rw [ite_eq_left h, ite_eq_left ((out_mem hc _ _).2 h), finiteOp_arr hc ξ h, spn_b, div_div]; rfl
    · rw [ite_eq_right h, ite_eq_right (mt (out_mem hc _ _).1 h)]

end

/-- A bound for all indices. -/
def bx (c : Spins) : ℕ := c.S + c.a₂ + c.a₃ + c.a₄ + c.a₅ + 2

lemma nds_bx {c : Spins} (hc : Fit c) {j m : ℕ} (h : (j + 1, m + 1) ∈ nds c) : j < bx c ∧ m < MM c.S := by
  have h1 := Finset.mem_product.1 (Finset.mem_filter.1 h).1
  have h2 := (mem_nds hc).1 h
  simp only [Finset.mem_range] at h1
  unfold bx MM; omega

lemma cls_bx {c : Spins} (hc : Fit c) {j m : ℕ} (h : (j, m) ∈ cls c) : j < bx c ∧ m < MM c.S := by
  have h1 := Finset.mem_product.1 (Finset.mem_filter.1 h).1
  have h2 := (mem_cls hc).1 h
  simp only [Finset.mem_range] at h1
  unfold bx MM; omega

lemma sum_nds {c : Spins} (hc : Fit c) (f : ℕ → ℕ → ℝ) : ∑ p ∈ nds c, f p.1 p.2 =
    ∑ j ∈ Finset.range (bx c), ∑ m ∈ Finset.range (MM c.S), if (j + 1, m + 1) ∈ nds c then f (j + 1) (m + 1) else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine (Finset.sum_bij (fun p _ => (p.1 + 1, p.2 + 1)) (fun p hp => (Finset.mem_filter.1 hp).2) ?_ ?_ fun _ _ => rfl).symm
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h; simp only [Prod.mk.injEq] at h ⊢; omega
  · rintro ⟨i, l⟩ hp
    obtain ⟨g1, g2, -⟩ := (mem_nds hc).1 hp
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have := nds_bx hc hp
    exact ⟨(j, m), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 this.1, Finset.mem_range.2 this.2⟩, hp⟩, rfl⟩

lemma sum_cls {c : Spins} (hc : Fit c) (f : ℕ → ℕ → ℝ) : ∑ p ∈ cls c, f p.1 p.2 =
    ∑ j ∈ Finset.range (bx c), ∑ m ∈ Finset.range (MM c.S), if (j, m) ∈ cls c then f j m else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext ⟨j, m⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => ⟨cls_bx hc h, h⟩, fun h => h.2⟩

lemma norm_sq_eq (f : H) {g : ℝ × ℝ → ℝ} (h : f =ᵐ[volume.restrict strip] g) : ‖f‖ ^ 2 = ∫ p in strip, g p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (h.mono fun p hp => ?_)
  simp only [hp, inner_self_eq_norm_sq_to_K]; simp

lemma inF_sq {c : Spins} {w : ℕ → ℕ → ℝ} (hw : OnNds c w) (j : ℕ) {m : ℕ} (hm : m < MM c.S) :
    inF c.S w j m ^ 2 * ar c.S j m =
      if (j + 1, m + 1) ∈ nds c then w (j + 1) (m + 1) ^ 2 / Ds c.S (j + 1) (m + 1) else 0 := by
  have ha := ar_pos c.S j hm
  have hD := Ds_pos c.S (j + 1) (m + 1)
  unfold inF
  split_ifs with h
  · rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp
  · rw [hw _ _ h]; simp

lemma outF_sq {c : Spins} (w : ℕ → ℕ → ℝ) (j : ℕ) {m : ℕ} (hm : m < MM c.S) :
    outF c w j m ^ 2 * ar c.S j m = if (j, m) ∈ cls c then Do c.S j m * czZ c w j m ^ 2 / c.b ^ 2 else 0 := by
  have ha := ar_pos c.S j hm
  have hD := Do_pos c.S j m
  unfold outF
  split_ifs
  · rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hD.le, Real.sq_sqrt ha.le]; field_simp
  · ring

lemma inF_far {c : Spins} (hc : Fit c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) {j m : ℕ} (hj : bx c ≤ j) : inF c.S w j m = 0 := by
  unfold inF; rw [hw _ _ fun h => absurd (nds_bx hc h).1 (not_lt.2 hj), zero_div]

lemma outF_far {c : Spins} (hc : Fit c) (w : ℕ → ℕ → ℝ) {j m : ℕ} (hj : bx c ≤ j) : outF c w j m = 0 :=
  ite_eq_right fun h => absurd (cls_bx hc h).1 (not_lt.2 hj)

/-- The norm of the input. -/
theorem norm_in {c : Spins} (hc : Fit c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) {f : H}
    (h : f =ᵐ[volume.restrict strip] fun p => inF c.S w (iS c.S p.1) (iT c.S p.2)) : ‖f‖ ^ 2 = massD c w := by
  rw [norm_sq_eq f h, (step_integral c.S (fun j m => inF c.S w j m ^ 2) (bx c)
    fun j m hj _ => by rw [inF_far hc hw hj]; ring).2]
  unfold massD
  rw [sum_nds hc fun i l => w i l ^ 2 / Ds c.S i l]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m hm => inF_sq hw j (Finset.mem_range.1 hm)

/-- The norm of the output. -/
theorem norm_out {c : Spins} (hc : Fit c) (hb : 0 < c.b) (w : ℕ → ℕ → ℝ) {f : H}
    (h : f =ᵐ[volume.restrict strip] fun p => outF c w (iS c.S p.1) (iT c.S p.2)) : ‖f‖ = et c w := by
  have h1 : ‖f‖ ^ 2 = forceD c w / c.b ^ 2 := by
    rw [norm_sq_eq f h, (step_integral c.S (fun j m => outF c w j m ^ 2) (bx c)
      fun j m hj _ => by rw [outF_far hc w hj]; ring).2]
    unfold forceD
    rw [Finset.sum_div, sum_cls hc fun j m => Do c.S j m * czZ c w j m ^ 2 / c.b ^ 2]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m hm => outF_sq w j (Finset.mem_range.1 hm)
  unfold et
  rw [← Real.sqrt_sq (norm_nonneg f), h1, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hb.le]

/-- The squared input norm beyond a cut-off. -/
theorem tail_in {c : Spins} (hc : Fit c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) (R : ℝ) :
    ∫ p in strip, (if R * kap c < iS c.S p.1 + 1 then inF c.S w (iS c.S p.1) (iT c.S p.2) ^ 2 else 0) = tailM c w R := by
  rw [(step_integral c.S (fun j m => if R * kap c < (j : ℝ) + 1 then inF c.S w j m ^ 2 else 0) (bx c)
    fun j m hj _ => by rw [inF_far hc hw hj]; simp).2]
  unfold tailM
  rw [Finset.sum_filter, sum_nds hc fun i l => if R * kap c < (i : ℝ) then w i l ^ 2 / Ds c.S i l else 0]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m hm => ?_
  rw [ite_mul, zero_mul, inF_sq hw j (Finset.mem_range.1 hm)]
  push_cast
  split_ifs <;> rfl

end HalfStrip
