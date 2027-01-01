/-
Min-max values of a graph that is the isometric image of a symmetric matrix with two colours, and the finite graph as such an image.
-/
import HalfStrip.OperatorMatrix
import HalfStrip.OperatorCells
import HalfStrip.Abstract

namespace HalfStrip.Op

open Matrix SquareRootGrowth SquareRootGrowth.Diam VolumeGap

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {col : ι → Bool}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [Fintype ι] [DecidableEq ι] in
lemma finrank_map_src {V : Type*} [AddCommGroup V] [Module ℝ V] {T : (ι → ℝ) →ₗ[ℝ] V} (hT : ∀ x ∈ srcVec col, T x = 0 → x = 0)
    {W : Submodule ℝ (ι → ℝ)} (hW : W ≤ srcVec col) : Module.finrank ℝ (W.map T) = Module.finrank ℝ W := by
  have h1 : LinearMap.range (T.comp W.subtype) = W.map T := by rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← h1]
  refine LinearMap.finrank_range_of_inj ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  exact fun x hx => Subtype.ext (hT x (hW x.2) hx)

/-- `T` is an isometry from the vectors `x` on one colour onto the graph of `x ↦ M x / r`. -/
structure IsImage (M : Matrix ι ι ℝ) (col : ι → Bool) (r : ℝ) (T : (ι → ℝ) →ₗ[ℝ] E × F) (G : Submodule ℝ (E × F)) : Prop where
  range : G = (srcVec col).map T
  fst : ∀ x ∈ srcVec col, ‖(T x).1‖ ^ 2 = x ⬝ᵥ x
  snd : ∀ x ∈ srcVec col, (r * ‖(T x).2‖) ^ 2 = M *ᵥ x ⬝ᵥ M *ᵥ x

variable {r : ℝ} {T : (ι → ℝ) →ₗ[ℝ] E × F} {G : Submodule ℝ (E × F)}

omit [DecidableEq ι] in
lemma IsImage.zero_of_fst (h : IsImage M col r T G) {x : ι → ℝ} (hx : x ∈ srcVec col) (h0 : (T x).1 = 0) : x = 0 := by
  have := h.fst x hx
  rw [h0, norm_zero, zero_pow two_ne_zero] at this
  exact dotProduct_self_eq_zero.1 this.symm

omit [DecidableEq ι] in
lemma IsImage.snd_eq_zero (h : IsImage M col r T G) (hr : 0 < r) {x : ι → ℝ} (hx : x ∈ srcVec col) :
    (T x).2 = 0 ↔ M *ᵥ x = 0 := by
  have := h.snd x hx
  rw [← dotProduct_self_eq_zero (v := M *ᵥ x), ← this, pow_eq_zero_iff two_ne_zero, mul_eq_zero, norm_eq_zero]
  exact ⟨Or.inr, fun h => h.resolve_left hr.ne'⟩

omit [DecidableEq ι] in
lemma IsImage.closable (h : IsImage M col r T G) {g : F} (hg : ((0 : E), g) ∈ G) : g = 0 := by
  rw [h.range] at hg
  obtain ⟨x, hx, e⟩ := hg
  have h1 : x = 0 := h.zero_of_fst hx (by rw [e])
  rw [h1, map_zero] at e
  exact (congrArg Prod.snd e).symm

omit [DecidableEq ι] in
lemma IsImage.finrank_ker (h : IsImage M col r T G) (hr : 0 < r) :
    Module.finrank ℝ (graphKer G) = Module.finrank ℝ (srcKer M col) := by
  have h1 : graphKer G = (srcKer M col).map ((LinearMap.fst ℝ E F).comp T) := by
    ext y
    rw [mem_graphKer, h.range]
    constructor
    · rintro ⟨x, hx, e⟩
      exact ⟨x, ⟨hx, (h.snd_eq_zero hr hx).1 (by rw [e])⟩, by simp [e]⟩
    · rintro ⟨x, hx, e⟩
      exact ⟨x, hx.1, Prod.ext e ((h.snd_eq_zero hr hx.1).2 hx.2)⟩
  rw [h1]
  exact finrank_map_src (fun x hx h0 => h.zero_of_fst hx h0) fun x hx => hx.1

omit [DecidableEq ι] in
lemma IsImage.bound_iff (h : IsImage M col r T G) (hr : 0 < r) {C : ℝ} (hC : 0 ≤ C) {x : ι → ℝ} (hx : x ∈ srcVec col) :
    ‖(T x).2‖ ≤ C * ‖(T x).1‖ ↔ M *ᵥ x ⬝ᵥ M *ᵥ x ≤ (r * C) ^ 2 * (x ⬝ᵥ x) := by
  rw [← h.fst x hx, ← h.snd x hx, ← mul_pow, pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_assoc,
    mul_le_mul_iff_right₀ hr]

/-- Subspaces of the graph with a bound, and levels. -/
theorem IsImage.subspace_iff (h : IsImage M col r T G) (hr : 0 < r) (hM : M.IsHermitian) (hcol : ∀ i j, col i = col j → M i j = 0) {C : ℝ}
    (hC : 0 ≤ C) (n : ℕ) : (∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = Module.finrank ℝ (graphKer G) + n ∧
      ∀ q ∈ W, ‖q.2‖ ≤ C * ‖q.1‖) ↔ n ≤ levelCount M (r * C) := by
  have hT : ∀ x ∈ srcVec col, T x = 0 → x = 0 := fun x hx h0 => h.zero_of_fst hx (by rw [h0]; rfl)
  rw [h.finrank_ker hr]
  constructor
  · rintro ⟨W, hW, hd, hb⟩
    have h1 : (srcVec col ⊓ W.comap T).map T = W := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx.2
      · intro hq
        have h2 := hW hq
        rw [h.range] at h2
        obtain ⟨x, hx, rfl⟩ := h2
        exact ⟨x, ⟨hx, hq⟩, rfl⟩
    refine le_levelCount_of_subspace hM hcol (mul_nonneg hr.le hC) (W := srcVec col ⊓ W.comap T) inf_le_left ?_ fun x hx => ?_
    · rw [← finrank_map_src hT inf_le_left, h1, hd]
    · exact (h.bound_iff hr hC hx.1).1 (hb _ hx.2)
  · intro hn
    obtain ⟨W, hW, hd, hb⟩ := exists_subspace_of_le_levelCount hcol hM (mul_nonneg hr.le hC) hn
    obtain ⟨W', hW', hd'⟩ := exists_le_finrank_eq hd
    refine ⟨W'.map T, ?_, (finrank_map_src hT (hW'.trans hW)).trans hd', ?_⟩
    · rw [h.range]; exact Submodule.map_mono (hW'.trans hW)
    · rintro _ ⟨x, hx, rfl⟩
      exact (h.bound_iff hr hC (hW (hW' hx))).2 (hb x (hW' hx))

lemma levelCount_pos {x : ℝ} (h : 0 < levelCount M x) : 0 < x := by
  classical
  unfold levelCount at h
  split_ifs at h
  · obtain ⟨k, hk⟩ := Finset.card_pos.1 h
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
    exact h1.trans_le h2
  · exact absurd h (lt_irrefl _)

open Pointwise in
/-- The min-max values after the kernel are the levels divided by `r`. -/
theorem IsImage.minMaxValue_eq (h : IsImage M col r T G) (hr : 0 < r) (hM : M.IsHermitian) (hcol : ∀ i j, col i = col j → M i j = 0) (i : ℕ) :
    minMaxValue G (Module.finrank ℝ (graphKer G) + i) = level M i / r := by
  have h1 : {x | 0 ≤ x ∧ ∃ W : Submodule ℝ (E × F), W ≤ G ∧ Module.finrank ℝ W = Module.finrank ℝ (graphKer G) + i + 1 ∧
      ∀ q ∈ W, ‖q.2‖ ≤ x * ‖q.1‖} = r⁻¹ • {x | i < levelCount M x} := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hr.ne'), inv_inv, smul_eq_mul]
    constructor
    · rintro ⟨hx, hW⟩
      exact (h.subspace_iff hr hM hcol hx (i + 1)).1 hW
    · intro hx
      have hx0 : 0 ≤ x := (pos_of_mul_pos_right (levelCount_pos (Nat.zero_lt_of_lt hx)) hr.le).le
      exact ⟨hx0, (h.subspace_iff hr hM hcol hx0 (i + 1)).2 hx⟩
  unfold minMaxValue level
  rw [h1, Real.sInf_smul_of_nonneg (inv_nonneg.2 hr.le), smul_eq_mul, div_eq_inv_mul]

/-- Subspaces of the graph and the number of levels. -/
theorem IsImage.exists_level (h : IsImage M col r T G) (hr : 0 < r) (hM : M.IsHermitian) (hcol : ∀ i j, col i = col j → M i j = 0) {i : ℕ}
    (hi : ∃ W ≤ G, Module.finrank ℝ W = Module.finrank ℝ (graphKer G) + i + 1) : ∃ x, i < levelCount M x := by
  obtain ⟨W, hW, hd⟩ := hi
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨c, hc, hcW⟩ := exists_norm_le_fst (W := W) fun g hg => h.closable (hW hg)
  exact ⟨r * c, (h.subspace_iff hr hM hcol hc.le (i + 1)).1 ⟨W, hW, hd, fun q hq => (norm_snd_le q).trans (hcW q hq)⟩⟩

end Abstract

/-! ### The finite graph -/

variable {S o₂ o₃ o₄ o₅ : ℕ}

/-- The colour of the abstract lemmas: `false` at the sources. -/
def siteCol (S o₂ o₃ o₄ o₅ : ℕ) (p : gridSite S o₂ o₃ o₄ o₅) : Bool := !isSource S p

/-- The gauge: the sign changes on the links that change `k`. -/
noncomputable def gauge (p : ℤ × ℤ) : ℝ := if p.2 / 2 % 2 = 0 then 1 else -1

lemma gauge_sq (p : ℤ × ℤ) : gauge p ^ 2 = 1 := by unfold gauge; split_ifs <;> norm_num

lemma gauge_mul (p : ℤ × ℤ) : gauge p * gauge p = 1 := by rw [← pow_two, gauge_sq]

lemma gauge_kernel (x y : ℤ × ℤ → ℝ) (p q : ℤ × ℤ) :
    (if p.2 = q.2 then (1 : ℝ) else -1) * linkKernel x y p q * gauge q = gauge p * linkKernel x y p q := by
  unfold linkKernel gauge
  split_ifs <;> first | omega | ring

/-- The array on the lattice of a vector on the sites, with the gauge. -/
noncomputable def arr (S o₂ o₃ o₄ o₅ : ℕ) : (gridSite S o₂ o₃ o₄ o₅ → ℝ) →ₗ[ℝ] (ℤ × ℤ → ℝ) where
  toFun x p := if h : p ∈ gridSite S o₂ o₃ o₄ o₅ then gauge p * x ⟨p, h⟩ else 0
  map_add' x y := by funext p; simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by funext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

lemma arr_coe (x : gridSite S o₂ o₃ o₄ o₅ → ℝ) (p : gridSite S o₂ o₃ o₄ o₅) : arr S o₂ o₃ o₄ o₅ x p = gauge p * x p := by
  simp [arr]

/-- The finite operator as a linear map. -/
noncomputable def finOp (S o₂ o₃ o₄ o₅ : ℕ) : (ℤ × ℤ → ℝ) →ₗ[ℝ] (ℤ × ℤ → ℝ) where
  toFun := finiteOp S o₂ o₃ o₄ o₅
  map_add' := finiteOp_add S o₂ o₃ o₄ o₅
  map_smul' := finiteOp_smul S o₂ o₃ o₄ o₅

/-- The embedding of the vectors on the sites into the graph. -/
noncomputable def emb (S o₂ o₃ o₄ o₅ : ℕ) : (gridSite S o₂ o₃ o₄ o₅ → ℝ) →ₗ[ℝ] H × H :=
  ((stepCls S (gridSite S o₂ o₃ o₄ o₅) true).comp (arr S o₂ o₃ o₄ o₅)).prod
    ((stepCls S (gridSite S o₂ o₃ o₄ o₅) false).comp ((finOp S o₂ o₃ o₄ o₅).comp (arr S o₂ o₃ o₄ o₅)))

lemma finiteOp_arr {x : gridSite S o₂ o₃ o₄ o₅ → ℝ} (hx : x ∈ srcVec (siteCol S o₂ o₃ o₄ o₅)) (p : gridSite S o₂ o₃ o₄ o₅) :
    finiteOp S o₂ o₃ o₄ o₅ (arr S o₂ o₃ o₄ o₅ x) p = gauge p * (gridMatrix 2 2 S o₂ o₃ o₄ o₅ *ᵥ x) p / (2 * pairSum o₂ o₃) := by
  unfold finiteOp
  rw [Finset.sum_filter, ← Finset.sum_coe_sort, mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with h h'
  · have h1 := gauge_kernel (fun p => |(2 : ℝ)| * gridX S o₂ o₃ p) (fun p => |(2 : ℝ)| * gridD S o₄ o₅ p) p q
    rw [ite_eq_left h', one_mul] at h1
    rw [arr_coe]; unfold gridMatrix gridEntry
    linear_combination x q / (2 * pairSum o₂ o₃) * h1
  · have h1 := gauge_kernel (fun p => |(2 : ℝ)| * gridX S o₂ o₃ p) (fun p => |(2 : ℝ)| * gridD S o₄ o₅ p) p q
    rw [ite_eq_right h'] at h1
    rw [arr_coe]; unfold gridMatrix gridEntry
    linear_combination x q / (2 * pairSum o₂ o₃) * h1
  · rw [hx q (by simp [siteCol, h])]; ring

lemma grid_colour (p q : gridSite S o₂ o₃ o₄ o₅) (h : siteCol S o₂ o₃ o₄ o₅ p = siteCol S o₂ o₃ o₄ o₅ q) :
    gridMatrix 2 2 S o₂ o₃ o₄ o₅ p q = 0 := by
  unfold siteCol isSource at h
  rw [Bool.not_inj_iff, decide_eq_decide] at h
  unfold gridMatrix gridEntry
  exact linkKernel_eq_zero_of_colour (S : ℤ) (by omega)

lemma pairSum_pos (o₂ o₃ : ℕ) : 0 < pairSum o₂ o₃ := by unfold pairSum; positivity

/-- The finite graph is the image of the grid matrix. -/
theorem finite_isImage (S o₂ o₃ o₄ o₅ : ℕ) : IsImage (gridMatrix 2 2 S o₂ o₃ o₄ o₅) (siteCol S o₂ o₃ o₄ o₅) (2 * pairSum o₂ o₃)
    (emb S o₂ o₃ o₄ o₅) (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) := by
  have ha := pairSum_pos o₂ o₃
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · ext q
    rw [mem_span_finiteGraph, mem_finiteGraph]
    constructor
    · rintro ⟨ξ, rfl⟩
      let x : gridSite S o₂ o₃ o₄ o₅ → ℝ := fun p => if isSource S p = true then gauge p * ξ p else 0
      have h1 : ∀ p ∈ gridSite S o₂ o₃ o₄ o₅, isSource S p = true → arr S o₂ o₃ o₄ o₅ x p = ξ p := fun p hp hs => by
        rw [arr_coe x ⟨p, hp⟩]
        simp only [x, hs, ite_true]
        rw [← mul_assoc, gauge_mul, one_mul]
      refine ⟨x, fun p hp => ?_, Prod.ext ?_ ?_⟩
      · have : isSource S p = false := by simpa [siteCol] using hp
        simp [x, this]
      · refine MeasureTheory.Lp.ext ((stepCls_coe _ _ _ _).trans (Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun y => ?_)
          (stepCls_coe _ _ _ _).symm))
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [h1 p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2]
      · have h2 : finiteOp S o₂ o₃ o₄ o₅ (arr S o₂ o₃ o₄ o₅ x) = finiteOp S o₂ o₃ o₄ o₅ ξ := by
          funext p
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [h1 q (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2]
        exact congrArg (stepCls S (gridSite S o₂ o₃ o₄ o₅) false) h2
    · rintro ⟨x, -, rfl⟩
      exact ⟨arr S o₂ o₃ o₄ o₅ x, rfl⟩
  · change ‖stepCls S (gridSite S o₂ o₃ o₄ o₅) true (arr S o₂ o₃ o₄ o₅ x)‖ ^ 2 = _
    rw [stepFun_norm_sq true _ (stepCls_coe S _ true (arr S o₂ o₃ o₄ o₅ x)), Finset.sum_filter, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [arr_coe, mul_pow, gauge_sq]; ring
    · rw [hx p (by simp [siteCol, h])]; ring
  · change (_ * ‖stepCls S (gridSite S o₂ o₃ o₄ o₅) false (finiteOp S o₂ o₃ o₄ o₅ (arr S o₂ o₃ o₄ o₅ x))‖) ^ 2 = _
    rw [mul_pow, stepFun_norm_sq false _ (stepCls_coe S _ false (finiteOp S o₂ o₃ o₄ o₅ (arr S o₂ o₃ o₄ o₅ x))), Finset.sum_filter,
      ← Finset.sum_coe_sort, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [finiteOp_arr hx, div_pow, mul_div_cancel₀ _ (by positivity), mul_pow, gauge_sq]; ring
    · have h1 : (gridMatrix 2 2 S o₂ o₃ o₄ o₅ *ᵥ x) p = 0 := by
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : siteCol S o₂ o₃ o₄ o₅ q = true
        · rw [hx q hq, mul_zero]
        · exact mul_eq_zero_of_left (grid_colour p q (by simp_all [siteCol])) _
      rw [h1]; ring

end HalfStrip.Op
