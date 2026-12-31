/-
Helpers for `ThreeSpin.Intercept`: lists of eigenvalues with multiplicities, and the first-order perturbation
of a cluster of eigenvalues of `H U + K + O(1/H)` near `H ν`.
-/
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace ThreeSpin

namespace Icpt

open Finset Module Module.End

/-! ### Two increasing lists with the same multiplicities -/

lemma multiset_eq_of_card {m n : ℕ} {f : Fin m → ℝ} {g : Fin n → ℝ}
    (h : ∀ x : ℝ, #{i | f i = x} = #{i | g i = x}) :
    (univ : Finset (Fin m)).val.map f = (univ : Finset (Fin n)).val.map g := by
  classical
  ext x
  have h1 := h x
  rw [Multiset.count_map, Multiset.count_map]
  simp only [eq_comm (a := x)]
  exact h1

lemma list_unique {m n : ℕ} {f : Fin m → ℝ} {g : Fin n → ℝ} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ x : ℝ, #{i | f i = x} = #{i | g i = x}) : ∃ e : m = n, ∀ i, f i = g (Fin.cast e i) := by
  have h1 := multiset_eq_of_card h
  have e : m = n := by simpa using congrArg Multiset.card h1
  subst e
  refine ⟨rfl, fun i => ?_⟩
  have h2 : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe]
    have k : ∀ f : Fin m → ℝ, ((List.ofFn f : List ℝ) : Multiset ℝ) = (univ : Finset (Fin m)).val.map f :=
      fun f => by rw [← Fin.univ_val_map]
    rw [k, k, h1]
  have h3 : List.ofFn f = List.ofFn g :=
    h2.eq_of_pairwise' (List.pairwise_ofFn.2 fun i j hij => hf hij.le) (List.pairwise_ofFn.2 fun i j hij => hg hij.le)
  exact congrFun (List.ofFn_injective h3) i

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ### Counting by test spaces -/

section Count

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V) {f : ι → ℝ} {T : V →ₗ[ℂ] V}

/-- The span of a part of an orthonormal basis. -/
noncomputable def specS (s : Finset ι) : Submodule ℂ V := Submodule.span ℂ (Set.range fun i : s => b i)

lemma finrank_specS (s : Finset ι) : finrank ℂ ↥(specS b s) = #s := by
  rw [specS, finrank_span_eq_card, Fintype.card_coe]
  exact b.orthonormal.linearIndependent.comp _ Subtype.val_injective

lemma specS_inner {s : Finset ι} {v : V} (hv : v ∈ specS b s) {i : ι} (hi : i ∉ s) : inner ℂ (b i) v = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact b.orthonormal.2 fun h => hi (h ▸ j.2)
  | zero => exact inner_zero_right _
  | add x y _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
  | smul c x _ h => rw [inner_smul_right, h, mul_zero]

lemma norm_sq_basis (v : V) : ‖v‖ ^ 2 = ∑ i, ‖inner ℂ (b i) v‖ ^ 2 := (b.sum_sq_norm_inner_right v).symm

lemma form_basis (hT : T.IsSymmetric) (hb : ∀ i, T (b i) = (f i : ℂ) • b i) (v : V) :
    (inner ℂ v (T v)).re = ∑ i, f i * ‖inner ℂ (b i) v‖ ^ 2 := by
  rw [← b.sum_inner_mul_inner v (T v), Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← hT, hb, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm v (b i)]
  rw [show (starRingEnd ℂ) (inner ℂ (b i) v) * ((f i : ℂ) * inner ℂ (b i) v) =
    (f i : ℂ) * (inner ℂ (b i) v * (starRingEnd ℂ) (inner ℂ (b i) v)) by ring, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma form_ge (hT : T.IsSymmetric) (hb : ∀ i, T (b i) = (f i : ℂ) • b i) {s : Finset ι} {x : ℝ}
    (hs : ∀ i ∈ s, x ≤ f i) {v : V} (hv : v ∈ specS b s) : x * ‖v‖ ^ 2 ≤ (inner ℂ v (T v)).re := by
  rw [form_basis b hT hb, norm_sq_basis b, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hs i hi) (by positivity)
  · rw [specS_inner b hv hi]; simp

lemma form_le (hT : T.IsSymmetric) (hb : ∀ i, T (b i) = (f i : ℂ) • b i) {s : Finset ι} {x : ℝ}
    (hs : ∀ i ∈ s, f i ≤ x) {v : V} (hv : v ∈ specS b s) : (inner ℂ v (T v)).re ≤ x * ‖v‖ ^ 2 := by
  rw [form_basis b hT hb, norm_sq_basis b, mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ s
  · exact mul_le_mul_of_nonneg_right (hs i hi) (by positivity)
  · rw [specS_inner b hv hi]; simp

/-- A space on which the form is above `x` is no larger than the number of the eigenvalues above `x`. -/
theorem count_gt [FiniteDimensional ℂ V] (hT : T.IsSymmetric) (hb : ∀ i, T (b i) = (f i : ℂ) • b i) {x : ℝ}
    (W : Submodule ℂ V) (hW : ∀ v ∈ W, v ≠ 0 → x * ‖v‖ ^ 2 < (inner ℂ v (T v)).re) :
    finrank ℂ ↥W ≤ #{i | x < f i} := by
  have hd : Disjoint W (specS b {i | ¬x < f i}) := by
    rw [Submodule.disjoint_def]
    intro v h1 h2
    by_contra h0
    exact absurd (form_le b hT hb (fun i hi => not_lt.1 (mem_filter.1 hi).2) h2) (not_le.2 (hW v h1 h0))
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hd
  rw [finrank_specS, finrank_eq_card_basis b.toBasis] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset ι)) fun i => x < f i
  rw [card_univ] at h2
  omega

end Count

/-! ### The comparison -/

lemma quad_pos {A B k R W : ℝ} (hA : 0 < A) (hAB : k ^ 2 < A * B) (h : R ≠ 0 ∨ W ≠ 0) :
    0 < A * R ^ 2 + B * W ^ 2 - 2 * k * R * W := by
  by_contra hn
  push Not at hn
  have h1 : (A * R - k * W) ^ 2 + (A * B - k ^ 2) * W ^ 2 ≤ 0 := by nlinarith
  have h2 : W = 0 := by
    by_contra hW
    have : 0 < (A * B - k ^ 2) * W ^ 2 := mul_pos (by linarith) (by positivity)
    nlinarith [sq_nonneg (A * R - k * W)]
  subst h2
  have hR := h.resolve_right (by simp)
  have : 0 < A * R ^ 2 := by positivity
  nlinarith

lemma re_inner_le (x y : V) : |(inner ℂ x y).re| ≤ ‖x‖ * ‖y‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y)

section Compare

variable [FiniteDimensional ℂ V] {ι₁ ι₂ ι₃ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  {U K h : V →ₗ[ℂ] V} {ν : ℝ}

/-- The eigenvalues of `h` above `H ν + y` are at least as many as those of `U` above `ν` and those of the
compression of `K` above `y + c`. -/
theorem compare_gt (hU : U.IsSymmetric) (hK : K.IsSymmetric) (hh : h.IsSymmetric)
    (b : OrthonormalBasis ι₁ ℂ V) {μ : ι₁ → ℝ} (hb : ∀ i, U (b i) = (μ i : ℂ) • b i)
    {k : eigenspace U (ν : ℂ) →ₗ[ℂ] eigenspace U (ν : ℂ)} (hk : k.IsSymmetric)
    (hkK : ∀ v w : eigenspace U (ν : ℂ), inner ℂ v (k w) = inner ℂ (v : V) (K w))
    (c : OrthonormalBasis ι₂ ℂ (eigenspace U (ν : ℂ))) {κ : ι₂ → ℝ} (hc : ∀ i, k (c i) = (κ i : ℂ) • c i)
    (d : OrthonormalBasis ι₃ ℂ V) {f : ι₃ → ℝ} (hd : ∀ i, h (d i) = (f i : ℂ) • d i)
    {H g N ε e y δ : ℝ} (hH : 0 ≤ H) (hg : ∀ i, ν < μ i → ν + g ≤ μ i) (hN : ∀ v, ‖K v‖ ≤ N * ‖v‖)
    (hε : ∀ v, ‖h v - (H : ℂ) • U v - K v‖ ≤ ε * ‖v‖) (hy : y ≤ δ * H) (he : ε < e)
    (hgap : N ^ 2 < (e - ε) * (H * (g - δ) - N - ε)) :
    #{i | ν < μ i} + #{i | y + e < κ i} ≤ #{i | H * ν + y < f i} := by
  set R := (specS c {i | y + e < κ i}).map (eigenspace U (ν : ℂ)).subtype with hR
  set P := specS b {i | ν < μ i} with hP
  have hUr : ∀ r ∈ R, U r = (ν : ℂ) • r := by
    rintro _ ⟨r, -, rfl⟩; exact mem_eigenspace_iff.1 r.2
  have horth : ∀ r ∈ R, ∀ w ∈ P, inner ℂ r w = 0 := by
    intro r hr w hw
    rw [← b.sum_inner_mul_inner r w]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : ν < μ i
    · have h1 := hU r (b i)
      rw [hUr r hr, hb, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
      have h2 : ((ν : ℂ) - μ i) * inner ℂ r (b i) = 0 := by linear_combination h1
      have h3 : ((ν : ℂ) - μ i) ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hi.ne
      rw [(mul_eq_zero.1 h2).resolve_left h3, zero_mul]
    · rw [specS_inner b hw (by simpa using hi), mul_zero]
  have hdis : Disjoint P R := by
    rw [Submodule.disjoint_def]
    intro v h1 h2
    exact inner_self_eq_zero.1 (horth v h2 v h1)
  have hfr : finrank ℂ ↥(P ⊔ R) = #{i | ν < μ i} + #{i | y + e < κ i} := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq P R
    rw [hdis.eq_bot, finrank_bot, add_zero, finrank_specS] at h1
    rw [h1, hR, (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).symm.finrank_eq, finrank_specS]
  rw [← hfr]
  refine count_gt d hh hd _ fun v hv hv0 => ?_
  obtain ⟨w, hw, r, hr, rfl⟩ := Submodule.mem_sup.1 hv
  have o1 : inner ℂ r w = 0 := horth r hr w hw
  have o2 : inner ℂ w r = 0 := by rw [← inner_conj_symm, o1, map_zero]
  have hn : ‖w + r‖ ^ 2 = ‖w‖ ^ 2 + ‖r‖ ^ 2 := by
    have := norm_add_sq (𝕜 := ℂ) w r
    rw [o2] at this; simpa using this
  -- the three parts of the form
  have f1 : (inner ℂ (w + r) (U (w + r))).re ≥ (ν + g) * ‖w‖ ^ 2 + ν * ‖r‖ ^ 2 := by
    have e1 : inner ℂ r (U w) = 0 := by
      rw [← hU, hUr r hr, inner_smul_left, o1, mul_zero]
    have e2 := form_ge b hU hb (s := {i | ν < μ i}) (x := ν + g) (fun i hi => hg i (mem_filter.1 hi).2) hw
    have e3 : (inner ℂ r r).re = ‖r‖ ^ 2 := by
      have := inner_self_eq_norm_sq (𝕜 := ℂ) r; simpa using this
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, e1, hUr r hr, inner_smul_right, inner_smul_right,
      o2, mul_zero, add_zero, zero_add, Complex.add_re, Complex.re_ofReal_mul, e3]
    linarith
  have f2 : (inner ℂ (w + r) (K (w + r))).re ≥ (y + e) * ‖r‖ ^ 2 - N * ‖w‖ ^ 2 - 2 * N * ‖r‖ * ‖w‖ := by
    have e1 : (y + e) * ‖r‖ ^ 2 ≤ (inner ℂ r (K r)).re := by
      obtain ⟨r', hr', rfl⟩ := hr
      have := form_ge c hk hc (s := {i | y + e < κ i}) (x := y + e) (fun i hi => (mem_filter.1 hi).2.le) hr'
      rw [hkK] at this
      exact this
    have e2 := (abs_le.1 (re_inner_le w (K w))).1
    have e3 := (abs_le.1 (re_inner_le r (K w))).1
    have e4 : (inner ℂ w (K r)).re = (inner ℂ r (K w)).re := by
      rw [← hK, ← inner_conj_symm, Complex.conj_re]
    have e5 := mul_le_mul_of_nonneg_left (hN w) (norm_nonneg w)
    have e6 := mul_le_mul_of_nonneg_left (hN w) (norm_nonneg r)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re, Complex.add_re, e4]
    nlinarith
  have f3 : (inner ℂ (w + r) (h (w + r) - (H : ℂ) • U (w + r) - K (w + r))).re ≥ -(ε * (‖w‖ ^ 2 + ‖r‖ ^ 2)) := by
    have e2 := (abs_le.1 (re_inner_le (w + r) (h (w + r) - (H : ℂ) • U (w + r) - K (w + r)))).1
    have e5 := mul_le_mul_of_nonneg_left (hε (w + r)) (norm_nonneg (w + r))
    have e6 : ‖w + r‖ * (ε * ‖w + r‖) = ε * (‖w‖ ^ 2 + ‖r‖ ^ 2) := by rw [← hn]; ring
    linarith
  have f4 : (inner ℂ (w + r) (h (w + r))).re = H * (inner ℂ (w + r) (U (w + r))).re +
      (inner ℂ (w + r) (K (w + r))).re + (inner ℂ (w + r) (h (w + r) - (H : ℂ) • U (w + r) - K (w + r))).re := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul]
    ring
  have hne : ‖r‖ ≠ 0 ∨ ‖w‖ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [norm_eq_zero, norm_eq_zero] at hcon
    exact hv0 (by rw [hcon.1, hcon.2, add_zero])
  have hq := quad_pos (sub_pos.2 he) hgap hne
  have f1' := mul_le_mul_of_nonneg_left f1 hH
  have hy' := mul_le_mul_of_nonneg_right hy (sq_nonneg ‖w‖)
  rw [f4, hn]
  nlinarith

/-- The same below `H ν + y`. -/
theorem compare_lt (hU : U.IsSymmetric) (hK : K.IsSymmetric) (hh : h.IsSymmetric)
    (b : OrthonormalBasis ι₁ ℂ V) {μ : ι₁ → ℝ} (hb : ∀ i, U (b i) = (μ i : ℂ) • b i)
    {k : eigenspace U (ν : ℂ) →ₗ[ℂ] eigenspace U (ν : ℂ)} (hk : k.IsSymmetric)
    (hkK : ∀ v w : eigenspace U (ν : ℂ), inner ℂ v (k w) = inner ℂ (v : V) (K w))
    (c : OrthonormalBasis ι₂ ℂ (eigenspace U (ν : ℂ))) {κ : ι₂ → ℝ} (hc : ∀ i, k (c i) = (κ i : ℂ) • c i)
    (d : OrthonormalBasis ι₃ ℂ V) {f : ι₃ → ℝ} (hd : ∀ i, h (d i) = (f i : ℂ) • d i)
    {H g N ε e y δ : ℝ} (hH : 0 ≤ H) (hg : ∀ i, μ i < ν → μ i ≤ ν - g) (hN : ∀ v, ‖K v‖ ≤ N * ‖v‖)
    (hε : ∀ v, ‖h v - (H : ℂ) • U v - K v‖ ≤ ε * ‖v‖) (hy : -(δ * H) ≤ y) (he : ε < e)
    (hgap : N ^ 2 < (e - ε) * (H * (g - δ) - N - ε)) :
    #{i | μ i < ν} + #{i | κ i < y - e} ≤ #{i | f i < H * ν + y} := by
  have hneg : ∀ {W : Type _} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {T : W →ₗ[ℂ] W}, T.IsSymmetric →
      (-T).IsSymmetric := fun hT x y => by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, hT]
  have hL : eigenspace (-U) ((-ν : ℝ) : ℂ) = eigenspace U (ν : ℂ) := by
    ext v
    rw [mem_eigenspace_iff, mem_eigenspace_iff, LinearMap.neg_apply, Complex.ofReal_neg, neg_smul, neg_inj]
  have key : ∀ (L' : Submodule ℂ V), L' = eigenspace U (ν : ℂ) → ∃ (k' : L' →ₗ[ℂ] L')
      (c' : OrthonormalBasis ι₂ ℂ L'), k'.IsSymmetric ∧
      (∀ v w : L', inner ℂ v (k' w) = inner ℂ (v : V) ((-K) w)) ∧ ∀ i, k' (c' i) = ((-κ i : ℝ) : ℂ) • c' i := by
    rintro _ rfl
    refine ⟨-k, c, hneg hk, fun v w => ?_, fun i => ?_⟩
    · rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_right, inner_neg_right, hkK]
    · rw [LinearMap.neg_apply, hc, Complex.ofReal_neg, neg_smul]
  obtain ⟨k', c', h1, h2, h3⟩ := key _ hL
  have h4 := compare_gt (y := -y) (g := g) (N := N) (ε := ε) (e := e) (H := H) (δ := δ) (hneg hU) (hneg hK) (hneg hh) b
    (μ := fun i => -μ i)
    (fun i => by rw [LinearMap.neg_apply, hb, Complex.ofReal_neg, neg_smul]) h1 h2 c' h3 d (f := fun i => -f i)
    (fun i => by rw [LinearMap.neg_apply, hd, Complex.ofReal_neg, neg_smul]) hH
    (fun i hi => by have := hg i (by linarith); linarith)
    (fun v => by rw [LinearMap.neg_apply, norm_neg]; exact hN v)
    (fun v => by
      rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, smul_neg,
        show -h v - -((H : ℂ) • U v) - -K v = -(h v - (H : ℂ) • U v - K v) by abel, norm_neg]
      exact hε v) (by linarith) he hgap
  have e1 : ∀ i, (-ν < -μ i ↔ μ i < ν) := fun i => neg_lt_neg_iff
  have e2 : ∀ i, (-y + e < -κ i ↔ κ i < y - e) := fun i => by constructor <;> intro h <;> linarith
  have e3 : ∀ i, (H * -ν + -y < -f i ↔ f i < H * ν + y) := fun i => by constructor <;> intro h <;> linarith
  simp only [e1, e2, e3] at h4
  exact h4

end Compare

end Icpt

end ThreeSpin
