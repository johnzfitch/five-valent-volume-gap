/-
Counting the eigenvalues of a symmetric operator with approximate eigenvectors: abstract estimates.
-/
import Mathlib

namespace PairingMeasurements.Spec

open Finset Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ} {T : V →ₗ[ℂ] V} (w : OrthonormalBasis (Fin n) ℂ V) {e : Fin n → ℝ}

lemma norm_sq (v : V) : ‖v‖ ^ 2 = ∑ j, ‖inner ℂ (w j) v‖ ^ 2 := (w.sum_sq_norm_inner_right v).symm

lemma inner_expand (u v : V) : inner ℂ u v = ∑ j, star (inner ℂ (w j) u) * inner ℂ (w j) v := by
  rw [← w.sum_inner_mul_inner u v]
  exact sum_congr rfl fun j _ => by rw [Complex.star_def, inner_conj_symm]

/-- The spectral decomposition. -/
structure Dia (T : V →ₗ[ℂ] V) (w : OrthonormalBasis (Fin n) ℂ V) (e : Fin n → ℝ) : Prop where
  sym : T.IsSymmetric
  eig : ∀ j, T (w j) = (e j : ℂ) • w j

variable {w}

lemma Dia.comp (h : Dia T w e) (v : V) (j : Fin n) : inner ℂ (w j) (T v) = e j * inner ℂ (w j) v := by
  rw [← h.sym, h.eig, inner_smul_left, Complex.conj_ofReal]

lemma Dia.form (h : Dia T w e) (v : V) : (inner ℂ v (T v)).re = ∑ j, e j * ‖inner ℂ (w j) v‖ ^ 2 := by
  rw [inner_expand w, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [h.comp, mul_left_comm, Complex.re_ofReal_mul, mul_comm (star _), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- The components with the numbers in `J`. -/
noncomputable def coor (w : OrthonormalBasis (Fin n) ℂ V) (J : Finset (Fin n)) : V →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun j => (innerSL ℂ (w j)).toLinearMap

lemma coor_apply (J : Finset (Fin n)) (v : V) (j : J) : coor w J v j = inner ℂ (w j) v := rfl

/-- The span of the vectors with the numbers in `J`. -/
noncomputable def spec (w : OrthonormalBasis (Fin n) ℂ V) (J : Finset (Fin n)) : Submodule ℂ V := Submodule.span ℂ (Set.range fun j : J => w j)

lemma finrank_spec (J : Finset (Fin n)) : finrank ℂ (spec w J) = J.card := by
  change finrank ℂ (Submodule.span ℂ (Set.range (w ∘ Subtype.val))) = _
  rw [finrank_span_eq_card (w.orthonormal.linearIndependent.comp _ Subtype.val_injective), Fintype.card_coe]

lemma spec_zero {J : Finset (Fin n)} {v : V} (hv : v ∈ spec w J) {j : Fin n} (hj : j ∉ J) : inner ℂ (w j) v = 0 := by
  unfold spec at hv
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact w.orthonormal.2 fun h => hj (h ▸ i.2)
  | zero => exact inner_zero_right _
  | add x y _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
  | smul a x _ h => rw [inner_smul_right, h, mul_zero]

/-- The number of eigenvalues below `E` bounds the dimension. -/
theorem Dia.dim_le (h : Dia T w e) {E : ℝ} {U : Submodule ℂ V} (hU : ∀ v ∈ U, (inner ℂ v (T v)).re ≤ E * ‖v‖ ^ 2) [FiniteDimensional ℂ U] : finrank ℂ U ≤ (univ.filter fun j => e j ≤ E).card := by
  set J := univ.filter fun j => e j ≤ E with hJ
  have hinj : Function.Injective ((coor w J).domRestrict U) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ h0
    have h1 : ∀ j ∈ J, inner ℂ (w j) v = 0 := fun j hj => congrFun h0 ⟨j, hj⟩
    have h2 := hU v hv
    rw [h.form, norm_sq w, mul_sum] at h2
    have h3 : ∀ j ∈ univ, 0 ≤ (e j - E) * ‖inner ℂ (w j) v‖ ^ 2 := fun j _ => by
      by_cases hj : j ∈ J
      · rw [h1 j hj]; simp
      · have : E < e j := by rw [hJ, mem_filter] at hj; push Not at hj; exact hj (mem_univ j)
        exact mul_nonneg (by linarith) (sq_nonneg _)
    have h4 : ∑ j, (e j - E) * ‖inner ℂ (w j) v‖ ^ 2 = 0 := le_antisymm (by simp only [sub_mul, sum_sub_distrib]; linarith) (sum_nonneg h3)
    have h5 : ∀ j, inner ℂ (w j) v = 0 := fun j => by
      by_cases hj : j ∈ J
      · exact h1 j hj
      · have : E < e j := by rw [hJ, mem_filter] at hj; push Not at hj; exact hj (mem_univ j)
        have h6 := (sum_eq_zero_iff_of_nonneg h3).1 h4 j (mem_univ j)
        have h7 := (mul_eq_zero.1 h6).resolve_left (by linarith)
        simpa using h7
    have h6 : ‖v‖ ^ 2 = 0 := by rw [norm_sq w]; exact sum_eq_zero fun j _ => by rw [h5]; simp
    ext; simpa using h6
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

lemma Dia.spec_le (h : Dia T w e) {E : ℝ} {J : Finset (Fin n)} (hJ : ∀ j ∈ J, e j ≤ E) {v : V} (hv : v ∈ spec w J) : (inner ℂ v (T v)).re ≤ E * ‖v‖ ^ 2 := by
  rw [h.form, norm_sq w, mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : j ∈ J
  · exact mul_le_mul_of_nonneg_right (hJ j hj) (sq_nonneg _)
  · rw [spec_zero hv hj]; simp

/-- The components of an approximate eigenvector. -/
lemma Dia.gap (h : Dia T w e) (u : V) {m δ C : ℝ} (hδ : 0 < δ) (hu : ‖T u - (m : ℂ) • u‖ ≤ C) {J : Finset (Fin n)} (hJ : ∀ j ∈ J, δ ≤ |e j - m|) : ∑ j ∈ J, ‖inner ℂ (w j) u‖ ^ 2 ≤ C ^ 2 / δ ^ 2 := by
  rw [le_div_iff₀ (by positivity), sum_mul]
  have h1 : ∑ j ∈ J, ‖inner ℂ (w j) (T u - (m : ℂ) • u)‖ ^ 2 ≤ C ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ J) fun _ _ _ => sq_nonneg _).trans ?_
    rw [← norm_sq w]; exact pow_le_pow_left₀ (norm_nonneg _) hu 2
  refine le_trans (sum_le_sum fun j hj => ?_) h1
  have h2 : inner ℂ (w j) (T u - (m : ℂ) • u) = ((e j - m : ℝ) : ℂ) * inner ℂ (w j) u := by rw [inner_sub_right, h.comp, inner_smul_right]; push_cast; ring
  rw [h2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (hJ j hj) 2) (sq_nonneg _)

/-- An orthonormal family in the span. -/
lemma proj {J : Finset (Fin n)} {ι : Type*} [Fintype ι] {b : ι → V} (hb : Orthonormal ℂ b) (hbJ : ∀ i, b i ∈ spec w J) (u : V) : ∑ i, ‖inner ℂ (b i) u‖ ^ 2 ≤ ∑ j ∈ J, ‖inner ℂ (w j) u‖ ^ 2 := by
  let p : V := ∑ j ∈ J, inner ℂ (w j) u • w j
  have hp : ∀ j, inner ℂ (w j) p = if j ∈ J then inner ℂ (w j) u else 0 := fun j => by
    simp only [p]
    rw [inner_sum]
    simp only [inner_smul_right, w.inner_eq_ite, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq]
  have h1 : ∀ i, inner ℂ (b i) u = inner ℂ (b i) p := fun i => by
    rw [inner_expand w, inner_expand w (b i) p]
    refine sum_congr rfl fun j _ => ?_
    rw [hp]
    split_ifs with hj
    · rfl
    · rw [spec_zero (hbJ i) hj]; simp
  have h2 : ‖p‖ ^ 2 = ∑ j ∈ J, ‖inner ℂ (w j) u‖ ^ 2 := by
    rw [norm_sq w, ← sum_filter_add_sum_filter_not univ (· ∈ J)]
    rw [sum_eq_zero (s := filter (fun j => ¬j ∈ J) univ) fun j hj => by rw [hp, ite_eq_right (mem_filter.1 hj).2]; simp, add_zero, filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun j hj => by rw [hp, ite_eq_left hj]
  simp only [h1]
  rw [← h2]; exact hb.sum_inner_products_le p

lemma ker_dim {U F : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] (f : U →ₗ[ℂ] F) : finrank ℂ U ≤ finrank ℂ f.ker + finrank ℂ F := by
  have h1 := f.finrank_range_add_finrank_ker
  have h2 := f.range.finrank_le
  omega

variable [FiniteDimensional ℂ V]

/-- **The number of levels from above.** -/
theorem Dia.upper (h : Dia T w e) {E δ C c : ℝ} (hδ : 0 < δ) (hc : 0 < c) {S s₁ K : ℕ} {u : ℕ → V} {m : ℕ → ℝ} (Λ : V →ₗ[ℂ] (Fin K → ℂ)) (hres : ∀ s < S, ‖T (u s) - (m s : ℂ) • u s‖ ≤ C)
    (hgap : ∀ s, s₁ ≤ s → s < S → E + δ ≤ m s) (hf : ∀ v, (inner ℂ v (T v)).re ≤ E * ‖v‖ ^ 2 → Λ v = 0 → c * ‖v‖ ^ 2 ≤ ∑ s ∈ range S, ‖inner ℂ (u s) v‖ ^ 2) :
    ((univ.filter fun j => e j ≤ E).card : ℝ) ≤ s₁ + K + S * (C ^ 2 / δ ^ 2) / c := by
  set J := univ.filter fun j => e j ≤ E with hJ
  have hJe : ∀ j ∈ J, e j ≤ E := fun j hj => (mem_filter.1 hj).2
  let Φ : spec w J →ₗ[ℂ] (Fin K → ℂ) × (Fin s₁ → ℂ) := (Λ.prod (LinearMap.pi fun s : Fin s₁ => (innerSL ℂ (u s)).toLinearMap)).domRestrict (spec w J)
  let b := stdOrthonormalBasis ℂ Φ.ker
  let b' : Fin (finrank ℂ Φ.ker) → V := fun i => ((b i : spec w J) : V)
  have hb' : Orthonormal ℂ b' := ⟨fun i => b.orthonormal.1 i, fun i j hij => b.orthonormal.2 hij⟩
  have hbJ : ∀ i, b' i ∈ spec w J := fun i => (b i : spec w J).2
  have hk : ∀ i, Λ (b' i) = 0 ∧ ∀ s < s₁, inner ℂ (u s) (b' i) = 0 := fun i => by
    have h1 : Φ (b i) = 0 := (b i).2
    exact ⟨congrArg Prod.fst h1, fun s hs => congrFun (congrArg Prod.snd h1) ⟨s, hs⟩⟩
  have d1 := ker_dim Φ
  rw [finrank_spec, finrank_prod, finrank_fin_fun, finrank_fin_fun] at d1
  have d2 : c * finrank ℂ Φ.ker ≤ S * (C ^ 2 / δ ^ 2) := by
    have e1 : ∀ i, c ≤ ∑ s ∈ range S, ‖inner ℂ (u s) (b' i)‖ ^ 2 := fun i => by
      have := hf (b' i) (h.spec_le hJe (hbJ i)) (hk i).1
      rwa [hb'.1 i, one_pow, mul_one] at this
    calc c * finrank ℂ Φ.ker = ∑ i : Fin (finrank ℂ Φ.ker), c := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i, ∑ s ∈ range S, ‖inner ℂ (u s) (b' i)‖ ^ 2 := sum_le_sum fun i _ => e1 i
      _ = ∑ s ∈ range S, ∑ i, ‖inner ℂ (u s) (b' i)‖ ^ 2 := sum_comm
      _ ≤ ∑ s ∈ range S, C ^ 2 / δ ^ 2 := sum_le_sum fun s hs => ?_
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    by_cases hs1 : s < s₁
    · rw [sum_eq_zero fun i _ => by rw [(hk i).2 s hs1]; simp]; positivity
    · have := (proj hb' hbJ (u s)).trans (h.gap (u s) hδ (hres s (mem_range.1 hs)) fun j hj => ?_)
      · refine le_trans (sum_le_sum fun i _ => ?_) this
        rw [norm_inner_symm]
      · have h1 := hgap s (by omega) (mem_range.1 hs)
        have h2 := hJe j hj
        rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  have d3 : (finrank ℂ Φ.ker : ℝ) ≤ S * (C ^ 2 / δ ^ 2) / c := by rw [le_div_iff₀ hc]; linarith
  have d4 : (J.card : ℝ) ≤ finrank ℂ Φ.ker + (K + s₁) := by exact_mod_cast d1
  linarith

omit [FiniteDimensional ℂ V] in
/-- **The number of levels from below.** -/
theorem Dia.lower (h : Dia T w e) {E δ C c : ℝ} (hδ : 0 < δ) (hc : 0 < c) {S K : ℕ} {u : Fin S → V} {m : Fin S → ℝ} (Λ : EuclideanSpace ℂ (Fin S) →ₗ[ℂ] (Fin K → ℂ)) (hres : ∀ s, ‖T (u s) - (m s : ℂ) • u s‖ ≤ C)
    (hgap : ∀ s, m s ≤ E - δ) (hf : ∀ a : EuclideanSpace ℂ (Fin S), Λ a = 0 → c * ‖a‖ ^ 2 ≤ ‖∑ s, a s • u s‖ ^ 2) :
    (S : ℝ) ≤ (univ.filter fun j => e j ≤ E).card + K + S * (C ^ 2 / δ ^ 2) / c := by
  set J := univ.filter fun j => e j ≤ E with hJ
  let A : EuclideanSpace ℂ (Fin S) →ₗ[ℂ] V := ∑ s, (EuclideanSpace.proj (𝕜 := ℂ) s : EuclideanSpace ℂ (Fin S) →L[ℂ] ℂ).toLinearMap.smulRight (u s)
  have hA : ∀ a, A a = ∑ s, a s • u s := fun a => by simp [A, LinearMap.sum_apply]
  let Φ : EuclideanSpace ℂ (Fin S) →ₗ[ℂ] (Fin K → ℂ) × (J → ℂ) := Λ.prod ((coor w J).comp A)
  let b := stdOrthonormalBasis ℂ Φ.ker
  let b' : Fin (finrank ℂ Φ.ker) → EuclideanSpace ℂ (Fin S) := fun i => (b i : EuclideanSpace ℂ (Fin S))
  have hb' : Orthonormal ℂ b' := ⟨fun i => b.orthonormal.1 i, fun i j hij => b.orthonormal.2 hij⟩
  have hk : ∀ i, Λ (b' i) = 0 ∧ ∀ j ∈ J, inner ℂ (w j) (A (b' i)) = 0 := fun i => by
    have h1 : Φ (b i) = 0 := (b i).2
    exact ⟨congrArg Prod.fst h1, fun j hj => congrFun (congrArg Prod.snd h1) ⟨j, hj⟩⟩
  have d1 := ker_dim Φ
  rw [finrank_prod, finrank_fin_fun, finrank_fintype_fun_eq_card, Fintype.card_coe, finrank_euclideanSpace_fin] at d1
  let z : Fin n → EuclideanSpace ℂ (Fin S) := fun j => WithLp.toLp 2 fun s => star (inner ℂ (w j) (u s))
  have hz : ∀ j a, inner ℂ (w j) (A a) = inner ℂ (z j) a := fun j a => by
    rw [hA, inner_sum, PiLp.inner_apply]
    exact sum_congr rfl fun s _ => by simp [z, inner_smul_right]
  have hzn : ∀ j, ‖z j‖ ^ 2 = ∑ s, ‖inner ℂ (w j) (u s)‖ ^ 2 := fun j => by
    rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun s _ => by simp only [z, norm_star]
  have d2 : c * finrank ℂ Φ.ker ≤ S * (C ^ 2 / δ ^ 2) := by
    have e1 : ∀ i, c ≤ ∑ j ∈ univ \ J, ‖inner ℂ (z j) (b' i)‖ ^ 2 := fun i => by
      have h1 := hf (b' i) (hk i).1
      rw [hb'.1 i, one_pow, mul_one, ← hA, norm_sq w, ← sum_sdiff (subset_univ J), sum_eq_zero (s := J) fun j hj => by rw [(hk i).2 j hj]; simp, add_zero] at h1
      exact h1.trans (le_of_eq (sum_congr rfl fun j _ => by rw [hz]))
    calc c * finrank ℂ Φ.ker = ∑ i : Fin (finrank ℂ Φ.ker), c := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i, ∑ j ∈ univ \ J, ‖inner ℂ (z j) (b' i)‖ ^ 2 := sum_le_sum fun i _ => e1 i
      _ = ∑ j ∈ univ \ J, ∑ i, ‖inner ℂ (z j) (b' i)‖ ^ 2 := sum_comm
      _ ≤ ∑ j ∈ univ \ J, ‖z j‖ ^ 2 := sum_le_sum fun j _ => by
          refine le_trans (sum_le_sum fun i _ => ?_) (hb'.sum_inner_products_le (s := univ) (z j))
          rw [norm_inner_symm]
      _ = ∑ s : Fin S, ∑ j ∈ univ \ J, ‖inner ℂ (w j) (u s)‖ ^ 2 := by simp only [hzn]; exact sum_comm
      _ ≤ ∑ s : Fin S, C ^ 2 / δ ^ 2 := sum_le_sum fun s _ => h.gap (u s) hδ (hres s) fun j hj => by
          have h1 : E < e j := by
            have := (mem_sdiff.1 hj).2
            rw [hJ, mem_filter] at this; push Not at this; exact this (mem_univ j)
          exact le_trans (by linarith [hgap s]) (le_abs_self _)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have d3 : (finrank ℂ Φ.ker : ℝ) ≤ S * (C ^ 2 / δ ^ 2) / c := by rw [le_div_iff₀ hc]; linarith
  have d4 : (S : ℝ) ≤ finrank ℂ Φ.ker + (K + J.card) := by exact_mod_cast d1
  linarith

end PairingMeasurements.Spec
