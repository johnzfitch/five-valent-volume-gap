/-
Helpers for `ThreeSpin.Intercept`, "A bound for moving triples": the norms of `U_z` and `K`, and the smallest nonzero
modulus of two symmetric operators with the same nullity.
-/
import ThreeSpin.InterceptRay

namespace ThreeSpin

open Matrix Finset Module Module.End VolumeGap VolumeGap.PencilAux VolumeGap.Racah

namespace Icpt

local notation "op" => toEuclideanLin

/-! ### Norms from eigenvalues -/

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma norm_op_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V) {f : ι → ℝ} {T : V →ₗ[ℂ] V}
    (hT : T.IsSymmetric) (hb : ∀ i, T (b i) = (f i : ℂ) • b i) (v : V) :
    ‖T v‖ ^ 2 = ∑ i, f i ^ 2 * ‖inner ℂ (b i) v‖ ^ 2 := by
  rw [norm_sq_basis b]
  refine sum_congr rfl fun i _ => ?_
  rw [← hT, hb, inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]

variable [FiniteDimensional ℂ V]

lemma norm_le_of_eigen {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) {j : ℝ} (hj : 0 ≤ j)
    (h : ∀ (x : ℝ) (v : V), v ≠ 0 → T v = (x : ℂ) • v → |x| ≤ j) (v : V) : ‖T v‖ ≤ j * ‖v‖ := by
  obtain ⟨f, b, -, hb, -⟩ := exists_list hT
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_op_basis b hT hb, mul_pow, norm_sq_basis b, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← sq_abs (f i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (h _ _ (b.orthonormal.ne_zero i) (hb i)) 2

/-- Two symmetric operators with the same nullity: the nonzero moduli of the first are at least the smallest of the
second less the norm of the difference. -/
theorem modulus_ge {A B : V →ₗ[ℂ] V} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hker : finrank ℂ ↥(eigenspace A ((0 : ℝ) : ℂ)) = finrank ℂ ↥(eigenspace B ((0 : ℝ) : ℂ))) {c g : ℝ}
    (hc : ∀ v, ‖A v - B v‖ ≤ c * ‖v‖) (hg : ∀ (μ : ℝ) (v : V), v ≠ 0 → B v = (μ : ℂ) • v → μ ≠ 0 → g ≤ |μ|)
    {x : ℝ} (hx : HasEigenvalue A (x : ℂ)) (hx0 : x ≠ 0) : g - c ≤ |x| := by
  obtain ⟨f, b, -, hb, hf⟩ := exists_list hA
  obtain ⟨μ, d, -, hd, hμ⟩ := exists_list hB
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i = x := by
    have h1 : 0 < #{i | f i = x} := by
      rw [hf, finrank_pos_iff_exists_ne_zero]
      obtain ⟨v, hv, h0⟩ := hx.exists_hasEigenvector
      exact ⟨⟨v, hv⟩, fun h => h0 (congrArg Subtype.val h)⟩
    obtain ⟨i, hi⟩ := card_pos.1 h1
    exact ⟨i, (mem_filter.1 hi).2⟩
  have hcard : #(insert i₀ (univ.filter fun i => f i = 0)) = #{i | μ i = 0} + 1 := by
    rw [card_insert_of_notMem (by simp [hi₀, hx0]), hf, hker, hμ]
  obtain ⟨w, hw1, hw2, hw0⟩ : ∃ w ∈ specS b (insert i₀ (univ.filter fun i => f i = 0)),
      w ∈ specS d (univ.filter fun i => ¬μ i = 0) ∧ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := Submodule.finrank_add_finrank_le_of_disjoint (Submodule.disjoint_def.2 hcon)
    rw [finrank_specS, finrank_specS, hcard] at h1
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (finrank ℂ V)))) fun i => μ i = 0
    rw [card_univ, Fintype.card_fin] at h2
    simp only [ne_eq] at h1 h2
    omega
  have hw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have k1 : ‖A w‖ ≤ |x| * ‖w‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [norm_op_basis b hA hb, mul_pow, norm_sq_basis b, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ insert i₀ (univ.filter fun i => f i = 0)
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rcases mem_insert.1 hi with rfl | hi
      · rw [hi₀, sq_abs]
      · rw [(mem_filter.1 hi).2]; exact pow_le_pow_left₀ le_rfl (abs_nonneg x) 2
    · rw [specS_inner b hw1 hi]; simp
  have k2 : g * ‖w‖ ≤ ‖B w‖ := by
    by_cases hg0 : g ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg hg0 hw.le).trans (norm_nonneg _)
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [norm_op_basis d hB hd, mul_pow, norm_sq_basis d, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ univ.filter fun i => ¬μ i = 0
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs (μ i)]
      exact pow_le_pow_left₀ (not_le.1 hg0).le (hg _ _ (d.orthonormal.ne_zero i) (hd i) (mem_filter.1 hi).2) 2
    · rw [specS_inner d hw2 hi]; simp
  have k3 := hc w
  have k4 : ‖B w‖ ≤ ‖A w‖ + ‖A w - B w‖ := by
    have := norm_sub_le (A w) (A w - B w); rwa [sub_sub_cancel] at this
  have k5 : (g - c) * ‖w‖ ≤ |x| * ‖w‖ := by linarith
  exact le_of_mul_le_mul_right k5 hw

end Abstract

/-! ### The norms -/

section Norms

variable {n : ℕ} {a : Fin n → ℕ}

lemma dot_cyc {A : Type*} [Ring A] [Algebra ℂ A] (J : Fin 3 → A) (k : Fin 3) :
    dot J J = J (k + 1) * J (k + 1) + J (k + 2) * J (k + 2) + J k * J k := by
  rw [dot_eq]
  fin_cases k
  · change _ = J 1 * J 1 + J 2 * J 2 + J 0 * J 0; abel
  · change _ = J 2 * J 2 + J 0 * J 0 + J 1 * J 1; abel
  · change _ = J 0 * J 0 + J 1 * J 1 + J 2 * J 2; abel

lemma spinOn_eigen (I : Fin n) (k : Fin 3) {x : ℝ} {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ≠ 0)
    (h : op (spinOn a I k) v = (x : ℂ) • v) : |x| ≤ (a I : ℝ) / 2 := by
  set X := spinOn a I (k + 1) with hX
  set Y := spinOn a I (k + 2) with hY
  set Z := spinOn a I k with hZ
  set j : ℝ := (a I : ℝ) / 2 with hj
  have hj0 : 0 ≤ j := by positivity
  have cXY : X * Y - Y * X = Complex.I • Z := by
    have := spinOn_comm a I (k + 1)
    rw [show k + 1 + 1 = k + 2 by rw [add_assoc]; rfl, show k + 1 + 2 = k by rw [add_assoc]; exact add_zero k] at this
    exact this
  have hcas : X * X + Y * Y + Z * Z = ((j * (j + 1) : ℝ) : ℂ) • (1 : Matrix (SpinIndex a) (SpinIndex a) ℂ) := by
    have h1 := spinOn_casimir a I
    have h2 : dot (spinOn a I) (spinOn a I) = X * X + Y * Y + Z * Z := dot_cyc _ k
    rw [← h2]
    refine (show dot (spinOn a I) (spinOn a I) = _ from h1).trans ?_
    congr 1; push_cast; rw [hj]; push_cast; ring
  have hP : ∀ (ε : ℝ), ε ^ 2 = 1 → 0 ≤ j * (j + 1) - x ^ 2 - ε * x := by
    intro ε hε
    set P := X + ((ε : ℂ) * Complex.I) • Y with hPdef
    have hPH : Pᴴ = X - ((ε : ℂ) * Complex.I) • Y := by
      rw [hPdef, conjTranspose_add, conjTranspose_smul, (spinOn_isHermitian a I _).eq, (spinOn_isHermitian a I _).eq]
      simp [sub_eq_add_neg]
      rfl
    have hε' : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
    have e1 : Pᴴ * P = ((j * (j + 1) : ℝ) : ℂ) • (1 : Matrix (SpinIndex a) (SpinIndex a) ℂ) - Z * Z - (ε : ℂ) • Z := by
      have h3 : Pᴴ * P = X * X + Y * Y + ((ε : ℂ) * Complex.I) • (X * Y - Y * X) := by
        rw [hPH, hPdef]
        simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
        have : (ε : ℂ) * Complex.I * ((ε : ℂ) * Complex.I) = -1 := by
          linear_combination (ε : ℂ) ^ 2 * Complex.I_sq - hε'
        rw [this]
        module
      rw [h3, cXY, ← hcas, smul_smul, mul_assoc, Complex.I_mul_I]
      module
    have e2 : inner ℂ (op P v) (op P v) = ((j * (j + 1) - x ^ 2 - ε * x : ℝ) : ℂ) * inner ℂ v v := by
      have e3 : op (((j * (j + 1) : ℝ) : ℂ) • (1 : Matrix (SpinIndex a) (SpinIndex a) ℂ) - Z * Z - (ε : ℂ) • Z) v =
          ((j * (j + 1) - x ^ 2 - ε * x : ℝ) : ℂ) • v := by
        rw [map_sub, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.smul_apply, op_one, op_mul, h, map_smul, h]
        push_cast; module
      rw [op_adj' (A := P) rfl, ← op_mul, e1, e3, inner_smul_right]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at e2
    have e4 : ‖op P v‖ ^ 2 = (j * (j + 1) - x ^ 2 - ε * x) * ‖v‖ ^ 2 := by
      apply Complex.ofReal_injective
      push_cast at e2 ⊢
      exact e2
    have hv' : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hv'
    linarith [sq_nonneg ‖op P v‖]
  have h1 := hP 1 (by norm_num)
  have h2 := hP (-1) (by norm_num)
  rw [abs_le]
  constructor <;> nlinarith

lemma spinOn_norm (I : Fin n) (k : Fin 3) (v : EuclideanSpace ℂ (SpinIndex a)) :
    ‖op (spinOn a I k) v‖ ≤ (a I : ℝ) / 2 * ‖v‖ :=
  norm_le_of_eigen (fun x y => op_adj' (spinOn_isHermitian a I k) x y) (by positivity)
    (fun _ _ h0 h => spinOn_eigen I k h0 h) v

lemma two_norm (I K : Fin n) (k l : Fin 3) (v : EuclideanSpace ℂ (SpinIndex a)) :
    ‖op (spinOn a I k * spinOn a K l) v‖ ≤ (a I : ℝ) / 2 * ((a K : ℝ) / 2) * ‖v‖ := by
  rw [op_mul, mul_assoc]
  exact (spinOn_norm I k _).trans (mul_le_mul_of_nonneg_left (spinOn_norm K l v) (by positivity))

lemma cross_norm (I K : Fin n) (k l k' l' : Fin 3) (v : EuclideanSpace ℂ (SpinIndex a)) :
    ‖op (spinOn a I k * spinOn a K l - spinOn a I k' * spinOn a K l') v‖ ≤
      2 * ((a I : ℝ) / 2 * ((a K : ℝ) / 2)) * ‖v‖ := by
  rw [map_sub, LinearMap.sub_apply]
  have h := norm_sub_le (op (spinOn a I k * spinOn a K l) v) (op (spinOn a I k' * spinOn a K l') v)
  linarith [two_norm I K k l v, two_norm I K k' l' v]

lemma triple_norm (I K L : Fin n) (v : EuclideanSpace ℂ (SpinIndex a)) :
    ‖op (tripleProduct a I K L) v‖ ≤ 6 * ((a I : ℝ) / 2 * ((a K : ℝ) / 2) * ((a L : ℝ) / 2)) * ‖v‖ := by
  rw [tripleProduct, map_sum, LinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k ∈ (univ : Finset (Fin 3)), ‖op (spinOn a I k * (spinOn a K (k + 1) * spinOn a L (k + 2) -
      spinOn a K (k + 2) * spinOn a L (k + 1))) v‖ ≤
        2 * ((a I : ℝ) / 2 * ((a K : ℝ) / 2) * ((a L : ℝ) / 2)) * ‖v‖ := by
    intro k _
    rw [op_mul]
    refine (spinOn_norm I k _).trans ?_
    have := mul_le_mul_of_nonneg_left (cross_norm K L (k + 1) (k + 2) (k + 2) (k + 1) v)
      (show 0 ≤ (a I : ℝ) / 2 by positivity)
    linarith
  refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end Norms

/-- `‖U_z‖ ≤ 2(AB + AC + BC)`. -/
lemma uz_norm (a : Fin 3 → ℕ) (v : PForm.E a) : ‖op (uT a 2) v‖ ≤
    2 * ((a 0 : ℝ) / 2 * (a 1 / 2) + a 0 / 2 * (a 2 / 2) + a 1 / 2 * (a 2 / 2)) * ‖v‖ := by
  change ‖op (crossZ a 0 1 + crossZ a 0 2 + crossZ a 1 2) v‖ ≤ _
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
  have h1 := cross_norm (a := a) 0 1 0 1 1 0 v
  have h2 := cross_norm (a := a) 0 2 0 1 1 0 v
  have h3 := cross_norm (a := a) 1 2 0 1 1 0 v
  have h4 := norm_add₃_le (a := op (crossZ a 0 1) v) (b := op (crossZ a 0 2) v) (c := op (crossZ a 1 2) v)
  unfold crossZ at h4 ⊢
  linarith

end Icpt

end ThreeSpin
