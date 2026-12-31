/-
"The Volume Gap at Five-Valent Vertices": Theorem 3.1 (sharp four-valent law), Theorem 1.3 (one triple
product) and Theorem 1.2 (closing) for the operator on the invariant space. The matrix versions are in
`FourValent.lean` and `Closing.lean`.
-/
import VolumeGap.OperatorGrid
import VolumeGap.NormalForm
import VolumeGap.Closing
import VolumeGap.FourValentChain
import VolumeGap.FourValentEdge

namespace VolumeGap

open Matrix Finset Module.End Filter Topology

/-! ### Transfers between the operator and the grid -/

/-- The eigenvalues of `A_{α,β}` on the invariant space are `-i r`, `r` an eigenvalue of the grid. -/
lemma isInvEigenvalue_normalForm_iff (α β : ℝ) (a : Fin 5 → ℕ) (μ : ℂ) :
    IsInvEigenvalue a (normalForm α β a) μ ↔
      ∃ r : ℝ, μ = -Complex.I * r ∧
        HasEigenvalue (toLin' (gridMatrix α β (a 0) (a 1) (a 2) (a 3) (a 4))) r := by
  have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have h1 : IsInvEigenvalue a (normalForm α β a) μ ↔
      IsInvEigenvalue a (Complex.I • normalForm α β a) (Complex.I * μ) := by
    refine exists_congr fun ψ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [map_smul, LinearMap.smul_apply, mul_smul]
    exact ⟨fun h => by rw [h], fun h => smul_right_injective _ Complex.I_ne_zero h⟩
  rw [h1, isInvEigenvalue_iff_grid]
  refine exists_congr fun r => and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, ← mul_assoc, hI, one_mul]
  · rw [h, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

lemma norm_neg_I_mul (r : ℝ) : ‖-Complex.I * (r : ℂ)‖ = |r| := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma neg_I_mul_ne_zero {r : ℝ} : -Complex.I * (r : ℂ) ≠ 0 ↔ r ≠ 0 := by
  simp [Complex.I_ne_zero]

lemma ne_zero_of_qmin_pos {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ} (h : 0 < qmin M) :
    M ≠ 0 := by
  rintro rfl
  have : nonzeroModuli (0 : Matrix n n ℝ) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro r ⟨μ, hμ, h0, -⟩
    obtain ⟨x, hx, he⟩ := hasEigenvalue_iff_mulVec.1 hμ
    rw [zero_mulVec] at he
    exact (smul_ne_zero h0 hx) he.symm
  rw [qmin, this, Real.sInf_empty] at h
  exact lt_irrefl _ h

/-- A bound for the grid is a bound for the operator. -/
lemma GapAtLeast.normalForm {α β g : ℝ} {a : Fin 5 → ℕ}
    (h : GapAtLeast (gridMatrix α β (a 0) (a 1) (a 2) (a 3) (a 4)) g) {μ : ℂ}
    (hμ : IsInvEigenvalue a (normalForm α β a) μ) (h0 : μ ≠ 0) : g ≤ ‖μ‖ := by
  obtain ⟨r, rfl, hr⟩ := (isInvEigenvalue_normalForm_iff α β a μ).1 hμ
  rw [norm_neg_I_mul]
  exact h r hr (neg_I_mul_ne_zero.1 h0)

/-- A unitary that intertwines two operators on the invariant spaces keeps the eigenvalues there. -/
lemma isInvEigenvalue_of_intertwine {a b : Fin 5 → ℕ} {A : Matrix (SpinIndex a) (SpinIndex a) ℂ}
    {B : Matrix (SpinIndex b) (SpinIndex b) ℂ}
    (W : EuclideanSpace ℂ (SpinIndex a) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex b))
    (h1 : (invariantSpace a).map W.toLinearEquiv.toLinearMap = invariantSpace b)
    (h2 : ∀ ψ ∈ invariantSpace a, W (toEuclideanLin A ψ) = toEuclideanLin B (W ψ)) (μ : ℂ) :
    IsInvEigenvalue a A μ ↔ IsInvEigenvalue b B μ := by
  constructor
  · rintro ⟨ψ, hψ, h0, he⟩
    refine ⟨W ψ, h1 ▸ ⟨ψ, hψ, rfl⟩, fun h => h0 (W.map_eq_zero_iff.1 h), ?_⟩
    rw [← h2 ψ hψ, he, map_smul]
  · rintro ⟨φ, hφ, h0, he⟩
    rw [← h1] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    refine ⟨ψ, hψ, fun h => h0 (by rw [h, map_zero]), W.injective ?_⟩
    rw [h2 ψ hψ, map_smul]
    exact he

/-- The eigenvalues of `J₁·(J₂ × J₃)` on four spins are those of the chain, divided by `4`. -/
lemma isInvEigenvalue_triple_iff (a : Fin 4 → ℕ) (μ : ℝ) :
    IsInvEigenvalue a (tripleProduct a 0 1 2) μ ↔ FourEig (a 0) (a 1) (a 2) (a 3) (4 * μ) := by
  obtain ⟨b, rfl, h⟩ : ∃ b : Fin 5 → ℕ, a = firstFour b ∧ b (Fin.last 4) = 0 := by
    refine ⟨![a 0, a 1, a 2, a 3, 0], ?_, rfl⟩
    ext i; fin_cases i <;> rfl
  have h1 : IsInvEigenvalue (firstFour b) (tripleProduct (firstFour b) 0 1 2) μ ↔
      IsInvEigenvalue b (tripleProduct b 0 1 2) μ := by
    rw [← isInvEigenvalue_drop h, ← tripleProduct_castSucc h]
    rfl
  have hc : (-4 * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have h2 : IsInvEigenvalue b (tripleProduct b 0 1 2) μ ↔
      IsInvEigenvalue b (normalForm 1 0 b) (-4 * Complex.I * μ) := by
    have e : normalForm 1 0 b = (-4 * Complex.I) • tripleProduct b 0 1 2 := by simp [normalForm]
    refine exists_congr fun ψ => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [e, map_smul, LinearMap.smul_apply, mul_smul (-4 * Complex.I) (μ : ℂ) ψ]
    exact ⟨fun h => by rw [h], fun h => smul_right_injective _ hc h⟩
  have h4 : b 4 = 0 := h
  rw [h1, h2, isInvEigenvalue_normalForm_iff, h4]
  have h5 : FourEig (firstFour b 0) (firstFour b 1) (firstFour b 2) (firstFour b 3) (4 * μ) ↔
      HasEigenvalue (toLin' (gridMatrix 1 0 (b 0) (b 1) (b 2) (b 3) 0)) (4 * μ) := by
    rw [hasEigenvalue_grid_iff_fourEig one_pos (Or.inl rfl), div_one]
    constructor
    · exact fun h => ⟨b 3, by push_cast; omega, h⟩
    · rintro ⟨D, hD, h⟩
      obtain rfl : D = b 3 := by push_cast at hD; omega
      exact h
  rw [h5]
  constructor
  · rintro ⟨r, hr, h6⟩
    have : r = 4 * μ := by
      have h7 : -Complex.I * (r : ℂ) = -Complex.I * ((4 * μ : ℝ) : ℂ) := by
        rw [← hr]; push_cast; ring
      exact Complex.ofReal_injective (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h7)
    rwa [← this]
  · exact fun h => ⟨4 * μ, by push_cast; ring, h⟩

/-- A nonzero eigenvalue of `J₁·(J₂ × J₃)` belongs to the four-valent matrix of the sorted spins. -/
lemma exists_sorted_of_isInvEigenvalue {a : Fin 4 → ℕ} {μ : ℝ}
    (hμ : IsInvEigenvalue a (tripleProduct a 0 1 2) μ) (h0 : μ ≠ 0) :
    ∃ (s : Sorted4) (σ : Equiv.Perm (Fin 4)), a ∘ σ = ![s.a₁, s.a₂, s.a₃, s.a₄] ∧
      HasEigenvalue (toLin' (fourMatrix s)) μ ∧ ∀ i, a i ≤ s.a₄ := by
  obtain ⟨s, σ, h1, h2⟩ := ((isInvEigenvalue_triple_iff a μ).1 hμ).exists_sorted
    (mul_ne_zero four_ne_zero h0)
  rw [mul_div_cancel_left₀ _ four_ne_zero] at h2
  refine ⟨s, σ, h1, h2, fun i => ?_⟩
  have h3 := congrFun h1 (σ.symm i)
  rw [Function.comp_apply, Equiv.apply_symm_apply] at h3
  have h4 : ∀ k, (![s.a₁, s.a₂, s.a₃, s.a₄] : Fin 4 → ℕ) k ≤ s.a₄ := by
    have := s.h₁₂
    have := s.h₂₃
    have := s.h₃₄
    intro k
    fin_cases k <;> simp <;> omega
  rw [h3]
  exact h4 _

/-- A nonzero eigenvalue of `A_{2,0}` belongs to a triple block. -/
lemma exists_block_of_isInvEigenvalue {a : Fin 5 → ℕ} {μ : ℂ}
    (hμ : IsInvEigenvalue a (normalForm 2 0 a) μ) (h0 : μ ≠ 0) :
    ∃ (s : Sorted4) (r : ℝ), IsTripleBlock (a 0) (a 1) (a 2) (a 3) (a 4) s ∧
      HasEigenvalue (toLin' ((8 : ℝ) • fourMatrix s)) r ∧ r ≠ 0 ∧ ‖μ‖ = |r| := by
  obtain ⟨r, rfl, hr⟩ := (isInvEigenvalue_normalForm_iff 2 0 a μ).1 hμ
  have hr0 := neg_I_mul_ne_zero.1 h0
  obtain ⟨C, hC, h1⟩ := (hasEigenvalue_grid_iff_fourEig two_pos (Or.inl rfl)).1 hr
  obtain ⟨s, σ, h2, h3⟩ := FourEig.exists_sorted (a := ![a 0, a 1, a 2, C]) h1
    (div_ne_zero hr0 two_ne_zero)
  refine ⟨s, r, ⟨C, by omega, by omega, by rw [Nat.even_iff]; omega, ?_⟩, ?_, hr0, norm_neg_I_mul r⟩
  · have e : (univ : Finset (Fin 4)).val.map ((![a 0, a 1, a 2, C] : Fin 4 → ℕ) ∘ σ) =
        (univ : Finset (Fin 4)).val.map (![a 0, a 1, a 2, C] : Fin 4 → ℕ) := by
      rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
    rw [h2] at e
    exact e
  · rw [hasEigenvalue_smul_iff _ (by norm_num)]
    rwa [div_div, show (2 : ℝ) * 4 = 8 by norm_num] at h3

/-! ### FROZEN statements -/

/-- **Theorem 3.1 (sharp four-valent law)** for `J₁·(J₂ × J₃)` on the invariant space of four positive
spins: `λ² ≥ j_max (j_max + 1)/4` for every nonzero eigenvalue. -/
theorem four_valent_operator {a : Fin 4 → ℕ} (ha : ∀ i, 1 ≤ a i) {μ : ℝ}
    (hμ : IsInvEigenvalue a (tripleProduct a 0 1 2) μ) (h0 : μ ≠ 0) (i : Fin 4) :
    1 / 4 * ((a i : ℝ) / 2 * ((a i : ℝ) / 2 + 1)) ≤ μ ^ 2 := by
  have _ := ha -- not needed
  obtain ⟨s, -, -, h2, h3⟩ := exists_sorted_of_isInvEigenvalue hμ h0
  have h4 := four_valent_law s h2 h0
  have h5 : (a i : ℝ) ≤ s.a₄ := by exact_mod_cast h3 i
  have h6 : (0 : ℝ) ≤ a i := Nat.cast_nonneg _
  refine le_trans ?_ h4
  unfold Sorted4.j₄
  nlinarith

/-- **Theorem 3.1**, the equality case: the bound is attained exactly for the sorted spins
`(1/2, 1/2, j, j)`. -/
theorem four_valent_operator_eq_iff {a : Fin 4 → ℕ} (ha : ∀ i, 1 ≤ a i) :
    (∃ (μ : ℝ) (i : Fin 4), IsInvEigenvalue a (tripleProduct a 0 1 2) μ ∧ μ ≠ 0 ∧
      μ ^ 2 = 1 / 4 * ((a i : ℝ) / 2 * ((a i : ℝ) / 2 + 1))) ↔
    ∃ (σ : Equiv.Perm (Fin 4)) (j : ℕ), a ∘ σ = ![1, 1, j, j] := by
  constructor
  · rintro ⟨μ, i, hμ, h0, heq⟩
    obtain ⟨s, σ, h1, h2, h3⟩ := exists_sorted_of_isInvEigenvalue hμ h0
    have h4 := four_valent_law s h2 h0
    have h5 : (a i : ℝ) ≤ s.a₄ := by exact_mod_cast h3 i
    have h6 : (0 : ℝ) ≤ a i := Nat.cast_nonneg _
    have h7 : μ ^ 2 = s.j₄ * (s.j₄ + 1) / 4 := by
      refine le_antisymm ?_ h4
      rw [heq]
      unfold Sorted4.j₄
      nlinarith
    obtain ⟨e1, e2, e3⟩ := (four_valent_law_eq_iff s).1 ⟨μ, h2, h0, h7⟩
    exact ⟨σ, s.a₄, by rw [h1, e1, e2, e3]⟩
  · rintro ⟨σ, j, hσ⟩
    have hj : 1 ≤ j := by
      have := congrFun hσ 2
      have h2 := ha (σ 2)
      simp only [Function.comp_apply] at this
      rw [this] at h2
      exact h2
    obtain ⟨s, hs⟩ : ∃ s : Sorted4, s = ⟨1, 1, j, j, le_rfl, le_rfl, hj, le_rfl, ⟨1 + j, by ring⟩, by simp⟩ :=
      ⟨_, rfl⟩
    obtain ⟨μ, h1, h0, h2⟩ := (four_valent_law_eq_iff s).2 (by rw [hs]; exact ⟨rfl, rfl, rfl⟩)
    have h3 : FourEig s.a₃ s.a₁ s.a₂ s.a₄ (4 * μ) := by
      rw [s.fourEig_iff, mul_div_cancel_left₀ _ four_ne_zero]
      exact h1
    rw [hs] at h3
    have h4 : FourEig 1 1 j j (4 * μ) := fourEig_swap03 (fourEig_swap23 h3)
    have h5 : ∀ k, a (σ k) = (![1, 1, j, j] : Fin 4 → ℕ) k := fun k => congrFun hσ k
    refine ⟨μ, σ 2, (isInvEigenvalue_triple_iff a μ).2 ((fourEig_perm σ _ a).1 ?_), h0, ?_⟩
    · rw [h5, h5, h5, h5]
      exact h4
    · rw [h2, h5, hs]
      change (j : ℝ) / 2 * ((j : ℝ) / 2 + 1) / 4 = 1 / 4 * ((j : ℝ) / 2 * ((j : ℝ) / 2 + 1))
      ring

/-- **Theorem 1.3 (`t = 0`)** for the operator `A_{2,0}` of five positive spins: `q ≥ 2√3`. -/
theorem one_product_operator {a : Fin 5 → ℕ} (ha : ∀ i, 1 ≤ a i) {μ : ℂ}
    (hμ : IsInvEigenvalue a (normalForm 2 0 a) μ) (h0 : μ ≠ 0) : 2 * √3 ≤ ‖μ‖ := by
  have _ := ha -- not needed
  obtain ⟨s, r, -, h1, h2, h3⟩ := exists_block_of_isInvEigenvalue hμ h0
  rw [h3]
  exact one_product_gap s r h1 h2

/-- **Theorem 1.3**, the equality case: the three edges of the triple product carry spin `1/2` and the
other two spins differ by `1/2`. -/
theorem one_product_operator_eq_iff {a : Fin 5 → ℕ} (ha : ∀ i, 1 ≤ a i) :
    (∃ μ : ℂ, IsInvEigenvalue a (normalForm 2 0 a) μ ∧ ‖μ‖ = 2 * √3) ↔
      a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 ∧ (a 3 = a 4 + 1 ∨ a 4 = a 3 + 1) := by
  have _ := ha -- not needed
  constructor
  · rintro ⟨μ, hμ, hn⟩
    have h0 : μ ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hn
      have : 0 < 2 * √3 := by positivity
      exact this.ne hn
    obtain ⟨s, r, h1, h2, h3, h4⟩ := exists_block_of_isInvEigenvalue hμ h0
    exact (one_product_gap_eq_iff _ _ _ _ _).1 ⟨s, h1, r, h2, h3, h4.symm.trans hn⟩
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨ν, hν, -, hsq⟩ := (four_valent_law_eq_iff Sorted4.half).2 ⟨rfl, rfl, rfl⟩
    refine ⟨-Complex.I * ((8 * ν : ℝ) : ℂ), (isInvEigenvalue_normalForm_iff 2 0 a _).2 ⟨8 * ν, rfl, ?_⟩, ?_⟩
    · refine (hasEigenvalue_grid_iff_fourEig two_pos (Or.inl rfl)).2 ⟨1, by omega, ?_⟩
      rw [h1, h2, h3]
      refine Sorted4.half.fourEig_iff.2 ?_
      rwa [show 8 * ν / 2 / 4 = ν by ring]
    · rw [norm_neg_I_mul, abs_eq_two_mul_sqrt_three_iff, mul_pow, hsq]
      norm_num [Sorted4.j₄, Sorted4.half]

/-- **Theorem 1.2** for the operator, at the Ashtekar-Lewandowski weights `t = 1/2`: at the spins
`(1/2; j - 1/2, j; j, j)`, `N = 2j ≥ 2`, the smallest nonzero eigenvalue modulus `q` satisfies
`(3/8) P_N ≤ q ≤ P_N`, `P_N = 4N √(2N + 1) 2^{-N}`. -/
theorem closing_operator {N : ℕ} (hN : 2 ≤ N) :
    (∃ μ : ℂ, IsInvEigenvalue ![1, N - 1, N, N, N] (normalForm 4 2 ![1, N - 1, N, N, N]) μ ∧ μ ≠ 0 ∧
      ‖μ‖ ≤ closingP N) ∧
    ∀ μ : ℂ, IsInvEigenvalue ![1, N - 1, N, N, N] (normalForm 4 2 ![1, N - 1, N, N, N]) μ → μ ≠ 0 →
      3 / 8 * closingP N ≤ ‖μ‖ := by
  have hg : gridMatrix 4 2 1 (N - 1) N N N = closingMatrix 4 2 N := rfl
  obtain ⟨hlo, hhi⟩ := closing_ii hN
  have hpos : 0 < qmin (closingMatrix 4 2 N) :=
    (closing_tendsto 4 2 (by norm_num) (by norm_num) (by rw [abs_of_pos] <;> norm_num)).2 N hN
  have hne := ne_zero_of_qmin_pos hpos
  have hherm : (closingMatrix 4 2 N).IsHermitian := gridMatrix_isHermitian
  constructor
  · obtain ⟨r, hr, h0, hq⟩ := (qmin_isLeast hne hherm).1
    refine ⟨-Complex.I * r, (isInvEigenvalue_normalForm_iff 4 2 _ _).2 ⟨r, rfl, hr⟩,
      neg_I_mul_ne_zero.2 h0, ?_⟩
    rw [norm_neg_I_mul, ← hq]
    exact hhi
  · intro μ hμ h0
    refine hlo.trans (GapAtLeast.normalForm (a := ![1, N - 1, N, N, N]) ?_ hμ h0)
    exact (gapAtLeast_iff_le_qmin hne hherm).2 le_rfl

/-- **Theorem 1.2** for the vertex: if the tangents are in general position and a reduced sign is `±4`,
then the operator of the vertex has nonzero eigenvalues that are arbitrarily close to zero, for
positive spins. -/
theorem vertex_gap_closes {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v)
    (h4 : ∃ k, |reducedSign (signOfVectors v) k| = 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin 5 → ℕ, (∀ i, 1 ≤ a i) ∧ ∃ μ : ℂ, IsInvEigenvalue a (volumeQ a (tangentSign v)) μ ∧
      μ ≠ 0 ∧ ‖μ‖ < ε := by
  obtain ⟨π, α, β, -, h42, hW⟩ := normal_form v hv
  obtain ⟨rfl, rfl⟩ : α = 4 ∧ β = 2 := Prod.ext_iff.1 (h42.2 h4)
  have ht := (closing_tendsto 4 2 (by norm_num) (by norm_num) (by rw [abs_of_pos] <;> norm_num))
  obtain ⟨N, hN, hN2⟩ := ((ht.1.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 2)).exists
  have hpos := ht.2 N hN2
  have hne := ne_zero_of_qmin_pos hpos
  have hherm : (closingMatrix 4 2 N).IsHermitian := gridMatrix_isHermitian
  obtain ⟨r, hr, h0, hq⟩ := (qmin_isLeast hne hherm).1
  set b : Fin 5 → ℕ := ![1, N - 1, N, N, N] with hb
  have hab : (b ∘ π.symm) ∘ π = b := by ext i; simp
  obtain ⟨W, h1, h2⟩ := hW (b ∘ π.symm)
  refine ⟨b ∘ π.symm, fun i => ?_, -Complex.I * r, ?_, neg_I_mul_ne_zero.2 h0, ?_⟩
  · have : ∀ k, 1 ≤ b k := by
      intro k
      fin_cases k <;> simp [hb] <;> omega
    exact this _
  · rw [isInvEigenvalue_of_intertwine W h1 h2, isInvEigenvalue_normalForm_iff]
    refine ⟨r, rfl, ?_⟩
    rw [hab, show ((4 : ℤ) : ℝ) = 4 by norm_num, show ((2 : ℤ) : ℝ) = 2 by norm_num]
    exact hr
  · rw [norm_neg_I_mul, ← hq]
    exact hN

end VolumeGap
