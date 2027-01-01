/-
"The Three Pairings on One State", the second part of the last corollary: the convergence is uniform on the low part of the spectrum of `8T`
outside the kernel (`uniform_low_of`). The state is a sum of eigenvectors for at most `2N` different values `± q_i`, `i < N`, and of a remainder.
-/
import ThreePairings.WordMain
import TwoReflections.ModeSpec
import VolumeGap.SpinHalf

namespace ThreePairings.Word

open Matrix VolumeGap ConservedQuantity Set Filter Topology Module.End

section Split

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

/-- The projection of a vector onto the eigenvalues in a set. -/
noncomputable def part (I : Set ℝ) (v : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := toEuclideanLin (matFun hA (I.indicator 1)) v

lemma norm_ind_le (I : Set ℝ) (t : ℝ) : ‖I.indicator (1 : ℝ → ℂ) t‖ ≤ 1 := by
  by_cases h : t ∈ I
  · rw [indicator_of_mem h]; simp
  · rw [indicator_of_notMem h]; simp

lemma norm_part_le (I : Set ℝ) (v : EuclideanSpace ℂ ι) : ‖part hA I v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [part, norm_matFun_sq, ← sum_coord hA v]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_ind_le _ _))

lemma act_id (v : EuclideanSpace ℂ ι) : toEuclideanLin A v = toEuclideanLin (matFun hA fun x => (x : ℂ)) v :=
  congrArg (fun B => toEuclideanLin B v) (matFun_id hA).symm

lemma act_part (lam : ℝ) (v : EuclideanSpace ℂ ι) : toEuclideanLin A (part hA {lam} v) = (lam : ℂ) • part hA {lam} v := by
  rw [act_id hA, part, ← act_mul, ← act_smul, matFun_mul, ← one_mul (matFun hA (({lam} : Set ℝ).indicator 1)), ← smul_mul_assoc, ← matFun_const hA, matFun_mul]
  refine congrArg (fun B => toEuclideanLin B v) (matFun_congr hA fun i => ?_)
  by_cases h4 : hA.eigenvalues i ∈ ({lam} : Set ℝ)
  · rw [mem_singleton_iff.1 h4]
  · rw [indicator_of_notMem h4, mul_zero, mul_zero]

lemma inner_part (I : Set ℝ) (v : EuclideanSpace ℂ ι) : inner ℂ (part hA I v) (part hA I v) = inner ℂ (part hA I v) v := by
  have e4 : (matFun hA (I.indicator 1))ᴴ * matFun hA (I.indicator 1) = (matFun hA (I.indicator 1))ᴴ := by
    rw [matFun_conjTranspose, matFun_mul]
    refine matFun_congr hA fun i => ?_
    by_cases h4 : hA.eigenvalues i ∈ I
    · rw [indicator_of_mem h4]; simp
    · rw [indicator_of_notMem h4]; simp
  unfold part
  rw [inner_act, inner_act, ← act_mul, e4]

lemma high_part {r : ℝ} (hr : 0 ≤ r) (v : EuclideanSpace ℂ ι) : r * ‖part hA {t | r < |t|} v‖ ≤ ‖toEuclideanLin A v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [act_id hA, mul_pow, part, norm_matFun_sq, norm_matFun_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  by_cases h4 : hA.eigenvalues i ∈ {t : ℝ | r < |t|}
  · rw [indicator_of_mem h4, Pi.one_apply, norm_one, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ hr (show r < |hA.eigenvalues i| from h4).le 2
  · rw [indicator_of_notMem h4, norm_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; positivity

lemma matFun_sum {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℂ) : matFun hA (fun t => ∑ k ∈ s, f k t) = ∑ k ∈ s, matFun hA (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using matFun_const hA 0
  | insert k s hk ih => rw [Finset.sum_insert hk, ← ih, matFun_add]; simp only [Finset.sum_insert hk]

/-- A vector is the sum of its parts at the small eigenvalues and of its part at the large ones. -/
lemma split_parts (r : ℝ) (v : EuclideanSpace ℂ ι) : ∃ s : Finset ℝ, (∀ lam ∈ s, |lam| ≤ r) ∧
    v = part hA {t | r < |t|} v + ∑ lam ∈ s, part hA {lam} v := by
  classical
  refine ⟨(Finset.univ.image hA.eigenvalues).filter fun t => |t| ≤ r, fun lam h => (Finset.mem_filter.1 h).2, ?_⟩
  have h1 : (1 : Matrix ι ι ℂ) = matFun hA ({t : ℝ | r < |t|}.indicator 1) +
      ∑ lam ∈ (Finset.univ.image hA.eigenvalues).filter fun t => |t| ≤ r, matFun hA (({lam} : Set ℝ).indicator 1) := by
    rw [← matFun_sum, matFun_add, ← one_smul ℂ (1 : Matrix ι ι ℂ), ← matFun_const hA]
    refine matFun_congr hA fun i => ?_
    by_cases h4 : r < |hA.eigenvalues i|
    · rw [indicator_of_mem (show hA.eigenvalues i ∈ {t : ℝ | r < |t|} from h4), Finset.sum_eq_zero]
      · simp
      · intro lam hl
        refine indicator_of_notMem (fun h5 => ?_) _
        rw [mem_singleton_iff.1 h5] at h4
        exact absurd (Finset.mem_filter.1 hl).2 (not_le.2 h4)
    · rw [indicator_of_notMem (show hA.eigenvalues i ∉ {t : ℝ | r < |t|} from h4), Finset.sum_eq_single (hA.eigenvalues i)]
      · rw [indicator_of_mem (mem_singleton _)]; simp
      · intro lam _ hne
        exact indicator_of_notMem (fun h5 => hne (mem_singleton_iff.1 h5).symm) _
      · intro h5
        exact (h5 (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), not_lt.1 h4⟩)).elim
  conv_lhs => rw [← act_one v, h1, act_add, map_sum, LinearMap.sum_apply]
  rfl

/-- An operator that is small on the parts of a vector at the eigenvalues in a finite list is small on the vector, up to the high part. -/
theorem split_bound {D : Matrix ι ι ℂ} {B δ r : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hr : 0 < r) (hD : ∀ v, ‖toEuclideanLin D v‖ ≤ B * ‖v‖) (Λ : Finset ℝ)
    (v : EuclideanSpace ℂ ι)
    (h : ∀ lam, |lam| ≤ r → part hA {lam} v = 0 ∨ (lam ∈ Λ ∧ ‖toEuclideanLin D (part hA {lam} v)‖ ≤ δ * ‖part hA {lam} v‖)) :
    ‖toEuclideanLin D v‖ ≤ B * (‖toEuclideanLin A v‖ / r) + Λ.card * (δ * ‖v‖) := by
  classical
  obtain ⟨s, hs, he⟩ := split_parts hA r v
  have h1 : ‖toEuclideanLin D (part hA {t | r < |t|} v)‖ ≤ B * (‖toEuclideanLin A v‖ / r) := by
    refine (hD _).trans (mul_le_mul_of_nonneg_left ?_ hB)
    rw [le_div_iff₀ hr, mul_comm]; exact high_part hA hr.le v
  have h2 : ‖∑ lam ∈ s, toEuclideanLin D (part hA {lam} v)‖ ≤ Λ.card * (δ * ‖v‖) := by
    calc _ ≤ ∑ lam ∈ s, ‖toEuclideanLin D (part hA {lam} v)‖ := norm_sum_le _ _
      _ ≤ ∑ lam ∈ s, if lam ∈ Λ then δ * ‖v‖ else 0 := by
          refine Finset.sum_le_sum fun lam hl => ?_
          rcases h lam (hs lam hl) with h3 | ⟨h3, h4⟩
          · rw [h3, map_zero, norm_zero]; split_ifs <;> positivity
          · rw [ite_eq_left h3]; exact h4.trans (mul_le_mul_of_nonneg_left (norm_part_le hA _ _) hδ)
      _ = ((s.filter (· ∈ Λ)).card : ℝ) * (δ * ‖v‖) := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2) (by positivity)
  conv_lhs => rw [he, map_add, map_sum]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end Split

section Spectrum

/-- Up to its sign, a nonzero eigenvalue of the grid matrix is a level. -/
lemma grid_level (S a₂ a₃ a₄ a₅ : ℕ) {lam : ℝ} (h0 : lam ≠ 0) (h1 : HasEigenvalue (toLin' (gridMatrix 2 2 S a₂ a₃ a₄ a₅)) lam) :
    ∃ i, HalfStrip.level (gridMatrix 2 2 S a₂ a₃ a₄ a₅) i = |lam| := by
  have hH : (gridMatrix 2 2 S a₂ a₃ a₄ a₅).IsHermitian := gridMatrix_isHermitian
  have hcol := gridMatrix_eq_zero_of_colour (α := 2) (β := 2) (S := S) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅)
  have h2 : HasEigenvalue (toLin' (gridMatrix 2 2 S a₂ a₃ a₄ a₅)) |lam| := by
    rcases abs_choice lam with h3 | h3 <;> rw [h3]
    · exact h1
    · exact hasEigenvalue_neg (col := fun p : gridSite S a₂ a₃ a₄ a₅ => gridColour S p) hcol h1
  generalize gridMatrix 2 2 S a₂ a₃ a₄ a₅ = M at *
  obtain ⟨w, hw0, hw⟩ := hasEigenvalue_iff_mulVec.1 h2
  obtain ⟨j, hj⟩ := TwoReflections.Mode.exists_eigenvalue_real hH hw0 (t := |lam|) le_rfl (by rw [hw]; simp)
  have h3 : hH.eigenvalues j = |lam| := sub_eq_zero.1 (abs_nonpos_iff.1 hj)
  obtain ⟨i, hi⟩ := TwoReflections.Mode.exists_level hH j (by rw [h3]; exact abs_pos.2 h0)
  exact ⟨i, hi.trans h3⟩

variable (a : Fin 5 → ℕ)

/-- The matrix `8T`. -/
noncomputable def opT8 : Op a := (8 : ℂ) • opT a

lemma opT8_herm : (opT8 a).IsHermitian := by
  have h1 : (opT a)ᴴ = opT a := by
    unfold opT
    rw [conjTranspose_add, VolumeGap.tripleProduct_isHermitian a (by decide) (by decide) (by decide),
      VolumeGap.tripleProduct_isHermitian a (by decide) (by decide) (by decide)]
  change ((8 : ℂ) • opT a)ᴴ = (8 : ℂ) • opT a
  rw [conjTranspose_smul, h1]; congr 1; simp

lemma act_opT8 (v : Sp a) : toEuclideanLin (opT8 a) v = (8 : ℂ) • toEuclideanLin (opT a) v := act_smul _ _ _

/-- The spectral projections of `8T` preserve the invariant space. -/
lemma part_mem (I : Set ℝ) {v : Sp a} (hv : v ∈ invariantSpace a) : part (opT8_herm a) I v ∈ invariantSpace a := by
  have h : IsScalar a (matFun (opT8_herm a) (I.indicator 1)) := fun k =>
    (matFun_commute (opT8_herm a) ((isScalar_opT (a := a)).smul 8 k).symm _).symm
  exact h.mem hv

/-- A nonzero eigenvalue of `8T` on the invariant space, up to its sign, is one of the positive levels. -/
theorem exists_level_of {lam : ℝ} (h0 : lam ≠ 0) {v : Sp a} (hv : v ∈ invariantSpace a) (hv0 : v ≠ 0) (h : toEuclideanLin (opT8 a) v = (lam : ℂ) • v) :
    ∃ i, HalfStrip.level (gridMatrix 2 2 (a 0) (a 1) (a 2) (a 3) (a 4)) i = |lam| := by
  have hN : Complex.I • normalForm 2 2 a = opT8 a := by
    unfold normalForm opT8 opT
    rw [smul_smul, ← smul_add, smul_smul]
    congr 1
    push_cast
    linear_combination (-8 : ℂ) * Complex.I_mul_I
  obtain ⟨r, hr, h2⟩ := (isInvEigenvalue_iff_grid 2 2 a lam).1 ⟨v, hv, hv0, by rw [hN]; exact h⟩
  rw [← Complex.ofReal_inj.1 hr] at h2
  exact grid_level _ _ _ _ _ h0 h2

end Spectrum

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- Below the level with the index `N` there are only the levels with a smaller index. -/
lemma level_index {b N : ℕ} {lam : ℝ} (h0 : lam ≠ 0) (hN : |lam| < q S d b N) {v : Sp (spins S d b)} (hv : v ∈ invariantSpace (spins S d b)) (hv0 : v ≠ 0)
    (h : toEuclideanLin (opT8 (spins S d b)) v = (lam : ℂ) • v) : ∃ i < N, q S d b i = |lam| := by
  obtain ⟨i, hi⟩ := exists_level_of (spins S d b) h0 hv hv0 h
  have hi' : q S d b i = |lam| := hi
  refine ⟨i, ?_, hi'⟩
  by_contra hiN
  have h1 : q S d b N ≤ q S d b i := TwoReflections.Count.level_mono (not_lt.1 hiN) (by
    change 0 < q S d b i; rw [hi']; exact abs_pos.2 h0)
  linarith

/-- **The last corollary, second part** (`uniform_low`), from the uniform law on every level and the growth of the levels. -/
theorem uniform_low_of (d : Fin 4 → ℕ) (h : ∀ i, UniformOn S d (levelSet S d i))
    (hq : ∀ C : ℝ, ∃ N, ∀ᶠ b in atTop, C * (bigM d b / Real.log (bigM d b)) < q S d b N)
    {w : List (Fin 6 × (ℝ → ℂ))} (hw : ∀ x ∈ w, Continuous x.2) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ ∈ invariantSpace (spins S d b),
      (∀ φ ∈ invariantSpace (spins S d b), toEuclideanLin (opT (spins S d b)) φ = 0 → inner ℂ φ ψ = 0) →
        ‖(8 : ℂ) • toEuclideanLin (opT (spins S d b)) ψ‖ ≤ C * (bigM d b / Real.log (bigM d b)) * ‖ψ‖ →
          ‖toEuclideanLin (word (spins S d b) (bigM d b) w - lawOp (spins S d b) (bigM d b) w) ψ‖ ≤ ε * ‖ψ‖ := by
  have hA : Allowed w := fun x hx => Or.inl (hw x hx)
  have hf := factor_word (h 0) (base_all (h 0)) hA
  obtain ⟨B₁, hB₁, hb₁⟩ := hf.bdd
  obtain ⟨B₂, hB₂, hb₂⟩ := hf.good.bdd
  set B := B₁ + B₂ with hB
  have hB0 : 0 ≤ B := by positivity
  -- the cut of the spectrum
  set C' := (|C| + 1) * (2 * (B + 1) / ε) with hC'
  have hC'0 : 0 < C' := by positivity
  obtain ⟨N, hN⟩ := hq C'
  set δ := ε / (2 * (2 * N + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hall : ∀ᶠ b in atTop, ∀ i < N, ∀ ψ ∈ levelSet S d i b,
      ‖toEuclideanLin (word (spins S d b) (bigM d b) w - lawOp (spins S d b) (bigM d b) w) ψ‖ < δ :=
    (eventually_all_finite (finite_lt_nat N)).2 fun i _ => (of_uniform (h i) hA hδ0).mono fun b hb ψ hψ => (hb ψ hψ).1
  filter_upwards [hN, hall, hb₁, fine_ev S d] with b h1 h2 h3 hfine ψ hψ hker hT
  set D := word (spins S d b) (bigM d b) w - lawOp (spins S d b) (bigM d b) w with hD
  have hDb : ∀ v, ‖toEuclideanLin D v‖ ≤ B * ‖v‖ := fun v => by
    rw [hD, act_sub, hB, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h3 v) (hfine.le_const (k := 0) hB₂ hb₂ v))
  set R := bigM d b / Real.log (bigM d b) with hR
  have hR0 : 0 < R := div_pos (by linarith [hfine.1]) (Real.log_pos hfine.1)
  set H := opT8_herm (spins S d b) with hH
  -- the list of the possible small eigenvalues
  set Λ : Finset ℝ := (Finset.range N).image (fun i => q S d b i) ∪ (Finset.range N).image (fun i => -q S d b i) with hΛ
  have hcard : (Λ.card : ℝ) ≤ 2 * N := by
    have : Λ.card ≤ N + N := (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
    have : (Λ.card : ℝ) ≤ N + N := by exact_mod_cast this
    linarith
  have key := split_bound H hB0 hδ0.le (mul_pos hC'0 hR0) hDb Λ ψ (fun lam hlam => by
    by_cases hv0 : part H {lam} ψ = 0
    · exact Or.inl hv0
    have hvi := part_mem (spins S d b) {lam} hψ
    have hev := act_part H lam ψ
    have hne : lam ≠ 0 := by
      rintro rfl
      rw [act_opT8, Complex.ofReal_zero, zero_smul] at hev
      have e2 := hker _ hvi ((smul_eq_zero.1 hev).resolve_left (by norm_num))
      rw [← inner_part] at e2
      exact hv0 (inner_self_eq_zero.1 e2)
    obtain ⟨i, hiN, hi⟩ := level_index hne (lt_of_le_of_lt hlam h1) hvi hv0 hev
    obtain ⟨s, hs, hsl⟩ : ∃ s ∈ ({1, -1} : Set ℝ), lam = s * q S d b i := by
      rcases abs_choice lam with h4 | h4
      · exact ⟨1, by simp, by rw [hi, h4, one_mul]⟩
      · exact ⟨-1, by simp, by rw [hi, h4]; ring⟩
    refine Or.inr ⟨?_, ?_⟩
    · rw [hΛ, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      rcases hs with rfl | rfl
      · exact Or.inl ⟨i, Finset.mem_range.2 hiN, by rw [hsl, one_mul]⟩
      · exact Or.inr ⟨i, Finset.mem_range.2 hiN, by rw [hsl]; ring⟩
    · set v := part H {lam} ψ with hv
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
      have h4 := h2 i hiN (((‖v‖⁻¹ : ℝ) : ℂ) • v) ⟨s, hs, Submodule.smul_mem _ _ hvi, by
        rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], by
          rw [← hsl, ← act_opT8, map_smul, hev, smul_comm]⟩
      rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_lt_iff₀ hn, mul_comm] at h4
      exact h4.le)
  -- the two errors
  have e1 : ‖toEuclideanLin (opT8 (spins S d b)) ψ‖ ≤ |C| * R * ‖ψ‖ := by
    rw [act_opT8]
    exact hT.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hR0.le) (norm_nonneg _))
  have e2 : B * (‖toEuclideanLin (opT8 (spins S d b)) ψ‖ / (C' * R)) ≤ ε / 2 * ‖ψ‖ := by
    have h4 : ‖toEuclideanLin (opT8 (spins S d b)) ψ‖ / (C' * R) ≤ ε / (2 * (B + 1)) * ‖ψ‖ := by
      rw [div_le_iff₀ (by positivity)]
      refine e1.trans ?_
      have h5 : ε / (2 * (B + 1)) * ‖ψ‖ * (C' * R) = (|C| + 1) * R * ‖ψ‖ := by rw [hC']; field_simp
      rw [h5]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hR0.le) (norm_nonneg _)
    calc _ ≤ (B + 1) * (ε / (2 * (B + 1)) * ‖ψ‖) := mul_le_mul (by linarith) h4 (by positivity) (by positivity)
      _ = _ := by field_simp
  have e3 : Λ.card * (δ * ‖ψ‖) ≤ ε / 2 * ‖ψ‖ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc _ ≤ (2 * N + 1 : ℝ) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
      _ = _ := by rw [hδ]; field_simp
  linarith

end ThreePairings.Word
