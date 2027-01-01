/-
"The Three Pairings on One State" (`pairings.tex`): the levels, the pattern and the simple eigenvalues for an arbitrary order of the outer spins.
-/
import ThreePairings.Defs
import TwoReflections.CountFlip
import FreeEnd.RulesFirst
import SquareRootGrowth.DiamCount

namespace ThreePairings

open Matrix VolumeGap ConservedQuantity Set Filter Topology HalfStrip

/-- The levels do not depend on the order of the outer spins. -/
theorem level_perm (S : ℕ) (a : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) (i : ℕ) :
    level (gridMatrix 2 2 S (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3))) i = level (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) i := by
  unfold level; simp only [SquareRootGrowth.Diam.levelCount_perm]

theorem secondSmallest_perm (a : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) : secondSmallest (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) = secondSmallest (a 0) (a 1) (a 2) (a 3) := by
  have h : [a (σ 0), a (σ 1), a (σ 2), a (σ 3)].Perm [a 0, a 1, a 2, a 3] := by
    have := Equiv.Perm.ofFn_comp_perm σ a
    simpa [List.ofFn_succ] using this
  unfold secondSmallest
  congr 1
  refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun x y _ _ h1 h2 => le_antisymm h1 h2) ?_ ?_ (((List.mergeSort_perm _ _).trans h).trans (List.mergeSort_perm _ _).symm)
  all_goals
    have := List.pairwise_mergeSort (le := fun x y : ℕ => decide (x ≤ y)) (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega) (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    simpa using this _

theorem le_secondSmallest {b x y z w : ℕ} : b ≤ secondSmallest (b + x) (b + y) (b + z) (b + w) := by
  rcases HalfStrip.Op.secondSmallest_mem (b + x) (b + y) (b + z) (b + w) with h | h | h | h <;> omega

/-- A common shift of the outer spins does not change the pattern. -/
theorem pattern_shift {m dn x y z w : ℕ} {lam : ℤ} (h : HasPattern m dn lam x y z w) (b : ℕ) : HasPattern m dn lam (b + x) (b + y) (b + z) (b + w) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1]; congr 1; push_cast; ring
  · rw [← h2]; congr 1; push_cast; ring
  · rw [← h3]; push_cast; ring

theorem pattern_parity {m dn x y z w : ℕ} {lam : ℤ} (h : HasPattern m dn lam x y z w) : (lam - dn) % 2 = 0 ∧ ((x + y + z + w : ℕ) : ℤ) % 2 = dn % 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases abs_cases ((x : ℤ) - y) with h4 | h4 <;> rcases abs_cases ((z : ℤ) - w) with h5 | h5 <;> constructor <;> push_cast <;> omega

/-- Every family has a pattern. -/
theorem exists_isPattern {S : ℕ} (hS : 0 < S) (d : Fin 4 → ℕ) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) : ∃ (m dn : ℕ) (lam : ℤ), IsPatternOf S d m dn lam := by
  obtain ⟨m, dn, lam, π, hπ, hmn⟩ := FreeEnd.RulesFirst.exists_pattern' d
  refine ⟨m, dn, lam, hS, hd, ?_, hmn, π, hπ⟩
  have h1 := (pattern_parity hπ).2
  have h2 : ∑ i, d (π i) = ∑ i, d i := Equiv.sum_comp π d
  simp only [Fin.sum_univ_four] at h2
  obtain ⟨k, hk⟩ := hd
  omega

/-- The rule of the pattern in the good order, for all large spins of the family. -/
theorem IsPatternOf.eventually {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) : ∃ π : Equiv.Perm (Fin 4), ∀ B₀ : ℕ, ∀ᶠ b in atTop,
    HasPattern m dn lam (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) ∧ B₀ ≤ secondSmallest (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) ∧
      ((secondSmallest (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) : ℕ) : ℝ) + 1 = bigM d b ∧
        ∀ i, level (gridMatrix 2 2 S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3))) i = q S d b i := by
  obtain ⟨-, -, -, -, π, hπ⟩ := hp
  refine ⟨π, fun B₀ => ?_⟩
  filter_upwards [eventually_ge_atTop B₀] with b hb
  refine ⟨pattern_shift hπ b, hb.trans le_secondSmallest, ?_, fun i => level_perm S (fun k => b + d k) π i⟩
  unfold bigM
  rw [secondSmallest_perm (fun k => b + d k) π]

theorem IsPatternOf.parity {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) : (lam - dn) % 2 = 0 := by
  obtain ⟨-, -, -, -, π, hπ⟩ := hp
  exact (pattern_parity hπ).1

theorem level_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (i : ℕ) : 0 ≤ level M i := by
  refine Real.sInf_nonneg fun x hx => ?_
  by_contra h
  have : SquareRootGrowth.levelCount M x = 0 := by
    unfold SquareRootGrowth.levelCount
    split_ifs with hM
    · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ hj => ?_)
      linarith [hj.1, hj.2]
    · rfl
  rw [mem_ofPred_eq, this] at hx
  exact absurd hx (Nat.not_lt_zero _)

/-- A level that is not zero is at least the smallest positive eigenvalue. -/
theorem level_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {i : ℕ} (h : level M i < level M (i + 1)) : 0 < level M i := by
  refine lt_of_le_of_ne (level_nonneg M i) fun h0 => ?_
  have hsub : {x | i + 1 < SquareRootGrowth.levelCount M x} ⊆ {x | i < SquareRootGrowth.levelCount M x} := fun x hx => (Nat.lt_succ_self i).trans hx
  have hne : {x | i < SquareRootGrowth.levelCount M x}.Nonempty := by
    by_contra h1
    have h2 := Set.subset_eq_empty hsub (not_nonempty_iff_eq_empty.1 h1)
    have h3 : level M (i + 1) = 0 := by unfold level; rw [h2, Real.sInf_empty]
    linarith
  by_cases hM : M.IsHermitian
  · obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ j, 0 < hM.eigenvalues j → δ ≤ hM.eigenvalues j := by
      have hf := (Set.toFinite (Set.range fun j => if 0 < hM.eigenvalues j then hM.eigenvalues j else 1))
      by_cases hι : Nonempty ι
      · obtain ⟨y, ⟨j, rfl⟩, hy⟩ := Set.exists_min_image _ id hf (Set.range_nonempty _)
        refine ⟨_, ?_, fun k hk => (hy _ ⟨k, rfl⟩).trans_eq (ite_eq_left hk)⟩
        dsimp only [id]; split_ifs with h1
        · exact h1
        · exact one_pos
      · exact ⟨1, one_pos, fun j => absurd ⟨j⟩ hι⟩
    have h4 : δ ≤ level M i := le_csInf hne fun x hx => by
      have h5 : 0 < SquareRootGrowth.levelCount M x := Nat.zero_lt_of_lt hx
      unfold SquareRootGrowth.levelCount at h5
      rw [dite_eq_left hM] at h5
      obtain ⟨j, hj⟩ := Finset.card_pos.1 h5
      have h6 := (Finset.mem_filter.1 hj).2
      exact (hδ' j h6.1).trans h6.2
    linarith
  · obtain ⟨x, hx⟩ := hne
    unfold SquareRootGrowth.levelCount at hx
    rw [mem_ofPred_eq, dite_eq_right hM] at hx
    exact Nat.not_lt_zero _ hx

open Finset in
/-- Two unit eigenvectors at a simple eigenvalue are not orthogonal. -/
theorem not_orth {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ℝ} {j₀ : ι} (hj : ∀ j ≠ j₀, hM.eigenvalues j ≠ μ) {u u' : ι → ℂ}
    (h : ∀ i, ∑ j, (M i j : ℂ) * u j = μ * u i) (h' : ∀ i, ∑ j, (M i j : ℂ) * u' j = μ * u' i) (h1 : ∑ i, ‖u i‖ ^ 2 = 1) (h1' : ∑ i, ‖u' i‖ ^ 2 = 1) :
    ∑ i, (starRingEnd ℂ) (u i) * u' i ≠ 0 := by
  intro h0
  have hz : ∀ v : ι → ℂ, (∀ i, ∑ j, (M i j : ℂ) * v j = μ * v i) → ∀ j ≠ j₀, TwoReflections.Mode.coef hM v j = 0 := fun v hv j hjj => by
    have e := TwoReflections.Mode.coef_mul hM v j
    rw [show (fun i => ∑ k, (M i k : ℂ) * v k) = fun i => (0 : ℂ) - (-(μ : ℂ)) * v i from funext fun i => by rw [hv]; ring] at e
    have e0 : TwoReflections.Mode.coef hM (fun _ => (0 : ℂ)) j = 0 := by simp [TwoReflections.Mode.coef]
    rw [TwoReflections.Mode.coef_sub hM (fun _ => 0) v, e0] at e
    have e1 : ((hM.eigenvalues j - μ : ℝ) : ℂ) * TwoReflections.Mode.coef hM v j = 0 := by push_cast; linear_combination -e
    exact (mul_eq_zero.1 e1).resolve_left (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (hj j hjj)))
  set c := TwoReflections.Mode.coef hM u j₀
  set c' := TwoReflections.Mode.coef hM u' j₀
  -- a combination without coefficients
  have hc0 : c ≠ 0 := fun hc => by
    have e := TwoReflections.Mode.parseval hM u
    rw [h1, sum_eq_zero fun j _ => ?_] at e
    · exact zero_ne_one e
    · by_cases hjj : j = j₀
      · rw [hjj]; change ‖c‖ ^ 2 = 0; rw [hc]; simp
      · rw [hz u h j hjj]; simp
  have hw : ∀ i, u' i - c' / c * u i = 0 := by
    have e := TwoReflections.Mode.parseval hM fun i => u' i - c' / c * u i
    rw [sum_eq_zero fun j _ => ?_] at e
    · intro i
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 e.symm i (mem_univ i)
      simpa using this
    · rw [TwoReflections.Mode.coef_sub]
      by_cases hjj : j = j₀
      · rw [hjj]; change ‖c' - c' / c * c‖ ^ 2 = 0; rw [div_mul_cancel₀ _ hc0]; simp
      · rw [hz u h j hjj, hz u' h' j hjj]; simp
  have e1 : ∀ i, u' i = c' / c * u i := fun i => sub_eq_zero.1 (hw i)
  have e2 : ∑ i, (starRingEnd ℂ) (u i) * u' i = c' / c * ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [e1, ← Complex.conj_mul']; ring
  rw [h1, Complex.ofReal_one, mul_one] at e2
  rw [e2] at h0
  rw [sum_eq_zero fun i _ => by rw [e1, h0]; simp] at h1'
  exact zero_ne_one h1'

/-- A level between two other levels is a simple eigenvalue. -/
theorem simple_index {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {i : ℕ} (h : ∀ k ≤ i, level M k < level M (k + 1)) :
    ∃ j₀, ∀ j ≠ j₀, hM.eigenvalues j ≠ level M i := by
  have hpos := level_pos (h i le_rfl)
  obtain ⟨lo, l0, l1, l2⟩ : ∃ lo, 0 ≤ lo ∧ lo < level M i ∧ (i ≠ 0 → level M (i - 1) < lo) := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact ⟨0, le_rfl, hpos, fun h1 => absurd h0 h1⟩
    · have h1 := h (i - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at h1
      have h2 := level_nonneg M (i - 1)
      exact ⟨(level M (i - 1) + level M i) / 2, by linarith, by linarith, fun _ => by linarith⟩
  have h3 := h i le_rfl
  obtain ⟨j₀, -, h4⟩ := TwoReflections.Mode.one_eigenvalue hM (hi := (level M i + level M (i + 1)) / 2) l0 l1 (by linarith) (by linarith) l2
    fun h0 => level_pos (by have := h (i - 1) (by omega); exact this)
  refine ⟨j₀, fun j hj he => ?_⟩
  rcases h4 j hj with h5 | h5 <;> linarith

open Finset in
/-- A level in a strictly increasing initial segment has a unit eigenvector. -/
theorem exists_unit_vector {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {i : ℕ} (h : ∀ k ≤ i, level M k < level M (k + 1)) :
    ∃ u : ι → ℂ, (∀ s, ∑ s', (M s s' : ℂ) * u s' = level M i * u s) ∧ ∑ s, ‖u s‖ ^ 2 = 1 := by
  have hpos := level_pos (h i le_rfl)
  obtain ⟨lo, l0, l1, l2⟩ : ∃ lo, 0 ≤ lo ∧ lo < level M i ∧ (i ≠ 0 → level M (i - 1) < lo) := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact ⟨0, le_rfl, hpos, fun h1 => absurd h0 h1⟩
    · have h1 := h (i - 1) (by omega)
      rw [Nat.sub_add_cancel h0] at h1
      have h2 := level_nonneg M (i - 1)
      exact ⟨(level M (i - 1) + level M i) / 2, by linarith, by linarith, fun _ => by linarith⟩
  have h3 := h i le_rfl
  obtain ⟨j₀, h4, -⟩ := TwoReflections.Mode.one_eigenvalue hM (hi := (level M i + level M (i + 1)) / 2) l0 l1 (by linarith) (by linarith) l2
    fun h0 => level_pos (by have := h (i - 1) (by omega); exact this)
  refine ⟨fun s => ((hM.eigenvectorBasis j₀ s : ℝ) : ℂ), fun s => ?_, ?_⟩
  · have h5 := congrFun (hM.mulVec_eigenvectorBasis j₀) s
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, h4] at h5
    beta_reduce
    exact_mod_cast h5
  · have h5 := hM.eigenvectorBasis.orthonormal.1 j₀
    have h6 : ‖hM.eigenvectorBasis j₀‖ ^ 2 = 1 := by rw [h5, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h6
    simpa only [Complex.norm_real] using h6

/-- The levels of a strictly increasing initial segment are different. -/
theorem levels_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {K : ℕ} (h : ∀ k ≤ K, level M k < level M (k + 1)) {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) (hij : j ≠ i) :
    level M j ≠ level M i := by
  have key : ∀ a b, a < b → b ≤ K → level M a < level M b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact fun hb => h a (by omega)
    | succ n hn ih => exact fun hb => (ih (by omega)).trans (h n (by omega))
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact (key j i h1 hi).ne
  · exact (key i j h1 hj).ne'

/-- **Every fixed initial segment of the positive spectrum is simple for large spins** (`levels_simple`). -/
theorem simple_levels {S : ℕ} (hS : 0 < S) (d : Fin 4 → ℕ) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) : ∀ᶠ b in atTop, 0 < q S d b i ∧ q S d b i < q S d b (i + 1) := by
  obtain ⟨m, dn, lam, hp⟩ := exists_isPattern hS d hd
  obtain ⟨π, hπ⟩ := hp.eventually
  obtain ⟨B₀, h⟩ := TwoReflections.Count.fixed_levels_simple hS hp.2.2.1 hp.parity hp.2.2.2.1 i
  filter_upwards [hπ B₀] with b hb
  have h1 := h _ _ _ _ hb.1 hb.2.1
  rw [hb.2.2.2, hb.2.2.2] at h1
  exact ⟨level_pos h1, h1⟩

/-- For large spins two eigenvectors at a fixed level, in the good order, are not orthogonal. -/
theorem IsPatternOf.simple {S : ℕ} {m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∃ B₀ : ℕ, ∀ x y z w : ℕ, HasPattern m dn lam x y z w → B₀ ≤ secondSmallest x y z w → ∀ u u' : gridSite S x y z w → ℂ,
      (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = level (gridMatrix 2 2 S x y z w) i * u s) →
        (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u' s' = level (gridMatrix 2 2 S x y z w) i * u' s) →
          ∑ s, ‖u s‖ ^ 2 = 1 → ∑ s, ‖u' s‖ ^ 2 = 1 → ∑ s, (starRingEnd ℂ) (u s) * u' s ≠ 0 := by
  choose B hB using TwoReflections.Count.fixed_levels_simple (m := m) (lam := lam) hS hn hpar hmn
  refine ⟨(Finset.range (i + 1)).sup B, fun x y z w hp hb u u' h h' h1 h1' => ?_⟩
  obtain ⟨j₀, hj⟩ := simple_index (gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := x) (a₃ := y) (a₄ := z) (a₅ := w)) (i := i) fun k hk =>
    hB k x y z w hp ((Finset.le_sup (f := B) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))).trans hb)
  exact not_orth _ hj h h' h1 h1'

end ThreePairings
