/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Proposition 2.2 (no splitting of zeros) and
the asymptotics of the gap along a ray.
-/
import ThreeSpin.RankCount
import ThreeSpin.RankAsym

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

/-! ### The two nullities -/

/-- The colour of a site of the limit grid: `true` on the targets. -/
def rayCol {b c a : ℕ} {M : ℤ} (p : raySite b c a M) : Bool :=
  decide ((p.1.1 + p.1.2) / 2 % 2 = 0)

lemma rayMatrix_eq_zero_of_col {b c a : ℕ} {M : ℤ} (p q : raySite b c a M) (h : rayCol p = rayCol q) :
    rayMatrix b c a M p q = 0 := by
  simp only [rayCol, decide_eq_decide] at h
  exact linkKernel_eq_zero_of_colour 0 (by omega)

/-- The nullity of the limit. -/
lemma ray_nullity_aux {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0) :
    Module.finrank ℝ (LinearMap.ker (toLin' (rayMatrix b c a M))) +
      ((idxSites b c a M).filter fun q => idxCol b c a M q = false).card =
      ((idxSites b c a M).filter fun q => idxCol b c a M q = true).card + 2 *
        if (a + b) % 2 = 1 then 0 else (rowWindow b c a M).card - (a - min b c) / 2 :=
  (rayModel hbc hM).nullity hbc hM (nodeChain_spin a) (col := rayCol) (fun _ _ _ => rfl)
    rayMatrix_eq_zero_of_col

/-- The nullity of the finite operator. -/
lemma fin_nullity_aux {b c a S a₅ : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (h5 : (a₅ : ℤ) = S - M) (h1 : (a + b + c : ℤ) ≤ 2 * S - M) (h2 : a ≤ a₅) :
    Module.finrank ℝ (LinearMap.ker (toLin' (gridMatrix 1 1 S b c a a₅))) +
      ((idxSites b c a M).filter fun q => idxCol b c a M q = false).card =
      ((idxSites b c a M).filter fun q => idxCol b c a M q = true).card + 2 *
        if (a + b) % 2 = 1 then 0 else (rowWindow b c a M).card - (a - min b c) / 2 := by
  have h2' : (a : ℝ) ≤ a₅ := by exact_mod_cast h2
  refine (gridModel hbc hM h5 h1 h2).nullity hbc hM (nodeChain_stark a (by linarith))
    (col := fun p => gridColour S p) (fun i j _ => ?_) gridMatrix_eq_zero_of_colour
  unfold gridColour idxCol finPt
  dsimp only
  rw [show idxL b c i + ((S : ℤ) + idxG a M j) - S = idxL b c i + idxG a M j by ring]

/-- The sites of one colour, counted in the indices. -/
lemma card_filter_ray {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    {P : ℤ × ℤ → Prop} [DecidablePred P] {R : ℕ × ℕ → Prop} [DecidablePred R]
    (h : ∀ i j, P (rayPt b c a M i j) ↔ R (i, j)) :
    ((raySite b c a M).filter P).card = ((idxSites b c a M).filter R).card := by
  symm
  refine card_bij (fun q _ => rayPt b c a M q.1 q.2) (fun q hq => ?_) (fun q _ q' _ e => ?_) fun p hp => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hq
    exact mem_filter.2 ⟨(rayPt_mem hbc hM _ _).2 h1, (h _ _).2 h2⟩
  · obtain ⟨h1, h2⟩ := (rayModel hbc hM).inj _ _ _ _ e
    exact Prod.ext h1 h2
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨i, j, rfl⟩ := rayPt_surj h1
    exact ⟨(i, j), mem_filter.2 ⟨(rayPt_mem hbc hM _ _).1 h1, (h _ _).1 h2⟩, rfl⟩

lemma card_raySource {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0) :
    (raySource b c a M).card = ((idxSites b c a M).filter fun q => idxCol b c a M q = false).card :=
  card_filter_ray hbc hM fun i j => by
    simp only [idxCol, decide_eq_false_iff_not, rayPt]; omega

lemma card_rayTarget {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0) :
    (rayTarget b c a M).card = ((idxSites b c a M).filter fun q => idxCol b c a M q = true).card :=
  card_filter_ray hbc hM fun i j => by
    simp only [idxCol, decide_eq_true_eq, rayPt]

/-- For two equal spins no source lies in the first row. -/
lemma rowWindow_eq_empty {b a : ℕ} {M : ℤ} : rowWindow b b a M = ∅ := by
  refine filter_eq_empty_iff.2 fun j _ => ?_
  rw [mem_idxSites]
  simp only [idxCol, decide_eq_false_iff_not, idxL, sub_self, abs_zero]
  rintro ⟨⟨-, h1, h2⟩, h3⟩
  omega

/-- The number of the sources in the first row is `h`. -/
lemma card_rowWindow {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (h : b ≤ c) : (rowWindow b c a M).card = rayH b c a M := by
  unfold rowWindow rayH
  have hL : idxL b c 0 = c - b := by
    unfold idxL; rw [abs_of_nonpos (by omega)]; push_cast; ring
  refine card_bij (fun j _ => idxG a M j) (fun j hj => ?_) (fun j _ j' _ e => ?_) fun g hg => ?_
  · rw [mem_filter, mem_idxSites, hL] at hj
    simp only [idxCol, decide_eq_false_iff_not, hL] at hj
    obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := hj
    rw [mem_range] at h1
    unfold idxG at *
    rw [mem_filter, mem_Icc, abs_lt]
    refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;> omega
  · unfold idxG at e; omega
  · rw [mem_filter, mem_Icc, abs_lt] at hg
    obtain ⟨⟨h1, h2⟩, h3, ⟨h4, h5⟩, h6⟩ := hg
    refine ⟨((g + a + M) / 2).toNat, ?_, by unfold idxG; omega⟩
    rw [mem_filter, mem_range, mem_idxSites]
    simp only [idxCol, decide_eq_false_iff_not, hL]
    unfold idxG idxN
    refine ⟨?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> omega

/-! ### The comparison of the two matrices -/

/-- The sites of the finite grid are those of the limit, shifted by `S`. -/
def shiftEquiv {b c a S a₅ : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (h5 : (a₅ : ℤ) = S - M) (h1 : (a + b + c : ℤ) ≤ 2 * S - M) (h2 : a ≤ a₅) :
    raySite b c a M ≃ gridSite S b c a a₅ where
  toFun p := ⟨(p.1.1, p.1.2 + S), by
    have := mem_raySite.1 p.2
    rw [mem_gridSite]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega⟩
  invFun p := ⟨(p.1.1, p.1.2 - S), by
    have := mem_gridSite.1 p.2
    rw [mem_raySite]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega⟩
  left_inv p := Subtype.ext (Prod.ext rfl (by simp))
  right_inv p := Subtype.ext (Prod.ext rfl (by simp))

/-- The bound for the entries of the difference. -/
noncomputable def rayBound (b c a : ℕ) (M : ℤ) : ℝ :=
  4 * ((a : ℝ) + b + c + |(M : ℝ)| + 2) * ∑ p ∈ raySite b c a M, (rayX b c p + rayY a M p)

lemma rayX_nonneg (b c : ℕ) (p : ℤ × ℤ) : 0 ≤ rayX b c p :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma rayY_nonneg (a : ℕ) (M : ℤ) (p : ℤ × ℤ) : 0 ≤ rayY a M p :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma entry_bound {b c a S a₅ : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (h5 : (a₅ : ℤ) = S - M) (h1 : (a + b + c : ℤ) ≤ 2 * S - M) (h2 : a ≤ a₅)
    (hS : 5 * ((a : ℝ) + b + c + |(M : ℝ)| + 2) ≤ S) (p q : raySite b c a M) :
    |((gridMatrix 1 1 S b c a a₅).submatrix (shiftEquiv hbc hM h5 h1 h2) (shiftEquiv hbc hM h5 h1 h2) -
      (S : ℝ) • rayMatrix b c a M) p q| ≤ rayBound b c a M := by
  set Q : ℝ := (a : ℝ) + b + c + |(M : ℝ)| + 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hnn : ∀ p, 0 ≤ rayX b c p + rayY a M p := fun p => add_nonneg (rayX_nonneg _ _ _) (rayY_nonneg _ _ _)
  have hle : ∀ p ∈ raySite b c a M, 4 * Q * rayX b c p ≤ rayBound b c a M ∧
      4 * Q * rayY a M p ≤ rayBound b c a M := fun p hp => by
    have h := single_le_sum (f := fun p => rayX b c p + rayY a M p) (fun p _ => hnn p) hp
    have hx := rayX_nonneg b c p
    have hy := rayY_nonneg a M p
    unfold rayBound
    rw [← hQ]
    constructor <;> exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have kX : ∀ p ∈ raySite b c a M, |gridX S b c (p.1, p.2 + S) - S * rayX b c p| ≤ rayBound b c a M :=
    fun p hp => by
      have := mem_raySite.1 hp
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      have hM0 := abs_nonneg (M : ℝ)
      exact (abs_gridX_sub (Q := Q) (by linarith) hS (by omega) (by omega) (by omega)).trans (hle p hp).1
  have kY : ∀ p ∈ raySite b c a M, |gridD S a a₅ (p.1, p.2 + S) - S * rayY a M p| ≤ rayBound b c a M :=
    fun p hp => by
      have := mem_raySite.1 hp
      exact (abs_gridD_sub (b := b) (c := c) (Q := Q) h5 le_rfl hS (by omega) (by omega) (by omega)
        (by omega) (by omega)).trans (hle p hp).2
  have h0 : 0 ≤ rayBound b c a M := by
    unfold rayBound
    exact mul_nonneg (by positivity) (sum_nonneg fun p _ => hnn p)
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  change |linkKernel (fun p => |(1 : ℝ)| * gridX S b c p) (fun p => |(1 : ℝ)| * gridD S a a₅ p)
    (p.1, p.2 + S) (q.1, q.2 + S) - S * linkKernel (rayX b c) (rayY a M) p q| ≤ _
  simp only [abs_one, one_mul]
  unfold linkKernel
  dsimp only
  have e1 : (q.2 + (S : ℤ) = p.2 + S) ↔ q.2 = p.2 := by omega
  have e2 : (p.2 + (S : ℤ) = q.2 + S) ↔ p.2 = q.2 := by omega
  have e3 : (q.2 + (S : ℤ) = p.2 + S + 2) ↔ q.2 = p.2 + 2 := by omega
  have e4 : (p.2 + (S : ℤ) = q.2 + S + 2) ↔ p.2 = q.2 + 2 := by omega
  simp only [e1, e2, e3, e4]
  split_ifs
  · exact kX q hq
  · exact kX p hp
  · exact kY q hq
  · exact kY p hp
  · simpa using h0

lemma gridMatrix_two (S b c a a₅ : ℕ) : gridMatrix 2 2 S b c a a₅ = (2 : ℝ) • gridMatrix 1 1 S b c a a₅ := by
  ext p q
  simp only [gridMatrix, gridEntry, linkKernel, Matrix.smul_apply, smul_eq_mul, abs_one, one_mul,
    abs_two]
  split_ifs <;> simp

/-! ### FROZEN statements -/

/-- **Proposition 2.2 (no splitting of zeros)** for the limit: the nullity is `|P| - |S| + 2h`, with
`h = 0` for mixed parities or `B = C`, and `A ≤ B ≤ C` otherwise. -/
theorem ray_nullity (b c a : ℕ) (M : ℤ) (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0) :
    ((a + b) % 2 = 1 ∨ b = c → Module.finrank ℝ (LinearMap.ker (toLin' (rayMatrix b c a M))) +
        (raySource b c a M).card = (rayTarget b c a M).card) ∧
      ((a + b) % 2 = 0 → a ≤ b → b ≤ c →
        Module.finrank ℝ (LinearMap.ker (toLin' (rayMatrix b c a M))) + (raySource b c a M).card =
          (rayTarget b c a M).card + 2 * rayH b c a M) := by
  have h := ray_nullity_aux hbc hM
  rw [← card_raySource hbc hM, ← card_rayTarget hbc hM] at h
  refine ⟨fun h' => ?_, fun h1 h2 h3 => ?_⟩
  · have : (if (a + b) % 2 = 1 then 0 else (rowWindow b c a M).card - (a - min b c) / 2) = 0 := by
      split_ifs with h1
      · rfl
      · obtain rfl := h'.resolve_left h1
        rw [rowWindow_eq_empty, card_empty, Nat.zero_sub]
    rw [this] at h
    exact h
  · rw [ite_eq_right (by omega), card_rowWindow hbc hM h3, min_eq_left h3, Nat.sub_eq_zero_of_le h2] at h
    exact h

/-- **Proposition 2.2** for the finite operator: at the spins `(s; B, C; A, s - M)` with
`2s - M ≥ A + B + C` and `s - M ≥ A` the nullity of `T` is the nullity of the limit. -/
theorem finite_nullity (b c a : ℕ) (M : ℤ) (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    {S a₅ : ℕ} (h5 : (a₅ : ℤ) = S - M) (h1 : (a + b + c : ℤ) ≤ 2 * S - M) (h2 : a ≤ a₅) :
    Module.finrank ℝ (LinearMap.ker (toLin' (gridMatrix 1 1 S b c a a₅))) =
      Module.finrank ℝ (LinearMap.ker (toLin' (rayMatrix b c a M))) := by
  have e1 := ray_nullity_aux hbc hM
  have e2 := fin_nullity_aux hbc hM h5 h1 h2
  omega

/-- The remark after Theorem 1.1: along a ray with a nonzero level the least `q` is `8 s ν + O(1)`,
where `ν` is the least positive modulus of `U_z`. Here `2ν = qmin (rayMatrix …)`. -/
theorem ray_asymptotic (b c a : ℕ) (M : ℤ) (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (hne : rayMatrix b c a M ≠ 0) :
    ∃ K : ℝ, ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → (a + b + c : ℤ) ≤ 2 * S - M → a ≤ a₅ →
      |qmin (gridMatrix 2 2 S b c a a₅) - 8 * ((S : ℝ) / 2) * (qmin (rayMatrix b c a M) / 2)| ≤ K := by
  set R := rayMatrix b c a M with hR
  have hRH : R.IsHermitian := rayMatrix_isHermitian b c a M
  set n : ℝ := ((Fintype.card (raySite b c a M) : ℕ) : ℝ) with hn
  set C : ℝ := n * |rayBound b c a M| with hC
  have hC0 : 0 ≤ C := by positivity
  -- the spins beyond a fixed size
  obtain ⟨S₀, hS₀⟩ := exists_nat_ge (5 * ((a : ℝ) + b + c + |(M : ℝ)| + 2))
  have hlarge : ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → (a + b + c : ℤ) ≤ 2 * S - M → a ≤ a₅ → S₀ ≤ S →
      |qmin (gridMatrix 2 2 S b c a a₅) - 8 * ((S : ℝ) / 2) * (qmin R / 2)| ≤ 2 * C := by
    intro S a₅ h5 h1 h2 hS
    have hS' : 5 * ((a : ℝ) + b + c + |(M : ℝ)| + 2) ≤ S := hS₀.trans (by exact_mod_cast hS)
    have hSpos : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) hS'
    set e := shiftEquiv hbc hM h5 h1 h2 with he
    set G := (gridMatrix 1 1 S b c a a₅).submatrix e e with hG
    have hGH : G.IsHermitian := gridMatrix_isHermitian.submatrix e
    have hSRH : ((S : ℝ) • R).IsHermitian := IsHermitian.ext fun i j => by
      have := hRH.apply i j
      simp only [star_trivial, Matrix.smul_apply] at this ⊢
      rw [this]
    have hSR0 : (S : ℝ) • R ≠ 0 := smul_ne_zero hSpos.ne' hne
    have hker : Module.finrank ℝ (LinearMap.ker (toLin' G)) =
        Module.finrank ℝ (LinearMap.ker (toLin' ((S : ℝ) • R))) := by
      rw [hG, finrank_ker_submatrix, finrank_ker_smul _ hSpos.ne']
      exact finite_nullity b c a M hbc hM h5 h1 h2
    have hent : ∀ x, ∑ i, ((G - (S : ℝ) • R) *ᵥ x) i ^ 2 ≤ C ^ 2 * ∑ i, x i ^ 2 :=
      mulVec_sq_le_of_entries fun p q => (entry_bound hbc hM h5 h1 h2 hS' p q).trans (le_abs_self _)
    have hent' : ∀ x, ∑ i, (((S : ℝ) • R - G) *ᵥ x) i ^ 2 ≤ C ^ 2 * ∑ i, x i ^ 2 := fun x => by
      have := hent x
      rw [← neg_sub, neg_mulVec] at this
      simpa using this
    have hG0 : G ≠ 0 := fun h0 => by
      have h1 : Module.finrank ℝ (LinearMap.ker (toLin' G)) = Fintype.card (raySite b c a M) := by
        rw [h0, map_zero, LinearMap.ker_zero, finrank_top, Module.finrank_fintype_fun_eq_card]
      have h2 : LinearMap.ker (toLin' ((S : ℝ) • R)) = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [← hker, h1, Module.finrank_fintype_fun_eq_card]
      rw [LinearMap.ker_eq_top] at h2
      exact hSR0 (by simpa using h2)
    have k1 := qmin_le_qmin_add hGH hSRH hSR0 hker hC0 hent
    have k2 := qmin_le_qmin_add hSRH hGH hG0 hker.symm hC0 hent'
    have hG1 : gridMatrix 1 1 S b c a a₅ ≠ 0 := fun h0 => hG0 (by rw [hG, h0]; rfl)
    rw [qmin_smul hRH hne hSpos] at k1 k2
    rw [hG, qmin_submatrix] at k1 k2
    rw [gridMatrix_two, qmin_smul gridMatrix_isHermitian hG1 two_pos, abs_le]
    constructor <;> linarith
  -- the finitely many small spins
  set F : ℕ → ℝ := fun S =>
    |qmin (gridMatrix 2 2 S b c a ((S : ℤ) - M).toNat) - 8 * ((S : ℝ) / 2) * (qmin R / 2)| with hF
  refine ⟨2 * C + ∑ S ∈ range S₀, F S, fun S a₅ h5 h1 h2 => ?_⟩
  have hF0 : 0 ≤ ∑ S ∈ range S₀, F S := sum_nonneg fun _ _ => abs_nonneg _
  by_cases hS : S₀ ≤ S
  · exact (hlarge S a₅ h5 h1 h2 hS).trans (by linarith)
  · have h := single_le_sum (f := F) (fun _ _ => abs_nonneg _) (mem_range.2 (not_le.1 hS))
    obtain rfl : a₅ = ((S : ℤ) - M).toNat := by omega
    exact h.trans (by linarith)

end ThreeSpin
