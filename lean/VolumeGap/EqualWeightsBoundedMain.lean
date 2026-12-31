/-
"The Volume Gap at Five-Valent Vertices", Theorem 7.4 (three bounded legs), for positive spins: the linear law
from the three-spin theorem and the comparison with the limit.
-/
import VolumeGap.EqualWeightsBoundedLinks
import VolumeGap.HeronStark
import VolumeGap.Permute

namespace VolumeGap

open Matrix Finset Module.End ThreeSpin

/-! ### The rows of the difference -/

lemma sum_indicator_le {A : Finset (ℤ × ℤ)} (r : ℤ × ℤ) {c : ℝ} (hc : 0 ≤ c) :
    ∑ q : A, (if q.1 = r then c else 0) ≤ c := by
  rw [Finset.sum_coe_sort A (fun q => if q = r then c else 0), Finset.sum_ite_eq']
  split_ifs <;> simp [hc]

section Rows

variable {K S₀ : ℕ} {eX eT eI C : ℚ} {b c a S a₅ : ℕ} {M : ℤ}

/-- The absolute row sums of the difference are at most `C`. -/
lemma row_sum_le (H : BoundedCheck K S₀ eX eT eI C) (hS : S₀ ≤ S) (hb : 1 ≤ b) (hbK : b ≤ K) (hc : 1 ≤ c)
    (hcK : c ≤ K) (ha : 1 ≤ a) (haK : a ≤ K) (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (h5 : (a₅ : ℤ) = S - M) (h1 : (a + b + c : ℤ) ≤ 2 * S - M) (h2 : a ≤ a₅) (p : raySite b c a M) :
    ∑ q, |((gridMatrix 1 1 S b c a a₅).submatrix (shiftEquiv hbc hM h5 h1 h2) (shiftEquiv hbc hM h5 h1 h2) -
      (S : ℝ) • rayMatrix b c a M) p q| ≤ C := by
  obtain ⟨hX0, hT0, hI0⟩ := H.nonneg
  have hX0' : (0 : ℝ) ≤ eX := by exact_mod_cast hX0
  have hT0' : (0 : ℝ) ≤ eT := by exact_mod_cast hT0
  have hI0' : (0 : ℝ) ≤ eI := by exact_mod_cast hI0
  have hs1 : (eX : ℝ) + 2 * eT ≤ C := by exact_mod_cast H.sum.1
  have hs2 : 2 * (eX : ℝ) + 2 * eI ≤ C := by exact_mod_cast H.sum.2
  set eD : ℝ := if p.1.1 = 2 * K then (eT : ℝ) else eI with heD
  set eU : ℝ := if p.1.1 = 2 * K then (0 : ℝ) else eX with heU
  have hD0 : 0 ≤ eD := by rw [heD]; split_ifs <;> assumption
  have hU0 : 0 ≤ eU := by rw [heU]; split_ifs <;> first | assumption | exact le_rfl
  -- the two kinds of links
  have kX : ∀ p q : ℤ × ℤ, p ∈ raySite b c a M → q ∈ raySite b c a M → p.1 = q.1 + 2 → p.2 = q.2 →
      |gridX S b c (p.1, p.2 + S) - S * rayX b c p| ≤ eX := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hp hq h3 h4
    have hp := mem_raySite.1 hp
    have hq := mem_raySite.1 hq
    dsimp only at hp hq h3 h4 ⊢
    obtain ⟨L, rfl⟩ : ∃ L, x = 2 * L := ⟨x / 2, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, y = 2 * g := ⟨y / 2, by omega⟩
    exact linkX_error H.x hX0 (H.size.trans hS) hb hbK hc hcK hbc (by omega) (by omega) (by omega) (by omega)
  have kD : ∀ p' q : ℤ × ℤ, p' ∈ raySite b c a M → q ∈ raySite b c a M → p'.1 = q.1 → p'.2 = q.2 + 2 →
      p'.1 = p.1.1 → |gridD S a a₅ (p'.1, p'.2 + S) - S * rayY a M p'| ≤ eD := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hp hq h3 h4 h6
    have hp := mem_raySite.1 hp
    have hq := mem_raySite.1 hq
    dsimp only at hp hq h3 h4 h6 ⊢
    obtain ⟨L, rfl⟩ : ∃ L, x = 2 * L := ⟨x / 2, by omega⟩
    obtain ⟨g, rfl⟩ : ∃ g, y = 2 * g := ⟨y / 2, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w : ℕ, 2 * (w : ℤ) = a + M + 2 * g := ⟨((a + M + 2 * g) / 2).toNat, by omega⟩
    rw [heD, ← h6]
    split_ifs with h7
    · obtain rfl : L = K := by omega
      exact linkD_error H.top hT0 H.size hS h5 ha haK le_rfl (by omega) (by omega) hw (by omega) (by omega)
    · exact linkD_error (H.inner L (mem_Ico.2 ⟨by omega, by omega⟩)) hI0 H.size hS h5 ha haK (by omega)
        (by omega) (by omega) hw (by omega) (by omega)
  -- the entries of the row
  have key : ∀ q : raySite b c a M,
      |((gridMatrix 1 1 S b c a a₅).submatrix (shiftEquiv hbc hM h5 h1 h2) (shiftEquiv hbc hM h5 h1 h2) -
        (S : ℝ) • rayMatrix b c a M) p q| ≤
      (if q.1 = (p.1.1 + 2, p.1.2) then eU else 0) + (if q.1 = (p.1.1 - 2, p.1.2) then (eX : ℝ) else 0) +
        ((if q.1 = (p.1.1, p.1.2 + 2) then eD else 0) + (if q.1 = (p.1.1, p.1.2 - 2) then eD else 0)) := by
    intro q
    have hnn : ∀ (P : Prop) [Decidable P] {t : ℝ}, 0 ≤ t → 0 ≤ if P then t else 0 := fun P _ t ht => by
      split_ifs <;> simp [ht]
    have n1 := hnn (q.1 = (p.1.1 + 2, p.1.2)) hU0
    have n2 := hnn (q.1 = (p.1.1 - 2, p.1.2)) hX0'
    have n3 := hnn (q.1 = (p.1.1, p.1.2 + 2)) hD0
    have n4 := hnn (q.1 = (p.1.1, p.1.2 - 2)) hD0
    change |linkKernel (fun p => |(1 : ℝ)| * gridX S b c p) (fun p => |(1 : ℝ)| * gridD S a a₅ p)
      (p.1.1, p.1.2 + S) (q.1.1, q.1.2 + S) - S * linkKernel (rayX b c) (rayY a M) p q| ≤ _
    simp only [abs_one, one_mul]
    unfold linkKernel
    dsimp only
    have e1 : (q.1.2 + (S : ℤ) = p.1.2 + S) ↔ q.1.2 = p.1.2 := by omega
    have e2 : (p.1.2 + (S : ℤ) = q.1.2 + S) ↔ p.1.2 = q.1.2 := by omega
    have e3 : (q.1.2 + (S : ℤ) = p.1.2 + S + 2) ↔ q.1.2 = p.1.2 + 2 := by omega
    have e4 : (p.1.2 + (S : ℤ) = q.1.2 + S + 2) ↔ p.1.2 = q.1.2 + 2 := by omega
    simp only [e1, e2, e3, e4]
    by_cases c1 : q.1.1 = p.1.1 + 2 ∧ q.1.2 = p.1.2
    · rw [ite_eq_left c1, ite_eq_left c1]
      have hU : eU = eX := by
        have := mem_raySite.1 q.2
        rw [heU, ite_eq_right (by omega)]
      rw [ite_eq_left (show q.1 = (p.1.1 + 2, p.1.2) from Prod.ext c1.1 c1.2), hU] at *
      exact (kX q p q.2 p.2 c1.1 c1.2).trans (by linarith)
    rw [ite_eq_right c1, ite_eq_right c1]
    by_cases c2 : p.1.1 = q.1.1 + 2 ∧ p.1.2 = q.1.2
    · rw [ite_eq_left c2, ite_eq_left c2]
      rw [ite_eq_left (show q.1 = (p.1.1 - 2, p.1.2) from Prod.ext (by dsimp only; omega) c2.2.symm)] at *
      exact (kX p q p.2 q.2 c2.1 c2.2).trans (by linarith)
    rw [ite_eq_right c2, ite_eq_right c2]
    by_cases c3 : q.1.1 = p.1.1 ∧ q.1.2 = p.1.2 + 2
    · rw [ite_eq_left c3, ite_eq_left c3]
      rw [ite_eq_left (show q.1 = (p.1.1, p.1.2 + 2) from Prod.ext c3.1 c3.2)] at *
      exact (kD q p q.2 p.2 c3.1 c3.2 c3.1).trans (by linarith)
    rw [ite_eq_right c3, ite_eq_right c3]
    by_cases c4 : p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 + 2
    · rw [ite_eq_left c4, ite_eq_left c4]
      rw [ite_eq_left (show q.1 = (p.1.1, p.1.2 - 2) from Prod.ext c4.1.symm (by dsimp only; omega))] at *
      exact (kD p q p.2 q.2 c4.1 c4.2 rfl).trans (by linarith)
    rw [ite_eq_right c4, ite_eq_right c4, mul_zero, sub_zero, abs_zero]
    positivity
  refine (sum_le_sum fun q _ => key q).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have i1 := sum_indicator_le (A := raySite b c a M) (p.1.1 + 2, p.1.2) hU0
  have i2 := sum_indicator_le (A := raySite b c a M) (p.1.1 - 2, p.1.2) hX0'
  have i3 := sum_indicator_le (A := raySite b c a M) (p.1.1, p.1.2 + 2) hD0
  have i4 := sum_indicator_le (A := raySite b c a M) (p.1.1, p.1.2 - 2) hD0
  have : eU + eX + (eD + eD) ≤ C := by
    rw [heU, heD]; split_ifs <;> linarith
  linarith

end Rows

/-! ### The limit -/

lemma slopeNu_nonneg : 0 ≤ slopeNu := Real.sqrt_nonneg _

lemma le_of_sharpLevel {a : Fin 3 → ℕ} {M : ℤ} {μ : ℝ} (h : SharpLevel a M μ) : slopeNu ≤ |μ| := by
  rcases h with h | h
  · exact h.2.ge
  · exact (slopeNu_lt.trans h).le

/-- The three-spin theorem for positive spins at most `3`. -/
lemma three_spin_six {a : Fin 3 → ℕ} (ha : ∀ i, 1 ≤ a i) (h6 : ∀ i, a i ≤ 6) {M : ℤ} {μ : ℝ}
    (hμ : IsUzEigenvalue a M μ) (h0 : μ ≠ 0) : slopeNu ≤ |μ| := by
  by_cases hc : (∃ i j, a i % 2 ≠ a j % 2) ∨ ∃ i j, i ≠ j ∧ a i = a j
  · exact le_of_sharpLevel (three_spin_mixed_or_equal ha hc hμ h0)
  push Not at hc
  obtain ⟨hpar, hne⟩ := hc
  set σ := Tuple.sort a with hσ
  have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  have h01 : a (σ 0) < a (σ 1) := lt_of_le_of_ne (hmono (by decide)) (hne _ _ (by simp))
  have h12 : a (σ 1) < a (σ 2) := lt_of_le_of_ne (hmono (by decide)) (hne _ _ (by simp))
  have p1 := hpar (σ 0) (σ 1)
  have p2 := hpar (σ 1) (σ 2)
  have b1 := ha (σ 0)
  have b2 := h6 (σ 2)
  exact le_of_sharpLevel (SharpLevel.of_perm σ (three_spin_ordered (a := a ∘ σ) (fun i => ha _) h01 h12
    (fun i j => hpar _ _) (Or.inl (by change a (σ 2) ≤ a (σ 1) + 4; omega))
    ((isUzEigenvalue_perm a σ).2 hμ) h0))

/-- The gap of the limit grid. -/
lemma ray_gap_six {b c a : ℕ} {M : ℤ} (hb : 1 ≤ b) (hb6 : b ≤ 6) (hc : 1 ≤ c) (hc6 : c ≤ 6) (ha : 1 ≤ a)
    (ha6 : a ≤ 6) (hbc : (b + c) % 2 = 0) : GapAtLeast (rayMatrix b c a M) (2 * slopeNu) := by
  intro μ hμ h0
  have h := (level_iff (a := ![b, c, a]) (M := M) (μ := μ / 2) 1 hbc).2 (by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact hμ)
  have := three_spin_six (a := ![b, c, a]) (by intro i; fin_cases i <;> assumption)
    (by intro i; fin_cases i <;> assumption) h (by simpa using h0)
  rw [abs_div, abs_two] at this
  linarith

/-! ### The linear law -/

/-- The linear law in the pairing `(b, c | a, a₅)` with `b + c` even. -/
theorem linear_law {K S₀ : ℕ} {eX eT eI C : ℚ} (H : BoundedCheck K S₀ eX eT eI C) (hK6 : K ≤ 6)
    {b c a S a₅ : ℕ} (hS : S₀ ≤ S) (hb : 1 ≤ b) (hbK : b ≤ K) (hc : 1 ≤ c)
    (hcK : c ≤ K) (ha : 1 ≤ a) (haK : a ≤ K) (hbc : (b + c) % 2 = 0) :
    GapAtLeast (gridMatrix 2 2 S b c a a₅) (4 * slopeNu * S - 2 * C) := by
  by_cases hE : Nonempty (gridSite S b c a a₅)
  swap
  · have := not_nonempty_iff.1 hE
    exact gapAtLeast_of_eq_zero (fun i => isEmptyElim i) _
  obtain ⟨p, hp⟩ := hE
  have hp := mem_gridSite.1 hp
  have hsize := H.size
  have hKS : 8 * K + 2 ≤ S := by omega
  obtain ⟨M, h5⟩ : ∃ M : ℤ, (a₅ : ℤ) = S - M := ⟨S - a₅, by ring⟩
  have hM : (a + b + c + M) % 2 = 0 := by omega
  have h1 : (a + b + c : ℤ) ≤ 2 * S - M := by omega
  have h2 : a ≤ a₅ := by omega
  set R := rayMatrix b c a M with hR
  have hRH : R.IsHermitian := rayMatrix_isHermitian b c a M
  have hSpos : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  set e := shiftEquiv hbc hM h5 h1 h2 with he
  set G := (gridMatrix 1 1 S b c a a₅).submatrix e e with hG
  have hGH : G.IsHermitian := gridMatrix_isHermitian.submatrix e
  have hSRH : ((S : ℝ) • R).IsHermitian := IsHermitian.ext fun i j => by
    have := hRH.apply i j
    simp only [star_trivial, Matrix.smul_apply] at this ⊢
    rw [this]
  have hker : Module.finrank ℝ (LinearMap.ker (toLin' G)) =
      Module.finrank ℝ (LinearMap.ker (toLin' ((S : ℝ) • R))) := by
    rw [hG, finrank_ker_submatrix, finrank_ker_smul _ hSpos.ne']
    exact finite_nullity b c a M hbc hM h5 h1 h2
  by_cases hG0 : G = 0
  · refine gapAtLeast_of_eq_zero (fun i j => ?_) _
    have : gridMatrix 1 1 S b c a a₅ i j = 0 := by
      have := congrFun (congrFun hG0 (e.symm i)) (e.symm j)
      simpa [hG] using this
    rw [gridMatrix_two, Matrix.smul_apply, this, smul_zero]
  have hG1 : gridMatrix 1 1 S b c a a₅ ≠ 0 := fun h0 => hG0 (by rw [hG, h0]; rfl)
  have hR0 : R ≠ 0 := fun h0 => by
    have h3 : Module.finrank ℝ (LinearMap.ker (toLin' G)) = Fintype.card (raySite b c a M) := by
      rw [hker, h0, smul_zero, map_zero, LinearMap.ker_zero, finrank_top,
        Module.finrank_fintype_fun_eq_card]
    have h4 : LinearMap.ker (toLin' G) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [h3, Module.finrank_fintype_fun_eq_card]
    rw [LinearMap.ker_eq_top] at h4
    exact hG0 (by simpa using h4)
  have hrow := row_sum_le H hS hb hbK hc hcK ha haK hbc hM h5 h1 h2
  have hsymm : ∀ i j, (G - (S : ℝ) • R) i j = (G - (S : ℝ) • R) j i := fun i j => by
    have := (hGH.sub hSRH).apply j i
    simpa only [star_trivial] using this
  have hcol : ∀ j, ∑ i, |(G - (S : ℝ) • R) i j| ≤ C := fun j => by
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (hrow j)
    rw [hsymm i j]
  have hC0 : (0 : ℝ) ≤ C := by
    obtain ⟨h3, h4, h5⟩ := H.nonneg
    have := H.sum.1
    exact_mod_cast (by linarith : (0 : ℚ) ≤ C)
  have hent : ∀ x, ∑ i, (((S : ℝ) • R - G) *ᵥ x) i ^ 2 ≤ (C : ℝ) ^ 2 * ∑ i, x i ^ 2 := fun x => by
    have := mulVec_sq_le_of_rows hrow hcol x
    rw [← neg_sub, neg_mulVec] at this
    simpa using this
  have k2 := qmin_le_qmin_add hSRH hGH hG0 hker.symm hC0 hent
  rw [qmin_smul hRH hR0 hSpos, hG, qmin_submatrix] at k2
  have hq : 2 * slopeNu ≤ qmin R := (gapAtLeast_iff_le_qmin hR0 hRH).1
    (ray_gap_six hb (hbK.trans hK6) hc (hcK.trans hK6) ha (haK.trans hK6) hbc)
  have h0 : gridMatrix 2 2 S b c a a₅ ≠ 0 := by
    rw [gridMatrix_two]; exact smul_ne_zero two_ne_zero hG1
  refine (gapAtLeast_iff_le_qmin h0 gridMatrix_isHermitian).2 ?_
  rw [gridMatrix_two, qmin_smul gridMatrix_isHermitian hG1 two_pos]
  nlinarith [mul_le_mul_of_nonneg_left hq hSpos.le]

/-- The linear law for every position of the fourth leg. -/
theorem linear_law_perm {K S₀ : ℕ} {eX eT eI C : ℚ} (H : BoundedCheck K S₀ eX eT eI C) (hK6 : K ≤ 6)
    {S : ℕ} {a : Fin 4 → ℕ} (hS : S₀ ≤ S) (i : Fin 4) (ha1 : ∀ k, k ≠ i → 1 ≤ a k)
    (ha : ∀ k, k ≠ i → a k ≤ K) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (4 * slopeNu * S - 2 * C) := by
  obtain ⟨σ, h3, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 3 = i ∧ (a (σ 0) + a (σ 1)) % 2 = 0 := by
    have hτ : ∀ i : Fin 4, ∃ τ : Equiv.Perm (Fin 4), τ 3 = i := by decide +kernel
    obtain ⟨τ, hτ⟩ := hτ i
    obtain ⟨π₁, h10, h11, h12, h13⟩ : ∃ π : Equiv.Perm (Fin 4), π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1 ∧ π 3 = 3 := by
      decide +kernel
    obtain ⟨π₂, h20, h21, h22, h23⟩ : ∃ π : Equiv.Perm (Fin 4), π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0 ∧ π 3 = 3 := by
      decide +kernel
    by_cases k1 : (a (τ 0) + a (τ 1)) % 2 = 0
    · exact ⟨τ, hτ, k1⟩
    by_cases k2 : (a (τ 0) + a (τ 2)) % 2 = 0
    · exact ⟨π₁.trans τ, by simp only [Equiv.trans_apply, h13, hτ],
        by simp only [Equiv.trans_apply, h10, h11]; exact k2⟩
    · exact ⟨π₂.trans τ, by simp only [Equiv.trans_apply, h23, hτ],
        by simp only [Equiv.trans_apply, h20, h21]; omega⟩
  have hne : ∀ j : Fin 4, j ≠ 3 → σ j ≠ i := fun j hj h => hj (σ.injective (h.trans h3.symm))
  refine (gap_perm S a σ _).1 (linear_law H hK6 hS (ha1 _ (hne 0 (by decide))) (ha _ (hne 0 (by decide)))
    (ha1 _ (hne 1 (by decide))) (ha _ (hne 1 (by decide))) (ha1 _ (hne 2 (by decide)))
    (ha _ (hne 2 (by decide))) hσ)

/-! ### Theorem 7.4 for positive spins -/

lemma gapAtLeast_of_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {g : ℝ} (hg : g ≤ 0) :
    GapAtLeast M g := fun _ _ _ => hg.trans (abs_nonneg _)

lemma slopeNu_bounds : (0.615 : ℝ) ≤ slopeNu ∧ slopeNu ≤ 0.6154 := by
  have h1 : √2 ≤ (1.4143 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h2 : (1.4142 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold slopeNu
  exact ⟨Real.le_sqrt_of_sq_le (by linarith), Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩⟩

/-- **Theorem 7.4** for positive bounded legs; the hypothesis is the finite computation, for positive legs. -/
theorem bounded_legs_gap_pos
    (h : ∀ S a b c d : ℕ, 1 ≤ S → S ≤ 226 → 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → a ≤ 6 → b ≤ 6 → c ≤ 6 → d ≤ S + 18 →
      GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607)
    {S : ℕ} {a : Fin 4 → ℕ} (hS : 1 ≤ S) (ha1 : ∀ k, 1 ≤ a k) (i : Fin 4)
    (ha : ∀ k, k ≠ i → a k ≤ 6) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) 4.5579607 ∧
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (8 * slopeNu * ((S : ℝ) / 2) - 1370) := by
  obtain ⟨n1, n2⟩ := slopeNu_bounds
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  by_cases hS2 : 227 ≤ S
  · have hS2' : (227 : ℝ) ≤ S := by exact_mod_cast hS2
    have h1 := linear_law_perm boundedCheck_six le_rfl hS2 i (fun k _ => ha1 k) ha
    refine ⟨fun μ hμ h0 => le_trans ?_ (h1 μ hμ h0), fun μ hμ h0 => le_trans ?_ (h1 μ hμ h0)⟩
    · push_cast; nlinarith
    · push_cast; linarith
  · refine ⟨?_, gapAtLeast_of_nonpos ?_⟩
    · obtain ⟨σ, h3⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 3 = i := by
        have hτ : ∀ i : Fin 4, ∃ τ : Equiv.Perm (Fin 4), τ 3 = i := by decide +kernel
        exact hτ i
      have hne : ∀ j : Fin 4, j ≠ 3 → σ j ≠ i := fun j hj h => hj (σ.injective (h.trans h3.symm))
      have b0 := ha _ (hne 0 (by decide))
      have b1 := ha _ (hne 1 (by decide))
      have b2 := ha _ (hne 2 (by decide))
      refine (gap_perm S a σ _).1 ?_
      by_cases hd : a (σ 3) ≤ S + 18
      · exact h S _ _ _ _ hS (by omega) (ha1 _) (ha1 _) (ha1 _) (ha1 _) b0 b1 b2 hd
      · refine gapAtLeast_of_eq_zero (fun p => ?_) _
        have := mem_gridSite.1 p.2
        omega
    · have : (S : ℝ) ≤ 226 := by exact_mod_cast (by omega : S ≤ 226)
      nlinarith

/-- **Theorem 7.4** for positive bounded legs, the constants `97` and `453`. No computation enters. -/
theorem bounded_legs_small_pos {S : ℕ} {a : Fin 4 → ℕ} (i : Fin 4) (ha1 : ∀ k, k ≠ i → 1 ≤ a k) :
    ((∀ k, k ≠ i → a k ≤ 2) →
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (8 * slopeNu * ((S : ℝ) / 2) - 97)) ∧
    ((∀ k, k ≠ i → a k ≤ 4) →
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (8 * slopeNu * ((S : ℝ) / 2) - 453)) := by
  obtain ⟨n1, n2⟩ := slopeNu_bounds
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  constructor <;> intro ha
  · by_cases hS2 : 40 ≤ S
    · refine fun μ hμ h0 => le_trans ?_ (linear_law_perm boundedCheck_two (by norm_num) hS2 i ha1 ha μ hμ h0)
      push_cast; linarith
    · have : (S : ℝ) ≤ 39 := by exact_mod_cast (by omega : S ≤ 39)
      exact gapAtLeast_of_nonpos (by nlinarith)
  · by_cases hS2 : 184 ≤ S
    · refine fun μ hμ h0 => le_trans ?_ (linear_law_perm boundedCheck_four (by norm_num) hS2 i ha1 ha μ hμ h0)
      push_cast; linarith
    · have : (S : ℝ) ≤ 183 := by exact_mod_cast (by omega : S ≤ 183)
      exact gapAtLeast_of_nonpos (by nlinarith)

end VolumeGap
