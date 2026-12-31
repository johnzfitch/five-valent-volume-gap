/-
Helpers for `ThreeSpin.Intercept`: `q_min` as the first intercept above the least level of `U_z`, and
"The two extremal rays": the expansion at the spins `(1/2, 1, 1)`, `M = ±1/2`.
-/
import ThreeSpin.InterceptMoving

namespace ThreeSpin

open Matrix Finset Module Module.End VolumeGap VolumeGap.PencilAux

namespace Icpt

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

/-- `8T` on the invariant space and `gridMatrix 2 2`. -/
lemma level8_grid {S a₅ : ℕ} {q : ℝ} : IsLevel8T S a₅ a q ↔
    q ≠ 0 ∧ HasEigenvalue (toLin' (gridMatrix 2 2 S (a 0) (a 1) (a 2) a₅)) q := by
  refine and_congr_right fun _ => ?_
  have h := isInvEigenvalue_iff_grid 2 2 (pencilSpins S a₅ a) (q : ℂ)
  have e : Complex.I • normalForm 2 2 (pencilSpins S a₅ a) =
      (8 : ℂ) • (tripleProduct (pencilSpins S a₅ a) 0 1 2 + tripleProduct (pencilSpins S a₅ a) 0 3 4) := by
    rw [normalForm, smul_smul, ← smul_add, smul_smul]
    congr 1
    push_cast
    linear_combination -8 * Complex.I_sq
  rw [e] at h
  refine Iff.trans (show _ ↔ IsInvEigenvalue _ _ _ from Iff.rfl) (h.trans ?_)
  constructor
  · rintro ⟨r, h1, h2⟩
    rwa [Complex.ofReal_injective h1]
  · exact fun h => ⟨q, rfl, h⟩

lemma level8_neg {S a₅ : ℕ} {q : ℝ} (h : IsLevel8T S a₅ a q) : IsLevel8T S a₅ a (-q) := by
  rw [level8_iff] at h ⊢
  exact ⟨neg_ne_zero.2 h.1, by rw [eightT_neg]; exact h.2⟩

/-- `q_min = 4 H_s ν + 4 κ₀ + O(1/H_s)`, `ν` the least positive level and `κ₀` the least eigenvalue of `P_ν K P_ν`. -/
theorem qmin_intercept_aux (ha : ∀ i, 1 ≤ a i) {ν : ℝ} (hν : 0 < ν)
    (hmin : ∀ μ : ℝ, IsUzEigenvalue a M μ → μ ≠ 0 → ν ≤ |μ|) {m : ℕ} {κ : Fin m → ℝ} (hκ : ListsKappa a M ν κ)
    (hm : 0 < m) : ∃ C : ℝ, ∃ S₀ : ℕ, 0 < C ∧ ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → S₀ ≤ S → 1 ≤ hParam S M ∧
      |qmin (gridMatrix 2 2 S (a 0) (a 1) (a 2) a₅) - (4 * hParam S M * ν + 4 * κ ⟨0, hm⟩)| ≤ C / hParam S M := by
  obtain ⟨δ, hδ, hiso⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, IsUzEigenvalue a M μ → μ ≠ ν → δ < |μ - ν| := by
    obtain ⟨f, d, -, hd, hf⟩ := exists_list (uV_symm (a := a) (M := M))
    obtain ⟨g, hg, hg'⟩ := exists_gap (μ := f) (ν := ν) (δ := 0) fun i hi => abs_pos.2 (sub_ne_zero.2 hi)
    refine ⟨g / 2, by linarith, fun μ hμ h0 => ?_⟩
    have h1 : 0 < #{i | f i = μ} := by
      rw [hf]
      refine finrank_pos_iff_exists_ne_zero.2 ?_
      obtain ⟨v, hv, h0⟩ := (isUz_iff.1 hμ).exists_hasEigenvector
      exact ⟨⟨v, hv⟩, fun h => h0 (congrArg Subtype.val h)⟩
    obtain ⟨i, hi⟩ := card_pos.1 h1
    have h2 := (mem_filter.1 hi).2
    have := hg' i (by rw [h2]; exact h0)
    rw [h2] at this; linarith
  obtain ⟨C, S₀, hC, h⟩ := intercepts_level hν hδ hiso hκ
  set R : ℝ := ((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2 with hR
  obtain ⟨S₁, hS₁⟩ := exists_nat_ge ((12 * R ^ 3 + 4 * |1 - (M : ℝ) / 2| * ν) / (4 * δ) + 1 + |(M : ℝ)|)
  refine ⟨C, max S₀ (max S₁ (3 * (a 0 + a 1 + a 2) + M.natAbs)), hC, fun S a₅ hM hS => ?_⟩
  obtain ⟨hRH, q, ⟨q1, q2, q3⟩, q4⟩ := h S a₅ hM (le_of_max_le_left hS)
  have hS2 := le_of_max_le_right hS
  have hS3 : (S₁ : ℝ) ≤ S := by exact_mod_cast le_of_max_le_left hS2
  have hS4 := le_of_max_le_right hS2
  have hHS : hParam S M = S + (1 - (M : ℝ) / 2) := by unfold hParam; ring
  have hHb : (12 * R ^ 3 + 4 * |1 - (M : ℝ) / 2| * ν) / (4 * δ) + 1 ≤ hParam S M := by
    rw [hHS]
    have k1 := le_abs_self (M : ℝ)
    have k2 := abs_nonneg (M : ℝ)
    linarith
  have hR0 : 0 ≤ R := by positivity
  have p1 : 0 ≤ (12 * R ^ 3 + 4 * |1 - (M : ℝ) / 2| * ν) / (4 * δ) := by positivity
  have hH1 : 1 ≤ hParam S M := by linarith
  refine ⟨hH1, ?_⟩
  have hHδ : 12 * R ^ 3 + 4 * |1 - (M : ℝ) / 2| * ν ≤ hParam S M * (4 * δ) := by
    have : (12 * R ^ 3 + 4 * |1 - (M : ℝ) / 2| * ν) / (4 * δ) ≤ hParam S M := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  set G := gridMatrix 2 2 S (a 0) (a 1) (a 2) a₅ with hG
  have hlev : ∀ i, IsLevel8T S a₅ a (q i) := fun i => by
    rw [level8_iff]
    refine ⟨(q4 i).1.ne', ?_⟩
    rw [← q3 _ (q2 i)]
    exact card_pos.2 ⟨i, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have hG0 : G ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := level8_grid.1 (hlev ⟨0, hm⟩)
    rw [← hG, h0] at h2
    obtain ⟨x, hx, e⟩ := hasEigenvalue_iff_mulVec.1 h2
    rw [zero_mulVec] at e
    exact (smul_ne_zero h1 hx) e.symm
  have hle : qmin G ≤ q ⟨0, hm⟩ := by
    have h1 := level8_grid.1 (hlev ⟨0, hm⟩)
    have := qmin_le_abs h1.2 h1.1
    rwa [abs_of_pos (q4 _).1] at this
  have hpos := qmin_pos hG0 gridMatrix_isHermitian
  have hq : IsLevel8T S a₅ a (qmin G) := by
    obtain ⟨μ, h1, h2, h3⟩ := (qmin_isLeast hG0 gridMatrix_isHermitian).1
    have h4 : IsLevel8T S a₅ a μ := level8_grid.2 ⟨h2, h1⟩
    rcases abs_choice μ with h5 | h5
    · rw [h3, h5]; exact h4
    · rw [h3, h5]; exact level8_neg h4
  have hlow := moving_bound_aux ha hM (by omega) hmin hq
  rw [abs_of_pos hpos] at hlow
  change 8 * ((S : ℝ) / 2) * ν - 12 * R ^ 3 ≤ qmin G at hlow
  have hwin : |qmin G - 4 * hParam S M * ν| ≤ 4 * hParam S M * δ := by
    have k1 := (abs_le.1 (show |q ⟨0, hm⟩ - 4 * hParam S M * ν| ≤ 4 * hParam S M * δ from q2 _)).2
    have k2 : (1 - (M : ℝ) / 2) * ν ≤ |1 - (M : ℝ) / 2| * ν := mul_le_mul_of_nonneg_right (le_abs_self _) hν.le
    have k3 : 4 * hParam S M * ν = 4 * S * ν + 4 * ((1 - (M : ℝ) / 2) * ν) := by rw [hHS]; ring
    rw [abs_le]
    constructor <;> linarith
  have hcard : 0 < #{i | q i = qmin G} := by
    rw [q3 _ hwin]; exact (level8_iff.1 hq).2
  obtain ⟨i, hi⟩ := card_pos.1 hcard
  have h6 := (mem_filter.1 hi).2
  have h7 : q ⟨0, hm⟩ ≤ q i := q1 (Fin.mk_le_of_le_val (Nat.zero_le _))
  rw [show qmin G = q ⟨0, hm⟩ from le_antisymm hle (h6 ▸ h7)]
  exact (q4 _).2

/-! ### The spins `1/2, 1, 1` -/

/-- The least level is simple. -/
lemma extremal_simple : finrank ℂ ↥(uzLevel ![1, 2, 2] 1 slopeNu) = 1 := by
  obtain ⟨h, hc⟩ := uz_charpoly
  have hν := slopeNu_facts
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : uzLevel ![1, 2, 2] 1 slopeNu ≠ ⊥ :=
    isUz_iff_level.1 (three_spin_attained ⟨⟨1, rfl⟩, rfl⟩)
  have h1 : finrank ℂ ↥(uzLevel ![1, 2, 2] 1 slopeNu) ≤ 1 := by
    have e : finrank ℂ ↥(uzLevel ![1, 2, 2] 1 slopeNu) =
        finrank ℂ ↥(eigenspace ((toEuclideanLin (uTot ![1, 2, 2] 2)).restrict h) (slopeNu : ℂ)) :=
      (eigen_finrank (a := ![1, 2, 2]) (M := 1) (X := toEuclideanLin (uTot ![1, 2, 2] 2))
        (x := (toEuclideanLin (uTot ![1, 2, 2] 2)).restrict h) (fun _ => rfl) _).symm
    rw [e]
    refine (LinearMap.finrank_eigenspace_le _ _).trans ?_
    rw [hc]
    by_contra hcon
    push Not at hcon
    have h2 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (by
      intro hz
      have := congrArg (Polynomial.eval 1) hz
      norm_num at this)).1 hcon
    have h3 := h2.2
    simp only [Polynomial.IsRoot.def, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
      Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_ofNat, Polynomial.derivative_ofNat, Polynomial.eval_zero, Polynomial.eval_one] at h3
    have h4 : 20 * slopeNu ^ 4 - 60 * slopeNu ^ 2 + 7 = 0 := by
      apply Complex.ofReal_injective
      push_cast at h3 ⊢
      linear_combination 4 * h3
    rw [show slopeNu ^ 4 = (slopeNu ^ 2) ^ 2 by ring, hν.2] at h4
    nlinarith [Real.sqrt_nonneg 2]
  have h2 : finrank ℂ ↥(uzLevel ![1, 2, 2] 1 slopeNu) ≠ 0 := fun h => h0 (Submodule.finrank_eq_zero.1 h)
  omega

lemma extremal_min {M : ℤ} : ∀ μ : ℝ, IsUzEigenvalue ![1, 2, 2] M μ → μ ≠ 0 → slopeNu ≤ |μ| := fun μ h h0 => by
  rcases three_spin_mixed_or_equal (a := ![1, 2, 2]) (by decide) (Or.inr ⟨1, 2, by decide, rfl⟩) h h0 with h | h
  · exact h.2.ge
  · exact (slopeNu_lt.trans h).le

set_option maxHeartbeats 800000 in
/-- The exact formula at `M = 1/2`, expanded. -/
lemma slope_expand {s : ℝ} (hs : 3 / 2 ≤ s) :
    |8 * √(slopeRoot (-1) s) - 4 * (2 * s + 1 / 2) * slopeNu - (1 - 1 / √2) / slopeNu| ≤ 20 / s := by
  obtain ⟨hν, hν2⟩ := slopeNu_facts
  obtain ⟨b1, b2⟩ := slopeRoot_bounds hs
  have h2 : √2 < 1.41422 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2' : 1.4142 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h22 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < s := by linarith
  have hν3 : 0.6 < slopeNu := by nlinarith
  have hy0 : 0 ≤ slopeRoot (-1) s := le_trans (by positivity) b1
  have c1 := Real.le_sqrt_of_sq_le b1
  have c2 := Real.sqrt_le_iff.2 ⟨by positivity, b2⟩
  have hysq := Real.sq_sqrt hy0
  have hL : (1 - 1 / √2) / slopeNu * (16 * slopeNu) = 16 - 8 * √2 := by
    have : (1 : ℝ) / √2 = √2 / 2 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]; nlinarith
    rw [this]; field_simp; ring
  have hL0 : 0 ≤ (1 - 1 / √2) / slopeNu := by
    refine div_nonneg (sub_nonneg.2 ?_) hν.le
    rw [div_le_one (by positivity)]; linarith
  have hL1 : (1 - 1 / √2) / slopeNu ≤ 1 := by
    by_contra hc
    have := mul_lt_mul_of_pos_right (not_le.1 hc) (show 0 < 16 * slopeNu by positivity)
    linarith
  set L := (1 - 1 / √2) / slopeNu with hLdef
  set Y := √(slopeRoot (-1) s) with hY
  -- the inner root
  have hw0 : 0 ≤ 8 * s ^ 2 - 12 * s + 5 := by nlinarith [sq_nonneg (4 * s - 3)]
  have hwsq := Real.sq_sqrt hw0
  have hwn := Real.sqrt_nonneg (8 * s ^ 2 - 12 * s + 5)
  have hdef : slopeRoot (-1) s = 5 / 2 * s ^ 2 + 3 / 2 * s - 9 / 4 -
      1 / 4 * (3 * s + 4) * √(8 * s ^ 2 - 12 * s + 5) := by unfold slopeRoot; ring
  set w := √(8 * s ^ 2 - 12 * s + 5) with hw
  set z := √2 * (2 * s - 3 / 2) with hz
  have hz1 : s ≤ z := by rw [hz]; nlinarith
  have hzsq : w ^ 2 - z ^ 2 = 1 / 2 := by rw [hwsq, hz, mul_pow, h22]; ring
  have hprod : (w - z) * (w + z) = 1 / 2 := by linear_combination hzsq
  have he0 : 0 ≤ w - z := by
    by_contra hc
    have := mul_neg_of_neg_of_pos (not_le.1 hc) (show 0 < w + z by linarith)
    linarith
  have he1 : (w - z) * (4 * s) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show 2 * s ≤ w + z by linarith) he0
    linarith
  have he2 : (3 * s + 4) * (w - z) ≤ 3 / 2 := by linarith [mul_nonneg he0 (sub_nonneg.2 hs)]
  have he3 : 0 ≤ (3 * s + 4) * (w - z) := by positivity
  -- the difference of the squares
  have hE : (8 * Y - 4 * (2 * s + 1 / 2) * slopeNu) * (8 * Y + 4 * (2 * s + 1 / 2) * slopeNu) =
      (16 - 8 * √2) * s + (-154 + 102 * √2 - 16 * ((3 * s + 4) * (w - z))) := by
    have k : (8 * Y - 4 * (2 * s + 1 / 2) * slopeNu) * (8 * Y + 4 * (2 * s + 1 / 2) * slopeNu) =
        64 * Y ^ 2 - 16 * (2 * s + 1 / 2) ^ 2 * slopeNu ^ 2 := by ring
    rw [k, hysq, hν2, hdef, hz]
    ring
  set Q := 8 * Y + 4 * (2 * s + 1 / 2) * slopeNu with hQ
  have hQ1 : 16 * slopeNu * s ≤ Q := by rw [hQ]; linarith
  have hQ2 : Q ≤ 16 * slopeNu * s + 4 := by
    have : slopeNu ≤ 1 := by nlinarith
    rw [hQ]; linarith
  have hQ0 : 9 * s ≤ Q := by linarith [mul_lt_mul_of_pos_right hν3 hs0]
  have hQp : 0 < Q := by linarith
  have key : (8 * Y - 4 * (2 * s + 1 / 2) * slopeNu - L) * Q =
      (-154 + 102 * √2 - 16 * ((3 * s + 4) * (w - z))) - L * (Q - 16 * slopeNu * s) := by
    linear_combination hE - s * hL
  have hb1 : 0 ≤ L * (Q - 16 * slopeNu * s) := mul_nonneg hL0 (by linarith)
  have hb2 : L * (Q - 16 * slopeNu * s) ≤ 4 := by
    have := mul_le_mul hL1 (show Q - 16 * slopeNu * s ≤ 4 by linarith) (by linarith) zero_le_one
    linarith
  have hb : |(8 * Y - 4 * (2 * s + 1 / 2) * slopeNu - L) * Q| ≤ 180 := by
    rw [key, abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_pos hQp] at hb
  rw [le_div_iff₀ hs0]
  have hab := abs_nonneg (8 * Y - 4 * (2 * s + 1 / 2) * slopeNu - L)
  have := mul_le_mul_of_nonneg_left hQ0 hab
  linarith

/-- The first intercept at `M = 1/2`. -/
lemma extremal_kappa {κ : Fin 1 → ℝ} (hκ : ListsKappa ![1, 2, 2] 1 slopeNu κ) :
    4 * κ 0 = (1 - 1 / √2) / slopeNu := by
  obtain ⟨C, S₀, hC, h⟩ := qmin_intercept_aux (a := ![1, 2, 2]) (M := 1) (by decide) slopeNu_facts.1 extremal_min hκ
    one_pos
  by_contra hne
  set D := |4 * κ 0 - (1 - 1 / √2) / slopeNu| with hD
  have hD0 : 0 < D := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨S, hS⟩ := exists_nat_gt ((C + 40) / D + S₀ + 3)
  have p1 : 0 ≤ (C + 40) / D := by positivity
  have hS0 : S₀ ≤ S := by
    have : (S₀ : ℝ) < S := by linarith
    exact_mod_cast this.le
  have hS3 : 3 ≤ S := by
    have h0 : (0 : ℝ) ≤ S₀ := S₀.cast_nonneg
    have : (3 : ℝ) < S := by linarith
    exact_mod_cast this.le
  have hSr : (3 : ℝ) ≤ S := by exact_mod_cast hS3
  obtain ⟨-, h1⟩ := h S (S - 1) (by omega) hS0
  have h2 := qmin_slope_family hS3
  change |qmin (gridMatrix 2 2 S 1 2 2 (S - 1)) - _| ≤ _ at h1
  rw [h2] at h1
  have h3 := slope_expand (s := (S : ℝ) / 2) (by linarith)
  have hH : hParam S 1 = 2 * ((S : ℝ) / 2) + 1 / 2 := by unfold hParam; push_cast; ring
  rw [hH] at h1
  have h4 : C / (2 * ((S : ℝ) / 2) + 1 / 2) ≤ C / S := by
    refine div_le_div_of_nonneg_left hC.le (by linarith) (by linarith)
  have h5 : (20 : ℝ) / ((S : ℝ) / 2) = 40 / S := by field_simp; norm_num
  rw [h5] at h3
  have h6 : D ≤ (C + 40) / S := by
    rw [add_div, hD]
    change |_ - (_ + 4 * κ 0)| ≤ _ at h1
    rw [abs_le] at h1 h3 ⊢
    constructor <;> linarith
  rw [le_div_iff₀ (by linarith)] at h6
  have h7 : (C + 40) / D < S := by
    have h0 : (0 : ℝ) ≤ S₀ := S₀.cast_nonneg
    linarith
  rw [div_lt_iff₀ hD0] at h7
  linarith

/-- **The two extremal rays.** -/
theorem extremal_aux {M : ℤ} (hM1 : M = 1 ∨ M = -1) : ∃ C : ℝ, ∃ S₀ : ℕ, 0 < C ∧ ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M →
    S₀ ≤ S → |qmin (gridMatrix 2 2 S 1 2 2 a₅) -
      (4 * hParam S M * slopeNu + (M : ℝ) * ((1 - 1 / √2) / slopeNu))| ≤ C / hParam S M := by
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin 1 → ℝ, ListsKappa ![1, 2, 2] 1 slopeNu κ := by
    obtain ⟨κ, hκ⟩ := exists_lists ![1, 2, 2] 1 slopeNu
    have hg : ∀ m : ℕ, m = 1 → ∀ κ : Fin m → ℝ, ListsKappa ![1, 2, 2] 1 slopeNu κ →
        ∃ κ' : Fin 1 → ℝ, ListsKappa ![1, 2, 2] 1 slopeNu κ' := by
      rintro _ rfl κ h; exact ⟨κ, h⟩
    exact hg _ extremal_simple κ hκ
  have hk := extremal_kappa hκ
  rcases hM1 with rfl | rfl
  · obtain ⟨C, S₀, hC, h⟩ := qmin_intercept_aux (by decide) slopeNu_facts.1 extremal_min hκ one_pos
    refine ⟨C, S₀, hC, fun S a₅ h1 h2 => ?_⟩
    have h3 := (h S a₅ h1 h2).2
    change |qmin (gridMatrix 2 2 S 1 2 2 a₅) - (_ + 4 * κ 0)| ≤ _ at h3
    rw [hk] at h3
    simpa using h3
  · obtain ⟨C, S₀, hC, h⟩ := qmin_intercept_aux (by decide) slopeNu_facts.1 extremal_min (lists_reverse hκ) one_pos
    refine ⟨C, S₀, hC, fun S a₅ h1 h2 => ?_⟩
    have h3 := (h S a₅ h1 h2).2
    change |qmin (gridMatrix 2 2 S 1 2 2 a₅) - (_ + 4 * -κ 0)| ≤ _ at h3
    rw [mul_neg, hk] at h3
    simpa using h3

end Icpt

end ThreeSpin
