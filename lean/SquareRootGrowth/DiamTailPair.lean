/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the pairing of the energy identity against
the force, for general links and for the array cut below the row `J`.
-/
import SquareRootGrowth.DiamTailDiag

namespace SquareRootGrowth.Diam

open Finset UniformGap

section
variable {x : ℕ → ℝ} {y : ℤ → ℝ} {ε c : ℝ} {K a J : ℕ} {w : ℕ → ℕ → ℝ}

/-- The pairing at one output. -/
noncomputable def pairG (x : ℕ → ℝ) (y : ℤ → ℝ) (ε c : ℝ) (K J : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  wα ε J K i l * (Ap x y (cu J w) i l ^ 2 - Am x y (cu J w) i l ^ 2) +
    wβ ε c K i l * (Bp x y (cu J w) i l ^ 2 - Bm x y (cu J w) i l ^ 2)

/-- The contribution of the lowest row. -/
noncomputable def rowG (x : ℕ → ℝ) (y : ℤ → ℝ) (ε c : ℝ) (K J : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  if i + 1 = J then wβ ε c K i l * Bp x y (cu J w) i l ^ 2 else 0

/-- The force at one output. -/
noncomputable def forG (x : ℕ → ℝ) (y : ℤ → ℝ) (K J : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  if J ≤ i ∧ l < K then Dc K i l * zc x y w i l ^ 2 else 0

lemma forG_eq {i l : ℕ} (hi : J ≤ i) (hl : l < K) : forG x y K J w i l = Dc K i l * zc x y w i l ^ 2 :=
  ite_eq_left ⟨hi, hl⟩

lemma forG_nonneg (i l : ℕ) : 0 ≤ forG x y K J w i l := by
  unfold forG; split_ifs
  · exact mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _)
  · exact le_rfl

noncomputable def dαG (ε : ℝ) (K J i l : ℕ) : ℝ := (wα ε J K i l - wα ε J K i (l + 1)) / 2

lemma dαG_nonneg (hK : 1 ≤ K) (_hKJ : K ≤ J) {i l : ℕ} (hl : l < K) : 0 ≤ dαG ε K J i l := by
  unfold dαG
  rcases Nat.lt_or_ge i J with h | h
  · unfold wα; rw [ite_eq_left h, ite_eq_left h]; norm_num
  · rw [wα_diff hl h]; exact (eA_pos hK hl).le

lemma pair_point (h0 : 0 < ε) (h1 : ε ≤ 1) (hc : 0 < c) (hK : 2 ≤ K) (hKJ : K ≤ J)
    (hw0 : ∀ i, w i 0 = 0) (hwK : ∀ i, w i (K + 1) = 0) {i l : ℕ} (hl : l ≤ K) :
    pairG x y ε c K J w i l ≤
      (1 / 2 * dαG ε K J i l * Ap x y (cu J w) i l ^ 2 +
        1 / 2 * dαG ε K J i (l - 1) * Am x y (cu J w) i l ^ 2) +
      (1 / 2 * fB ε c K i l * Bp x y (cu J w) i l ^ 2 +
        1 / 2 * fB ε c K (i - 1) l * Bm x y (cu J w) i l ^ 2) +
      (1800 + 8 * c / ε) * forG x y K J w i l + rowG x y ε c K J w i l := by
  have hK1 : 1 ≤ K := by omega
  have hv0 : ∀ i, cu J w i 0 = 0 := fun i => by unfold cu; rw [hw0]; simp
  have hvK : ∀ i, cu J w i (K + 1) = 0 := fun i => by unfold cu; rw [hwK]; simp
  have fnn : ∀ i, 0 ≤ fB ε c K i l := fun i => by
    rcases hl.lt_or_eq with h | rfl
    · exact (fB_pos h0 h1 hc hK1 h).le
    · unfold fB; rw [wβ_top, wβ_top]; norm_num
  have hF := forG_nonneg (x := x) (y := y) (K := K) (J := J) (w := w) i l
  have hcf : 0 ≤ (1800 + 8 * c / ε) * forG x y K J w i l := by positivity
  have hAtop : l = K → Ap x y (cu J w) i l = 0 := by rintro rfl; simp [Ap, hvK]
  have hA0 : l = 0 → Am x y (cu J w) i l = 0 := by rintro rfl; simp [Am, hv0]
  have n1 : 0 ≤ 1 / 2 * dαG ε K J i l * Ap x y (cu J w) i l ^ 2 := by
    rcases hl.lt_or_eq with h | h
    · have := dαG_nonneg (ε := ε) hK1 hKJ (i := i) h; positivity
    · rw [hAtop h]; simp
  have n2 : 0 ≤ 1 / 2 * dαG ε K J i (l - 1) * Am x y (cu J w) i l ^ 2 := by
    have := dαG_nonneg (ε := ε) hK1 hKJ (i := i) (show l - 1 < K by omega); positivity
  have n3 : 0 ≤ 1 / 2 * fB ε c K i l * Bp x y (cu J w) i l ^ 2 := by have := fnn i; positivity
  have n4 : 0 ≤ 1 / 2 * fB ε c K (i - 1) l * Bm x y (cu J w) i l ^ 2 := by
    have := fnn (i - 1); positivity
  rcases Nat.lt_or_ge i J with hi | hi
  · have hα : wα ε J K i l = 0 := by unfold wα; rw [ite_eq_left hi]
    have hv : ∀ l, cu J w i l = 0 := cu_lt hi w
    have hB : Bm x y (cu J w) i l = 0 := by simp [Bm, hv]
    unfold pairG rowG
    rw [hα]
    split_ifs with h
    · rw [hB] at n4 ⊢; linarith
    · have hv' : ∀ l, cu J w (i + 1) l = 0 := cu_lt (by omega) w
      have : Bp x y (cu J w) i l = 0 := by simp [Bp, hv']
      rw [this] at n3 ⊢; rw [hB] at n4 ⊢; linarith
  have hr : rowG x y ε c K J w i l = 0 := by unfold rowG; rw [ite_eq_right (by omega)]
  have hαi : ∀ l, wα ε J K i l = ph ε K i * AA K l := fun l => by unfold wα; rw [ite_eq_right (by omega)]
  rw [hr, add_zero]
  rcases hl.lt_or_eq with hl' | hl'
  swap
  · unfold pairG
    subst hl'
    rw [wβ_top, hαi]
    have h3 : 0 ≤ ph ε l i * AA l l * Am x y (cu J w) i l ^ 2 :=
      mul_nonneg (mul_nonneg (ph_pos hK1 i).le
        (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
            linarith [(AA_bounds hK1 l).1])) (sq_nonneg _)
    rw [hAtop rfl] at n1 ⊢
    linarith
  -- the interior
  have hZA : zc x y w i l = Ap x y (cu J w) i l + Am x y (cu J w) i l := by
    unfold zc Ap Am; simp only [cu_ge hi, cu_ge (show J ≤ i + 1 by omega)]; ring
  have hZB : zc x y w i l = Bp x y (cu J w) i l + Bm x y (cu J w) i l := by
    unfold zc Bp Bm; simp only [cu_ge hi, cu_ge (show J ≤ i + 1 by omega)]; ring
  unfold pairG
  rw [forG_eq hi hl']
  set P := Ap x y (cu J w) i l
  set Q := Am x y (cu J w) i l
  set R := Bp x y (cu J w) i l
  set S := Bm x y (cu J w) i l
  set Z := zc x y w i l
  have hDZ : 0 ≤ Dc K i l * Z ^ 2 := mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _)
  have a1 : wα ε J K i l * Z * P ≤ 1 / 2 * dαG ε K J i l * P ^ 2 + 600 * (Dc K i l * Z ^ 2) := by
    rw [hαi]; unfold dαG; rw [wα_diff hl' hi]
    exact young (eA_pos hK1 hl') (cs_α h0.le hK (hKJ.trans hi) hl')
  have a2 : wα ε J K i l * Z * (-Q) ≤ 1 / 2 * dαG ε K J i (l - 1) * Q ^ 2 + 1200 * (Dc K i l * Z ^ 2) := by
    rcases l with _ | l
    · rw [hA0 rfl]; simp; linarith
    · rw [hαi, Nat.add_sub_cancel]; unfold dαG; rw [wα_diff (by omega) hi, ← neg_sq Q]
      exact young (eA_pos hK1 (by omega)) (cs_α' h0.le hK (hKJ.trans hi) hl')
  have b1 : wβ ε c K i l * Z * R ≤ 1 / 2 * fB ε c K i l * R ^ 2 + 4 * c / ε * (Dc K i l * Z ^ 2) :=
    young (fB_pos h0 h1 hc hK1 hl') (cs_β h0 h1 hc hK (hKJ.trans hi) hl' (fB_low h0.le h1 hc.le hK1 hl))
  have b2 : wβ ε c K i l * Z * (-S) ≤ 1 / 2 * fB ε c K (i - 1) l * S ^ 2 + 4 * c / ε * (Dc K i l * Z ^ 2) := by
    rw [← neg_sq S]
    refine young (fB_pos h0 h1 hc hK1 hl') (cs_β h0 h1 hc hK (hKJ.trans hi) hl' (le_trans ?_ (fB_low h0.le h1 hc.le hK1 hl)))
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    have h3 : (0 : ℝ) ≤ K * (K - l) :=
      mul_nonneg (Nat.cast_nonneg K) (by have : (l : ℝ) ≤ K := by exact_mod_cast hl
                                         linarith)
    have h4 := ph_anti h0.le h1 hK1 j
    have h5 := (ph_pos (ε := ε) hK1 (j + 1)).le
    have h6 := gb_anti c K j l
    have h7 := gb_nonneg hc.le K (j + 1) l
    have h8 : VV K (j + 1) ≤ VV K (j + 1 + 1) := by rw [VV_succ K (j + 1)]; linarith
    refine div_le_div₀ ?_ ?_ (VV_pos _ _) h8
    · have := gb_nonneg hc.le K j l
      have := (ph_pos (ε := ε) hK1 j).le
      positivity
    · have := (ph_pos (ε := ε) hK1 j).le
      gcongr
  have e1 : wα ε J K i l * (P ^ 2 - Q ^ 2) = wα ε J K i l * Z * P + wα ε J K i l * Z * (-Q) := by rw [hZA]; ring
  have e2 : wβ ε c K i l * (R ^ 2 - S ^ 2) = wβ ε c K i l * Z * R + wβ ε c K i l * Z * (-S) := by rw [hZB]; ring
  have e3 : (1800 + 8 * c / ε) * (Dc K i l * Z ^ 2) = 600 * (Dc K i l * Z ^ 2) + 1200 * (Dc K i l * Z ^ 2) +
      4 * c / ε * (Dc K i l * Z ^ 2) + 4 * c / ε * (Dc K i l * Z ^ 2) := by ring
  rw [e1, e2, e3]; linarith

/-- The force in the rows from `J` on. -/
noncomputable def forceG (x : ℕ → ℝ) (y : ℤ → ℝ) (K a J : ℕ) (w : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range a, ∑ l ∈ range K, forG x y K J w i l

lemma forceG_nonneg : 0 ≤ forceG x y K a J w := sum_nonneg fun i _ => sum_nonneg fun l _ => forG_nonneg i l

/-- **Equation (26)**: half of the squares and the diagonal are bounded by the force and the lowest row. -/
lemma half_energy (h0 : 0 < ε) (h1 : ε ≤ 1) (hc : 0 < c) (hK : 2 ≤ K) (hKJ : K ≤ J)
    (hw0 : ∀ i, w i 0 = 0) (hwK : ∀ i, w i (K + 1) = 0)
    (hwa : ∀ l, w a l = 0) :
    1 / 2 * (∑ i ∈ range a, ∑ l ∈ range K, sqA x y (cu J w) (wα ε J K) i l +
        ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB x y (cu J w) (wβ ε c K) i l) +
      ∑ i ∈ range a, ∑ l ∈ range K, diagW x y (wα ε J K) (wβ ε c K) i l * cu J w (i + 1) (l + 1) ^ 2 ≤
    (1800 + 8 * c / ε) * forceG x y K a J w + ∑ i ∈ range a, ∑ l ∈ range (K + 1), rowG x y ε c K J w i l := by
  have hv0 : ∀ i, cu J w i 0 = 0 := fun i => by unfold cu; rw [hw0]; simp
  have hvK : ∀ i, cu J w i (K + 1) = 0 := fun i => by unfold cu; rw [hwK]; simp
  have hvi : ∀ l, cu J w 0 l = 0 := cu_lt (by omega) w
  have hva : ∀ l, cu J w a l = 0 := fun l => by unfold cu; rw [hwa l]; simp
  have hid := energy_identity (x := x) (y := y) (w := cu J w) (wα ε J K) (wβ ε c K) (I := a) (K := K)
    hvi hva hv0 hvK
  have hp : ∑ i ∈ range a, ∑ l ∈ range (K + 1), pairG x y ε c K J w i l ≤ _ :=
    sum_le_sum fun i _ => sum_le_sum fun l hl =>
      pair_point h0 h1 hc hK hKJ hw0 hwK (i := i) (show l ≤ K by rw [mem_range] at hl; omega)
  simp only [sum_add_distrib (f := fun l => _ + _)] at hp
  simp only [sum_add_distrib] at hp
  have s1 : ∑ i ∈ range a, ∑ l ∈ range (K + 1), 1 / 2 * dαG ε K J i l * Ap x y (cu J w) i l ^ 2 +
      ∑ i ∈ range a, ∑ l ∈ range (K + 1), 1 / 2 * dαG ε K J i (l - 1) * Am x y (cu J w) i l ^ 2 =
      1 / 2 * ∑ i ∈ range a, ∑ l ∈ range K, sqA x y (cu J w) (wα ε J K) i l := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_succ, sum_range_succ' (fun l => 1 / 2 * dαG ε K J i (l - 1) * Am x y (cu J w) i l ^ 2)]
    have e1 : Ap x y (cu J w) i K = 0 := by simp [Ap, hvK]
    have e2 : Am x y (cu J w) i 0 = 0 := by simp [Am, hv0]
    rw [e1, e2, mul_sum]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Nat.add_sub_cancel]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    unfold sqA dαG; ring
  have s2 : ∑ i ∈ range a, ∑ l ∈ range (K + 1), 1 / 2 * fB ε c K i l * Bp x y (cu J w) i l ^ 2 +
      ∑ i ∈ range a, ∑ l ∈ range (K + 1), 1 / 2 * fB ε c K (i - 1) l * Bm x y (cu J w) i l ^ 2 =
      1 / 2 * ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB x y (cu J w) (wβ ε c K) i l := by
    rw [sum_shift (f := fun i => ∑ l ∈ range (K + 1), 1 / 2 * fB ε c K (i - 1) l *
        Bm x y (cu J w) i l ^ 2) a (sum_eq_zero fun l _ => by simp [Bm, hvi])
        (sum_eq_zero fun l _ => by simp [Bm, hva]), ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Nat.add_sub_cancel]; unfold sqB fB; ring
  have s3 : ∑ i ∈ range a, ∑ l ∈ range (K + 1), (1800 + 8 * c / ε) * forG x y K J w i l =
      (1800 + 8 * c / ε) * forceG x y K a J w := by
    simp_rw [← mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_succ, show forG x y K J w i K = 0 from ite_eq_right (by omega), add_zero]
  have hid' : ∑ i ∈ range a, ∑ l ∈ range (K + 1), pairG x y ε c K J w i l = _ := hid
  linarith

end

end SquareRootGrowth.Diam
