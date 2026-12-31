/-
"Square-root growth on the half-step family", Section 5: the pairing of the identity against the force, for the array
cut below the row `K`.
-/
import SquareRootGrowth.GrowthPair

namespace SquareRootGrowth

open Finset UniformGap

/-- The array above the row `K`. -/
def cu (K : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ := if K ≤ i then w i l else 0

lemma cu_ge {K i : ℕ} (h : K ≤ i) (w : ℕ → ℕ → ℝ) (l : ℕ) : cu K w i l = w i l := by unfold cu; rw [ite_eq_left h]
lemma cu_lt {K i : ℕ} (h : i < K) (w : ℕ → ℕ → ℝ) (l : ℕ) : cu K w i l = 0 := by unfold cu; rw [ite_eq_right (by omega)]

lemma lx_top (a : ℕ) : lx a a = 0 := by unfold lx; simp

/-- There is no force off the output set. -/
lemma cellZ_off {K a : ℕ} {w : ℕ → ℕ → ℝ} (hw : OnNodes K a w) {i l : ℕ} (hl : l < K) (h : (i, l) ∉ cells K a) :
    cellZ K a w i l = 0 := by
  rw [mem_cells] at h
  have off : ∀ i l, ¬ (1 ≤ i ∧ 1 ≤ l ∧ l ≤ K ∧ i + l ≤ a ∧ K + i + 1 ≤ a + l) → w i l = 0 := fun i l h =>
    hw i l (by rwa [mem_nodes])
  unfold cellZ
  by_cases h1 : i + l + 1 ≤ a
  · have h2 : ¬ K + i + 1 ≤ a + l := fun h2 => h ⟨hl, h1, h2⟩
    rw [off (i + 1) (l + 1) (by omega), off i l (by omega), off (i + 1) l (by omega)]
    by_cases h3 : K + i = a + l
    · have : ly a (kk K i l) = 0 := by
        have h3' : (K : ℝ) + i = a + l := by exact_mod_cast h3
        unfold ly kk
        rw [show (K : ℝ) - 1 / 2 + i - l = a - 1 / 2 by linarith]; simp
      rw [this]; ring
    · rw [off i (l + 1) (by omega)]; ring
  · rw [off (i + 1) (l + 1) (by omega), off i (l + 1) (by omega), off (i + 1) l (by omega)]
    by_cases h3 : i + l = a
    · rw [h3, lx_top]; ring
    · rw [off i l (by omega)]; ring

section
variable {ε c : ℝ} {K a : ℕ} {w : ℕ → ℕ → ℝ}

/-- The pairing at one output. -/
noncomputable def pairT (ε c : ℝ) (K a : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  wα ε K K i l * (Ap (lX a) (lY K a) (cu K w) i l ^ 2 - Am (lX a) (lY K a) (cu K w) i l ^ 2) +
    wβ ε c K i l * (Bp (lX a) (lY K a) (cu K w) i l ^ 2 - Bm (lX a) (lY K a) (cu K w) i l ^ 2)

/-- The contribution of the lowest row. -/
noncomputable def rowT (ε c : ℝ) (K a : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  if i + 1 = K then wβ ε c K i l * Bp (lX a) (lY K a) (cu K w) i l ^ 2 else 0

/-- The force at one output. -/
noncomputable def forT (K a : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  if (i, l) ∈ cells K a then Dc K i l * cellZ K a w i l ^ 2 else 0

lemma forT_eq (hw : OnNodes K a w) {i l : ℕ} (hl : l < K) : forT K a w i l = Dc K i l * cellZ K a w i l ^ 2 := by
  unfold forT; split_ifs with h
  · rfl
  · rw [cellZ_off hw hl h]; ring

lemma forT_nonneg (i l : ℕ) : 0 ≤ forT K a w i l := by
  unfold forT; split_ifs
  · exact mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _)
  · exact le_rfl

noncomputable def dα (ε : ℝ) (K i l : ℕ) : ℝ := (wα ε K K i l - wα ε K K i (l + 1)) / 2

lemma dα_nonneg (hK : 1 ≤ K) {i l : ℕ} (hl : l < K) : 0 ≤ dα ε K i l := by
  unfold dα
  rcases Nat.lt_or_ge i K with h | h
  · unfold wα; rw [ite_eq_left h, ite_eq_left h]; norm_num
  · rw [wα_diff hl h]; exact (eA_pos hK hl).le

lemma wβ_nonneg (hc : 0 ≤ c) (hK : 1 ≤ K) {i l : ℕ} (hl : l ≤ K) : 0 ≤ wβ ε c K i l := by
  have : (l : ℝ) ≤ K := by exact_mod_cast hl
  exact mul_nonneg (mul_nonneg (ph_pos hK i).le (mul_nonneg (Nat.cast_nonneg K) (by linarith))) (gb_nonneg hc K i l)

lemma wβ_top (ε c : ℝ) (K i : ℕ) : wβ ε c K i K = 0 := by unfold wβ; ring

lemma pair_point (h0 : 0 < ε) (h1 : ε ≤ 1) (hc : 0 < c) (hK : 2 ≤ K) (hw : OnNodes K a w) {i l : ℕ} (hl : l ≤ K) :
    pairT ε c K a w i l ≤
      (1 / 2 * dα ε K i l * Ap (lX a) (lY K a) (cu K w) i l ^ 2 +
        1 / 2 * dα ε K i (l - 1) * Am (lX a) (lY K a) (cu K w) i l ^ 2) +
      (1 / 2 * fB ε c K i l * Bp (lX a) (lY K a) (cu K w) i l ^ 2 +
        1 / 2 * fB ε c K (i - 1) l * Bm (lX a) (lY K a) (cu K w) i l ^ 2) +
      (1800 + 8 * c / ε) * forT K a w i l + rowT ε c K a w i l := by
  have hK1 : 1 ≤ K := by omega
  have hw0 : ∀ i, w i 0 = 0 := fun i => hw i 0 (by rw [mem_nodes]; omega)
  have hwK : ∀ i, w i (K + 1) = 0 := fun i => hw i (K + 1) (by rw [mem_nodes]; omega)
  have hv0 : ∀ i, cu K w i 0 = 0 := fun i => by unfold cu; rw [hw0]; simp
  have hvK : ∀ i, cu K w i (K + 1) = 0 := fun i => by unfold cu; rw [hwK]; simp
  have fnn : ∀ i, 0 ≤ fB ε c K i l := fun i => by
    rcases hl.lt_or_eq with h | rfl
    · exact (fB_pos h0 h1 hc hK1 h).le
    · unfold fB; rw [wβ_top, wβ_top]; norm_num
  have hF := forT_nonneg (K := K) (a := a) (w := w) i l
  have hcf : 0 ≤ (1800 + 8 * c / ε) * forT K a w i l := by positivity
  have hAtop : l = K → Ap (lX a) (lY K a) (cu K w) i l = 0 := by rintro rfl; simp [Ap, hvK]
  have hA0 : l = 0 → Am (lX a) (lY K a) (cu K w) i l = 0 := by rintro rfl; simp [Am, hv0]
  have n1 : 0 ≤ 1 / 2 * dα ε K i l * Ap (lX a) (lY K a) (cu K w) i l ^ 2 := by
    rcases hl.lt_or_eq with h | h
    · have := dα_nonneg (ε := ε) hK1 (i := i) h; positivity
    · rw [hAtop h]; simp
  have n2 : 0 ≤ 1 / 2 * dα ε K i (l - 1) * Am (lX a) (lY K a) (cu K w) i l ^ 2 := by
    have := dα_nonneg (ε := ε) hK1 (i := i) (show l - 1 < K by omega); positivity
  have n3 : 0 ≤ 1 / 2 * fB ε c K i l * Bp (lX a) (lY K a) (cu K w) i l ^ 2 := by have := fnn i; positivity
  have n4 : 0 ≤ 1 / 2 * fB ε c K (i - 1) l * Bm (lX a) (lY K a) (cu K w) i l ^ 2 := by
    have := fnn (i - 1); positivity
  rcases Nat.lt_or_ge i K with hi | hi
  · have hα : wα ε K K i l = 0 := by unfold wα; rw [ite_eq_left hi]
    have hv : ∀ l, cu K w i l = 0 := cu_lt hi w
    have hB : Bm (lX a) (lY K a) (cu K w) i l = 0 := by simp [Bm, hv]
    unfold pairT rowT
    rw [hα]
    split_ifs with h
    · rw [hB] at n4 ⊢; linarith
    · have hv' : ∀ l, cu K w (i + 1) l = 0 := cu_lt (by omega) w
      have : Bp (lX a) (lY K a) (cu K w) i l = 0 := by simp [Bp, hv']
      rw [this] at n3 ⊢; rw [hB] at n4 ⊢; linarith
  have hr : rowT ε c K a w i l = 0 := by unfold rowT; rw [ite_eq_right (by omega)]
  have hαi : ∀ l, wα ε K K i l = ph ε K i * AA K l := fun l => by unfold wα; rw [ite_eq_right (by omega)]
  rw [hr, add_zero]
  rcases hl.lt_or_eq with hl' | hl'
  swap
  · unfold pairT
    subst hl'
    rw [wβ_top, hαi]
    have h3 : 0 ≤ ph ε l i * AA l l * Am (lX a) (lY l a) (cu l w) i l ^ 2 :=
      mul_nonneg (mul_nonneg (ph_pos hK1 i).le
        (by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
            linarith [(AA_bounds hK1 l).1])) (sq_nonneg _)
    rw [hAtop rfl] at n1 ⊢
    linarith
  -- the interior
  have hZA : cellZ K a w i l = Ap (lX a) (lY K a) (cu K w) i l + Am (lX a) (lY K a) (cu K w) i l := by
    rw [cellZ_A]; unfold Ap Am; simp only [cu_ge hi, cu_ge (show K ≤ i + 1 by omega)]
  have hZB : cellZ K a w i l = Bp (lX a) (lY K a) (cu K w) i l + Bm (lX a) (lY K a) (cu K w) i l := by
    rw [cellZ_B]; unfold Bp Bm; simp only [cu_ge hi, cu_ge (show K ≤ i + 1 by omega)]
  unfold pairT
  rw [forT_eq hw hl']
  set P := Ap (lX a) (lY K a) (cu K w) i l
  set Q := Am (lX a) (lY K a) (cu K w) i l
  set R := Bp (lX a) (lY K a) (cu K w) i l
  set S := Bm (lX a) (lY K a) (cu K w) i l
  set Z := cellZ K a w i l
  have hDZ : 0 ≤ Dc K i l * Z ^ 2 := mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _)
  have a1 : wα ε K K i l * Z * P ≤ 1 / 2 * dα ε K i l * P ^ 2 + 600 * (Dc K i l * Z ^ 2) := by
    rw [hαi]; unfold dα; rw [wα_diff hl' hi]
    exact young (eA_pos hK1 hl') (cs_α h0.le hK hi hl')
  have a2 : wα ε K K i l * Z * (-Q) ≤ 1 / 2 * dα ε K i (l - 1) * Q ^ 2 + 1200 * (Dc K i l * Z ^ 2) := by
    rcases l with _ | l
    · rw [hA0 rfl]; simp; linarith
    · rw [hαi, Nat.add_sub_cancel]; unfold dα; rw [wα_diff (by omega) hi, ← neg_sq Q]
      exact young (eA_pos hK1 (by omega)) (cs_α' h0.le hK hi hl')
  have b1 : wβ ε c K i l * Z * R ≤ 1 / 2 * fB ε c K i l * R ^ 2 + 4 * c / ε * (Dc K i l * Z ^ 2) :=
    young (fB_pos h0 h1 hc hK1 hl') (cs_β h0 h1 hc hK hi hl' (fB_low h0.le h1 hc.le hK1 hl))
  have b2 : wβ ε c K i l * Z * (-S) ≤ 1 / 2 * fB ε c K (i - 1) l * S ^ 2 + 4 * c / ε * (Dc K i l * Z ^ 2) := by
    rw [← neg_sq S]
    refine young (fB_pos h0 h1 hc hK1 hl') (cs_β h0 h1 hc hK hi hl' (le_trans ?_ (fB_low h0.le h1 hc.le hK1 hl)))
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
  have e1 : wα ε K K i l * (P ^ 2 - Q ^ 2) = wα ε K K i l * Z * P + wα ε K K i l * Z * (-Q) := by rw [hZA]; ring
  have e2 : wβ ε c K i l * (R ^ 2 - S ^ 2) = wβ ε c K i l * Z * R + wβ ε c K i l * Z * (-S) := by rw [hZB]; ring
  have e3 : (1800 + 8 * c / ε) * (Dc K i l * Z ^ 2) = 600 * (Dc K i l * Z ^ 2) + 1200 * (Dc K i l * Z ^ 2) +
      4 * c / ε * (Dc K i l * Z ^ 2) + 4 * c / ε * (Dc K i l * Z ^ 2) := by ring
  rw [e1, e2, e3]; linarith

/-- **Equation (26)**: half of the squares and the diagonal are bounded by the force and the lowest row. -/
lemma half_energy (h0 : 0 < ε) (h1 : ε ≤ 1) (hc : 0 < c) (hK : 2 ≤ K) (hw : OnNodes K a w) :
    1 / 2 * (∑ i ∈ range a, ∑ l ∈ range K, sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l +
        ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l) +
      ∑ i ∈ range a, ∑ l ∈ range K, diagW (lX a) (lY K a) (wα ε K K) (wβ ε c K) i l * cu K w (i + 1) (l + 1) ^ 2 ≤
    (1800 + 8 * c / ε) * forceN K a w + ∑ i ∈ range a, ∑ l ∈ range (K + 1), rowT ε c K a w i l := by
  have hw0 : ∀ i, w i 0 = 0 := fun i => hw i 0 (by rw [mem_nodes]; omega)
  have hwK : ∀ i, w i (K + 1) = 0 := fun i => hw i (K + 1) (by rw [mem_nodes]; omega)
  have hv0 : ∀ i, cu K w i 0 = 0 := fun i => by unfold cu; rw [hw0]; simp
  have hvK : ∀ i, cu K w i (K + 1) = 0 := fun i => by unfold cu; rw [hwK]; simp
  have hvi : ∀ l, cu K w 0 l = 0 := cu_lt (by omega) w
  have hva : ∀ l, cu K w a l = 0 := fun l => by unfold cu; rw [hw a l (by rw [mem_nodes]; omega)]; simp
  have hid := energy_identity (x := lX a) (y := lY K a) (w := cu K w) (wα ε K K) (wβ ε c K) (I := a) (K := K)
    hvi hva hv0 hvK
  have hp : ∑ i ∈ range a, ∑ l ∈ range (K + 1), pairT ε c K a w i l ≤ _ :=
    sum_le_sum fun i _ => sum_le_sum fun l hl =>
      pair_point h0 h1 hc hK hw (i := i) (show l ≤ K by rw [mem_range] at hl; omega)
  simp only [sum_add_distrib (f := fun l => _ + _)] at hp
  simp only [sum_add_distrib] at hp
  have s1 : ∑ i ∈ range a, ∑ l ∈ range (K + 1), 1 / 2 * dα ε K i l * Ap (lX a) (lY K a) (cu K w) i l ^ 2 +
      ∑ i ∈ range a, ∑ l ∈ range (K + 1), 1 / 2 * dα ε K i (l - 1) * Am (lX a) (lY K a) (cu K w) i l ^ 2 =
      1 / 2 * ∑ i ∈ range a, ∑ l ∈ range K, sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_succ, sum_range_succ' (fun l => 1 / 2 * dα ε K i (l - 1) * Am (lX a) (lY K a) (cu K w) i l ^ 2)]
    have e1 : Ap (lX a) (lY K a) (cu K w) i K = 0 := by simp [Ap, hvK]
    have e2 : Am (lX a) (lY K a) (cu K w) i 0 = 0 := by simp [Am, hv0]
    rw [e1, e2, mul_sum]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Nat.add_sub_cancel]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    unfold sqA dα; ring
  have s2 : ∑ i ∈ range a, ∑ l ∈ range (K + 1), 1 / 2 * fB ε c K i l * Bp (lX a) (lY K a) (cu K w) i l ^ 2 +
      ∑ i ∈ range a, ∑ l ∈ range (K + 1), 1 / 2 * fB ε c K (i - 1) l * Bm (lX a) (lY K a) (cu K w) i l ^ 2 =
      1 / 2 * ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l := by
    rw [sum_shift (f := fun i => ∑ l ∈ range (K + 1), 1 / 2 * fB ε c K (i - 1) l *
        Bm (lX a) (lY K a) (cu K w) i l ^ 2) a (sum_eq_zero fun l _ => by simp [Bm, hvi])
        (sum_eq_zero fun l _ => by simp [Bm, hva]), ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Nat.add_sub_cancel]; unfold sqB fB; ring
  have s3 : ∑ i ∈ range a, ∑ l ∈ range (K + 1), (1800 + 8 * c / ε) * forT K a w i l =
      (1800 + 8 * c / ε) * forceN K a w := by
    simp_rw [← mul_sum]
    congr 1
    rw [← sum_product' (f := fun i l => forT K a w i l)]
    unfold forT forceN
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext ⟨i, l⟩
    rw [mem_filter, mem_product, mem_range, mem_range, mem_cells]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨⟨by omega, by omega⟩, h⟩
  have hid' : ∑ i ∈ range a, ∑ l ∈ range (K + 1), pairT ε c K a w i l = _ := hid
  linarith

end

end SquareRootGrowth
