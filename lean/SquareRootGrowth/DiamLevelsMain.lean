/-
"Square-root growth for four outer spins of bounded diameter", Theorem 1.1, the upper bound for each fixed level:
the sums over the trial blocks and the choice of the pairs.
-/
import SquareRootGrowth.DiamLevels
import SquareRootGrowth.Defs

namespace SquareRootGrowth.Diam

open Finset UniformGap VolumeGap

variable {c : Spins} {N s : ℕ} {E p₀ p₁ : ℝ}

/-- The size of all labels on the blocks, in units of `s`. -/
noncomputable def qq (N : ℕ) : ℝ := 8 * N + 18

lemma block_force (hc : Fit c) (h : Scale c N s E p₀ p₁) {j : ℕ} (hj : j < N) {B : ℝ}
    (hB : B = 1 / (2 * p₀) + 4 * dv N E p₀ p₁) :
    forceD c (trialW s j) ≤ 18 * (s : ℝ) ^ 4 * qq N ^ 2 * B ^ 2 := by
  classical
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast h.pos
  have hSr : (c.S : ℝ) ≤ 16 * s := by exact_mod_cast h.high
  set C := (Ico (4 * s * j + s) (4 * s * j + 3 * s)) ×ˢ range (9 * s) with hC
  have h1 : ∀ p ∈ cls c, Do c.S p.1 p.2 * czZ c (trialW s j) p.1 p.2 ^ 2 ≤
      if p ∈ C then (qq N * s) ^ 2 * B ^ 2 else 0 := by
    rintro ⟨i, l⟩ hp
    have hl := ((mem_cls hc).1 hp).1
    dsimp only
    by_cases hz : 4 * s * j + s ≤ i ∧ i < 4 * s * j + 3 * s ∧ s ≤ l
    · have hh := h.high
      have := h.pos
      rw [ite_eq_left (by rw [hC, mem_product, mem_Ico, mem_range]; exact ⟨⟨hz.1, hz.2.1⟩, by dsimp only; omega⟩)]
      have h2 := block_cell h hj hz.1 hz.2.1 hz.2.2 hl
      rw [← hB] at h2
      have hb := block_le (s := s) hj
      have hir : (i : ℝ) + 1 ≤ 4 * N * s := by exact_mod_cast (show i + 1 ≤ 4 * N * s by omega)
      refine mul_le_mul (Do_le hl hc.pos (by unfold qq; nlinarith)) ?_ (sq_nonneg _) (by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    · rw [block_cell_zero h.pos hz]
      split_ifs
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]; positivity
      · simp
  calc forceD c (trialW s j) ≤ ∑ p ∈ cls c, if p ∈ C then (qq N * s) ^ 2 * B ^ 2 else 0 := sum_le_sum h1
    _ = ∑ p ∈ cls c with p ∈ C, (qq N * s) ^ 2 * B ^ 2 := (sum_filter _ _).symm
    _ ≤ ∑ p ∈ C, (qq N * s) ^ 2 * B ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2) fun _ _ _ => by positivity
    _ = _ := by
        rw [sum_const, nsmul_eq_mul, hC, card_product, Nat.card_Ico, card_range]
        rw [show 4 * s * j + 3 * s - (4 * s * j + s) = 2 * s by omega]; push_cast; ring

lemma block_mass (hc : Fit c) (h : Scale c N s E p₀ p₁) {j : ℕ} (hj : j < N) :
    1 / (64 * qq N ^ 2) ≤ massD c (trialW s j) := by
  classical
  have hs := h.pos
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  have hSr : (c.S : ℝ) ≤ 16 * s := by exact_mod_cast h.high
  have hq : 0 < qq N := by unfold qq; positivity
  set C := (Icc (4 * s * j + 2 * s) (4 * s * j + 2 * s + s / 2)) ×ˢ (Icc (2 * s) (2 * s + s / 2)) with hC
  have hsub : C ⊆ nds c := by
    rintro ⟨i, l⟩ hp
    rw [hC, mem_product, mem_Icc, mem_Icc] at hp
    dsimp only at hp
    exact block_nds hc h hj (by omega) (by omega) (by omega) (by omega)
  have hterm : ∀ p ∈ C, 1 / (16 * (qq N * s) ^ 2) ≤ trialW s j p.1 p.2 ^ 2 / Ds c.S p.1 p.2 := by
    rintro ⟨i, l⟩ hp
    have hn := (mem_nds hc).1 (hsub hp)
    rw [hC, mem_product, mem_Icc, mem_Icc] at hp
    dsimp only at hp ⊢
    have hb := block_le (s := s) hj
    have hir : (i : ℝ) + 1 ≤ 4 * N * s := by exact_mod_cast (show i + 1 ≤ 4 * N * s by omega)
    have hD : Ds c.S i l ≤ (qq N * s) ^ 2 := Ds_le hn.1 hn.2.1 hn.2.2.1 hc.pos (by unfold qq; nlinarith)
    have hW : 1 / 4 ≤ trialW s j i l := by
      have a1 : (4 * s * j + 2 * s : ℝ) ≤ i := by exact_mod_cast hp.1.1
      have a2 : (2 * (i : ℝ)) ≤ 2 * (4 * s * j + 2 * s) + s := by
        exact_mod_cast (show 2 * i ≤ 2 * (4 * s * j + 2 * s) + s by omega)
      have b1 : (2 * s : ℝ) ≤ l := by exact_mod_cast hp.2.1
      have b2 : (2 * (l : ℝ)) ≤ 2 * (2 * s) + s := by exact_mod_cast (show 2 * l ≤ 2 * (2 * s) + s by omega)
      have t1 := tent_half (x := (i : ℝ) - 4 * s * j) hs0 (by linarith) (by linarith)
      have t2 := tent_half (x := (l : ℝ)) hs0 (by linarith) (by linarith)
      unfold trialW
      nlinarith
    calc _ = (1 / 4) ^ 2 / (qq N * s) ^ 2 := by field_simp; norm_num
      _ ≤ _ := div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by norm_num) hW 2) (Ds_pos _ _ _) hD
  have hcard : ((s : ℝ) / 2) ^ 2 ≤ (C.card : ℝ) := by
    rw [hC, card_product, Nat.card_Icc, Nat.card_Icc]
    have e1 : 4 * s * j + 2 * s + s / 2 + 1 - (4 * s * j + 2 * s) = s / 2 + 1 := by omega
    have e2 : 2 * s + s / 2 + 1 - 2 * s = s / 2 + 1 := by omega
    have h : (s : ℝ) / 2 ≤ ((s / 2 + 1 : ℕ) : ℝ) := by
      have : (s : ℝ) ≤ 2 * ((s / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (show s ≤ 2 * (s / 2 + 1) by omega)
      linarith
    rw [e1, e2, sq]; push_cast at h ⊢
    exact mul_le_mul h h (by positivity) (by positivity)
  calc _ = ((s : ℝ) / 2) ^ 2 * (1 / (16 * (qq N * s) ^ 2)) := by field_simp; norm_num
    _ ≤ (C.card : ℝ) * (1 / (16 * (qq N * s) ^ 2)) := by gcongr
    _ = ∑ p ∈ C, 1 / (16 * (qq N * s) ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ C, trialW s j p.1 p.2 ^ 2 / Ds c.S p.1 p.2 := sum_le_sum hterm
    _ ≤ massD c (trialW s j) :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => div_nonneg (sq_nonneg _) (Ds_pos _ _ _).le

lemma block_disjoint (hs : 0 < s) {j k : ℕ} (hjk : j ≠ k) (i l : ℕ) :
    czZ c (trialW s j) i l * czZ c (trialW s k) i l = 0 := by
  by_cases h1 : 4 * s * j + s ≤ i ∧ i < 4 * s * j + 3 * s
  · rw [block_cell_zero (j := k) hs, mul_zero]
    rintro ⟨h2, h4, -⟩
    rcases lt_or_gt_of_ne hjk with h3 | h3
    · have : 4 * s * (j + 1) ≤ 4 * s * k := Nat.mul_le_mul_left _ h3
      have e : 4 * s * (j + 1) = 4 * s * j + 4 * s := by ring
      omega
    · have : 4 * s * (k + 1) ≤ 4 * s * j := Nat.mul_le_mul_left _ h3
      have e : 4 * s * (k + 1) = 4 * s * k + 4 * s := by ring
      omega
  · rw [block_cell_zero hs fun h => h1 ⟨h.1, h.2.1⟩, zero_mul]

lemma czZ_sum {n : ℕ} (r : Fin n → ℝ) (W : Fin n → ℕ → ℕ → ℝ) (i l : ℕ) :
    czZ c (fun i l => ∑ m, r m * W m i l) i l = ∑ m, r m * czZ c (W m) i l := by
  unfold czZ
  simp only [mul_sum]
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => by ring

/-- The levels of a grid with the scale `s`. -/
theorem levels_of_scale (hc : Fit c) {n q : ℕ} (hq : 2 * q = |(c.a₄ : ℤ) - c.a₅|) (h : Scale c (n + q) s E p₀ p₁)
    {C : ℝ} (hC : 0 ≤ C) (hCs : 4608 * (s : ℝ) ^ 4 * qq (n + q) ^ 4 *
      (1 / (2 * p₀) + 4 * dv (n + q) E p₀ p₁) ^ 2 ≤ C ^ 2) : n ≤ levelCount (mtx c) C := by
  have hQ : 0 < qq (n + q) := by unfold qq; positivity
  refine levels_of_arr hc hq hC (fun m => trialW s m) (fun m => trialW_onNds hc h m.2) fun r hr => ?_
  have hmass : massD c (fun i l => ∑ m, r m * trialW s m i l) = ∑ m, r m ^ 2 * massD c (trialW s m) := by
    unfold massD
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_sq_disjoint r _ fun j k hjk => trial_disjoint h.pos (fun e => hjk (Fin.ext e)) p.1 p.2, sum_div]
    exact sum_congr rfl fun m _ => by ring
  have hforce : forceD c (fun i l => ∑ m, r m * trialW s m i l) = ∑ m, r m ^ 2 * forceD c (trialW s m) := by
    unfold forceD
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [czZ_sum, sum_sq_disjoint r _ fun j k hjk => block_disjoint h.pos (fun e => hjk (Fin.ext e)) p.1 p.2, mul_sum]
    exact sum_congr rfl fun m _ => by ring
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.1 hr
  have hpos : 0 < 1 / (64 * qq (n + q) ^ 2) := by positivity
  rw [hmass, hforce]
  constructor
  · refine sum_pos' (fun m _ => mul_nonneg (sq_nonneg _) (hpos.le.trans (block_mass hc h m.2))) ⟨m₀, mem_univ _, ?_⟩
    exact mul_pos (sq_pos_of_ne_zero hm₀) (hpos.trans_le (block_mass hc h m₀.2))
  · rw [mul_sum, mul_sum]
    refine sum_le_sum fun m _ => ?_
    have h1 := block_force hc h m.2 rfl
    have h2 := block_mass hc h m.2
    have h3 : 4 * forceD c (trialW s m) ≤ C ^ 2 * massD c (trialW s m) := by
      refine le_trans ?_ (mul_le_mul hCs h2 hpos.le (sq_nonneg _))
      refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (le_of_eq ?_)
      field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (r m))]

end SquareRootGrowth.Diam
