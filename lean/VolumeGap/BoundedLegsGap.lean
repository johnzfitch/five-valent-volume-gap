/-
"The Volume Gap at Five-Valent Vertices", Appendix G, three bounded legs: a certificate `blkCheck` gives the gap
for all `S` of its interval (`blkCheck_sound`), and a chain of certificates gives it for a ray (`blkChain_sound`).
-/
import VolumeGap.BoundedLegsSound
import VolumeGap.Permute

namespace VolumeGap

open Matrix Finset

variable {a b c d U V W S S0 S1 τ e : ℕ}

/-- The parity of the number of a point. -/
lemma blk_parity (hW : W % 2 = 1) (k : ℕ) : k % 2 = (k % W + k / W) % 2 := by
  have h := Nat.mod_add_div k W
  obtain ⟨w, hw⟩ : ∃ w, W = 2 * w + 1 := ⟨W / 2, by omega⟩
  have : W * (k / W) = 2 * (w * (k / W)) + k / W := by
    generalize k / W = t
    rw [hw]; ring
  omega

/-- What a certificate says: the approximate links `X`, `D` are close to the links of the grid, and their form is
large on the class `τ`. -/
lemma blkCheck_spec (h : BlkRay a b c d U V S) (hc : blkCheck a b c U V W S0 S1 τ e = true) (h0 : S0 ≤ S)
    (h1 : S ≤ S1) : τ ≤ 1 ∧ W % 2 = 1 ∧ a + 1 ≤ W ∧ 1 ≤ S0 ∧ 1 ≤ e ∧
      (∀ k, W * (c + 1) ≤ k → blkSite a c U V S (k % W) (k / W) ≠ true) ∧
      ∃ (g : ℕ) (X D : ℕ → ℝ), 0 < g ∧ 2333696 ≤ 1000 * S0 * g ∧ X 0 = 0 ∧ (∀ k < W, D k = 0) ∧
        (∀ k, |blkLX a b c d U V S (k % W) (k / W) - X k| ≤ e) ∧
        (∀ k, |blkLD a b c d U V S (k % W) (k / W) - D k| ≤ e) ∧
        ∀ z : ℕ → ℝ, (∀ k, z k ≠ 0 → blkSite a c U V S (k % W) (k / W) = true) → (∀ k, k % 2 ≠ τ → z k = 0) →
          ((g : ℝ) + 4 * e) ^ 2 * ∑ p ∈ range (W * (c + 1) + 2 * W), z p ^ 2 ≤
            ∑ k ∈ range (W * (c + 1) + 2 * W), blkOp W X D z k ^ 2 := by
  unfold blkCheck at hc
  simp only [blkF_eq] at hc
  obtain ⟨ha, hc⟩ := (Bool.and_eq_true _ _).mp hc
  obtain ⟨hall, hpsd⟩ := (Bool.and_eq_true _ _).mp hc
  obtain ⟨hW, ha⟩ := (Bool.and_eq_true _ _).mp ha
  obtain ⟨haW, ha⟩ := (Bool.and_eq_true _ _).mp ha
  obtain ⟨hS0, ha⟩ := (Bool.and_eq_true _ _).mp ha
  obtain ⟨hτ, he⟩ := (Bool.and_eq_true _ _).mp ha
  have hW : W = 3 ∨ W = 5 ∨ W = 7 := by
    rcases (Bool.or_eq_true _ _).mp hW with h | h
    · exact Or.inl (Nat.eq_of_beq_eq_true h)
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))
    · exact Or.inr (Or.inr (Nat.eq_of_beq_eq_true h))
  have haW : a + 1 ≤ W := Nat.le_of_ble_eq_true haW
  have hS0 : 1 ≤ S0 := Nat.le_of_ble_eq_true hS0
  have hτ : τ ≤ 1 := Nat.le_of_ble_eq_true hτ
  have he : 1 ≤ e := Nat.le_of_ble_eq_true he
  have hW0 : 0 < W := by omega
  have hWodd : W % 2 = 1 := by omega
  have hS : 0 < S := by omega
  revert hall hpsd
  generalize blkTab _ _ = tX
  generalize blkTab _ _ = tD
  intro hall hpsd
  obtain ⟨N, hN⟩ : ∃ N, N = W * (c + 1) := ⟨_, rfl⟩
  change blkAll _ (W * (c + 1) + W) = true at hall
  change blkPsd ((W * (c + 1) + 1) / 2) (blkRows a c U V S0 W ((2333696 / (1000 * S0) + 1 + 4 * e) ^ 2) tX tD τ
    ((W * (c + 1) + 1) / 2) 0) = true at hpsd
  rw [← hN] at hall hpsd
  obtain ⟨g, hg⟩ : ∃ g, g = 2333696 / (1000 * S0) + 1 := ⟨_, rfl⟩
  rw [← hg] at hpsd
  have hall' := blkAll_spec hall
  simp only [Bool.and_eq_true] at hall'
  -- the sites do not change on the interval
  have hsite : ∀ m n, m < W → blkSite a c U V S m n = blkSite a c U V S0 m n := fun m n hm => by
    by_cases hn : n ≤ c
    · refine blkSite_between h0 h1 ?_
      have hk : m + W * n < N + W := by
        have : W * n ≤ W * c := Nat.mul_le_mul_left _ hn
        rw [hN, Nat.mul_succ]; omega
      have h2 := (hall' _ hk).2
      change Bool.rec (not (blkSite a c U V S1 ((m + W * n) % W) ((m + W * n) / W))) true
        (blkSite a c U V S0 ((m + W * n) % W) ((m + W * n) / W)) = true at h2
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm, Nat.add_mul_div_left _ _ hW0, Nat.div_eq_of_lt hm,
        zero_add] at h2
      cases h3 : blkSite a c U V S0 m n with
      | true =>
        symm
        rw [blkSite_iff] at h3 ⊢
        omega
      | false =>
        rw [h3] at h2
        have : (!blkSite a c U V S1 m n) = true := h2
        simpa using this.symm
    · rw [Bool.eq_iff_iff, blkSite_iff, blkSite_iff]
      omega
  -- the tables
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun k => if k < N + W then (blkGet tX k : ℝ) else 0 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℝ, D = fun k => if k < N + W then (blkGet tD k : ℝ) else 0 := ⟨_, rfl⟩
  have hlink := fun k hk => blkLink_spec h (m := k % W) (n := k / W) hS0 h0 h1
    (fun m' n' hm' => hsite m' n' (lt_of_le_of_lt hm' (Nat.mod_lt k hW0))) (hall' k hk).1
  have hX1 : ∀ k, k < N + W → X k = blkGet tX k := fun k hk => by rw [hX]; simp [hk]
  have hD1 : ∀ k, k < N + W → D k = blkGet tD k := fun k hk => by rw [hD]; simp [hk]
  have hNc : ∀ k, N ≤ k → c < k / W := fun k hk => by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hW0, mul_comm]; rwa [hN] at hk
  have hNs : ∀ k, N ≤ k → blkSite a c U V S (k % W) (k / W) ≠ true := fun k hk h' => by
    have := (blkSite_iff.1 h').2.1
    have := hNc k hk
    omega
  have hX0 : X 0 = 0 := by
    rw [hX1 0 (by omega), (hlink 0 (by omega)).1 (Nat.zero_mod W)]; simp
  have hD0 : ∀ k < W, D k = 0 := fun k hk => by
    rw [hD1 k (by omega), (hlink k (by omega)).2.1 (Nat.div_eq_of_lt hk)]; simp
  have eX : ∀ k, |blkLX a b c d U V S (k % W) (k / W) - X k| ≤ e := fun k => by
    by_cases hk : k < N + W
    · rw [hX1 k hk]; exact (hlink k hk).2.2.1
    · rw [blkLX, ite_eq_right (fun h' => hNs k (by omega) h'.2.1), hX]; simp [hk]
  have eD : ∀ k, |blkLD a b c d U V S (k % W) (k / W) - D k| ≤ e := fun k => by
    by_cases hk : k < N + W
    · rw [hD1 k hk]; exact (hlink k hk).2.2.2
    · rw [blkLD, ite_eq_right (fun h' => hNs k (by omega) h'.2.1), hD]; simp [hk]
  rw [← hN]
  refine ⟨hτ, hWodd, haW, hS0, he, hNs, g, X, D, hg ▸ Nat.succ_pos _, ?_, hX0, hD0, eX, eD, fun z hzs hzτ => ?_⟩
  · rw [hg]; exact (Nat.lt_mul_div_succ 2333696 (by omega)).le
  have hzN : ∀ k, N ≤ k → z k = 0 := fun k hk => by
    by_contra h'; exact hNs k hk (hzs k h')
  -- the elimination
  have hform := blk_form (W := W) (N := N) (X := X) (D := D) (z := z) hW0 hzN hX0 hD0
  have hq : 0 ≤ ∑ t ∈ range ((N + 1) / 2), blkRowForm W ((g + 4 * e) ^ 2) tX tD
      (fun p => blkSite a c U V S0 (p % W) (p / W)) z (2 * (0 + t) + τ) := by
    rw [← blkRows_form hW z]
    refine blkPsd_sound _ _ _ hpsd fun t ht => hzN _ ?_
    rw [blkRows_length] at ht
    omega
  have hsum : ∑ t ∈ range ((N + 1) / 2), blkRowForm W ((g + 4 * e) ^ 2) tX tD
      (fun p => blkSite a c U V S0 (p % W) (p / W)) z (2 * (0 + t) + τ) =
      ∑ p ∈ range (N + 2 * W), blkRowForm W ((g + 4 * e) ^ 2) tX tD
        (fun p => blkSite a c U V S0 (p % W) (p / W)) z p := by
    refine sum_of_injOn (fun t => 2 * (0 + t) + τ) (fun s _ t _ hst => by dsimp only at hst; omega) ?_ ?_
      fun _ _ => rfl
    · intro t ht
      simp only [coe_range, Set.mem_Iio] at ht ⊢
      omega
    · intro p _ hp
      have : z p = 0 := by
        by_contra h'
        have k1 : p < N := by by_contra h2; exact h' (hzN p (by omega))
        have k2 : p % 2 = τ := by by_contra h2; exact h' (hzτ p h2)
        exact hp ⟨p / 2, by simp only [coe_range, Set.mem_Iio]; omega, by dsimp only; omega⟩
      rw [blkRowForm, this, zero_mul]
  have hrow : ∀ p, blkRowForm W ((g + 4 * e) ^ 2) tX tD (fun p => blkSite a c U V S0 (p % W) (p / W)) z p =
      z p * ((X p ^ 2 + X (p + 1) ^ 2 + (D p ^ 2 + D (p + W) ^ 2)) * z p + 2 * (X (p + 1) * X (p + 2) * z (p + 2) +
        (X p * D (p + W - 1) + D (p + W) * X (p + W)) * z (p + W - 1) +
        (X (p + 1) * D (p + W + 1) + D (p + W) * X (p + W + 1)) * z (p + W + 1) +
        D (p + W) * D (p + 2 * W) * z (p + 2 * W))) - ((g : ℝ) + 4 * e) ^ 2 * z p ^ 2 := fun p => by
    by_cases hp : z p = 0
    · rw [blkRowForm, hp]; ring
    have k1 : p < N := by by_contra h2; exact hp (hzN p (by omega))
    have k2 := hzs p hp
    rw [hsite _ _ (Nat.mod_lt p hW0)] at k2
    have i1 : X (p + 2) * z (p + 2) = blkGet tX (p + 2) * z (p + 2) := by
      by_cases h2 : p + 2 < N
      · rw [hX1 _ (by omega)]
      · rw [hzN (p + 2) (by omega)]; ring
    have i2 : D (p + W + 1) * z (p + W + 1) = blkGet tD (p + W + 1) * z (p + W + 1) := by
      by_cases h2 : p + W + 1 < N
      · rw [hD1 _ (by omega)]
      · rw [hzN (p + W + 1) (by omega)]; ring
    have i3 : X (p + W + 1) * z (p + W + 1) = blkGet tX (p + W + 1) * z (p + W + 1) := by
      by_cases h2 : p + W + 1 < N
      · rw [hX1 _ (by omega)]
      · rw [hzN (p + W + 1) (by omega)]; ring
    have i4 : D (p + 2 * W) * z (p + 2 * W) = blkGet tD (p + 2 * W) * z (p + 2 * W) := by
      by_cases h2 : p + 2 * W < N
      · rw [hD1 _ (by omega)]
      · rw [hzN (p + 2 * W) (by omega)]; ring
    rw [blkRowForm, blkDiag]
    simp only [k2, ite_true]
    rw [hX1 p (by omega), hX1 (p + 1) (by omega), hD1 p (by omega), hD1 (p + W) (by omega),
      hD1 (p + W - 1) (by omega), hX1 (p + W) (by omega)]
    push_cast
    linear_combination (-2 * z p * blkGet tX (p + 1)) * i1 + (-2 * z p * blkGet tX (p + 1)) * i2 +
      (-2 * z p * blkGet tD (p + W)) * i3 + (-2 * z p * blkGet tD (p + W)) * i4
  have hmain : ((g : ℝ) + 4 * e) ^ 2 * ∑ p ∈ range (N + 2 * W), z p ^ 2 ≤
      ∑ k ∈ range (N + 2 * W), blkOp W X D z k ^ 2 := by
    rw [hsum, sum_congr rfl fun p _ => hrow p, sum_sub_distrib, ← mul_sum, ← hform] at hq
    linarith
  exact hmain

/-- **A certificate gives the gap** for every `S` of its interval. -/
theorem blkCheck_sound (h : BlkRay a b c d U V S) (hc : blkCheck a b c U V W S0 S1 τ e = true) (h0 : S0 ≤ S)
    (h1 : S ≤ S1) : GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607 := by
  obtain ⟨hτ, hWodd, haW, hS0, he, hNs, g, X, D, hg0, hgr, hX0, hD0, eX, eD, hform⟩ := blkCheck_spec h hc h0 h1
  have hW0 : 0 < W := by omega
  have hS : 0 < S := by omega
  have hLX0 : blkLX a b c d U V S (0 % W) (0 / W) = 0 := by
    rw [blkLX, ite_eq_right (by simp)]
  have hLD0 : ∀ k < W, blkLD a b c d U V S (k % W) (k / W) = 0 := fun k hk => by
    rw [blkLD, ite_eq_right (by rw [Nat.div_eq_of_lt hk]; simp)]
  obtain ⟨N, hN⟩ : ∃ N, N = W * (c + 1) := ⟨_, rfl⟩
  -- the colour class
  obtain ⟨col, hcoldef⟩ : ∃ col : gridSite S a b c d → Bool, col = fun p =>
    decide ((p.1.1 + p.1.2 - ((b : ℤ) - a + d - c)) / 2 % 2 ≠ τ) := ⟨_, rfl⟩
  refine gap_of_class gridMatrix_isHermitian (col := col) (fun p q hpq => ?_) (fun x hx => ?_) (by norm_num)
  · unfold gridMatrix gridEntry
    refine linkKernel_eq_zero_of_colour ((b : ℤ) - a + d - c) ?_
    rw [hcoldef] at hpq
    simp only [decide_eq_decide] at hpq
    omega
  obtain ⟨v, hv⟩ : ∃ v : ℤ × ℤ → ℝ, v = fun q => if h : q ∈ gridSite S a b c d then x ⟨q, h⟩ else 0 := ⟨_, rfl⟩
  have hv0 : ∀ p, p ∉ gridSite S a b c d → v p = 0 := fun p hp => by rw [hv]; simp [hp]
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun k => v (blkP a b c d W k) := ⟨_, rfl⟩
  have hzs : ∀ k, z k ≠ 0 → blkSite a c U V S (k % W) (k / W) = true := fun k hk => by
    by_contra h'
    refine hk ?_
    rw [hz]
    exact hv0 _ fun h'' => h' ((blkSite_mem h).2 h'')
  have hzN : ∀ k, N ≤ k → z k = 0 := fun k hk => by
    by_contra h'; exact hNs k (by omega) (hzs k h')
  have hzτ : ∀ k, k % 2 ≠ τ → z k = 0 := fun k hk => by
    by_contra h'
    have hmem := (blkSite_mem h).1 (hzs k h')
    refine h' ?_
    rw [hz, hv]
    refine (dite_eq_left (c := blkP a b c d W k ∈ gridSite S a b c d) hmem).trans ?_
    refine hx _ ?_
    rw [hcoldef]
    have hpar := blk_parity hWodd k
    simp only [decide_eq_true_eq]
    unfold blkP blkPt
    dsimp only
    rw [show ((b : ℤ) - a + 2 * (k % W : ℕ) + (d - c + 2 * (k / W : ℕ)) - (b - a + d - c)) / 2 =
      ((k % W + k / W : ℕ) : ℤ) by push_cast; omega]
    omega
  have hT : W * (c + 1) ≤ N + 2 * W := by omega
  have hmain := hform z hzs hzτ
  rw [← hN] at hmain
  have hZ : ∑ i, x i ^ 2 = ∑ k ∈ range (N + 2 * W), z k ^ 2 := by
    have e1 := blk_sum_sites h haW hT (f := fun p => v p ^ 2) (fun p hp => by rw [hv0 p hp]; ring)
    have e2 : ∀ k, z k ^ 2 = v (blkP a b c d W k) ^ 2 := fun k => by rw [hz]
    simp only [e2]
    refine Eq.trans ?_ e1
    refine Eq.trans ?_ (Finset.sum_coe_sort (gridSite S a b c d) fun p => v p ^ 2)
    refine sum_congr rfl fun p _ => ?_
    rw [hv]; simp
  have hM : ∑ i, (gridMatrix 2 2 S a b c d *ᵥ x) i ^ 2 = ∑ k ∈ range (N + 2 * W),
      (2 * S / 1024 * blkOp W (fun k => blkLX a b c d U V S (k % W) (k / W))
        (fun k => blkLD a b c d U V S (k % W) (k / W)) z k) ^ 2 := by
    have e1 : ∀ k, 2 * S / 1024 * blkOp W (fun k => blkLX a b c d U V S (k % W) (k / W))
        (fun k => blkLD a b c d U V S (k % W) (k / W)) z k =
        if blkP a b c d W k ∈ gridSite S a b c d then gridOp 2 2 S a b c d v (blkP a b c d W k) else 0 := fun k => by
      have := blkOp_grid h haW hS hv0 k
      rw [← hz] at this
      linear_combination this / 1024
    have e2 := blk_sum_sites h haW hT
      (f := fun p => (if p ∈ gridSite S a b c d then gridOp 2 2 S a b c d v p else 0) ^ 2) (fun p hp => by simp [hp])
    simp only [e1]
    refine Eq.trans ?_ e2
    refine Eq.trans ?_ (Finset.sum_coe_sort (gridSite S a b c d)
      fun p => (if p ∈ gridSite S a b c d then gridOp 2 2 S a b c d v p else 0) ^ 2)
    refine sum_congr rfl fun p _ => ?_
    rw [gridMatrix_mulVec, ← hv]; simp
  have hS0r : (1 : ℝ) ≤ S0 := by exact_mod_cast hS0
  have hSr : (S0 : ℝ) ≤ S := by exact_mod_cast h0
  have hgr : (2333696 : ℝ) ≤ 1000 * S0 * g := by exact_mod_cast hgr
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg0
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hfin := blk_perturb (N := N) (LX := fun k => blkLX a b c d U V S (k % W) (k / W))
    (LD := fun k => blkLD a b c d U V S (k % W) (k / W)) hW0 he' hg0 hzN hX0 hD0 hLX0 hLD0 eX eD hmain
  rw [hZ, hM]
  simp only [mul_pow (2 * (S : ℝ) / 1024)]
  rw [← mul_sum]
  have hZ0 : 0 ≤ ∑ k ∈ range (N + 2 * W), z k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hk : (4.5579607 : ℝ) ≤ 2 * S / 1024 * g := by
    have : 1000 * (S0 : ℝ) * g ≤ 1000 * S * g := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
    linarith
  calc (4.5579607 : ℝ) ^ 2 * ∑ k ∈ range (N + 2 * W), z k ^ 2
      ≤ (2 * S / 1024 * g) ^ 2 * ∑ k ∈ range (N + 2 * W), z k ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hk 2) hZ0
    _ = (2 * S / 1024) ^ 2 * (g ^ 2 * ∑ k ∈ range (N + 2 * W), z k ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin (sq_nonneg _)

end VolumeGap
