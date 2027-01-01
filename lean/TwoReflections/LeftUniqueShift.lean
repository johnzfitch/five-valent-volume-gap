/-
"Two Reflections at Fixed Common Spin", the left problem: the shift is injective on the solutions, and the joint eigenfunction is unique
up to a factor (`left_unique`).
-/
import TwoReflections.LeftUnique

namespace TwoReflections.Left

open Complex

variable {S R : ℕ} {m dn : ℤ} {x : ℂ} {g g' : Fun}

/-- `shift g` vanishes outside the band. -/
lemma shift_band (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0) {i k : ℤ} (hb : (S : ℤ) < |2 * i - (2 * k + S % 2)|) : shift (off S) (S / 2) g i k = 0 := by
  have z1 : g i k = 0 := hs _ _ fun h => by have := h.2.2.1; omega
  have z2 : g (i - 1) (k - 1) = 0 := hs _ _ fun h => by have := h.2.2.1; grind
  have z3 : g (i + 1) (k + 1) = 0 := hs _ _ fun h => by have := h.2.2.1; grind
  have e := snd_eq (S := S) (k := k) rfl
  have z4 : sNW (S / 2) i (off S + k) * g (i - 1) (k + 1) = 0 := by
    by_cases h : OnGrid S m dn (i - 1) (k + 1)
    · have : 2 * i - (2 * k + S % 2) = S + 2 ∨ 2 * i - (2 * k + S % 2) = S + 4 := by unfold OnGrid at h; grind
      rcases this with h1 | h1 <;>
      · have d := diff_eq h1
        push_cast at d
        rw [sNW, d]; ring
    · rw [hs _ _ h, mul_zero]
  have z5 : sSE (S / 2) i (off S + k) * g (i + 1) (k - 1) = 0 := by
    by_cases h : OnGrid S m dn (i + 1) (k - 1)
    · have : 2 * i - (2 * k + S % 2) = -(S : ℤ) - 2 ∨ 2 * i - (2 * k + S % 2) = -(S : ℤ) - 4 := by unfold OnGrid at h; grind
      rcases this with h1 | h1 <;>
      · have d := diff_eq h1
        push_cast at d
        rw [sSE, d]; ring
    · rw [hs _ _ h, mul_zero]
  rw [shift, z1, z2, z3, z4, z5]; ring

/-- The inverse shift at a site, if the shifted function vanishes on its grid. -/
lemma back_zero (hpar : (dn - S) % 2 = 0) (hm : 0 ≤ m) (hn : dn ≤ 0) (hs : ∀ i k, ¬OnGrid S m dn i k → g i k = 0)
    (hz : ∀ i k, OnGrid S (m + 1) (dn + 2) i k → shift (off S) (S / 2) g i k = 0) {i k : ℤ} (hon : OnGrid S m dn i k) (hk : 2 * k + S % 2 ≠ 1) :
    back (off S) (S / 2) m (dn / 2) (shift (off S) (S / 2) g) i k = 0 := by
  have e := snd_eq (S := S) (k := k) rfl
  have g1 := hon.1
  have g2 := hon.2.1
  rw [abs_of_nonneg hm] at g1
  rw [abs_of_nonpos hn] at g2
  -- a site that is read is on the new grid, or outside the band, or its coefficient vanishes
  have key : ∀ (i' k' : ℤ) (c : ℂ), (m + 1 ≤ i' ∧ |dn + 2| ≤ 2 * k' + S % 2 ∧ (S : ℤ) ≤ 2 * i' + (2 * k' + S % 2) ∨ c = 0) → c * shift (off S) (S / 2) g i' k' = 0 := fun i' k' c h => by
    rcases h with ⟨h1, h2, h3⟩ | h
    · by_cases hb : |2 * i' - (2 * k' + S % 2)| ≤ S
      · rw [hz _ _ ⟨by rw [abs_of_nonneg (by omega)]; exact h1, h2, hb, h3⟩, mul_zero]
      · rw [shift_band hs (not_le.1 hb), mul_zero]
    · rw [h, zero_mul]
  have im : i = m → (i : ℂ) - m = 0 := fun h => by rw [h, sub_self]
  have im1 : i = m + 1 → (i : ℂ) - m - 1 = 0 := fun h => by rw [h]; push_cast; ring
  have t0 : dn = 0 → 2 * k + S % 2 = 0 → off S + (k : ℂ) - dn / 2 = 0 := fun h1 h2 => by rw [snd_eq h2, h1]; push_cast; ring
  have t1 : dn = 0 → 2 * k + S % 2 = 2 → off S + (k : ℂ) - dn / 2 - 1 = 0 := fun h1 h2 => by rw [snd_eq h2, h1]; push_cast; ring
  have u : ∀ c : ℤ, 2 * i + (2 * k + S % 2) = c → (i : ℂ) + (off S + k) = c / 2 := fun c h => sum_eq h
  have A : b0 m (dn / 2) i (off S + k) * shift (off S) (S / 2) g i k = 0 := key _ _ _ (by
    by_cases h1 : i = m
    · right; rw [b0, im h1]; ring
    by_cases h2 : dn = 0 ∧ 2 * k + S % 2 = 0
    · right; rw [b0, t0 h2.1 h2.2]; ring
    · left; exact ⟨by omega, by grind, hon.2.2.2⟩)
  have B : bSW (S / 2) m (dn / 2) i (off S + k) * shift (off S) (S / 2) g (i - 1) (k - 1) = 0 := key _ _ _ (by
    by_cases h1 : i = m
    · right; rw [bSW, im h1]; ring
    by_cases h1 : i = m + 1
    · right; rw [bSW, im1 h1]; ring
    by_cases h2 : dn = 0 ∧ 2 * k + S % 2 = 0
    · right; rw [bSW, t0 h2.1 h2.2]; ring
    by_cases h3 : dn = 0 ∧ 2 * k + S % 2 = 2
    · right; rw [bSW, t1 h3.1 h3.2]; ring
    by_cases h4 : 2 * i + (2 * k + S % 2) = S
    · right; rw [bSW, sSW, u _ h4]; push_cast; ring
    by_cases h5 : 2 * i + (2 * k + S % 2) = S + 2
    · right; rw [bSW, sSW, u _ h5]; push_cast; ring
    · have := hon.2.2.2
      left; exact ⟨by omega, by grind, by omega⟩)
  have C : bNE (S / 2) m (dn / 2) i (off S + k) * shift (off S) (S / 2) g (i + 1) (k + 1) = 0 := key _ _ _ (by
    have := hon.2.2.2
    left; exact ⟨by omega, by grind, by omega⟩)
  have D : bNW (S / 2) m (dn / 2) i (off S + k) * shift (off S) (S / 2) g (i - 1) (k + 1) = 0 := key _ _ _ (by
    by_cases h1 : i = m
    · right; rw [bNW, im h1]; ring
    by_cases h1 : i = m + 1
    · right; rw [bNW, im1 h1]; ring
    · have := hon.2.2.2
      left; exact ⟨by omega, by grind, by omega⟩)
  have E : bSE (S / 2) m (dn / 2) i (off S + k) * shift (off S) (S / 2) g (i + 1) (k - 1) = 0 := key _ _ _ (by
    by_cases h2 : dn = 0 ∧ 2 * k + S % 2 = 0
    · right; rw [bSE, t0 h2.1 h2.2]; ring
    by_cases h3 : dn = 0 ∧ 2 * k + S % 2 = 2
    · right; rw [bSE, t1 h3.1 h3.2]; ring
    · have := hon.2.2.2
      left; exact ⟨by omega, by grind, by omega⟩)
  rw [back, A, B, C, D, E]; ring

/-- The operators applied twice. -/
lemma twice (hpar : (dn - S) % 2 = 0) (hm : 0 ≤ m) (hn : dn ≤ 0) (h : IsLeft S m dn R x g) {i k : ℤ} (hon : OnGrid S m dn i k) :
    opM (off S) (S / 2) m (dn / 2) (opM (off S) (S / 2) m (dn / 2) g) i k = (R * x) ^ 2 * g i k ∧
      opC (off S) (S / 2) m (dn / 2) (opC (off S) (S / 2) m (dn / 2) g) i k = ((R / 2) ^ 2 + x ^ 2) ^ 2 * g i k := by
  have g1 := hon.1
  have g4 := hon.2.2.2
  rw [abs_of_nonneg hm] at g1
  have im : i = m → (i : ℂ) = m := fun h => by rw [h]
  have u : ∀ c : ℤ, 2 * i + (2 * k + S % 2) = c → (i : ℂ) + (off S + k) = c / 2 := fun c h => sum_eq h
  have at' : ∀ i' k', m ≤ i' → (S : ℤ) ≤ 2 * i' + (2 * k' + S % 2) → opM (off S) (S / 2) m (dn / 2) g i' k' = R * x * g i' k' ∧
      opC (off S) (S / 2) m (dn / 2) g i' k' = ((R / 2) ^ 2 + x ^ 2) * g i' k' := fun i' k' h1 h2 => by
    by_cases h' : OnGrid S m dn i' k'
    · exact ⟨h.eqM _ _ h', h.eqC _ _ h'⟩
    · obtain ⟨a, b⟩ := op_off hpar h.support h' (.inr (by rw [abs_of_nonneg hm]; exact h1)) (.inl hn) h2
      rw [a, b, h.support _ _ h', mul_zero, mul_zero]; exact ⟨rfl, rfl⟩
  have kM : ∀ i' k' (c : ℂ), (m ≤ i' ∧ (S : ℤ) ≤ 2 * i' + (2 * k' + S % 2) ∨ c = 0) → c * opM (off S) (S / 2) m (dn / 2) g i' k' = c * (R * x * g i' k') := fun i' k' c h' => by
    rcases h' with h' | h'
    · rw [(at' i' k' h'.1 h'.2).1]
    · rw [h', zero_mul, zero_mul]
  have kC : ∀ i' k' (c : ℂ), (m ≤ i' ∧ (S : ℤ) ≤ 2 * i' + (2 * k' + S % 2) ∨ c = 0) → c * opC (off S) (S / 2) m (dn / 2) g i' k' = c * (((R / 2) ^ 2 + x ^ 2) * g i' k') := fun i' k' c h' => by
    rcases h' with h' | h'
    · rw [(at' i' k' h'.1 h'.2).2]
    · rw [h', zero_mul, zero_mul]
  constructor
  · have E := h.eqM _ _ hon
    rw [opM] at E
    conv_lhs => rw [opM]
    rw [kM (i - 1) k _ (by
        by_cases h1 : i = m
        · right; exact mW_zero (.inl (im h1))
        by_cases h2 : 2 * i + (2 * k + S % 2) = S
        · right; exact mW_zero (.inr (.inr (by rw [u _ h2]; push_cast; rfl)))
        · left; omega), kM (i + 1) k _ (.inl (by omega)), kM i (k - 1) _ (by
        by_cases h2 : 2 * i + (2 * k + S % 2) = S
        · right; exact mS_zero (.inr (.inr (by rw [u _ h2]; push_cast; rfl)))
        · left; omega), kM i (k + 1) _ (.inl (by omega))]
    linear_combination (R * x) * E
  · have E := h.eqC _ _ hon
    rw [opC] at E
    conv_lhs => rw [opC]
    rw [kC i k _ (.inl (by omega)), kC (i - 1) (k - 1) _ (by
        by_cases h1 : i = m
        · right; exact cSW_zero (.inl (im h1))
        by_cases h2 : 2 * i + (2 * k + S % 2) = S
        · right; exact cSW_zero (.inr (.inr (.inl (by rw [u _ h2]; push_cast; rfl))))
        by_cases h3 : 2 * i + (2 * k + S % 2) = S + 2
        · right; exact cSW_zero (.inr (.inr (.inr (by rw [u _ h3]; push_cast; ring))))
        · left; omega), kC (i + 1) (k + 1) _ (.inl (by omega)), kC (i - 1) (k + 1) _ (by
        by_cases h1 : i = m
        · right; rw [cNW, im h1]; ring
        · left; omega), kC (i + 1) (k - 1) _ (.inl (by omega))]
    linear_combination ((R / 2) ^ 2 + x ^ 2) * E

/-- **The shift is injective** on the solutions. -/
theorem shift_zero {p : ℝ} (hR0 : 0 < R) (hp : 0 < p) (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (hm : 0 ≤ m) (hn : dn ≤ 0) (h : IsLeft S m dn R (p * I) g)
    (hz : ∀ i k, OnGrid S (m + 1) (dn + 2) i k → shift (off S) (S / 2) g i k = 0) : g = 0 := by
  have hs := h.support
  -- the operators applied twice
  have M : ∀ i k, OnGrid S m dn i k → opM (off S) (S / 2) m (dn / 2) (opM (off S) (S / 2) m (dn / 2) g) i k = (R * (p * I)) ^ 2 * g i k := fun i k hon => (twice hpar hm hn h hon).1
  have C : ∀ i k, OnGrid S m dn i k → opC (off S) (S / 2) m (dn / 2) (opC (off S) (S / 2) m (dn / 2) g) i k = ((R / 2) ^ 2 + (p * I) ^ 2) ^ 2 * g i k := fun i k hon => (twice hpar hm hn h hon).2
  have most : ∀ i k : ℤ, 2 * k + S % 2 ≠ 1 → g i k = 0 := fun i k hk => by
    by_cases hon : OnGrid S m dn i k
    · have g2 := (abs_nonneg _).trans hon.2.1
      have e := snd_eq (S := S) (k := k) rfl
      have B := back_shift (J := S / 2) (m := m) (n := dn / 2) (off S) g i k (halfZ_ne (c := 2 * (2 * k + S % 2) + 2) (by push_cast at e ⊢; linear_combination 2 * e) (by omega))
        (halfZ_ne (c := 2 * (2 * k + S % 2) - 2) (by push_cast at e ⊢; linear_combination 2 * e) (by omega))
        (halfZ_ne (c := 2 * (2 * k + S % 2) + 6) (by push_cast at e ⊢; linear_combination 2 * e) (by omega))
      rw [back_zero hpar hm hn hs hz hon hk, M i k hon, C i k hon, h.eqC i k hon] at B
      have F := factor_ne hR0 hp (2 * m + dn + 2)
      refine (mul_eq_zero.1 (?_ : _ * g i k = 0)).resolve_left F
      push_cast
      linear_combination -B
    · exact hs _ _ hon
  have row : ∀ i k : ℤ, 2 * k + S % 2 = 1 → 1 < S ∨ i = 1 → g i k = 0 := fun i k hk h1 => by
    by_cases hon : OnGrid S m dn i k
    · have hk0 : k = 0 := by omega
      have g1 := hon.1
      have g2 := hon.2.1
      have g3 := abs_le.1 hon.2.2.1
      have g4 := hon.2.2.2
      rw [abs_of_nonneg hm] at g1
      have hon' : OnGrid S m dn i (k + 1) := by unfold OnGrid at hon ⊢; grind
      have E := h.eqM _ _ hon'
      rw [opM, most (i - 1) (k + 1) (by omega), most (i + 1) (k + 1) (by omega), most i (k + 1) (by omega), most i (k + 1 + 1) (by omega), add_sub_cancel_right] at E
      have E' : mS (S / 2) (dn / 2) (i : ℂ) (off S + ((k + 1 : ℤ) : ℂ)) * g i k = 0 := by linear_combination E
      refine (mul_eq_zero.1 E').resolve_left ?_
      have e := snd_eq (S := S) (k := k) rfl
      rw [mS]
      push_cast at e ⊢
      refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · exact halfZ_ne (c := 2 * k + S % 2 + 2 - dn) (by push_cast; linear_combination e) (by omega)
      · exact halfZ_ne (c := S + 2 * i - (2 * k + S % 2)) (by push_cast; linear_combination -e) (by omega)
      · exact halfZ_ne (c := 2 * i + (2 * k + S % 2) + 2 - S) (by push_cast; linear_combination e) (by omega)
      · exact halfZ_ne (c := 2 * (2 * k + S % 2) + 6) (by push_cast; linear_combination 2 * e) (by omega)
    · exact hs _ _ hon
  funext i k
  by_cases hk : 2 * k + S % 2 = 1
  · by_cases h1 : 1 < S ∨ i = 1
    · exact row i k hk h1
    · by_cases hon : OnGrid S m dn i k
      · have g1 := (abs_nonneg _).trans hon.1
        have g3 := abs_le.1 hon.2.2.1
        have E := h.eqM _ _ hon
        rw [opM, row (i + 1) k hk (by omega), most i (k + 1) (by omega), most i (k - 1) (by omega), hs (i - 1) k fun hh => by have := (abs_nonneg _).trans hh.1; omega] at E
        have E' : (R * (p * I) : ℂ) * g i k = 0 := by linear_combination -E
        refine (mul_eq_zero.1 E').resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 hR0.ne') (mul_ne_zero (ofReal_ne_zero.2 hp.ne') I_ne_zero))
      · exact hs _ _ hon
  · exact most i k hk

/-- A pointwise factor carries the uniqueness over. -/
lemma uniq_flipN (hpar : (dn - S) % 2 = 0) (h : Uniq S m (-dn) R x) : Uniq S m dn R x := fun g g' hg hg' h0 => by
  have ne : ∀ i k, OnGrid S m dn i k → flip (dn / 2) (off S + k) ≠ 0 := fun i k hon => by
    have e := snd_eq (S := S) (k := k) rfl
    have a := abs_le.1 hon.2.1
    push_cast at e
    exact flip_ne (c := 2 * k + S % 2 + dn + 2) (d := 2 * k + S % 2 - dn + 2) (by push_cast; linear_combination e) (by push_cast; linear_combination e) (by omega) (by omega)
  have z : ∀ (f : Fun), (∀ i k, ¬OnGrid S m dn i k → f i k = 0) → ∀ i k, flipN S dn f i k = 0 → f i k = 0 := fun f hf i k hz => by
    by_cases hon : OnGrid S m dn i k
    · exact (mul_eq_zero.1 hz).resolve_left (ne i k hon)
    · exact hf _ _ hon
  obtain ⟨c, hc⟩ := h _ _ (flipN_isLeft hg) (flipN_isLeft hg') fun h1 => h0 (by funext i k; exact z g hg.support i k (congrFun (congrFun h1 i) k))
  exact ⟨c, fun i k => z _ (hg.comb hg' c).support i k (by have := hc i k; simp only [flipN] at this ⊢; linear_combination this)⟩

lemma uniq_flipM (h : Uniq S (-m) dn R x) : Uniq S m dn R x := fun g g' hg hg' h0 => by
  have ne : ∀ i k, OnGrid S m dn i k → flip m i ≠ 0 := fun i k hon => by
    have a := abs_le.1 hon.1
    exact flip_ne (c := 2 * (i + m + 1)) (d := 2 * (i - m + 1)) (by push_cast; ring) (by push_cast; ring) (by omega) (by omega)
  have z : ∀ (f : Fun), (∀ i k, ¬OnGrid S m dn i k → f i k = 0) → ∀ i k, flipM m f i k = 0 → f i k = 0 := fun f hf i k hz => by
    by_cases hon : OnGrid S m dn i k
    · exact (mul_eq_zero.1 hz).resolve_left (ne i k hon)
    · exact hf _ _ hon
  obtain ⟨c, hc⟩ := h _ _ (flipM_isLeft hg) (flipM_isLeft hg') fun h1 => h0 (by funext i k; exact z g hg.support i k (congrFun (congrFun h1 i) k))
  exact ⟨c, fun i k => z _ (hg.comb hg' c).support i k (by have := hc i k; simp only [flipM] at this ⊢; linear_combination this)⟩

lemma uniq_shift {p : ℝ} (hR0 : 0 < R) (hp : 0 < p) (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (hm : 0 ≤ m) (hn : dn ≤ 0) (h : Uniq S (m + 1) (dn + 2) R (p * I)) :
    Uniq S m dn R (p * I) := fun g g' hg hg' h0 => by
  obtain ⟨c, hc⟩ := h _ _ (left_shift_aux hpar hg) (left_shift_aux hpar hg') fun h1 => h0 (shift_zero hR0 hp hS hpar hm hn hg fun i k hon => by
    rw [← cut_on (g := shift (off S) (S / 2) g) hon]; exact congrFun (congrFun h1 i) k)
  refine ⟨c, fun i k => congrFun (congrFun (shift_zero hR0 hp hS hpar hm hn (hg.comb hg' c) fun i k hon => ?_) i) k⟩
  have := hc i k
  rw [cut_on hon, cut_on hon] at this
  rw [shift] at this ⊢
  rw [shift] at this
  linear_combination this

/-- **Uniqueness.** -/
theorem left_unique {p : ℝ} (hR0 : 0 < R) (hp : 0 < p) (hS : 0 < S) (hpar : (dn - S) % 2 = 0) : Uniq S m dn R (p * I) := by
  have main : ∀ N : ℕ, ∀ m dn : ℤ, 0 ≤ m → dn ≤ 0 → (dn - S) % 2 = 0 → S - dn - 2 * m + (if dn = 0 then 1 else 0) ≤ N → Uniq S m dn R (p * I) := by
    intro N
    induction N with
    | zero => exact fun m dn hm hn hp1 hN => uniq_corner hS hp1 (by rw [abs_of_nonpos hn]; split_ifs at hN <;> push_cast at hN <;> omega)
    | succ N ih =>
      intro m dn hm hn hp1 hN
      by_cases hc : |dn| + S ≤ 2 * m
      · exact uniq_corner hS hp1 hc
      · refine uniq_shift hR0 hp hS hp1 hm hn ?_
        push_cast at hN
        by_cases h2 : dn + 2 ≤ 0
        · exact ih _ _ (by omega) h2 (by omega) (by split_ifs at hN ⊢ <;> omega)
        · exact uniq_flipN (by omega) (ih _ _ (by omega) (by omega) (by omega) (by split_ifs at hN ⊢ <;> omega))
  have pos : ∀ m : ℤ, 0 ≤ m → Uniq S m dn R (p * I) := fun m hm => by
    by_cases hn : dn ≤ 0
    · exact main _ m dn hm hn hpar (Int.self_le_toNat _)
    · exact uniq_flipN hpar (main _ m (-dn) hm (by omega) (by omega) (Int.self_le_toNat _))
  by_cases hm : 0 ≤ m
  · exact pos m hm
  · exact uniq_flipM (pos (-m) (by omega))

end TwoReflections.Left
