/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the pivot row, and one step of the
elimination in terms of the entries of the window.
-/
import VolumeGap.SmallRangeWindow

namespace VolumeGap.SmallRange

open Finset

/-- The lanes of the window with the entries `e`; `g` is the number without meaning. -/
def wl (e : ℕ → ℕ → ℤ) (g i j : ℕ) : ℕ := 2 ^ 34 * (2 ^ 46 + e i j).toNat + if i = 0 ∧ j = 0 then g else 0

/-- The number `E` is the window with the entries `e`. -/
def Win (n E : ℕ) (e : ℕ → ℕ → ℤ) : Prop := ∃ g < 2 ^ 34, E = L2 (n + 1) (wl e g)

/-- The entries are symmetric and small. -/
structure Bd (n : ℕ) (e : ℕ → ℕ → ℤ) : Prop where
  symm : ∀ i j, e i j = e j i
  bd : ∀ i ≤ n, ∀ j ≤ n, |e i j| ≤ min i j * (2 ^ 41 + 2 ^ 15)

/-- The entries after a step: `f` in the old part, `0` in the new row. -/
def shf (f : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := if i = 0 ∨ j = 0 then 0 else f (i - 1) (j - 1)

lemma Bd.small {n : ℕ} {e : ℕ → ℕ → ℤ} (h : Bd n e) (hn : n ≤ 20) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    |e i j| ≤ 20 * (2 ^ 41 + 2 ^ 15) := by
  refine (h.bd i hi j hj).trans ?_
  have : ((min i j : ℕ) : ℤ) ≤ 20 := by exact_mod_cast (min_le_left i j).trans (hi.trans hn)
  exact mul_le_mul_of_nonneg_right this (by norm_num)

lemma nxt_wl {f : ℕ → ℕ → ℤ} {z : ℕ → ℕ → ℕ} {n g : ℕ} (h : ∀ i < n, ∀ j < n, z i j = 2 ^ 34 * (2 ^ 46 + f i j).toNat)
    {i j : ℕ} (hi : i < n + 1) (hj : j < n + 1) : nxt z g i j = wl (shf f) g i j := by
  unfold nxt wl shf
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · norm_num
    · simp [hj0.ne']
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [hi0.ne']
    · simp only [hi0.ne', hj0.ne', ite_false, false_and, false_or, add_zero]
      exact h _ (by omega) _ (by omega)

lemma wl_lt {n : ℕ} {e : ℕ → ℕ → ℤ} (h : Bd n e) (hn : n ≤ 20) {g : ℕ} (hg : g < 2 ^ 34) {i j : ℕ} (hi : i < n + 1)
    (hj : j < n + 1) : wl e g i j < 2 ^ 81 := by
  have h1 := abs_le.1 (h.small hn (Nat.lt_succ_iff.1 hi) (Nat.lt_succ_iff.1 hj))
  have h2 : (2 ^ 46 + e i j).toNat < 2 ^ 47 - 1 := by omega
  unfold wl
  split_ifs <;> omega

lemma Bd.shf {n : ℕ} {e f : ℕ → ℕ → ℤ} (h : Bd n e) (hs : ∀ i j, f i j = f j i)
    (hf : ∀ i < n, ∀ j < n, |f i j| ≤ |e i j| + (2 ^ 41 + 2 ^ 15)) : Bd n (shf f) := by
  refine ⟨fun i j => ?_, fun i hi j hj => ?_⟩
  · unfold SmallRange.shf
    simp only [or_comm (a := i = 0), hs (i - 1)]
  · unfold SmallRange.shf
    split_ifs with h0
    · rw [abs_zero]; positivity
    · push Not at h0
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.1
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.2
      have h1 := hf i (by omega) j (by omega)
      have h2 := h.bd i (by omega) j (by omega)
      rw [Nat.succ_sub_one, Nat.succ_sub_one]
      have e1 : ((min i.succ j.succ : ℕ) : ℤ) = (min i j : ℕ) + 1 := by push_cast; omega
      push_cast at e1 h2 ⊢
      rw [e1]; linarith

/-- The step at a site that is not in the region. -/
lemma skip_win {n E : ℕ} {e : ℕ → ℕ → ℤ} (h : Win n E e) (hb : Bd n e) (hn : n ≤ 20) {g : ℕ} (hg : g < 2 ^ 34) :
    Win n (Nat.shiftLeft (Nat.land E (2417851639229241169543168 * (ones 81 n * ones (81 * (n + 1)) n))) (81 * (n + 2)) +
      (1208925819614629174706176 * (ones 81 (n + 1) + ones (81 * (n + 1)) (n + 1) - 1) + g)) (shf e) ∧ Bd n (shf e) := by
  obtain ⟨g', hg', rfl⟩ := h
  refine ⟨⟨g, hg, ?_⟩, hb.shf hb.symm fun i _ j _ => by linarith [show (0 : ℤ) < 2 ^ 41 + 2 ^ 15 by norm_num]⟩
  rw [step_mask fun i hi j hj => wl_lt hb hn hg' hi hj]
  refine L2_congr fun i hi j hj => nxt_wl (fun i hi j hj => ?_) hi hj
  rw [ite_eq_left ⟨hi, hj⟩]
  unfold wl
  split_ifs <;> omega

lemma win_row {n E : ℕ} {e : ℕ → ℕ → ℤ} (h : Win n E e) (hb : Bd n e) (hn : n ≤ 20) (hn1 : 1 ≤ n) :
    Nat.shiftRight E (81 * ((n + 1) * n) + 34) = lan 81 (n + 1) fun i => (2 ^ 46 + e i n).toNat := by
  obtain ⟨g, hg, rfl⟩ := h
  refine L2_row (fun i hi j hj => wl_lt hb hn hg hi hj) fun i _ => ?_
  unfold wl
  rw [ite_eq_right (fun h => by omega), add_zero]

/-- The pivot row: if the test of the bits succeeds, its lanes are the entries with the bias `2 ^ 24`. -/
lemma row_lanes {n u : ℕ} {a : ℕ → ℕ} (ha : ∀ i < n + 1, a i < 2 ^ 80)
    (hu : u = lan 81 (n + 1) a - 70368727400448 * ones 81 (n + 1)) (h0 : u ≠ 0)
    (hm : Nat.land u (2417851639229258315857920 * ones 81 (n + 1)) = 0) :
    ∃ v : ℕ → ℕ, u = lan 81 (n + 1) v ∧ (∀ i < n + 1, v i < 2 ^ 25) ∧ ∀ i < n + 1, a i = v i + 70368727400448 := by
  have h1 : u < 2 ^ (81 * (n + 1)) := lt_of_le_of_lt (hu ▸ Nat.sub_le _ _)
    (lan_lt fun i hi => (ha i hi).trans (by norm_num))
  have hd := lan_digits h1
  set v : ℕ → ℕ := fun i => u / 2 ^ (81 * i) % 2 ^ 81 with hv
  have hv1 : ∀ i < n + 1, v i < 2 ^ 81 := fun i _ => Nat.mod_lt _ (by positivity)
  rw [ones_lan, mul_lan, hd, lan_land hv1 fun i _ => by norm_num] at hm
  have hz : ∀ i < n + 1, v i < 2 ^ 25 := fun i hi => by
    have h2 := (sum_eq_zero_iff.1 hm) i (mem_range.2 hi)
    have h3 := (Nat.mul_eq_zero.1 h2).resolve_right (by positivity)
    refine lt_of_land_eq_zero (k := 81) (by norm_num) (hv1 i hi) ?_
    convert h3 using 2
  refine ⟨v, hd, hz, fun i hi => ?_⟩
  have h4 : lan 81 (n + 1) a = lan 81 (n + 1) fun i => v i + 70368727400448 := by
    rw [← lan_add, ← hd]
    have : 70368727400448 * ones 81 (n + 1) = lan 81 (n + 1) fun _ => 70368727400448 := by
      rw [ones_lan, mul_lan]
    rw [← this]; omega
  exact lan_inj (fun i hi => (ha i hi).trans (by norm_num)) (fun i hi => by have := hz i hi; omega) h4 hi

/-- The entries of the pivot row without the bias, and with `lam` taken from the pivot. -/
def ent (n lam : ℕ) (v : ℕ → ℕ) (i : ℕ) : ℤ := (v i : ℤ) - 16777216 - if i = n then (lam : ℤ) else 0

lemma sub_bias {k n lam : ℕ} {v : ℕ → ℕ} (hk : 25 ≤ k) (hn : 16777216 + lam + 1 ≤ v n) :
    ((Nat.sub (lan k (n + 1) v) (16777216 * ones k (n + 1) + Nat.shiftLeft lam (k * n)) : ℕ) : ℤ) =
      ∑ i ∈ range (n + 1), ent n lam v i * 2 ^ (k * i) := by
  have e1 : 16777216 * ones k (n + 1) + Nat.shiftLeft lam (k * n) =
      2 ^ (k * n) * (16777216 + lam) + lan k n fun _ => 16777216 := by
    change _ + lam <<< _ = _
    rw [ones_lan, mul_lan, lan_succ, Nat.shiftLeft_eq]; ring
  have h1 : lan k n (fun _ => 16777216) < 2 ^ (k * n) := lan_lt fun i _ =>
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos hk)
  have h2 : 16777216 * ones k (n + 1) + Nat.shiftLeft lam (k * n) ≤ lan k (n + 1) v := by
    rw [e1, lan_succ]
    have := Nat.mul_le_mul_left (2 ^ (k * n)) hn
    linarith [Nat.zero_le (lan k n v)]
  change ((lan k (n + 1) v - _ : ℕ) : ℤ) = _
  rw [Nat.cast_sub h2, e1, lan_succ, sum_range_succ]
  have e2 : ∑ i ∈ range n, ent n lam v i * 2 ^ (k * i) = (lan k n v : ℤ) - (lan k n fun _ => 16777216 : ℕ) := by
    unfold lan
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold ent
    rw [ite_eq_right (by have := mem_range.1 hi; omega)]; ring
  rw [e2, ent, ite_eq_left rfl]
  push_cast; ring

/-- The pivot column: the lanes of the row, spread. -/
lemma col_lanes {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 20) {v : ℕ → ℕ} (hv : ∀ i < n + 1, v i < 2 ^ 25) :
    Nat.land (Nat.mul (lan 81 (n + 1) v) (ones (81 * n) (n + 1))) (2417851639229258349412351 * ones (81 * (n + 1)) (n + 1)) =
      lan (81 * (n + 1)) (n + 1) v := by
  set T := range (n + 1) ×ˢ range (n + 1) with hT
  set f : ℕ × ℕ → ℕ × ℕ := fun p => ((p.1 + n * p.2) % (n + 1), (p.1 + n * p.2) / (n + 1)) with hf
  have hfT : ∀ p ∈ T, f p ∈ T := fun p hp => by
    have h := mem_product.1 hp
    have h1 := mem_range.1 h.1
    have h2 := mem_range.1 h.2
    refine mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ (by omega)), mem_range.2 ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith
  set s : ℕ → ℕ → ℕ := fun a b => ∑ p ∈ T with f p = (a, b), v p.1 with hs
  have e1 : Nat.mul (lan 81 (n + 1) v) (ones (81 * n) (n + 1)) = L2 (n + 1) s := by
    rw [L2_eq]
    change lan 81 (n + 1) v * _ = _
    rw [ones_eq, lan, sum_mul_sum, ← sum_product', sum_comm, ← sum_product' (range (n + 1)) (range (n + 1))
      (fun a b => s a b * 2 ^ (81 * a + 81 * (n + 1) * b)), ← hT, ← sum_fiberwise_of_maps_to hfT]
    refine sum_congr rfl fun q _ => ?_
    rw [hs, sum_mul]
    refine sum_congr rfl fun p hp => ?_
    have h1 := (mem_filter.1 hp).2
    rw [show q.1 = (p.1 + n * p.2) % (n + 1) from (congrArg Prod.fst h1).symm,
      show q.2 = (p.1 + n * p.2) / (n + 1) from (congrArg Prod.snd h1).symm, mul_assoc, ← pow_add]
    congr 2
    have h2 := Nat.mod_add_div (p.1 + n * p.2) (n + 1)
    change 81 * p.1 + 81 * n * p.2 = 81 * ((p.1 + n * p.2) % (n + 1)) + 81 * (n + 1) * ((p.1 + n * p.2) / (n + 1))
    calc _ = 81 * (p.1 + n * p.2) := by ring
      _ = 81 * ((p.1 + n * p.2) % (n + 1) + (n + 1) * ((p.1 + n * p.2) / (n + 1))) := by rw [h2]
      _ = _ := by ring
  have e2 : 2417851639229258349412351 * ones (81 * (n + 1)) (n + 1) = L2 (n + 1) fun i _ => if i = 0 then 2 ^ 81 - 1 else 0 := by
    rw [L2_eq, ones_eq, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single_of_mem 0 (mem_range.2 (by omega)) fun i _ hi => by rw [ite_eq_right hi, zero_mul], ite_eq_left rfl]
    norm_num
  have h1 : ∀ i j, s i j < 2 ^ 81 := fun i j => by
    have : s i j ≤ ∑ p ∈ T, 2 ^ 25 := (sum_le_sum_of_subset (filter_subset _ _)).trans
      (sum_le_sum fun p hp => (hv _ (mem_range.1 (mem_product.1 hp).1)).le)
    rw [sum_const, hT, card_product, card_range, smul_eq_mul] at this
    have h3 : (n + 1) * (n + 1) ≤ 21 * 21 := Nat.mul_le_mul (by omega) (by omega)
    have := this.trans (Nat.mul_le_mul_right _ h3)
    exact lt_of_le_of_lt this (by norm_num)
  have h2 : ∀ j < n + 1, s 0 j = v j := fun j hj => by
    have : T.filter (fun p => f p = (0, j)) = {(j, j)} := by
      ext ⟨a, b⟩
      simp only [mem_filter, hT, mem_product, mem_range, hf, Prod.mk.injEq, mem_singleton]
      constructor
      · rintro ⟨⟨ha, hb⟩, h3, h4⟩
        have h5 := Nat.mod_add_div (a + n * b) (n + 1)
        rw [h3, h4, zero_add] at h5
        have hjb : j = b := by
          rcases lt_trichotomy j b with h | h | h
          · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
            exfalso; nlinarith
          · exact h
          · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
            exfalso; nlinarith
        subst hjb
        exact ⟨by nlinarith, rfl⟩
      · rintro ⟨h6, h7⟩
        rw [h6, h7]
        have : j + n * j = (n + 1) * j := by ring
        rw [this]
        exact ⟨⟨hj, hj⟩, Nat.mul_mod_right _ _, Nat.mul_div_cancel_left _ (by omega)⟩
    rw [hs]; simp only; rw [this, sum_singleton]
  rw [e1, e2, L2_land (fun i _ j _ => h1 i j) fun i _ j _ => by split_ifs <;> norm_num, L2_eq]
  unfold lan
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single_of_mem 0 (mem_range.2 (by omega)) fun i _ hi => by rw [ite_eq_right hi, land_zero', zero_mul],
    ite_eq_left rfl, land_ones (h1 0 j), h2 j (mem_range.1 hj), mul_zero, zero_add]

end VolumeGap.SmallRange
