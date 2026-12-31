/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the force above the cut row in the weights
of the half-step family, and the mixed difference at one cell with separate bounds for the two links.
-/
import SquareRootGrowth.DiamTailLks
import SquareRootGrowth.DiamTailPair

namespace SquareRootGrowth.Diam

open Finset UniformGap

lemma dd_cmp {r s s' t : ℕ} (h : 1 ≤ s + t) (h1 : s ≤ s') (h2 : s' ≤ s + 1) : dd r s' t ≤ 4 * dd r s t := by
  have g1 := (dd_two r s t h).1
  have g2 := (dd_two r s' t (by omega)).2
  have h2' : (s' : ℝ) ≤ s + 1 := by exact_mod_cast h2
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have e : √(((r : ℝ) + 1) * (r + s' + t + 2) * (s' + 1) * (t + 1)) ≤ 2 * √(((r : ℝ) + 1) * (r + s + t + 2) * (s + 1) * (t + 1)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc _ ≤ ((r : ℝ) + 1) * (2 * (r + s + t + 2)) * (2 * (s + 1)) * (t + 1) := by gcongr <;> linarith
      _ = _ := by ring
  linarith

lemma Dc_cmp {c : Spins} (_hS : 1 ≤ c.S) {i l : ℕ} (hl : l < cK c) : Dc (cK c) i l ≤ 4 * Do c.S i l := by
  unfold Dc Do cK at *
  exact dd_cmp (by omega) (by omega) (by omega)

lemma Dn_cmp {c : Spins} (_hS : 1 ≤ c.S) {i l : ℕ} (hl : 1 ≤ l) (hl2 : 2 * l ≤ c.S + 1) : Dn (cK c) i l ≤ 4 * Ds c.S i l := by
  unfold Dn Ds cK at *
  exact dd_cmp (by omega) (by omega) (by omega)

/-- Above the row `D` there is no force off the outputs. -/
lemma czZ_off {c : Spins} {D : ℕ} {Γ : ℝ} (h : InWin D Γ c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) {i l : ℕ} (hi : D ≤ i)
    (hl : l < cK c) (hc : (i, l) ∉ cls c) : czZ c w i l = 0 := by
  have fit := h.fit
  have hD : (D : ℝ) ≤ i := by exact_mod_cast hi
  have r1 : |(c.a₄ : ℝ) - c.a₅| ≤ 2 * i := by have := h.n_le; unfold Spins.n at this; linarith
  have r2 : |(c.a₂ : ℝ) - c.a₃| ≤ 2 * i := by have := h.m_le; unfold Spins.m at this; linarith
  have r1' := abs_le.1 r1; have r2' := abs_le.1 r2
  have q1 : (c.a₄ : ℤ) - c.a₅ ≤ 2 * i := by exact_mod_cast r1'.2
  have q2 : (c.a₅ : ℤ) - c.a₄ ≤ 2 * i := by exact_mod_cast (show (c.a₅ : ℝ) - c.a₄ ≤ 2 * i by linarith)
  have q3 : (c.a₂ : ℤ) - c.a₃ ≤ 2 * i := by exact_mod_cast r2'.2
  have q4 : (c.a₃ : ℤ) - c.a₂ ≤ 2 * i := by exact_mod_cast (show (c.a₃ : ℝ) - c.a₂ ≤ 2 * i by linarith)
  have hk := fit.k_even; have hm := fit.l_mod
  have hl2 : 2 * l ≤ c.S := by unfold cK at hl; omega
  rw [mem_cls fit] at hc
  have z : ∀ i' l' : ℕ, (c.a₂ + c.a₃ : ℤ) < c.S + 2 * i' - 2 * l' ∨ (c.a₄ + c.a₅ : ℤ) < 2 * i' + 2 * l' - 2 → w i' l' = 0 := by
    intro i' l' h'
    refine hw i' l' fun hn => ?_
    have := (mem_nds fit).1 hn
    omega
  have hcase : (c.a₂ + c.a₃ : ℤ) < c.S + 2 * i - 2 * l ∨ (c.a₄ + c.a₅ : ℤ) < 2 * i + 2 * l := by
    by_contra h'
    push Not at h'
    exact hc ⟨hl2, by omega, by omega, h'.1, by omega, by omega, h'.2⟩
  unfold czZ
  rcases hcase with h1 | h1
  · rw [z (i + 1) (l + 1) (by push_cast; omega), z i l (Or.inl h1), z (i + 1) l (by push_cast; omega)]
    by_cases h2 : (c.a₂ + c.a₃ : ℤ) + 2 = c.S + 2 * i - 2 * l
    · have h2' : (c.a₂ : ℝ) + c.a₃ + 2 = c.S + 2 * i - 2 * l := by exact_mod_cast h2
      have e : ll c.S i l = c.a := by unfold ll Spins.a; linarith
      have e2 : yl c (ll c.S i l) = 0 := by unfold yl linkSq; rw [e]; simp
      rw [e2]; ring
    · rw [z i (l + 1) (by push_cast; omega)]; ring
  · rw [z (i + 1) (l + 1) (by push_cast; omega), z i (l + 1) (by push_cast; omega), z (i + 1) l (by push_cast; omega)]
    by_cases h2 : (c.a₄ + c.a₅ : ℤ) + 2 = 2 * i + 2 * l
    · have h2' : (c.a₄ : ℝ) + c.a₅ + 2 = 2 * i + 2 * l := by exact_mod_cast h2
      have e : (i : ℝ) + l = c.b := by unfold Spins.b; linarith
      have e2 : xk c ((i : ℝ) + l) = 0 := by unfold xk linkSq; rw [e]; simp
      rw [e2]; ring
    · rw [z i l (by omega)]; ring

/-- The force above the row `J`. -/
lemma forceG_le {c : Spins} {D : ℕ} {Γ : ℝ} (h : InWin D Γ c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) {a J : ℕ} (hJ : D ≤ J) :
    forceG (cx' c) (cy' c) (cK c) a J w ≤ 4 * forceD c w := by
  classical
  unfold forceG forceD
  rw [← sum_product', mul_sum]
  have h1 : ∀ p ∈ range a ×ˢ range (cK c), forG (cx' c) (cy' c) (cK c) J w p.1 p.2 ≤
      if p ∈ cls c then 4 * (Do c.S p.1 p.2 * czZ c w p.1 p.2 ^ 2) else 0 := by
    rintro ⟨i, l⟩ hp
    rw [mem_product, mem_range, mem_range] at hp
    unfold forG
    rw [zc_eq]
    by_cases h2 : J ≤ i ∧ l < cK c
    · rw [ite_eq_left h2]
      split_ifs with h3
      · have := mul_le_mul_of_nonneg_right (Dc_cmp h.fit.pos (i := i) h2.2) (sq_nonneg (czZ c w i l))
        linarith
      · rw [czZ_off h hw (hJ.trans h2.1) h2.2 h3]; norm_num
    · rw [ite_eq_right h2]
      split_ifs
      · have := Do_pos c.S i l; positivity
      · exact le_rfl
  refine (sum_le_sum h1).trans ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2) fun p _ _ => by
    have := Do_pos c.S p.1 p.2; positivity

set_option maxHeartbeats 800000 in
/-- **One cell**, with a bound `Hx` of the entries for the first link and a bound `Hy` for the second. -/
lemma mix_cell2 {c : Spins} {D : ℕ} {Γ R Hx Hy : ℝ} {I j m : ℕ} (h : Far D Γ R c I) {w : ℕ → ℕ → ℝ} (hw : OnNds c w)
    (hj : j < I) (hm : m < LL c.S) (hx : ∀ i l, i = j ∨ i = j + 1 → l = m ∨ l = m + 1 → |w i l| ≤ Hx)
    (hy : ∀ i l, i = j ∨ i = j + 1 → l = m ∨ l = m + 1 → |w i l| ≤ Hy) :
    |mix w j m| ≤ 2 / c.b * (if (j, m) ∈ cls c then |czZ c w j m| else 0) +
      (Hx * (40 * ((D : ℝ) + 1) ^ 2 * zz (j + m) + 4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2) +
        Hy * (40 * ((D : ℝ) + 1) ^ 2 * zz (j + (LL c.S - 1 - m)) + 4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2)) := by
  obtain ⟨⟨fit, up, lo, ab, m_le, n_le⟩, hR, hI, hcap, hD2⟩ := h
  have hκ := kap_pos c
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hHx : 0 ≤ Hx := (abs_nonneg _).trans (hx j m (Or.inl rfl) (Or.inl rfl))
  have hHy : 0 ≤ Hy := (abs_nonneg _).trans (hy j m (Or.inl rfl) (Or.inl rfl))
  have hb0 : 0 < c.b := by nlinarith
  have hS := fit.pos
  have hLL : 2 * LL c.S ≤ c.S + 1 := by unfold LL; omega
  have hm2 : 2 * m + 1 ≤ c.S := by omega
  have hm0 : 0 ≤ c.m := by unfold Spins.m; positivity
  have hn0 : 0 ≤ c.n := by unfold Spins.n; positivity
  have hjr : (j : ℝ) + 1 ≤ (R + 1) * kap c := le_trans (by exact_mod_cast hj) hI
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hmr0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmr : 2 * (m : ℝ) + 1 ≤ c.S := by exact_mod_cast hm2
  have hSk : (c.S : ℝ) + 1 = 2 * kap c := by unfold kap; ring
  have ex : ((LL c.S - 1 - m : ℕ) : ℝ) ≤ (c.S : ℝ) / 2 - m - 1 / 2 := by
    have : 2 * (LL c.S - 1 - m) + 2 * m + 1 ≤ c.S := by omega
    have : 2 * ((LL c.S - 1 - m : ℕ) : ℝ) + 2 * m + 1 ≤ c.S := by exact_mod_cast this
    linarith
  have ex0 : (0 : ℝ) ≤ ((LL c.S - 1 - m : ℕ) : ℝ) := Nat.cast_nonneg _
  have ab' := abs_le.1 ab
  by_cases hc : (j, m) ∈ cls c
  · rw [ite_eq_left hc]
    have hll : ll c.S j m = (c.S : ℝ) / 2 + j - m := rfl
    -- the labels of a source
    have key : ∀ i l : ℕ, w i l ≠ 0 → c.n ≤ (i : ℝ) + l - 1 ∧ (i : ℝ) + l ≤ c.b ∧ c.m ≤ (c.S : ℝ) / 2 + i - l ∧
        (c.S : ℝ) / 2 + i - l + 1 ≤ c.a ∧ 1 ≤ i ∧ 1 ≤ l := by
      intro i l hne
      have hp : (i, l) ∈ nds c := by by_contra hp; exact hne (hw i l hp)
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := (mem_nds fit).1 hp
      have g4' : (c.a₂ : ℝ) - c.a₃ ≤ c.S + 2 * i - 2 * l := by exact_mod_cast g4
      have g5' : (c.a₃ : ℝ) - c.a₂ ≤ c.S + 2 * i - 2 * l := by exact_mod_cast g5
      have g6' : (c.S : ℝ) + 2 * i - 2 * l ≤ c.a₂ + c.a₃ := by exact_mod_cast g6
      have g7' : (c.a₄ : ℝ) - c.a₅ ≤ 2 * i + 2 * l - 2 := by exact_mod_cast g7
      have g8' : (c.a₅ : ℝ) - c.a₄ ≤ 2 * i + 2 * l - 2 := by exact_mod_cast g8
      have g9' : (2 : ℝ) * i + 2 * l - 2 ≤ c.a₄ + c.a₅ := by exact_mod_cast g9
      have q1 : |(c.a₄ : ℝ) - c.a₅| ≤ 2 * i + 2 * l - 2 := by rw [abs_le]; constructor <;> linarith
      have q2 : |(c.a₂ : ℝ) - c.a₃| ≤ c.S + 2 * i - 2 * l := by rw [abs_le]; constructor <;> linarith
      unfold Spins.n Spins.m Spins.a Spins.b
      refine ⟨by linarith, by linarith, by linarith, by linarith, g1, g2⟩
    have T0 : (0 : ℝ) ≤ R + 3 := by linarith
    have bx : |c.b - c.b| ≤ (D : ℝ) := by rw [sub_self, abs_zero]; exact hD0
    have x1 := link_term (x := j + m) (X := xk c ((j : ℝ) + m + 1)) (w := w (j + 1) (m + 1)) hn0 n_le hκ lo hb0
      bx (by linarith) (by linarith) hHx (hx _ _ (Or.inr rfl) (Or.inr rfl)) T0 rfl (fun hne => by
        have := key _ _ hne; push_cast at this ⊢
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    have x2 := link_term (x := j + m) (X := xk c ((j : ℝ) + m)) (w := w j m) hn0 n_le hκ lo hb0
      bx (by linarith) (by linarith) hHx (hx _ _ (Or.inl rfl) (Or.inl rfl)) T0 rfl (fun hne => by
        have h1 := key _ _ hne
        have h2 : (1 : ℝ) ≤ j := by exact_mod_cast h1.2.2.2.2.1
        push_cast
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    have y1 := link_term (x := j + (LL c.S - 1 - m)) (X := yl c (ll c.S j m)) (w := w j (m + 1)) hm0 m_le hκ lo hb0
      ab (by linarith) (by linarith) hHy (hy _ _ (Or.inl rfl) (Or.inr rfl)) T0 rfl (fun hne => by
        have h1 := key _ _ hne
        have h2 : (1 : ℝ) ≤ j := by exact_mod_cast h1.2.2.2.2.1
        push_cast at h1 ⊢; rw [hll]
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    have y2 := link_term (x := j + (LL c.S - 1 - m)) (X := yl c (ll c.S j m + 1)) (w := w (j + 1) m) hm0 m_le hκ lo hb0
      ab (by linarith) (by linarith) hHy (hy _ _ (Or.inr rfl) (Or.inl rfl)) T0 rfl (fun hne => by
        have h1 := key _ _ hne
        push_cast at h1 ⊢; rw [hll]
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    have e : mix w j m = 2 / c.b * czZ c w j m - 2 / c.b * (xk c ((j : ℝ) + m + 1) - c.b / 2) * w (j + 1) (m + 1)
        - 2 / c.b * (xk c ((j : ℝ) + m) - c.b / 2) * w j m + 2 / c.b * (yl c (ll c.S j m) - c.b / 2) * w j (m + 1)
        + 2 / c.b * (yl c (ll c.S j m + 1) - c.b / 2) * w (j + 1) m := by
      unfold mix czZ; field_simp; ring
    have e0 : |2 / c.b * czZ c w j m| = 2 / c.b * |czZ c w j m| := by rw [abs_mul, abs_of_pos (by positivity)]
    generalize 2 / c.b * (xk c ((j : ℝ) + m + 1) - c.b / 2) * w (j + 1) (m + 1) = A1 at *
    generalize 2 / c.b * (xk c ((j : ℝ) + m) - c.b / 2) * w j m = A2 at *
    generalize 2 / c.b * (yl c (ll c.S j m) - c.b / 2) * w j (m + 1) = A3 at *
    generalize 2 / c.b * (yl c (ll c.S j m + 1) - c.b / 2) * w (j + 1) m = A4 at *
    rw [e, ← e0]
    have z1 := zz_nonneg (j + m); have z2 := zz_nonneg (j + (LL c.S - 1 - m))
    have hD4 : 32 * ((D : ℝ) ^ 2 + 1) ≤ 40 * ((D : ℝ) + 1) ^ 2 := by nlinarith
    have hP1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD4 z1) hHx
    have hP2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD4 z2) hHy
    have hs : |2 / c.b * czZ c w j m - A1 - A2 + A3 + A4| ≤ |2 / c.b * czZ c w j m| + |A1| + |A2| + |A3| + |A4| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (2 / c.b * czZ c w j m), neg_abs_le (2 / c.b * czZ c w j m), le_abs_self A1,
        neg_abs_le A1, le_abs_self A2, neg_abs_le A2, le_abs_self A3, neg_abs_le A3, le_abs_self A4, neg_abs_le A4]
    refine hs.trans ?_
    have hfin : ∀ H z : ℝ, H * (16 * ((D : ℝ) ^ 2 + 1) * z + (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2) * 2 =
        H * (32 * ((D : ℝ) ^ 2 + 1) * z) + H * (4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2) / 2 := by intro H z; ring
    have f1 := hfin Hx (zz (j + m)); have f2 := hfin Hy (zz (j + (LL c.S - 1 - m)))
    have hq : 0 ≤ 4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2 := by
      have hΓ : 0 < Γ := pos_of_mul_pos_left ((by positivity : 0 < kap c ^ 2).trans_le lo) hb0.le
      positivity
    have g1 := mul_nonneg hHx hq; have g2 := mul_nonneg hHy hq
    linarith
  · rw [ite_eq_right hc, mul_zero, zero_add]
    have hΓ : 0 < Γ := pos_of_mul_pos_left ((by positivity : 0 < kap c ^ 2).trans_le lo) hb0.le
    have hmix : ∀ H, (∀ i l, i = j ∨ i = j + 1 → l = m ∨ l = m + 1 → |w i l| ≤ H) → |mix w j m| ≤ 4 * H := by
      intro H hH
      have h1 := abs_le.1 (hH _ _ (Or.inr rfl) (Or.inr rfl)); have h2 := abs_le.1 (hH _ _ (Or.inl rfl) (Or.inl rfl))
      have h3 := abs_le.1 (hH _ _ (Or.inl rfl) (Or.inr rfl)); have h4 := abs_le.1 (hH _ _ (Or.inr rfl) (Or.inl rfl))
      unfold mix; rw [abs_le]; constructor <;> linarith
    have hz : ∀ x : ℕ, (x : ℝ) ≤ D → 1 ≤ ((D : ℝ) + 1) ^ 2 * zz x := by
      intro x hx
      unfold zz
      rw [mul_one_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hx' : ((j + m : ℕ) : ℝ) ≤ D ∨ ((j + (LL c.S - 1 - m) : ℕ) : ℝ) ≤ D := by
      by_contra hcon
      push Not at hcon
      obtain ⟨g1, g2⟩ := hcon
      push_cast at g1 g2
      have r1 : |(c.a₄ : ℝ) - c.a₅| < 2 * j + 2 * m := by have := n_le; unfold Spins.n at this; linarith
      have r2 : |(c.a₂ : ℝ) - c.a₃| < c.S + 2 * j - 2 * m := by have := m_le; unfold Spins.m at this; linarith
      have r3 : (2 : ℝ) * j + 2 * m ≤ c.a₄ + c.a₅ := by
        have : (j : ℝ) + m + 1 ≤ c.b := by linarith
        unfold Spins.b at this; linarith
      have r4 : (c.S : ℝ) + 2 * j - 2 * m ≤ c.a₂ + c.a₃ := by
        have : (c.S : ℝ) / 2 + j - m + 1 ≤ c.a := by linarith
        unfold Spins.a at this; linarith
      have r1' := abs_lt.1 r1; have r2' := abs_lt.1 r2
      refine hc ((mem_cls fit).2 ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩)
      · exact_mod_cast r2'.2.le
      · exact_mod_cast (show (c.a₃ : ℝ) - c.a₂ ≤ c.S + 2 * j - 2 * m by linarith)
      · exact_mod_cast r4
      · exact_mod_cast r1'.2.le
      · exact_mod_cast (show (c.a₅ : ℝ) - c.a₄ ≤ 2 * j + 2 * m by linarith)
      · exact_mod_cast r3
    have z1 := zz_nonneg (j + m); have z2 := zz_nonneg (j + (LL c.S - 1 - m))
    have hD3 : 0 ≤ ((D : ℝ) + 1) ^ 2 := sq_nonneg _
    have hq : 0 ≤ 4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2 := by positivity
    have t1 := mul_nonneg hHx (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) hD3) z1) hq)
    have t2 := mul_nonneg hHy (add_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 40) hD3) z2) hq)
    rcases hx' with hx' | hx'
    · have := mul_le_mul_of_nonneg_left (hz _ hx') hHx
      have h5 := hmix Hx hx
      have h6 := mul_nonneg hHx hq
      linarith
    · have := mul_le_mul_of_nonneg_left (hz _ hx') hHy
      have h5 := hmix Hy hy
      have h6 := mul_nonneg hHy hq
      linarith

end SquareRootGrowth.Diam
