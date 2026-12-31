/-
"Square-root growth for four outer spins of bounded diameter", Section 7: the mixed difference of an array at one
cell, bounded by the force and by the inverse squares of the two labels.
-/
import SquareRootGrowth.DiamSums

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- `(1 + x)⁻²`. -/
noncomputable def zz (x : ℕ) : ℝ := 1 / (1 + (x : ℝ)) ^ 2

lemma zz_nonneg (x : ℕ) : 0 ≤ zz x := by unfold zz; positivity

/-- One link times one entry, against the constant link. -/
lemma link_term {b' n t w b H X Γ T κ : ℝ} {D x : ℕ} (hn : 0 ≤ n) (hnD : n ≤ D) (hκ : 0 < κ) (hb : κ ^ 2 ≤ Γ * b)
    (hb0 : 0 < b) (hbb : |b' - b| ≤ D) (hb2 : b ≤ 2 * b') (hb3 : b' ≤ 2 * b) (hH : 0 ≤ H) (hw : |w| ≤ H) (_hT : 0 ≤ T)
    (hX : X = √(linkSq b' n t))
    (h : w ≠ 0 → n ≤ t ∧ 1 ≤ t ∧ t ≤ b' ∧ 1 + (x : ℝ) ≤ 2 * t ∧ t ≤ T * κ) :
    |2 / b * (X - b / 2) * w| ≤ H * (16 * ((D : ℝ) ^ 2 + 1) * zz x + (4 * Γ ^ 2 * T ^ 2 + Γ * D) / κ ^ 2) := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hΓ : 0 < Γ := pos_of_mul_pos_left (hκ2.trans_le hb) hb0.le
  have hz := zz_nonneg x
  by_cases h0 : w = 0
  · rw [h0, mul_zero, abs_zero]; positivity
  obtain ⟨h1, h2, h3, h4, h5⟩ := h h0
  have hb1 : 0 < b' := by linarith
  have hx1 : (0 : ℝ) < 1 + x := by positivity
  have e1 := lk_dev (E := (D : ℝ) ^ 2) hn (pow_le_pow_left₀ hn hnD 2) h1 h2 h3
  rw [← hX] at e1
  have hbi : 1 / b ≤ Γ / κ ^ 2 := by rw [div_le_div_iff₀ hb0 hκ2]; linarith
  have e2 : |X - b / 2| ≤ t ^ 2 / b' + ((D : ℝ) ^ 2 + 1) * b' / t ^ 2 + D / 2 := by
    have := abs_le.1 e1; have := abs_le.1 hbb
    rw [abs_le]; constructor <;> linarith
  have t1 : 2 / b * (t ^ 2 / b') ≤ 4 * Γ ^ 2 * T ^ 2 / κ ^ 2 := by
    have q1 : t ^ 2 ≤ T ^ 2 * κ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h5 2
    have q2 : 1 / b' ≤ 2 * (1 / b) := by
      rw [mul_one_div, div_le_div_iff₀ hb1 hb0]; linarith
    calc 2 / b * (t ^ 2 / b') = 2 * (1 / b) * (1 / b') * t ^ 2 := by field_simp
      _ ≤ 2 * (Γ / κ ^ 2) * (2 * (Γ / κ ^ 2)) * (T ^ 2 * κ ^ 2) := by
          gcongr
          exact q2.trans (by linarith)
      _ = _ := by field_simp; ring
  have t2 : 2 / b * (((D : ℝ) ^ 2 + 1) * b' / t ^ 2) ≤ 16 * ((D : ℝ) ^ 2 + 1) * zz x := by
    have q1 : (1 + (x : ℝ)) ^ 2 ≤ 4 * t ^ 2 := by nlinarith
    have q2 : 1 / t ^ 2 ≤ 4 * zz x := by
      unfold zz; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc 2 / b * (((D : ℝ) ^ 2 + 1) * b' / t ^ 2) = 2 * ((D : ℝ) ^ 2 + 1) * (b' / b) * (1 / t ^ 2) := by field_simp
      _ ≤ 2 * ((D : ℝ) ^ 2 + 1) * 2 * (4 * zz x) := by
          have : b' / b ≤ 2 := by rw [div_le_iff₀ hb0]; linarith
          gcongr
      _ = _ := by ring
  have t3 : 2 / b * ((D : ℝ) / 2) ≤ Γ * D / κ ^ 2 := by
    calc 2 / b * ((D : ℝ) / 2) = 1 / b * D := by field_simp
      _ ≤ Γ / κ ^ 2 * D := by gcongr
      _ = _ := by ring
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / b), mul_comm H]
  refine mul_le_mul ?_ hw (abs_nonneg _) (by positivity)
  calc 2 / b * |X - b / 2| ≤ 2 / b * (t ^ 2 / b' + ((D : ℝ) ^ 2 + 1) * b' / t ^ 2 + D / 2) := by gcongr
    _ = 2 / b * (t ^ 2 / b') + 2 / b * (((D : ℝ) ^ 2 + 1) * b' / t ^ 2) + 2 / b * (D / 2) := by ring
    _ ≤ 4 * Γ ^ 2 * T ^ 2 / κ ^ 2 + 16 * ((D : ℝ) ^ 2 + 1) * zz x + Γ * D / κ ^ 2 := by linarith
    _ = _ := by ring

/-- The numbers for which the caps of the rectangle are far beyond the band `i ≤ I`. -/
structure Far (D : ℕ) (Γ R : ℝ) (c : Spins) (I : ℕ) : Prop where
  win : InWin D Γ c
  R0 : 0 ≤ R
  I_le : (I : ℝ) ≤ (R + 1) * kap c
  cap : (R + 3) * kap c + D + 2 ≤ c.b
  D_le : 2 * (D : ℝ) ≤ c.b

lemma kap_pos (c : Spins) : 0 < kap c := by unfold kap; positivity

set_option maxHeartbeats 800000 in
/-- **One cell.** The mixed difference is at most the force at the cell plus the inverse squares of the labels times a
bound `H` of the entries. If the cell has no output, one of the labels is at most `D`. -/
lemma mix_cell {c : Spins} {D : ℕ} {Γ R H : ℝ} {I j m : ℕ} (h : Far D Γ R c I) {w : ℕ → ℕ → ℝ} (hw : OnNds c w)
    (hj : j < I) (hm : m < LL c.S) (hH : ∀ i l, i ≤ j + 1 → |w i l| ≤ H) :
    |mix w j m| ≤ 2 / c.b * (if (j, m) ∈ cls c then |czZ c w j m| else 0) +
      H * (40 * ((D : ℝ) + 1) ^ 2 * (zz (j + m) + zz (j + (LL c.S - 1 - m))) +
        4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2) := by
  obtain ⟨⟨fit, up, lo, ab, m_le, n_le⟩, hR, hI, hcap, hD2⟩ := h
  have hκ := kap_pos c
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 0 (by omega))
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
      bx (by linarith) (by linarith) hH0 (hH _ _ le_rfl) T0 rfl (fun hne => by
        have := key _ _ hne; push_cast at this ⊢
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    have x2 := link_term (x := j + m) (X := xk c ((j : ℝ) + m)) (w := w j m) hn0 n_le hκ lo hb0
      bx (by linarith) (by linarith) hH0 (hH _ _ (by omega)) T0 rfl (fun hne => by
        have h1 := key _ _ hne
        have h2 : (1 : ℝ) ≤ j := by exact_mod_cast h1.2.2.2.2.1
        push_cast
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    have y1 := link_term (x := j + (LL c.S - 1 - m)) (X := yl c (ll c.S j m)) (w := w j (m + 1)) hm0 m_le hκ lo hb0
      ab (by linarith) (by linarith) hH0 (hH _ _ (by omega)) T0 rfl (fun hne => by
        have h1 := key _ _ hne
        have h2 : (1 : ℝ) ≤ j := by exact_mod_cast h1.2.2.2.2.1
        push_cast at h1 ⊢; rw [hll]
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
    have y2 := link_term (x := j + (LL c.S - 1 - m)) (X := yl c (ll c.S j m + 1)) (w := w (j + 1) m) hm0 m_le hκ lo hb0
      ab (by linarith) (by linarith) hH0 (hH _ _ le_rfl) T0 rfl (fun hne => by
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
    have hP : 32 * ((D : ℝ) ^ 2 + 1) * (zz (j + m) + zz (j + (LL c.S - 1 - m))) ≤
        40 * ((D : ℝ) + 1) ^ 2 * (zz (j + m) + zz (j + (LL c.S - 1 - m))) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have hP' := mul_le_mul_of_nonneg_left hP hH0
    have hs : |2 / c.b * czZ c w j m - A1 - A2 + A3 + A4| ≤ |2 / c.b * czZ c w j m| + |A1| + |A2| + |A3| + |A4| := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (2 / c.b * czZ c w j m), neg_abs_le (2 / c.b * czZ c w j m), le_abs_self A1,
        neg_abs_le A1, le_abs_self A2, neg_abs_le A2, le_abs_self A3, neg_abs_le A3, le_abs_self A4, neg_abs_le A4]
    refine hs.trans ?_
    have hfin : H * (16 * ((D : ℝ) ^ 2 + 1) * zz (j + m) + (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2) * 2 +
        H * (16 * ((D : ℝ) ^ 2 + 1) * zz (j + (LL c.S - 1 - m)) + (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2) * 2 =
        H * (32 * ((D : ℝ) ^ 2 + 1) * (zz (j + m) + zz (j + (LL c.S - 1 - m)))) +
          H * (4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2) := by ring
    rw [mul_add]
    linarith
  · rw [ite_eq_right hc, mul_zero, zero_add]
    have hΓ : 0 < Γ := pos_of_mul_pos_left ((by positivity : 0 < kap c ^ 2).trans_le lo) hb0.le
    have hmix : |mix w j m| ≤ 4 * H := by
      have h1 := abs_le.1 (hH (j + 1) (m + 1) le_rfl); have h2 := abs_le.1 (hH j m (by omega))
      have h3 := abs_le.1 (hH j (m + 1) (by omega)); have h4 := abs_le.1 (hH (j + 1) m le_rfl)
      unfold mix; rw [abs_le]; constructor <;> linarith
    have hz : ∀ x : ℕ, (x : ℝ) ≤ D → 1 ≤ ((D : ℝ) + 1) ^ 2 * zz x := by
      intro x hx
      unfold zz
      rw [mul_one_div, one_le_div (by positivity)]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hx : ((j + m : ℕ) : ℝ) ≤ D ∨ ((j + (LL c.S - 1 - m) : ℕ) : ℝ) ≤ D := by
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
    have hz' : 1 ≤ ((D : ℝ) + 1) ^ 2 * (zz (j + m) + zz (j + (LL c.S - 1 - m))) := by
      rcases hx with hx | hx
      · have := hz _ hx; nlinarith [mul_nonneg hD3 z2]
      · have := hz _ hx; nlinarith [mul_nonneg hD3 z1]
    have hq : 0 ≤ 4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2 := by positivity
    refine hmix.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) hH0

end SquareRootGrowth.Diam
