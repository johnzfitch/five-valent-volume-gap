/-
"Square-root growth for four outer spins of bounded diameter", Section 6: spins in the window satisfy the hypotheses
`Lks` of the energy identity and of the transport.
-/
import SquareRootGrowth.DiamTailWin

namespace SquareRootGrowth.Diam

open Finset UniformGap

lemma win_one {D : ℕ} {Γ : ℝ} {c : Spins} (h : InWin D Γ c) : 1 ≤ Γ := by
  have h1 : 0 < kap c ^ 2 := pow_pos (kap_pos c) 2
  have hb := win_b h
  have hΓ : 0 < Γ := pos_of_mul_pos_left (h1.trans_le h.lo) hb.le
  have h2 : kap c ^ 2 ≤ Γ * (Γ * kap c ^ 2) := h.lo.trans (mul_le_mul_of_nonneg_left h.up hΓ.le)
  by_contra h3
  have h4 : Γ * Γ < 1 := by nlinarith
  nlinarith

set_option maxHeartbeats 800000 in
theorem lks_of (D : ℕ) (Γ : ℝ) : ∃ Γ' : ℝ, 1 ≤ Γ' ∧ ∃ P : ℕ, 1 ≤ P ∧ ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ c : Spins, InWin D Γ c → K₀ ≤ kap c →
    Lks Γ' (cK c) (ca c) (P * cK c) (nds c) (cx' c) (cy' c) := by
  by_cases hΓ : 1 ≤ Γ
  swap
  · exact ⟨1, le_rfl, 1, le_rfl, 1, le_rfl, fun c h _ => absurd (win_one h) hΓ⟩
  set Q : ℝ := 4 * (D : ℝ) ^ 2 + 1 with hQ
  set W : ℝ := Q * (4 * Γ) ^ 2 with hW
  have hQ1 : 1 ≤ Q := by rw [hQ]; nlinarith [sq_nonneg (D : ℝ)]
  have hΓ2 : 4 * Γ ≤ (4 * Γ) ^ 2 := by nlinarith
  have hWΓ : 4 * Γ ≤ W := hΓ2.trans (le_mul_of_one_le_left (sq_nonneg _) hQ1)
  set P : ℕ := ⌈1000 * W⌉₊ with hPd
  have hP : 1000 * W ≤ P := Nat.le_ceil _
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ P := by linarith
    exact_mod_cast this
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  refine ⟨20 * W, by linarith, P, hP1, Γ * (100 * Q + 4 * W + 2 * P) + 100, by nlinarith, fun c h hκ => ?_⟩
  obtain ⟨σ, hσ, hσ1, hS, hκσ⟩ := cK_eq c
  obtain ⟨hk1, hk2⟩ := kap_cK c
  have hfit := h.fit
  have hbd := ca_eq hfit
  have hb := win_b h
  have hκ0 := kap_pos c
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hbig : kap c * (100 * Q + 4 * W + 2 * P) ≤ c.b := by
    have h1 : Γ * (kap c * (100 * Q + 4 * W + 2 * P)) ≤ Γ * c.b := by
      refine le_trans ?_ h.lo
      have : Γ * (100 * Q + 4 * W + 2 * P) ≤ kap c := by linarith
      calc _ = kap c * (Γ * (100 * Q + 4 * W + 2 * P)) := by ring
        _ ≤ kap c * kap c := mul_le_mul_of_nonneg_left this hκ0.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h1 (by linarith)
  have hκ100 : 100 ≤ kap c := by
    have : 0 ≤ Γ * (100 * Q + 4 * W + 2 * P) := by positivity
    linarith
  have hXX : 0 ≤ 100 * Q + 4 * W + 2 * P := by positivity
  have hbX : 100 * Q + 4 * W + 2 * P ≤ c.b := le_trans (le_mul_of_one_le_left hXX (by linarith)) hbig
  have hW0 : 0 ≤ W := by linarith
  have hN : Nums D Q (4 * Γ) W P (cK c) c.b c.a := {
    D0 := hD
    hQ := hQ
    g1 := by linarith
    hW := hW
    hP := hP
    K1 := by linarith
    up := by
      have h1 : kap c ^ 2 ≤ (cK c : ℝ) ^ 2 := pow_le_pow_left₀ hκ0.le hk1 2
      have := h.up
      nlinarith [sq_nonneg (cK c : ℝ)]
    low := by
      have h1 : (cK c : ℝ) ^ 2 ≤ (2 * kap c) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk2 2
      have := h.lo
      nlinarith
    bb := h.ab
    bD := by linarith }
  have hK := hN.K1
  have hK1 : 80 ≤ cK c := by exact_mod_cast hK
  have hm0 : 0 ≤ c.m := by unfold Spins.m; positivity
  have hn0 : 0 ≤ c.n := by unfold Spins.n; positivity
  have hPK : 1000 * (cK c : ℝ) ≤ P * cK c := mul_le_mul_of_nonneg_right hN.P1 (by linarith)
  have hDPK : 2 * (D : ℝ) ≤ P * cK c / 2 := by
    have h1 := hN.DQ; have h2 := hN.QW
    have h3 : (P : ℝ) * 80 ≤ P * cK c := mul_le_mul_of_nonneg_left hK hP0
    linarith
  have hb2 := hN.b2
  have ab := abs_le.1 h.ab
  -- the two links
  have fx : ∀ t : ℝ, P * cK c / 2 ≤ t → t ≤ c.b → 4 * xk c t ^ 2 = c.b ^ 2 - t ^ 2 + crr c.b c.n t := fun t h1 h2 =>
    four_link hn0 (by linarith [h.n_le]) (by linarith) h2
  have fy : ∀ t : ℝ, P * cK c / 2 ≤ t → t ≤ c.a → 4 * yl c t ^ 2 = c.a ^ 2 - t ^ 2 + crr c.a c.m t := fun t h1 h2 =>
    four_link hm0 (by linarith [h.m_le]) (by linarith) h2
  have ey : ∀ i l : ℕ, cy' c ((i : ℤ) - l) = yl c (cK c - 1 / 2 - σ + i - l) := fun i l => by
    unfold cy'; rw [hS]; push_cast; congr 1; ring
  have ey' : ∀ i l : ℕ, cy' c ((i : ℤ) - l + 1) = yl c (cK c - 1 / 2 - σ + i - l + 1) := fun i l => by
    unfold cy'; rw [hS]; push_cast; congr 1; ring
  have ex : ∀ i l : ℕ, cx' c (i + l) = xk c ((i : ℝ) + l) := fun i l => by unfold cx'; push_cast; rfl
  have ex1 : ∀ i l : ℕ, cx' c (i + l + 1) = xk c ((i : ℝ) + l + 1) := fun i l => by unfold cx'; push_cast; rfl
  have ex2 : ∀ i l : ℕ, cx' c (i + l + 2) = xk c ((i : ℝ) + l + 2) := fun i l => by unfold cx'; push_cast; rfl
  have far : ∀ i l : ℕ, P * cK c ≤ i → l < cK c → 2 * VV (cK c) i ≤ (ca c : ℝ) → _ := fun i l hi hl hV => by
    have hir : (P : ℝ) * cK c ≤ i := by exact_mod_cast hi
    have hlr : (l : ℝ) + 1 ≤ cK c := by exact_mod_cast hl
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    rw [hbd] at hV
    unfold VV at hV
    have hbQ := hN.bD; have hDQ := hN.DQ
    have x1 := hN.corr hb.le (by linarith) hn0 h.n_le (t := i + l) (by linarith) (by linarith)
    have x2 := hN.corr hb.le (by linarith) hn0 h.n_le (t := i + l + 1) (by linarith) (by linarith)
    have y1 := hN.corr hb2.1 hb2.2 hm0 h.m_le (t := cK c - 1 / 2 - σ + i - l) (by linarith) (by linarith)
    have y2 := hN.corr hb2.1 hb2.2 hm0 h.m_le (t := cK c - 1 / 2 - σ + i - l + 1) (by linarith) (by linarith)
    exact far_nums hN hσ hσ1 hir hl0 hlr (fx _ (by linarith) (by linarith)) (fx _ (by linarith) (by linarith))
      (fy _ (by linarith) (by linarith)) (fy _ (by linarith) (by linarith)) x1.2 x2.2 y1.2 y2.2 (VV (cK c) i) rfl
  exact {
    win := by
      refine ⟨by linarith, by omega, ?_, ?_⟩
      · rw [hbd]; refine hN.up.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      · rw [hbd]; exact hN.low.trans (mul_le_mul_of_nonneg_right (by linarith) hb.le)
    KJ := Nat.le_mul_of_pos_left _ hP1
    Ja := by
      have h1 : ((P * cK c : ℕ) : ℝ) ≤ ca c := by
        rw [hbd]; push_cast
        refine le_trans ?_ hbig
        have : (P : ℝ) * cK c ≤ P * (2 * kap c) := mul_le_mul_of_nonneg_left hk2 hP0
        have h5 : 0 ≤ kap c * (100 * Q + 4 * W) := by positivity
        linarith
      exact_mod_cast h1
    sub := by
      intro i l hp
      have h1 := (mem_nds hfit).1 hp
      have := hfit.k_even
      unfold ca cK
      omega
    x0 := fun n => Real.sqrt_nonneg _
    y0 := fun m => Real.sqrt_nonneg _
    big := by
      intro n hJ hn
      rw [hbd] at hn ⊢
      have hJr : (P : ℝ) * cK c ≤ n := by exact_mod_cast hJ
      have e := fx n (by linarith) (by linarith)
      have h1 := abs_le.1 (hN.corr hb.le (by linarith) hn0 h.n_le (t := n) (by linarith) (by linarith)).2
      have h2 : (n : ℝ) ^ 2 ≤ (c.b / 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) 2
      have h3 : W * c.b ≤ 1 / 4 * c.b * c.b := mul_le_mul_of_nonneg_right (by linarith) hb.le
      refine (abs_le_of_sq_le_sq' ?_ (Real.sqrt_nonneg _)).2
      change _ ≤ xk c n ^ 2
      nlinarith
    dx := by
      intro i l hi hl hV
      have := (far i l hi hl hV).1
      rw [ex1 i l, ex i l, ey i l, ey' i l, hbd]
      exact this
    dxy := by
      intro i l hi hl hV
      have := (far i l hi hl hV).2
      rw [ex1 i l, ex i l, ey i l, ey' i l, hbd]
      exact this
    diag := by
      intro i l hi hp
      obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := (mem_nds hfit).1 hp
      push_cast at g4 g5 g6 g7 g8 g9
      have g6' : (c.S : ℝ) + 2 * (i + 1) - 2 * (l + 1) ≤ c.a₂ + c.a₃ := by exact_mod_cast g6
      have g9' : (2 : ℝ) * (i + 1) + 2 * (l + 1) - 2 ≤ c.a₄ + c.a₅ := by exact_mod_cast g9
      have g3' : (2 : ℝ) * (l + 1) ≤ c.S + 1 := by exact_mod_cast g3
      have cb : (i : ℝ) + l + 2 ≤ c.b := by unfold Spins.b; linarith
      have cab : (cK c : ℝ) - 1 / 2 - σ + i - l + 1 ≤ c.a := by unfold Spins.a; linarith
      have hir : (P : ℝ) * cK c ≤ i + 1 := by exact_mod_cast hi
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have hlr : (l : ℝ) + 1 ≤ cK c := by linarith
      have x1 := hN.corr hb.le (by linarith) hn0 h.n_le (t := i + l + 1) (by linarith) (by linarith)
      have x2 := hN.corr hb.le (by linarith) hn0 h.n_le (t := i + l + 2) (by linarith) (by linarith)
      have y1 := hN.corr hb2.1 hb2.2 hm0 h.m_le (t := cK c - 1 / 2 - σ + i - l) (by linarith) (by linarith)
      have y2 := hN.corr hb2.1 hb2.2 hm0 h.m_le (t := cK c - 1 / 2 - σ + i - l + 1) (by linarith) (by linarith)
      have x12 := hN.corr_diff hb.le (by linarith) hn0 h.n_le (t := i + l + 1) (by linarith) (by linarith)
      have y12 := hN.corr_diff hb2.1 hb2.2 hm0 h.m_le (t := cK c - 1 / 2 - σ + i - l) (by linarith) (by linarith)
      rw [show (i : ℝ) + l + 1 + 1 = i + l + 2 by ring] at x12
      obtain ⟨r1, r2, r3, r4, r5⟩ := diag_nums hN hσ hσ1 hir hl0 hlr (fx _ (by linarith) (by linarith)) (fx _ (by linarith) (by linarith))
        (fy _ (by linarith) (by linarith)) (fy _ (by linarith) (by linarith)) x1.1 x2.1 y1.1 y2.1 x12 y12 (VV (cK c) i) rfl
      constructor <;> (try rw [ex1 i l]) <;> (try rw [ex2 i l]) <;> (try rw [ey' i l]) <;> (try rw [ey i l]) <;> assumption }

end SquareRootGrowth.Diam
