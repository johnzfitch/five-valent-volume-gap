/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the first pair of legs is the shorter one.
-/
import VolumeGap.EqualWeightsTailRegimes

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The weights `e (b + h)² U` of the two chains and the corresponding gains. -/
noncomputable def frW0 (S a₂ a₃ a₄ a₅ : ℕ) (b : ℝ) : ℝ :=
  tE0 (S / 2) b * (b + S / 2) ^ 2 * tU (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) b
noncomputable def frU0 (S a₂ a₃ a₄ a₅ : ℕ) (c : ℝ) : ℝ :=
  tR0 (S / 2) (c - 1) * c ^ 2 * tU (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (c - 1)
noncomputable def frW1 (S a₂ a₃ a₄ a₅ : ℕ) (b : ℝ) : ℝ :=
  tE1 (S / 2) b * (b + (S / 2 - 2)) ^ 2 * tU (S / 2 - 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) b
noncomputable def frU1 (S a₂ a₃ a₄ a₅ : ℕ) (c : ℝ) : ℝ :=
  tR1 (S / 2) (c - 1) * c ^ 2 * tU (S / 2 - 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (c - 1)

lemma frame_add {e x h n2 m2 N2 M2 b : ℝ} (hx : x = b + h) (h0 : x ≠ 0) :
    e * tP N2 M2 x + e * (b + h) ^ 2 * tU h n2 m2 N2 M2 b = e * x ^ 2 * (tP n2 m2 (b + 1) / (b + 1) ^ 2) := by
  unfold tU
  rw [← hx]
  field_simp
  ring

lemma frame_mul {e r h n2 m2 N2 M2 b : ℝ} (h1 : b + 1 ≠ 0) :
    r * (b + 1) ^ 2 * tU h n2 m2 N2 M2 b * (e * (b + h) ^ 2 * (tP n2 m2 (b + 1) / (b + 1) ^ 2)) =
      e * (b + h) ^ 2 * tU h n2 m2 N2 M2 b * (r * tP n2 m2 (b + 1)) := by
  field_simp

lemma frame_le {r h n2 m2 N2 M2 b : ℝ} (hr : 0 ≤ r) (h1 : b + 1 ≠ 0) (hQ : 0 ≤ tP N2 M2 (b + h)) :
    r * (b + 1) ^ 2 * tU h n2 m2 N2 M2 b ≤ r * tP n2 m2 (b + 1) := by
  have h2 : (b + 1) ^ 2 * tU h n2 m2 N2 M2 b ≤ tP n2 m2 (b + 1) := by
    unfold tU
    rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 h1)]
    have := mul_nonneg (sq_nonneg (b + 1)) (div_nonneg hQ (sq_nonneg (b + h)))
    linarith
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hr

lemma tP_pos {n m2 L : ℝ} (h1 : m2 < L ^ 2) (h0 : 0 ≤ L) (h2 : L < n) : 0 < tP (n ^ 2) m2 L := by
  unfold tP; exact mul_pos (by nlinarith) (by linarith)

section
variable (hS : S = 3 ∨ S = 4)
include hS

lemma frame0_link (cA : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ < ((B : ℝ) / 2) ^ 2)
    (B : ℤ) (hB : ColA S a₂ a₃ a₄ a₅ (B + 2)) :
    (0 ≤ B ∧ 0 < rowQ0 S a₄ a₅ (B / 2) + frW0 S a₂ a₃ a₄ a₅ (B / 2) ∧
      frU0 S a₂ a₃ a₄ a₅ (B / 2 + 1) * (rowQ0 S a₄ a₅ (B / 2) + frW0 S a₂ a₃ a₄ a₅ (B / 2)) ≤
        frW0 S a₂ a₃ a₄ a₅ (B / 2) * rowP0 S a₂ a₃ (B / 2)) ∨
    (¬ColA S a₂ a₃ a₄ a₅ B ∧ (frU0 S a₂ a₃ a₄ a₅ (B / 2 + 1) ≤ 0 ∨
      0 ≤ B ∧ frU0 S a₂ a₃ a₄ a₅ (B / 2 + 1) ≤ rowP0 S a₂ a₃ (B / 2))) := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
  obtain ⟨b6, b7⟩ := cA _ hB
  push_cast at b1 b2 b3 b4 b5 b6 b7
  have e : ((B : ℝ) + 2) / 2 = B / 2 + 1 := by ring
  rw [e] at b3 b4 b5 b6 b7
  have hB0 : 0 ≤ B := by
    have : (0 : ℝ) ≤ B := by linarith
    exact_mod_cast this
  have hb : (0 : ℝ) ≤ B / 2 := by linarith
  simp only [frU0, frW0, rowQ0, rowP0, nSq_eq, add_sub_cancel_right]
  rcases hB0.eq_or_lt with h0 | h0
  · right
    refine ⟨fun h => ?_, Or.inr ⟨hB0, ?_⟩⟩
    · have := (cA _ h).1
      rw [← h0] at this; norm_num at this
    · exact frame_le (tR0_nonneg hs1 hb) (by linarith)
        (tP_nonneg (b4.trans (le_of_eq (by ring))) (by linarith) (by linarith))
  · left
    have h1 : (0 : ℝ) < B := by exact_mod_cast h0
    rw [frame_add rfl (by linarith)]
    refine ⟨hB0, ?_, (frame_mul (by linarith)).le⟩
    have hE : 0 < tE0 (S / 2) (B / 2) := by unfold tE0; exact div_pos (by linarith) (by linarith)
    have := tP_pos b7 (by linarith) (show (B : ℝ) / 2 + 1 < nL a₂ a₃ by linarith)
    positivity

lemma frame0_top (B : ℤ) (hB : ColA S a₂ a₃ a₄ a₅ B) :
    0 ≤ rowQ0 S a₄ a₅ (B / 2) + frW0 S a₂ a₃ a₄ a₅ (B / 2) := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
  simp only [frW0, rowQ0, nSq_eq]
  rw [frame_add rfl (by linarith)]
  have := tE0_nonneg hs1 (show (0 : ℝ) ≤ B / 2 by linarith)
  have := tP_nonneg (n := nL a₂ a₃) (b2.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)) (by linarith) b3
  positivity

lemma frame1_link (cX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 2 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ < ((B : ℝ) / 2) ^ 2)
    (B : ℤ) (hB : ColX S a₂ a₃ a₄ a₅ (B + 2)) :
    (∀ x : ℝ, 0 ≤ x → (3 ≤ B → x = rowQ1 S a₄ a₅ (B / 2)) → (B ≤ 2 → x = 0) →
      0 < x + frW1 S a₂ a₃ a₄ a₅ (B / 2) ∧
        frU1 S a₂ a₃ a₄ a₅ (B / 2 + 1) * (x + frW1 S a₂ a₃ a₄ a₅ (B / 2)) ≤
          frW1 S a₂ a₃ a₄ a₅ (B / 2) * rowP1 S a₂ a₃ (B / 2)) ∨
    (¬ColX S a₂ a₃ a₄ a₅ B ∧ frU1 S a₂ a₃ a₄ a₅ (B / 2 + 1) ≤ rowP1 S a₂ a₃ (B / 2)) := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  obtain ⟨b1, b2, b3, b4, b5⟩ := colX_facts hS hB
  obtain ⟨b6, b7⟩ := cX _ hB
  push_cast at b1 b2 b3 b4 b5 b6 b7
  have e : ((B : ℝ) + 2) / 2 = B / 2 + 1 := by ring
  rw [e] at b3 b4 b5 b6 b7
  simp only [frU1, frW1, rowQ1, rowP1, nSq_eq, add_sub_cancel_right]
  rcases le_or_gt 3 B with h0 | h0
  · left
    intro x _ hx _
    have h1 : (3 : ℝ) ≤ B := by exact_mod_cast h0
    rw [hx h0, frame_add rfl (by linarith)]
    refine ⟨?_, (frame_mul (by linarith)).le⟩
    have hE : 0 < tE1 (S / 2) (B / 2) := by
      unfold tE1; split_ifs
      · exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
      · exact div_pos (by linarith) (by linarith)
    have h3 := tP_pos b7 (by linarith) (show (B : ℝ) / 2 + 1 < nL a₂ a₃ by linarith)
    have h4 : 0 < (B : ℝ) / 2 + (S / 2 - 2) := by linarith
    positivity
  · right
    refine ⟨fun h => ?_, ?_⟩
    · have := (colX_facts hS h).1
      have h1 : (B : ℝ) < 3 := by exact_mod_cast h0
      linarith
    · exact frame_le (tR1_nonneg hs1 (by linarith)) (by linarith)
        (tP_nonneg (b4.trans (le_of_eq (by ring))) (by linarith) (by linarith))

lemma frame1_top (B : ℤ) (hB : ColX S a₂ a₃ a₄ a₅ B) :
    0 ≤ rowQ1 S a₄ a₅ (B / 2) + frW1 S a₂ a₃ a₄ a₅ (B / 2) := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  obtain ⟨b1, b2, b3, b4, b5⟩ := colX_facts hS hB
  simp only [frW1, rowQ1, nSq_eq]
  rw [frame_add rfl (by linarith)]
  have := tE1_nonneg (s := S / 2) (show (1 : ℝ) ≤ B / 2 by linarith)
  have := tP_nonneg (n := nL a₂ a₃) (b2.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)) (by linarith) b3
  positivity

/-- The second pair has a sum larger by `s` or more. -/
theorem regime_short {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607)
    (hN : 12 ≤ nSq a₄ a₅ - nSq a₂ a₃)
    (cA : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ < ((B : ℝ) / 2) ^ 2)
    (cX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 2 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ < ((B : ℝ) / 2) ^ 2)
    (fA : ∀ B, ColA S a₂ a₃ a₄ a₅ B →
      (nSq a₄ a₅ - nSq a₂ a₃) / 2 ≤ tV0 (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2) ∧
      tLam (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2) ≤ 0)
    (fX : ∀ B, ColX S a₂ a₃ a₄ a₅ B →
      (nSq a₄ a₅ - nSq a₂ a₃) / 2 ≤ tV1 (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2)) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  obtain ⟨hg0, hg1, hg2⟩ := scale_bounds hS h3 h4
  obtain ⟨hρ0, hρ1⟩ := rho_bounds hS
  refine gap_of_tail hS hg0 (ε := 1 / 2) (by norm_num) (by linarith) (frU0 S a₂ a₃ a₄ a₅) (frW0 S a₂ a₃ a₄ a₅)
    (frU1 S a₂ a₃ a₄ a₅) (frW1 S a₂ a₃ a₄ a₅) (frame0_link hS cA) (fun B h _ => frame0_top hS B h)
    (frame1_link hS cX) (fun B h _ => frame1_top hS B h) (fun B hB => hg1 _ ?_) (fun B hB => hg2 _ _ (by norm_num) ?_)
  · obtain ⟨f1, f2⟩ := fA B hB
    have f3 : 6 ≤ frU0 S a₂ a₃ a₄ a₅ (B / 2) - frW0 S a₂ a₃ a₄ a₅ (B / 2) := le_trans (by linarith) f1
    nlinarith
  · have f3 : 6 ≤ frU1 S a₂ a₃ a₄ a₅ (B / 2) - frW1 S a₂ a₃ a₄ a₅ (B / 2) := le_trans (by linarith) (fX B hB)
    linarith

/-- The second pair has a sum larger by `s - 1`. -/
theorem regime_near {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607)
    (hn : 1999 ≤ nL a₂ a₃) (hN : nL a₄ a₅ = nL a₂ a₃ + S / 2 - 1)
    (cA : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ (B : ℝ) / 2)
    (cX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 2 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ < ((B : ℝ) / 2) ^ 2)
    (fA : ∀ B, ColA S a₂ a₃ a₄ a₅ B →
      (nL a₂ a₃ + B / 2 + 2 * (S / 2) - 2) * tK0 (S / 2) (mSq a₄ a₅) (B / 2) + nL a₂ a₃ / 4 ≤
        (nL a₂ a₃ + B / 2) * tPi0 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tLam (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2) ≤ 6 * ((B : ℝ) / 2) ^ 2)
    (fX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → (B : ℝ) / 2 * nL a₂ a₃ / 2 + nL a₂ a₃ ^ 2 / (B / 2) / 4 ≤
      tV1 (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2)) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  obtain ⟨hg0, hg1, hg2⟩ := scale_bounds hS h3 h4
  obtain ⟨hρ0, hρ1⟩ := rho_bounds hS
  obtain ⟨hs1, hs2⟩ := half_ge hS
  obtain ⟨n, hn'⟩ : ∃ n, n = nL a₂ a₃ := ⟨_, rfl⟩
  rw [← hn'] at hn hN
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (26 * n) := ⟨_, rfl⟩
  have hεn : ε * n = 1 / 26 := by rw [hε]; field_simp
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 / 100 := by
    by_contra h; push Not at h; nlinarith
  have w0 : ∀ B : ℤ, ColA S a₂ a₃ a₄ a₅ B → 0 ≤ rowQ0 S a₄ a₅ (B / 2) ∧ 0 ≤ n * (n - (B / 2 + 1)) / 4 := by
    intro B hB
    obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
    rw [← hn'] at b3
    constructor
    · unfold rowQ0
      rw [nSq_eq]
      exact mul_nonneg (tE0_nonneg hs1 (by linarith)) (tP_nonneg
        (b4.trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)) (by linarith) (by linarith))
    · have := mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ n - ((B : ℝ) / 2 + 1) by linarith)
      linarith
  -- the row below a column
  have low : ∀ c : ℝ, 1 ≤ c → c + 1 ≤ n → mSq a₂ a₃ ≤ c ^ 2 → mSq a₄ a₅ ≤ (c + S / 2 - 1) ^ 2 →
      0 ≤ rowQ0 S a₄ a₅ (c - 1) ∧ 0 < n * (n - c) / 4 := by
    intro c h1 h2 h3 h4
    constructor
    · unfold rowQ0
      rw [nSq_eq, hN]
      exact mul_nonneg (tE0_nonneg hs1 (by linarith)) (tP_nonneg (h4.trans (le_of_eq (by ring))) (by linarith) (by linarith))
    · have := mul_pos (show 0 < n by linarith) (show 0 < n - c by linarith)
      linarith
  refine gap_of_tail hS hg0 (ε := ε) hε0 (by nlinarith)
    (fun c => n * (n - c) / 4 * rowP0 S a₂ a₃ (c - 1) / (rowQ0 S a₄ a₅ (c - 1) + n * (n - c) / 4))
    (fun b => n * (n - (b + 1)) / 4) (frU1 S a₂ a₃ a₄ a₅) (frW1 S a₂ a₃ a₄ a₅) (fun B hB => ?_)
    (fun B h _ => add_nonneg (w0 B h).1 (w0 B h).2)
    (frame1_link hS cX) (fun B h _ => frame1_top hS B h) (fun B hB => hg1 _ ?_) (fun B hB => hg2 _ _ hε0.le ?_)
  · left
    obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
    have b6 := cA _ hB
    push_cast at b1 b2 b3 b4 b5 b6
    rw [← hn'] at b3
    rw [show ((B : ℝ) + 2) / 2 = B / 2 + 1 by ring] at b2 b3 b4 b6
    obtain ⟨l1, l2⟩ := low _ b6 b3 b2 b4
    rw [add_sub_cancel_right] at l1
    refine ⟨?_, by linarith, le_of_eq ?_⟩
    · have : (0 : ℝ) ≤ B := by linarith
      exact_mod_cast this
    · simp only [add_sub_cancel_right]
      exact div_mul_cancel₀ _ (by linarith)
  · obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
    have b6 := cA _ hB
    obtain ⟨f1, f2⟩ := fA _ hB
    rw [← hn'] at b3 f1
    generalize (B : ℝ) / 2 = c at *
    obtain ⟨l1, l2⟩ := low _ b6 b3 b2 b4
    have hQ : rowQ0 S a₄ a₅ (c - 1) = (n - c) * ((n + c + 2 * (S / 2) - 2) * tK0 (S / 2) (mSq a₄ a₅) c) := by
      unfold rowQ0 tK0 tP; rw [nSq_eq, hN]; ring
    have hP : rowP0 S a₂ a₃ (c - 1) = (n - c) * ((n + c) * tPi0 (S / 2) (mSq a₂ a₃) c) := by
      unfold rowP0 tPi0 tP; rw [nSq_eq, ← hn']; ring
    have hQP : rowQ0 S a₄ a₅ (c - 1) + n * (n - c) / 4 ≤ rowP0 S a₂ a₃ (c - 1) := by
      rw [hQ, hP]
      have := mul_le_mul_of_nonneg_left f1 (show 0 ≤ n - c by linarith)
      linarith
    have hu : n * (n - c) / 4 ≤
        n * (n - c) / 4 * rowP0 S a₂ a₃ (c - 1) / (rowQ0 S a₄ a₅ (c - 1) + n * (n - c) / 4) := by
      rw [le_div_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hQP l2.le
    have hV : n / 4 ≤ n * (n - c) / 4 * rowP0 S a₂ a₃ (c - 1) / (rowQ0 S a₄ a₅ (c - 1) + n * (n - c) / 4) -
        n * (n - (c + 1)) / 4 := by linarith
    generalize n * (n - c) / 4 * rowP0 S a₂ a₃ (c - 1) / (rowQ0 S a₄ a₅ (c - 1) + n * (n - c) / 4) -
        n * (n - (c + 1)) / 4 = V at hV ⊢
    generalize (S - 1 : ℝ) / (S / 2) = ρ at *
    have g1 := mul_le_mul_of_nonneg_left f2 hε0.le
    have g2 : c ^ 2 ≤ n * n := by nlinarith
    have g3 := mul_le_mul_of_nonneg_left g2 hε0.le
    have g4 : ε * (n * n) = n / 26 := by linear_combination n * hεn
    have g5 : ε * ρ * (n / 4) ≤ 1 / 50 := by
      have : ε * ρ * (n / 4) = ρ / 104 := by linear_combination ρ / 4 * hεn
      rw [this]; linarith
    have g6 : 0 ≤ 1 - ε * ρ := by nlinarith
    have g7 := mul_le_mul_of_nonneg_left hV g6
    linarith
  · obtain ⟨b1, b2, b3, b4, b5⟩ := colX_facts hS hB
    have f1 : _ ≤ frU1 S a₂ a₃ a₄ a₅ (B / 2) - frW1 S a₂ a₃ a₄ a₅ (B / 2) := fX B hB
    rw [← hn'] at f1
    generalize (B : ℝ) / 2 = c at *
    generalize frU1 S a₂ a₃ a₄ a₅ c - frW1 S a₂ a₃ a₄ a₅ c = V at *
    have hc0 : 0 < c := by linarith
    have h1 : 31 * n ≤ c * n / 2 + n ^ 2 / c / 4 := by
      rw [show c * n / 2 + n ^ 2 / c / 4 = (n * (2 * c ^ 2 + n)) / (4 * c) by field_simp; ring, le_div_iff₀ (by positivity)]
      have : 0 ≤ 2 * c ^ 2 + n - 124 * c := by nlinarith [sq_nonneg (c - 31)]
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left (h1.trans f1) hε0.le
    have h3 : ε * (31 * n) = 31 / 26 := by linear_combination 31 * hεn
    linarith

end

end VolumeGap
