/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the first pair of legs is the longer one.
-/
import VolumeGap.EqualWeightsTailMain
import VolumeGap.EqualWeightsTailSecond

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- `n = j + j' + 1` of a pair of legs. -/
noncomputable def nL (a b : ℕ) : ℝ := ((a : ℝ) + b) / 2 + 1

lemma nSq_eq (a b : ℕ) : nSq a b = nL a b ^ 2 := rfl

lemma sq_le_of_abs {a b : ℕ} {x : ℤ} (h1 : (a : ℤ) - b ≤ x) (h2 : (b : ℤ) - a ≤ x) : mSq a b ≤ ((x : ℝ) / 2) ^ 2 := by
  have h1' : (a : ℝ) - b ≤ x := by exact_mod_cast h1
  have h2' : (b : ℝ) - a ≤ x := by exact_mod_cast h2
  unfold mSq
  exact sq_le_sq' (by linarith) (by linarith)

lemma colA_facts (_hS : S = 3 ∨ S = 4) {B : ℤ} (h : ColA S a₂ a₃ a₄ a₅ B) :
    1 / 2 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ ≤ ((B : ℝ) / 2) ^ 2 ∧ (B : ℝ) / 2 + 1 ≤ nL a₂ a₃ ∧
      mSq a₄ a₅ ≤ ((B : ℝ) / 2 + S / 2 - 1) ^ 2 ∧ (B : ℝ) / 2 + S / 2 ≤ nL a₄ a₅ := by
  have hB := mem_gridSite.1 h
  dsimp only at hB
  have h1 : (1 : ℝ) ≤ B := by exact_mod_cast (show (1 : ℤ) ≤ B by omega)
  have h2 : (B : ℝ) ≤ a₂ + a₃ := by exact_mod_cast hB.1.2.2.1
  have h3 : (B : ℝ) + S - 2 ≤ a₄ + a₅ := by exact_mod_cast hB.2.1.2.2.1
  have h4 := sq_le_of_abs hB.2.1.1 hB.2.1.2.1
  push_cast at h4
  unfold nL
  refine ⟨by linarith, sq_le_of_abs hB.1.1 hB.1.2.1, by linarith, h4.trans (le_of_eq (by ring)), by linarith⟩

lemma colX_facts (_hS : S = 3 ∨ S = 4) {B : ℤ} (h : ColX S a₂ a₃ a₄ a₅ B) :
    3 / 2 ≤ (B : ℝ) / 2 ∧ mSq a₂ a₃ ≤ ((B : ℝ) / 2) ^ 2 ∧ (B : ℝ) / 2 + 1 ≤ nL a₂ a₃ ∧
      mSq a₄ a₅ ≤ ((B : ℝ) / 2 + S / 2 - 3) ^ 2 ∧ (B : ℝ) / 2 + S / 2 - 2 ≤ nL a₄ a₅ := by
  have hB := mem_gridSite.1 h
  dsimp only at hB
  have h1 : (3 : ℝ) ≤ B := by exact_mod_cast (show (3 : ℤ) ≤ B by omega)
  have h2 : (B : ℝ) ≤ a₂ + a₃ := by exact_mod_cast hB.1.2.2.1
  have h3 : (B : ℝ) + S - 6 ≤ a₄ + a₅ := by exact_mod_cast hB.2.1.2.2.1
  have h4 := sq_le_of_abs hB.2.1.1 hB.2.1.2.1
  push_cast at h4
  unfold nL
  refine ⟨by linarith, sq_le_of_abs hB.1.1 hB.1.2.1, by linarith, h4.trans (le_of_eq (by ring)), by linarith⟩

lemma tE0_nonneg {s b : ℝ} (hs : 3 / 2 ≤ s) (hb : 0 ≤ b) : 0 ≤ tE0 s b := by
  unfold tE0; exact div_nonneg (by linarith) (by linarith)

lemma tR0_nonneg {s b : ℝ} (hs : 3 / 2 ≤ s) (hb : 0 ≤ b) : 0 ≤ tR0 s b := by
  unfold tR0; exact div_nonneg (by linarith) (by linarith)

lemma tE1_nonneg {s b : ℝ} (hb : 1 ≤ b) : 0 ≤ tE1 s b := by
  unfold tE1; split_ifs
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  · exact div_nonneg (by linarith) (by linarith)

lemma tR1_nonneg {s b : ℝ} (hs : 3 / 2 ≤ s) (hb : 1 / 2 ≤ b) : 0 ≤ tR1 s b := by
  unfold tR1; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))

lemma half_ge (hS : S = 3 ∨ S = 4) : (3 / 2 : ℝ) ≤ S / 2 ∧ (S / 2 : ℝ) ≤ 2 := by
  rcases hS with rfl | rfl <;> norm_num

lemma rho_bounds (hS : S = 3 ∨ S = 4) : (0 : ℝ) ≤ (S - 1) / (S / 2) ∧ (S - 1 : ℝ) / (S / 2) ≤ 3 / 2 := by
  rcases hS with rfl | rfl <;> norm_num

lemma scale_bounds (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) :
    0 ≤ g ∧ (∀ x : ℝ, 1.3 ≤ x → g ^ 2 ≤ 8 * (S / 2 : ℝ) * x) ∧
      ∀ ε x : ℝ, 0 ≤ ε → 1.16 * (1 + ε) ≤ x → g ^ 2 * (1 + ε) ≤ 24 * (S / 2 - 1 : ℝ) * x := by
  rcases hS with rfl | rfl
  · rw [h3 rfl]; push_cast
    refine ⟨by norm_num, fun x hx => by linarith, fun ε x h0 hx => by linarith⟩
  · rw [h4 rfl]; push_cast
    refine ⟨by norm_num, fun x hx => by linarith, fun ε x h0 hx => by linarith⟩

lemma tP_nonneg {n m2 L : ℝ} (h1 : m2 ≤ L ^ 2) (h0 : 0 ≤ L) (h2 : L ≤ n) : 0 ≤ tP (n ^ 2) m2 L := by
  unfold tP; exact mul_nonneg (by nlinarith) (by linarith)

set_option maxHeartbeats 800000 in
/-- The gain of the first chain exceeds the loss by the coupling. -/
lemma long_first {n r d ρ c t V L : ℝ} (hρ1 : ρ ≤ 3 / 2) (hn : 1999 ≤ n) (hr : 44 ≤ r) (hd0 : 0 < d)
    (hd2 : d ^ 2 * n = 1) (hdn : n * d = r) (hd1 : d ^ 2 ≤ 1 / 1999) (b6 : 1 ≤ c) (b3 : c ≤ n) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 2 * n * (n - c)) (key : n * (1 / 4 + d * c) + (4 * t * c + 10 * c ^ 2) * d ^ 2 + 9 * n / c ≤ V)
    (f4 : L ≤ 4 * t * c + 10 * c ^ 2 + 8 * n ^ 2 / c) : 1.3 ≤ (1 - d ^ 2 * ρ) * V - d ^ 2 * L := by
  have hc0 : 0 < c := by linarith
  have hz0 : 0 ≤ n / c := by positivity
  have hz1 : n / c ≤ n := div_le_self (by linarith) b6
  have g1 : d ^ 2 * (8 * n ^ 2 / c) = 8 * (n / c) := by
    rw [show d ^ 2 * (8 * n ^ 2 / c) = 8 * (n / c) * (d ^ 2 * n) by ring, hd2, mul_one]
  have g2 := mul_le_mul_of_nonneg_left f4 (sq_nonneg d)
  have hY0 : 0 ≤ 4 * t * c + 10 * c ^ 2 := by positivity
  have hY : (4 * t * c + 10 * c ^ 2) * d ^ 2 ≤ 8 * n * c + 10 * n * c := by
    have e : (8 * n * c + 10 * n * c) = (8 * n ^ 2 * c + 10 * n ^ 2 * c) * d ^ 2 := by
      linear_combination (-(18 * n * c)) * hd2
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg d)
    have h1 : t ≤ 2 * n ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hc0.le
    have h3 : c * c ≤ n * n := mul_le_mul (by linarith) (by linarith) hc0.le (by linarith)
    have h4 : c ≤ n := by linarith
    nlinarith
  -- the lower bound `f` of the gain
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = (4 * t * c + 10 * c ^ 2) * d ^ 2 := ⟨_, rfl⟩
  rw [← hYd] at key hY
  have e9 : 9 * n / c = 9 * (n / c) := by ring
  rw [e9] at key
  have k2 : n * (1 / 4 + d * c) = n / 4 + r * c := by rw [← hdn]; ring
  rw [k2] at key
  have hcoef : 0 ≤ 1 - d ^ 2 * ρ := by nlinarith
  have g3 := mul_le_mul_of_nonneg_left key hcoef
  have hF : d ^ 2 * (n / 4 + r * c + Y + 9 * (n / c)) ≤ 1 / 4 + c + 18 * c + 9 := by
    have e : 1 / 4 + c + 18 * c + 9 = d ^ 2 * (n / 4 + n * c + 18 * n * c + 9 * n) := by
      linear_combination (-(1 / 4 + c + 18 * c + 9)) * hd2
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg d)
    have : r * c ≤ n * c := mul_le_mul_of_nonneg_right (by nlinarith) hc0.le
    linarith
  have hF0 : 0 ≤ d ^ 2 * (n / 4 + r * c + Y + 9 * (n / c)) := by
    have : 0 ≤ Y := by rw [hYd]; positivity
    have : 0 ≤ r * c := by positivity
    exact mul_nonneg (sq_nonneg d) (by linarith)
  have g4 : ρ * (d ^ 2 * (n / 4 + r * c + Y + 9 * (n / c))) ≤ 3 / 2 * (1 / 4 + c + 18 * c + 9) :=
    mul_le_mul hρ1 hF hF0 (by norm_num)
  have g5 : 44 * c ≤ r * c := mul_le_mul_of_nonneg_right hr hc0.le
  have g6 : d ^ 2 * L ≤ Y + 8 * (n / c) := by
    refine g2.trans (le_of_eq ?_)
    rw [hYd]; linear_combination g1
  linarith

set_option maxHeartbeats 800000 in
/-- The first pair has the larger sum. -/
theorem regime_long (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607)
    (hn : 1999 ≤ nL a₂ a₃) (hN : nL a₄ a₅ ≤ nL a₂ a₃ - (2 - S / 2))
    (cA : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ (B : ℝ) / 2)
    (cX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 2 ≤ (B : ℝ) / 2)
    (fA : ∀ B, ColA S a₂ a₃ a₄ a₅ B →
      ((B : ℝ) / 2 + 1) * tK0 (S / 2) (mSq a₄ a₅) (B / 2) ≤ B / 2 * tPi0 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK0 (S / 2) (mSq a₄ a₅) (B / 2) + B / 2 ≤ tPi0 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK0 (S / 2) (mSq a₄ a₅) (B / 2) ≤ 5 / 4 * ((B : ℝ) / 2) ^ 2 ∧
      tLam (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2) ≤
        4 * (nSq a₂ a₃ - nSq a₄ a₅) * (B / 2) + 10 * ((B : ℝ) / 2) ^ 2 + 8 * nSq a₂ a₃ / (B / 2))
    (fX : ∀ B, ColX S a₂ a₃ a₄ a₅ B →
      ((B : ℝ) / 2 + 1) * tK1 (S / 2) (mSq a₄ a₅) (B / 2) ≤ B / 2 * tPi1 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK1 (S / 2) (mSq a₄ a₅) (B / 2) + 2 / 3 * (B / 2) ≤ tPi1 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK1 (S / 2) (mSq a₄ a₅) (B / 2) + (B / 2 - 3) ≤ tPi1 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK1 (S / 2) (mSq a₄ a₅) (B / 2) ≤ ((B : ℝ) / 2) ^ 2) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  obtain ⟨hg0, hg1, hg2⟩ := scale_bounds hS h3 h4
  obtain ⟨hs1, hs2⟩ := half_ge hS
  obtain ⟨hρ0, hρ1⟩ := rho_bounds hS
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = S / 2 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = nL a₂ a₃ := ⟨_, rfl⟩
  obtain ⟨N, hN'⟩ : ∃ N, N = nL a₄ a₅ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (S - 1) / (S / 2) := ⟨_, rfl⟩
  rw [← hρ] at hρ0 hρ1
  rw [← hs] at hs1 hs2 hN
  rw [← hn'] at hn hN
  rw [← hN'] at hN
  simp only [nSq_eq, ← hs, ← hn', ← hN'] at fA fX
  -- the square root
  obtain ⟨r, hr0, hrn⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ 2 = n := ⟨√n, Real.sqrt_nonneg _, Real.sq_sqrt (by linarith)⟩
  have hr : 44 ≤ r := by
    by_contra h; push Not at h; nlinarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d * r = 1 := ⟨1 / r, by field_simp⟩
  have hd0 : 0 < d := by
    by_contra h; push Not at h; nlinarith
  have hd2 : d ^ 2 * n = 1 := by rw [← hrn]; linear_combination (d * r + 1) * hd
  have hdn : n * d = r := by rw [← hrn]; linear_combination r * hd
  have hd1 : d ^ 2 ≤ 1 / 1999 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_nonneg d]
  have w0 : ∀ L, 0 ≤ L → L < n → 0 < rowW n d L := fun L h h' => by
    unfold rowW
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have w0' : ∀ L, 0 ≤ L → L ≤ n → 0 ≤ rowW n d L := fun L h h' => by
    unfold rowW
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  refine gap_of_tail hS hg0 (ε := d ^ 2) (by positivity) ?_
    (fun c => rowW n d c * rowP0 S a₂ a₃ (c - 1) / (rowQ0 S a₄ a₅ (c - 1) + rowW n d c)) (fun b => rowW n d (b + 1))
    (fun c => rowW n d c * rowP1 S a₂ a₃ (c - 1) / (rowQ1 S a₄ a₅ (c - 1) + rowW n d c)) (fun b => rowW n d (b + 1))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← hρ]; nlinarith
  · intro B hB
    left
    obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
    have b6 := cA _ hB
    push_cast at b1 b2 b3 b4 b5 b6
    rw [← hn'] at b3; rw [← hN', ← hs] at b5; rw [← hs] at b4
    have hw := w0 ((B : ℝ) / 2 + 1) (by linarith) (by linarith)
    have hQ : 0 ≤ rowQ0 S a₄ a₅ (B / 2) := by
      unfold rowQ0
      rw [nSq_eq, ← hs, ← hN']
      refine mul_nonneg (tE0_nonneg hs1 (by linarith)) (tP_nonneg (b4.trans (le_of_eq (by ring))) (by linarith) (by linarith))
    refine ⟨?_, by linarith, le_of_eq ?_⟩
    · have : (0 : ℝ) ≤ B := by linarith
      exact_mod_cast this
    · simp only [add_sub_cancel_right]
      exact div_mul_cancel₀ _ (by linarith)
  · intro B hB _
    obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
    rw [← hn'] at b3; rw [← hN', ← hs] at b5; rw [← hs] at b4
    refine add_nonneg ?_ (w0' _ (by linarith) b3)
    unfold rowQ0
    rw [nSq_eq, ← hs, ← hN']
    refine mul_nonneg (tE0_nonneg hs1 (by linarith)) (tP_nonneg (b4.trans ?_) (by linarith) (by linarith))
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · intro B hB
    left
    intro x hx0 hx3 hx2
    obtain ⟨b1, b2, b3, b4, b5⟩ := colX_facts hS hB
    have b6 := cX _ hB
    push_cast at b1 b2 b3 b4 b5 b6
    rw [← hn'] at b3; rw [← hN', ← hs] at b5; rw [← hs] at b4
    have hw := w0 ((B : ℝ) / 2 + 1) (by linarith) (by linarith)
    have hQ : 0 ≤ rowQ1 S a₄ a₅ (B / 2) := by
      unfold rowQ1
      rw [nSq_eq, ← hs, ← hN']
      refine mul_nonneg (tE1_nonneg (by linarith)) (tP_nonneg (b4.trans (le_of_eq (by ring))) (by linarith) (by linarith))
    have hP : 0 ≤ rowP1 S a₂ a₃ (B / 2) := by
      unfold rowP1
      rw [nSq_eq, ← hs, ← hn']
      refine mul_nonneg (tR1_nonneg hs1 (by linarith)) (tP_nonneg (b2.trans (le_of_eq (by ring))) (by linarith) (by linarith))
    have hxQ : x ≤ rowQ1 S a₄ a₅ (B / 2) := by
      rcases le_or_gt 3 B with h | h
      · exact (hx3 h).le
      · rw [hx2 (by omega)]; exact hQ
    refine ⟨by linarith, ?_⟩
    simp only [add_sub_cancel_right]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hw.le hP)
  · intro B hB _
    obtain ⟨b1, b2, b3, b4, b5⟩ := colX_facts hS hB
    rw [← hn'] at b3; rw [← hN', ← hs] at b5; rw [← hs] at b4
    refine add_nonneg ?_ (w0' _ (by linarith) b3)
    unfold rowQ1
    rw [nSq_eq, ← hs, ← hN']
    refine mul_nonneg (tE1_nonneg (by linarith)) (tP_nonneg (b4.trans ?_) (by linarith) (by linarith))
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · intro B hB
    apply hg1
    obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
    have b6 := cA _ hB
    obtain ⟨f1, f2, f3, f4⟩ := fA _ hB
    rw [← hn'] at b3; rw [← hN', ← hs] at b5; rw [← hs] at b4
    rw [← hρ]
    simp only [rowP0, rowQ0, nSq_eq, ← hs, ← hn', ← hN']
    generalize (B : ℝ) / 2 = c at *
    have hκ : 0 ≤ tK0 s (mSq a₄ a₅) c := by
      unfold tK0; exact mul_nonneg (by linarith) (tE0_nonneg hs1 (by linarith))
    obtain ⟨t, ht⟩ : ∃ t, t = n ^ 2 - N ^ 2 := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; nlinarith
    have ht1 : t ≤ 2 * n * (n - c) := by rw [ht]; nlinarith
    have hQ : ((n - c) * (n + c) - (t + 2 * (s - 1) * c + (s - 1) ^ 2)) * tK0 s (mSq a₄ a₅) c =
        tE0 s (c - 1) * tP (N ^ 2) (mSq a₄ a₅) (c - 1 + s) := by
      rw [ht]; unfold tK0 tP; ring
    have hP : (n - c) * (n + c) * tPi0 s (mSq a₂ a₃) c = tR0 s (c - 1) * tP (n ^ 2) (mSq a₂ a₃) (c - 1 + 1) := by
      unfold tPi0 tP; ring
    have key := first_gain (r := r) (d := d) (c := c) (κ := tK0 s (mSq a₄ a₅) c) (π := tPi0 s (mSq a₂ a₃) c) (t := t)
      (δ := t + 2 * (s - 1) * c + (s - 1) ^ 2) (by linarith) hd b6 (by rw [hrn]; exact b3) hκ f3 ht0
      (by rw [hrn]; exact ht1) f1 f2 (by nlinarith [sq_nonneg (s - 1)]) (by
        rw [hrn, hQ]
        exact mul_nonneg (tE0_nonneg hs1 (by linarith)) (tP_nonneg (b4.trans (le_of_eq (by ring))) (by linarith) (by linarith)))
    rw [hrn, hQ, hP] at key
    rw [← ht] at f4
    exact long_first hρ1 hn hr hd0 hd2 hdn hd1 b6 (by linarith) ht0 ht1 key f4
  · intro B hB
    refine hg2 _ _ (sq_nonneg d) ?_
    obtain ⟨b1, b2, b3, b4, b5⟩ := colX_facts hS hB
    have b6 := cX _ hB
    obtain ⟨f1, f2, f3, f4⟩ := fX _ hB
    rw [← hn'] at b3; rw [← hN', ← hs] at b5; rw [← hs] at b4
    simp only [rowP1, rowQ1, nSq_eq, ← hs, ← hn', ← hN']
    generalize (B : ℝ) / 2 = c at *
    have hκ : 0 ≤ tK1 s (mSq a₄ a₅) c := by
      unfold tK1; exact mul_nonneg (by linarith) (tE1_nonneg (by linarith))
    have hP : (n - c) * (n + c) * tPi1 s (mSq a₂ a₃) c = tR1 s (c - 1) * tP (n ^ 2) (mSq a₂ a₃) (c - 1 + 1) := by
      unfold tPi1 tP; ring
    have hQ : tE1 s (c - 1) * tP (N ^ 2) (mSq a₄ a₅) (c - 1 + (s - 2)) =
        (N ^ 2 - (c + s - 3) ^ 2) * tK1 s (mSq a₄ a₅) c := by unfold tK1 tP; ring
    have hNn : N ^ 2 - (c + s - 3) ^ 2 ≤ (n - c) * (n + c) + 2 * c - 1 := by
      have h1 : N ^ 2 ≤ (n - (2 - s)) ^ 2 := pow_le_pow_left₀ (by linarith) hN 2
      have h2 : 0 ≤ (2 - s) * (n - c + 1) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hN2 : 0 ≤ N ^ 2 - (c + s - 3) ^ 2 := by
      have := pow_le_pow_left₀ (show 0 ≤ c + s - 3 by linarith) (show c + s - 3 ≤ N by linarith) 2
      linarith
    have key := second_gain (r := r) (d := d) (c := c) (κ := tK1 s (mSq a₄ a₅) c) (π := tPi1 s (mSq a₂ a₃) c)
      (q := (N ^ 2 - (c + s - 3) ^ 2) * tK1 s (mSq a₄ a₅) c) (by linarith) hd b6 (by rw [hrn]; exact b3) hκ f4 f1 f2 f3
      (mul_nonneg hN2 hκ) (by rw [hrn]; exact mul_le_mul_of_nonneg_right hNn hκ)
    rw [hrn, hP, ← hQ] at key
    have := mul_le_mul_of_nonneg_left key (sq_nonneg d)
    nlinarith

end VolumeGap
