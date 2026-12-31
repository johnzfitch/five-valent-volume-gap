/-
The profile (8.3): the vertical quantities `p_j(s) = 2 R_j(s) - s` are comparable with
`√(η_C² + (j - a)²)`. The scalar recursions of `ExtBarrier` are compared with the recursion of the
binomial weight. All lengths are doubled.
-/
import SharpSlope.ExtVertical

namespace SharpSlope

/-- `D_j^* = √(η_C² + (j - a)²)`, doubled. -/
noncomputable def profD (C α x : ℝ) : ℝ := √(C ^ 2 - α ^ 2 + (2 * x - α) ^ 2)

theorem profD_sq {C α : ℝ} (h0 : 0 ≤ α) (h : α ≤ C) (x : ℝ) :
    profD C α x ^ 2 = C ^ 2 - α ^ 2 + (2 * x - α) ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg (2 * x - α)])

theorem profD_nonneg (C α x : ℝ) : 0 ≤ profD C α x := Real.sqrt_nonneg _

/-- `D^*` changes by at most twice the change of the index. -/
theorem profD_lip {C α : ℝ} (h0 : 0 ≤ α) (h : α ≤ C) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    profD C α (x + t) ≤ profD C α x + 2 * t ∧ profD C α x ≤ profD C α (x + t) + 2 * t := by
  have a := profD_sq h0 h x
  have b := profD_sq h0 h (x + t)
  have a0 := profD_nonneg C α x
  have b0 := profD_nonneg C α (x + t)
  have a1 : |2 * x - α| ≤ profD C α x := by
    refine abs_le_of_sq_le_sq ?_ a0
    rw [a]; nlinarith
  have b1 : |2 * (x + t) - α| ≤ profD C α (x + t) := by
    refine abs_le_of_sq_le_sq ?_ b0
    rw [b]; nlinarith
  have a2 := abs_le.1 a1
  have b2 := abs_le.1 b1
  constructor
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
    rw [b]
    nlinarith [mul_le_mul_of_nonneg_left a2.2 ht]
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
    rw [a]
    nlinarith [mul_le_mul_of_nonneg_left b2.1 ht]

/-- The recursion of the binomial weight at `C`. -/
noncomputable def binG (C α : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => fmap α (C + 1) (binG C α j) (j + 1 : ℕ)

theorem binG_nonneg {C α : ℝ} {n : ℕ} (hn : (n : ℝ) = α) (hC : α + 3 ≤ C) :
    ∀ j ≤ n, 0 ≤ binG C α j := by
  intro j
  induction j with
  | zero => intro _; exact le_rfl
  | succ j ih =>
    intro hj
    have a := ih (by omega)
    have h : ((j + 1 : ℕ) : ℝ) ≤ α := by rw [← hn]; exact_mod_cast hj
    exact fmap_nonneg (Nat.cast_nonneg _) (by linarith) (by linarith)

/-- `p_j(C) = (C p_{j-1} + (D_j^*)²)/(C + p_{j-1})` and `D^*/2 ≤ p(C) ≤ 4 D^*`. -/
theorem binG_bounds {C α : ℝ} {n : ℕ} (hn : (n : ℝ) = α) (hα : 1 ≤ α) (hC : α + 3 ≤ C) :
    ∀ j ≤ n, profD C α j / 2 ≤ C - 2 * j + 2 * binG C α j ∧
      C - 2 * j + 2 * binG C α j ≤ 4 * profD C α j := by
  intro j
  induction j with
  | zero =>
    intro _
    have : profD C α (0 : ℕ) = C := by
      unfold profD
      rw [show C ^ 2 - α ^ 2 + (2 * ((0 : ℕ) : ℝ) - α) ^ 2 = C ^ 2 by push_cast; ring,
        Real.sqrt_sq (by linarith)]
    rw [this]; simp only [binG]; push_cast
    constructor <;> linarith
  | succ j ih =>
    intro hj
    obtain ⟨p1, p2⟩ := ih (by omega)
    have g0 := binG_nonneg hn hC j (by omega)
    have h : ((j + 1 : ℕ) : ℝ) ≤ α := by rw [← hn]; exact_mod_cast hj
    have hl := profD_lip (C := C) (by linarith : 0 ≤ α) (by linarith) (j : ℝ) (t := 1) zero_le_one
    have hs := profD_sq (C := C) (by linarith : 0 ≤ α) (by linarith) ((j + 1 : ℕ) : ℝ)
    have hs' := profD_sq (C := C) (by linarith : 0 ≤ α) (by linarith) (j : ℝ)
    have d0 := profD_nonneg C α j
    have d1 := profD_nonneg C α ((j + 1 : ℕ) : ℝ)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    simp only [binG]
    push_cast at *
    set P := C - 2 * j + 2 * binG C α j with hP
    set d := profD C α j
    set D := profD C α (j + 1)
    have hCP : 0 < C + P := by linarith
    have e : C - 2 * ((j : ℝ) + 1) + 2 * fmap α (C + 1) (binG C α j) (j + 1) =
        (C * P + D ^ 2) / (C + P) := by
      have e1 : binG C α j = (P - C + 2 * j) / 2 := by rw [hP]; ring
      unfold fmap
      rw [e1, show C + 1 + (P - C + 2 * j) / 2 - (j + 1) = (C + P) / 2 by ring, hs]
      field_simp; ring
    rw [e]
    have hC2 : 3 * C ≤ C ^ 2 - α ^ 2 := by
      have := mul_nonneg (by linarith : 0 ≤ C - α - 3) (by linarith : 0 ≤ C + α)
      linarith
    have hD2 : 3 * C ≤ D ^ 2 := by rw [hs]; linarith [sq_nonneg (2 * ((j : ℝ) + 1) - α)]
    have hd2 : 3 * C ≤ d ^ 2 := by rw [hs']; linarith [sq_nonneg (2 * (j : ℝ) - α)]
    have hDC : D ≤ C := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
      rw [hs]
      have := mul_nonneg (by linarith : 0 ≤ (j : ℝ) + 1) (sub_nonneg.2 h)
      linarith
    have hd3 : 2 ≤ d := le_of_pow_le_pow_left₀ two_ne_zero d0 (by linarith)
    have hD3 : 2 ≤ D := le_of_pow_le_pow_left₀ two_ne_zero d1 (by linarith)
    have hD4 : 2 * D ≤ D ^ 2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hD3 d1
    have hC0 : 0 ≤ C := by linarith
    have hP0 : 0 ≤ P := by linarith
    clear_value P d D
    clear e hs hs' g0 h hj hj0 hP ih hn hα hC hd2 d0
    constructor
    · rw [le_div_iff₀ hCP]
      have hPC : 0 ≤ C - D / 2 := by linarith
      have h1 := mul_le_mul_of_nonneg_left p1 hPC
      have h2 := mul_le_mul_of_nonneg_left hl.1 d1
      have h3 := mul_le_mul_of_nonneg_left hl.1 hC0
      have h4 := mul_le_mul_of_nonneg_left hl.2 d1
      linarith
    · rw [div_le_iff₀ hCP]
      have hdD : D ≤ 2 * d := by linarith
      have h2 := mul_le_mul_of_nonneg_left hdD d1
      rcases le_total (4 * D) C with h4 | h4
      · have h1 := mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ C - 4 * D)
        have h3 := mul_le_mul_of_nonneg_left hl.2 hC0
        linarith
      · have h1 := mul_nonneg (by linarith : 0 ≤ 4 * D - C) hP0
        have h3 := mul_le_mul_of_nonneg_left h4 d1
        have h5 := mul_nonneg d1 hC0
        have h6 := mul_le_mul_of_nonneg_left hDC d1
        linarith

/-- The comparison of the recursion with feedback with the binomial one. -/
theorem feedback_bounds {C α : ℝ} {n L : ℕ} (hn : (n : ℝ) = α) (hC : α + 3 ≤ C) {G H : ℕ → ℝ}
    (hGz : G 0 = 0)
    (hG : ∀ j < n, G (j + 1) = fmap α (C + 1) (G j) ((j + 1 : ℕ) - H (j + 1)))
    (hX : ∀ j ≤ n, 0 ≤ (j : ℝ) - H j ∧ (j : ℝ) - H j ≤ α)
    (h0 : ∀ j ≤ n, 0 ≤ H j) (hL : ∀ j ≤ n, H j ≤ L) :
    (∀ j ≤ n, 0 ≤ G j) ∧ (∀ j ≤ n, G j ≤ binG C α j) ∧ ∀ j, j + L ≤ n → binG C α j ≤ G (j + L) := by
  have hj' : ∀ j ≤ n, ((j : ℕ) : ℝ) ≤ α := fun j hj => by rw [← hn]; exact_mod_cast hj
  have p : ∀ j ≤ n, 0 ≤ G j := by
    intro j
    induction j with
    | zero => intro _; rw [hGz]
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      obtain ⟨x0, x1⟩ := hX (j + 1) hj
      rw [hG j (by omega)]
      exact fmap_nonneg x0 (by linarith) (by linarith)
  refine ⟨p, fun j => ?_, fun j => ?_⟩
  · induction j with
    | zero => intro _; rw [hGz]; exact le_rfl
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have a0 := p j (by omega)
      have b0 := binG_nonneg hn hC j (by omega)
      have := hj' _ hj
      rw [hG j (by omega)]
      exact fmap_mono (hX _ hj).1 (by linarith [h0 _ hj]) this a (by linarith) (by linarith)
  · induction j with
    | zero => intro hj; exact p _ hj
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b0 := binG_nonneg hn hC j (by omega)
      have hj2 : j + L + 1 ≤ n := by omega
      have e : j + 1 + L = j + L + 1 := by ring
      rw [e, hG (j + L) (by omega)]
      have := hL _ hj2
      have := (hX _ hj2).2
      refine fmap_mono (Nat.cast_nonneg _) ?_ this a (by linarith) (by linarith)
      push_cast at *; linarith

/-- The upper bound `2 h_j ≤ η_C - (C - s) - …` of the feedback, from the barrier for `g`. -/
theorem feedback_small {α S c : ℝ} {n : ℕ} (h0 : 0 < α) (hαS : α < S) (hc : S ≤ c) {G H : ℕ → ℝ}
    (hHz : H 0 = 0) (hH : ∀ j < n, H (j + 1) = fmap S c (H j) ((j + 1 : ℕ) - G (j + 1)))
    (hT : ∀ j ≤ n, 0 ≤ (j : ℝ) - G j) (hG : ∀ j ≤ n, (j : ℝ) - G j ≤ barV α S) :
    ∀ j ≤ n, 0 ≤ H j ∧ H j ≤ barV α S - barV α c := by
  have hw := barV_eq h0.le (hαS.le.trans hc)
  have hw0 := barV_nonneg h0.le (hαS.le.trans hc)
  have hw2 := barV_le_half (α := α) (c := c)
  have hv := barV_eq h0.le hαS.le
  have hv2 := barV_le_half (α := α) (c := S)
  have hvw := barV_anti h0.le hαS.le hc
  set V := barV α S
  set w := barV α c
  intro j
  induction j with
  | zero => intro _; rw [hHz]; constructor <;> linarith
  | succ j ih =>
    intro hj
    obtain ⟨a0, a⟩ := ih (by omega)
    have t0 := hT (j + 1) hj
    have t1 := hG (j + 1) hj
    rw [hH j (by omega)]
    refine ⟨fmap_nonneg t0 (by linarith) (by linarith), ?_⟩
    refine (fmap_mono (q' := V - w) (X' := V) t0 (by linarith) (by linarith) a (by linarith)
      (by linarith)).trans ?_
    unfold fmap
    rw [show c + (V - w) - V = c - w by ring, div_le_iff₀ (by linarith)]
    nlinarith

end SharpSlope
