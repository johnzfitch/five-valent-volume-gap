/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 2: the size of the vertical argument `Z_j` for
the binomial weight, `p_j(s) ≍ η_C + |j - a|` ("The Sharp Slope", (8.2)), by two linear barriers.
-/
import SharpSlope.Extension

namespace LowerDegrees

open Finset ThreeSpin SharpSlope

/-- The auxiliary sequence `h_j` stays below `V - W`. -/
theorem first_h {α S C : ℝ} (h0 : 0 < α) (hS : α < S) (hC : S ≤ C) {n : ℕ} {h T : ℕ → ℝ} (hz : h 0 = 0)
    (hT0 : ∀ j ≤ n, 0 ≤ T j) (hT : ∀ j ≤ n, T j ≤ barV α S)
    (hh : ∀ j < n, h (j + 1) = fmap S C (h j) (T (j + 1))) :
    ∀ j ≤ n, 0 ≤ h j ∧ h j ≤ barV α S - barV α C := by
  have v1 := barV_eq h0.le hS.le
  have w1 := barV_eq h0.le (hS.le.trans hC)
  have vw := barV_anti h0.le hS.le hC
  have v2 := barV_le_half (α := α) (c := S)
  have w2 := barV_le_half (α := α) (c := C)
  have w0 := barV_nonneg h0.le (hS.le.trans hC)
  have v0 := barV_nonneg h0.le hS.le
  intro j
  induction j with
  | zero => intro _; rw [hz]; exact ⟨le_rfl, by linarith⟩
  | succ j ih =>
    intro hj
    obtain ⟨i0, i1⟩ := ih (by omega)
    have t0 := hT0 _ hj
    have t1 := hT _ hj
    rw [hh j (by omega)]
    refine ⟨fmap_nonneg t0 (by linarith) (by linarith), ?_⟩
    refine (fmap_mono t0 t1 (by linarith) i1 (by linarith) (by linarith)).trans (le_of_eq ?_)
    unfold fmap
    rw [div_eq_iff (by linarith)]
    linear_combination w1 - v1

/-- The upper barrier. -/
theorem first_upper {α S C e : ℝ} (h0 : 0 < α) (hS : α < S) (hC : S ≤ C) (hC1 : α + 1 ≤ C) (he : 0 < e)
    (hee : e ^ 2 = C ^ 2 - α ^ 2) {n : ℕ} (hn : (n : ℝ) ≤ α) {G h : ℕ → ℝ} (hz : G 0 = 0)
    (hG0 : ∀ j ≤ n, 0 ≤ G j) (hh : ∀ j ≤ n, 0 ≤ h j) (hX : ∀ j ≤ n, 0 ≤ (j : ℝ) - h j)
    (hG : ∀ j < n, G (j + 1) = fmap α (C + 1) (G j) ((j + 1 : ℕ) - h (j + 1))) :
    ∀ j ≤ n, G j ≤ j - S / 2 + |(j : ℝ) - α / 2| + e := by
  have eC : C - α ≤ e := by nlinarith only [hee, h0, hC1, he]
  intro j
  induction j with
  | zero =>
    intro _
    rw [hz, Nat.cast_zero, zero_sub, zero_sub, abs_neg, abs_of_pos (by linarith)]
    linarith
  | succ j ih =>
    intro hj
    have i1 := ih (by omega)
    have g0 := hG0 j (by omega)
    have jn : ((j + 1 : ℕ) : ℝ) ≤ α := le_trans (by exact_mod_cast hj) hn
    rw [hG j (by omega)]
    have hab : |(j : ℝ) - α / 2| ≤ |((j + 1 : ℕ) : ℝ) - α / 2| + 1 := by
      push_cast
      have := abs_sub_abs_le_abs_sub ((j : ℝ) - α / 2) ((j : ℝ) + 1 - α / 2)
      rw [show (j : ℝ) - α / 2 - (j + 1 - α / 2) = -1 by ring, abs_neg, abs_one] at this
      linarith
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((j + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hjx : (j : ℝ) = x - 1 := by rw [hx]; push_cast; ring
    rw [← hx] at hab jn ⊢
    obtain ⟨v, hv⟩ : ∃ v, v = |x - α / 2| := ⟨_, rfl⟩
    have v0 : 0 ≤ v := hv ▸ abs_nonneg _
    have v2 : v ^ 2 = (x - α / 2) ^ 2 := by rw [hv, sq_abs]
    rw [← hv] at hab ⊢
    have x0 := hX _ hj
    have x1 := hh _ hj
    rw [← hx] at x0
    have hq : G j ≤ x - S / 2 + v + e := by linarith
    refine (fmap_mono x0 (by linarith : x - h (j + 1) ≤ x) jn hq (by linarith) (by linarith)).trans ?_
    unfold fmap
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [v2, v0, hee, he, hC, hC1, h0, hS, mul_nonneg v0 he.le, eC, mul_nonneg (sub_nonneg.2 hC) v0,
      mul_nonneg (sub_nonneg.2 hC) he.le, sq_nonneg (C - S)]

/-- The lower barrier on the right half. -/
theorem first_lower {α S C e : ℝ} (h0 : 0 < α) (hS : α < S) (hC : S ≤ C) (hC1 : α + 1 ≤ C) (he : 0 < e)
    (hee : e ^ 2 = C ^ 2 - α ^ 2) {n : ℕ} (hn : (n : ℝ) ≤ α) {G h : ℕ → ℝ} (hz : G 0 = 0)
    (hG0 : ∀ j ≤ n, 0 ≤ G j) (hG1 : ∀ j ≤ n, (j : ℝ) - S / 2 ≤ G j)
    (hh : ∀ j ≤ n, 0 ≤ h j) (hh1 : ∀ j ≤ n, h j ≤ e / 2)
    (hG : ∀ j < n, G (j + 1) = fmap α (C + 1) (G j) ((j + 1 : ℕ) - h (j + 1))) :
    ∀ j ≤ n, (j : ℝ) - S / 2 + ((j : ℝ) - α / 2) / 2 - 3 * e ≤ G j := by
  have eC : C - α ≤ e := by nlinarith only [hee, h0, hC1, he]
  intro j
  induction j with
  | zero =>
    intro _
    rw [hz, Nat.cast_zero]
    linarith
  | succ j ih =>
    intro hj
    have i1 := ih (by omega)
    have g0 := hG0 j (by omega)
    have g1 := hG1 _ hj
    have jn : ((j + 1 : ℕ) : ℝ) ≤ α := le_trans (by exact_mod_cast hj) hn
    rcases le_or_gt (((j + 1 : ℕ) : ℝ) - α / 2) (6 * e) with hu | hu
    · linarith
    rw [hG j (by omega)]
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((j + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hjx : (j : ℝ) = x - 1 := by rw [hx]; push_cast; ring
    have x1 := hh _ hj
    have x2 := hh1 _ hj
    rw [← hx] at jn hu ⊢
    rw [hjx] at i1
    have hS2 : x - S / 2 + (x - α / 2) / 2 - 3 * e ≥ 0 ∨ x - S / 2 + (x - α / 2) / 2 - 3 * e < 0 :=
      le_or_gt _ _
    rcases hS2 with hp | hp
    swap
    · refine hp.le.trans (fmap_nonneg (by linarith) (by linarith) (by linarith))
    refine le_trans ?_ (fmap_mono (d := α) (e := C + 1) (q := x - 1 - S / 2 + (x - 1 - α / 2) / 2 - 3 * e)
      (X := x - e / 2) (by linarith) (by linarith : x - e / 2 ≤ x - h (j + 1)) (by linarith) i1
      (by linarith) (by linarith))
    unfold fmap
    obtain ⟨u, hu'⟩ : ∃ u, u = x - α / 2 := ⟨_, rfl⟩
    obtain rfl : x = u + α / 2 := by linarith
    have hd : C - S ≤ e := by linarith
    have hd0 : 0 ≤ C - S := by linarith
    rw [le_div_iff₀ (by linarith)]
    have h6 : 6 * e < u := by linarith
    have k1 : ((C - S) / 2 + u / 2 - 5 / 2 * e) ^ 2 ≤ (u / 2 - 2 * e) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have k2 : 6 * e * e ≤ u * e := mul_le_mul_of_nonneg_right h6.le he.le
    have k3 : C ≤ e ^ 2 := by nlinarith only [hee, h0, hC1]
    nlinarith only [k1, k2, k3, hee, sq_nonneg u, mul_pos he he, hS, hC, hd, he, h6]

/-- **(8.2) of "The Sharp Slope"** in doubled labels: `p_j(s) ≍ η_C + |j - a|`. -/
theorem first_vertical {a b m k : ℕ} (hab : a + 2 ≤ b) (hkm : k ≤ m) {j : ℕ} (hj : j ≤ a + 1) :
    2 * (rat (nodes a) (restWeight b m a k) (b + 2 * k) j : ℝ) - (b + 2 * k) ≤
        |2 * (j : ℝ) - (a + 1)| + 2 * √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) ∧
      |2 * (j : ℝ) - (a + 1)| ≤
        2 * (2 * (rat (nodes a) (restWeight b m a k) (b + 2 * k) j : ℝ) - (b + 2 * k)) +
          12 * √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := by positivity
  have hk : (0 : ℝ) ≤ k := by positivity
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have hle : ∀ i j, rat (nodes a) (restWeight b (k + i) a k) (b + 2 * k) j ≤ b + 2 * k := fun i j =>
    (div_le_iff₀ (nu_pos hab _ k j)).2 ((evenW_restWeight (by omega) _ k).eval_le j
      (nu_pos hab _ k _).le)
  have er : ∀ i, ∀ j ≤ a + 1, (rat (nodes a) (restWeight b (k + i) a k) (b + 2 * k) j : ℝ) =
      b + 2 * k - j + gSeq a b k (k + i) j := fun i j hj => by
    rw [rat_nu hab (Nat.le_add_right k i) hj]; push_cast; ring
  have glow : ∀ i, ∀ j ≤ a + 1, (j : ℝ) - barV ((a : ℝ) + 1) (b + 2 * k) ≤ gSeq a b k (k + i) j := by
    intro i j hj
    have := ((vertical_rat (m := k + i) (k := k) hab (by omega)).1 j hj).1
    rw [er i j hj] at this
    unfold barV; linarith
  have gT : ∀ i, ∀ j ≤ a + 1, 0 ≤ (j : ℝ) - gSeq a b k (k + i) j := by
    intro i j hj
    have : (rat (nodes a) (restWeight b (k + i) a k) (b + 2 * k) j : ℝ) ≤ b + 2 * k := by
      exact_mod_cast hle i j
    rw [er i j hj] at this; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = b + 2 * k := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = b + 2 * ((k + i : ℕ) : ℝ) := ⟨_, rfl⟩
  have hSC : S ≤ C := by rw [hS, hC]; linarith
  have hα : (0 : ℝ) < a + 1 := by linarith
  have hαS : (a : ℝ) + 1 < S := by linarith
  have hsub : 0 < C ^ 2 - ((a : ℝ) + 1) ^ 2 := by nlinarith only [hSC, hαS, hα]
  have he : 0 < √(C ^ 2 - ((a : ℝ) + 1) ^ 2) := Real.sqrt_pos.2 hsub
  have hee := Real.sq_sqrt hsub.le
  have H : ∀ j ≤ a + 1, 0 ≤ (hSeq a b k i j : ℝ) ∧
      (hSeq a b k i j : ℝ) ≤ √(C ^ 2 - ((a : ℝ) + 1) ^ 2) / 2 := by
    cases i with
    | zero => intro j _; simp only [hSeq, Rat.cast_zero]; exact ⟨le_rfl, by positivity⟩
    | succ i =>
      intro j hj
      have := first_h (h := fun j => (hSeq a b k (i + 1) j : ℝ)) (n := a + 1)
        (T := fun j => (j : ℝ) - gSeq a b k (k + i) j) hα hαS hSC
        (by simp [hSeq, kap_zero]) (gT i) (fun j hj => by rw [hS]; linarith [glow i j hj])
        (fun j hj => by
          have := congrArg (Rat.cast (K := ℝ)) (hSeq_succ (k := k) hab i hj)
          unfold fmap; rw [hS, hC]; push_cast at this ⊢; exact this) j hj
      refine ⟨this.1, this.2.trans ?_⟩
      unfold barV
      linarith [Real.sqrt_nonneg (S ^ 2 - ((a : ℝ) + 1) ^ 2)]
  have X : ∀ j ≤ a + 1, 0 ≤ (j : ℝ) - hSeq a b k i j := by
    intro j hj
    have e := rat_rho (k := k) hab i hj
    have p1 : rat (nodes (a + 1)) (restWeight (b - 1) (k + i) (a + 1) k) (a + 1) j ≤ a + 1 :=
      (div_le_iff₀ (rho_pos hab _ hj)).2 ((evenW_restWeight (by omega) _ k).eval_le j
        (rho_nonneg hab _ (by omega)))
    have q0 : 0 ≤ (j : ℚ) - hSeq a b k i j := by linarith
    exact_mod_cast q0
  have rc : ∀ j < a + 1, (gSeq a b k (k + i) (j + 1) : ℝ) = fmap ((a : ℝ) + 1) (C + 1)
      (gSeq a b k (k + i) j) ((j + 1 : ℕ) - hSeq a b k i (j + 1)) := by
    intro j hj
    have := congrArg (Rat.cast (K := ℝ)) (gSeq_succ (k := k) hab i hj)
    unfold fmap; rw [hC]; push_cast at this ⊢; exact this
  have gz : (gSeq a b k (k + i) 0 : ℝ) = 0 := by simp only [gSeq, kap_zero, Rat.cast_zero]
  have hC1 : (a : ℝ) + 1 + 1 ≤ C := by linarith
  have G0 : ∀ j ≤ a + 1, 0 ≤ (gSeq a b k (k + i) j : ℝ) := by
    intro j
    induction j with
    | zero => intro _; rw [gz]
    | succ j ih =>
      intro hj
      have g := ih (by omega)
      rw [rc j (by omega)]
      have h1 := (H _ hj).1
      have h3 : ((j + 1 : ℕ) : ℝ) ≤ a + 1 := by exact_mod_cast hj
      exact fmap_nonneg (X _ hj) (by linarith) (by linarith)
  have U := first_upper (h := fun j => (hSeq a b k i j : ℝ)) hα hαS hSC hC1 he hee (n := a + 1)
    (by push_cast; exact le_rfl) gz G0 (fun j hj => (H j hj).1) X rc j hj
  have L := first_lower (h := fun j => (hSeq a b k i j : ℝ)) hα hαS hSC hC1 he hee (n := a + 1)
    (by push_cast; exact le_rfl) gz G0
    (fun j hj => by
      have := glow i j hj
      have := barV_le_half (α := (a : ℝ) + 1) (c := b + 2 * k)
      rw [hS]; linarith)
    (fun j hj => (H j hj).1) (fun j hj => (H j hj).2) rc j hj
  have g0 := G0 j hj
  rw [er i j hj, ← hS, ← hC]
  have e2 : |2 * (j : ℝ) - (a + 1)| = 2 * |(j : ℝ) - (a + 1) / 2| := by
    rw [← abs_of_pos (two_pos : (0 : ℝ) < 2), ← abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    congr 1; ring
  constructor
  · rw [e2]; linarith
  · rcases abs_cases (2 * (j : ℝ) - (a + 1)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end LowerDegrees
