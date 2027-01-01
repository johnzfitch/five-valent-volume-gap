/-
"Two Reflections at Fixed Common Spin", the quasi-mode: the grid matrix on a vector in the coordinates diagonal and row.
-/
import TwoReflections.ModeLink

namespace TwoReflections.Mode

open Set Real VolumeGap

/-- The row `(b + c + 1) / 2` of the site `(2b, 2c)`. -/
noncomputable def row (p : ℤ × ℤ) : ℝ := ((p.1 : ℝ) + p.2) / 4 + 1 / 2

/-- The diagonal `S / 2 + b - c`. -/
def dia (S : ℕ) (p : ℤ × ℤ) : ℕ := ((S + p.1 - p.2) / 2).toNat

/-- The real gauge factor at the row `N` and the diagonal `n`. -/
noncomputable def wt (S n : ℕ) (N : ℝ) : ℝ := (√N)⁻¹ * (√(S.choose n))⁻¹

/-- The vector with the amplitudes `f (n + 1) N` on the diagonal `n` and the row `N`. -/
noncomputable def vec (S : ℕ) (f : ℕ → ℝ → ℂ) (p : ℤ × ℤ) : ℂ :=
  Complex.I ^ ((p.1 + p.2 - S) / 2) * (wt S (dia S p) (row p) : ℂ) * f (dia S p + 1) (row p)

/-- `(M₁² - L²)^{1/2}`. -/
noncomputable def sd (M₁ L : ℝ) : ℝ := √(M₁ ^ 2 - L ^ 2)

section

variable {S x y z w : ℕ}

/-- The grid matrix on a complex function. -/
lemma sum_grid (W : ℤ × ℤ → ℂ) (p : gridSite S x y z w) : ∑ q : gridSite S x y z w, (gridMatrix 2 2 S x y z w p q : ℂ) * W q =
    ((2 * gridX S x y (p.1.1 + 2, p.1.2) : ℝ) : ℂ) * W (p.1.1 + 2, p.1.2) + ((2 * gridX S x y p.1 : ℝ) : ℂ) * W (p.1.1 - 2, p.1.2) +
      ((2 * gridD S z w (p.1.1, p.1.2 + 2) : ℝ) : ℂ) * W (p.1.1, p.1.2 + 2) + ((2 * gridD S z w p.1 : ℝ) : ℂ) * W (p.1.1, p.1.2 - 2) := by
  have key : ∀ v : ℤ × ℤ → ℝ, ∑ q : gridSite S x y z w, gridMatrix 2 2 S x y z w p q * v q = gridOp 2 2 S x y z w v p.1 := fun v => by
    rw [gridOp, ← sum_linkKernel_mul (fun _ hq => gridEntry_closed p.2 hq)]
    exact Finset.sum_coe_sort (gridSite S x y z w) fun r => linkKernel (fun p => |2| * gridX S x y p) (fun p => |2| * gridD S z w p) p.1 r * v r
  have h1 := key fun q => (W q).re
  have h2 := key fun q => (W q).im
  rw [gridOp_apply, abs_two] at h1 h2
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.add_re]
    exact h1
  · simp only [Complex.im_sum, Complex.im_ofReal_mul, Complex.add_im]
    exact h2

lemma coef_up {n : ℕ} (h : n < S) : √(((S : ℝ) - n) * (n + 1)) * (√(S.choose (n + 1)))⁻¹ = (n + 1) * (√(S.choose n))⁻¹ := by
  have h1 : ((S.choose (n + 1) : ℕ) : ℝ) * (n + 1) = S.choose n * (S - n) := by
    have := Nat.choose_succ_right_eq S n
    have h2 : ((S - n : ℕ) : ℝ) = S - n := Nat.cast_sub h.le
    rw [← h2]; exact_mod_cast this
  have h3 : (0 : ℝ) < S.choose n := by exact_mod_cast Nat.choose_pos h.le
  have h4 : (0 : ℝ) < S.choose (n + 1) := by exact_mod_cast Nat.choose_pos h
  have h5 : (0 : ℝ) < S - n := sub_pos.2 (by exact_mod_cast h)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity), ← sqrt_mul (by positivity)]
  rw [show ((S : ℝ) - n) * (n + 1) * S.choose n = (n + 1) ^ 2 * S.choose (n + 1) by linear_combination (-(n : ℝ) - 1) * h1,
    sqrt_mul (by positivity), sqrt_sq (by positivity)]

lemma coef_down {n : ℕ} (h0 : 0 < n) (h : n ≤ S) : √((n : ℝ) * (S - n + 1)) * (√(S.choose (n - 1)))⁻¹ = (S - n + 1) * (√(S.choose n))⁻¹ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : ((S.choose (k + 1) : ℕ) : ℝ) * (k + 1) = S.choose k * (S - k) := by
    have := Nat.choose_succ_right_eq S k
    have h2 : ((S - k : ℕ) : ℝ) = S - k := Nat.cast_sub (by omega)
    rw [← h2]; exact_mod_cast this
  have h3 : (0 : ℝ) < S.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have h4 : (0 : ℝ) < S.choose (k + 1) := by exact_mod_cast Nat.choose_pos h
  have h5 : (0 : ℝ) < S - k := sub_pos.2 (by exact_mod_cast h)
  rw [Nat.add_sub_cancel, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  rw [show (S : ℝ) - (k + 1) + 1 = S - k by ring, ← sqrt_mul (by positivity)]
  rw [show ((k : ℝ) + 1) * (S - k) * S.choose (k + 1) = (S - k) ^ 2 * S.choose k by linear_combination ((S : ℝ) - k) * h1,
    sqrt_mul (by positivity), sqrt_sq h5.le]

lemma row_fac {N N' : ℝ} (h : 0 < N) (h' : 0 < N') : 2 * √(N * N') * (√N')⁻¹ = 2 * N * (√N)⁻¹ := by
  rw [sqrt_mul h.le]
  have h1 := sq_sqrt h.le
  have h2 := sqrt_pos.2 h
  have h3 := sqrt_pos.2 h'
  field_simp
  linarith

/-- One link in the gauge: `c` is the factor of the diagonals. -/
lemma link_wt {x y : ℕ} {L u t N N' c c' : ℝ} (hL : L ^ 2 ≤ (((x : ℝ) + y) / 2 + 1) ^ 2) (hu : 0 < u) (hJ : (S : ℝ) / 2 ≤ u)
    (ht : 0 ≤ gridF (S / 2) t) (hN : (u + 1) / 2 * (u / 2) = N * N') (hN0 : 0 < N) (hN0' : 0 < N') {ch ch' : ℝ}
    (hc : √(gridF (S / 2) t) * ch' = c * ch) (hcc : c' = c) :
    2 * (√(pairLinkSq x y L) * √(gridF (S / 2) t * gridG (S / 2) u)) * ((√N')⁻¹ * ch') =
      (√N)⁻¹ * ch * (2 * N) * (c' * (sd (((x : ℝ) + y) / 2 + 1) L * om (((x : ℝ) - y) / 2) L (S / 2) u)) := by
  rw [link_eq hL hu hJ ht, hN, sd, hcc]
  have h1 := row_fac hN0 hN0'
  linear_combination (√(((((x : ℝ) + y) / 2 + 1)) ^ 2 - L ^ 2) * om (((x : ℝ) - y) / 2) L (S / 2) u) * (2 * √(N * N') * (√N')⁻¹) * hc +
    (√(((((x : ℝ) + y) / 2 + 1)) ^ 2 - L ^ 2) * om (((x : ℝ) - y) / 2) L (S / 2) u) * c * ch * h1

/-- The four corrected factors at a site and the sum of the four links, in units of `2 N`, without the gauge factor. -/
noncomputable def star (S x y z w : ℕ) (f : ℕ → ℝ → ℂ) (p : ℤ × ℤ) : ℂ :=
  ((dia S p : ℂ) + 1) * ((sd (((x : ℝ) + y) / 2 + 1) (p.1 / 2 + 1) * om (((x : ℝ) - y) / 2) (p.1 / 2 + 1) (S / 2) (2 * row p)) • f (dia S p + 2) (row p + 1 / 2) -
      (sd (((z : ℝ) + w) / 2 + 1) (p.2 / 2) * om (((z : ℝ) - w) / 2) (p.2 / 2) (S / 2) (2 * row p - 1)) • f (dia S p + 2) (row p - 1 / 2)) -
    ((S : ℂ) - dia S p + 1) * ((sd (((x : ℝ) + y) / 2 + 1) (p.1 / 2) * om (((x : ℝ) - y) / 2) (p.1 / 2) (S / 2) (2 * row p - 1)) • f (dia S p) (row p - 1 / 2) -
      (sd (((z : ℝ) + w) / 2 + 1) (p.2 / 2 + 1) * om (((z : ℝ) - w) / 2) (p.2 / 2 + 1) (S / 2) (2 * row p)) • f (dia S p) (row p + 1 / 2))

lemma site_facts (hS : 0 < S) {p : ℤ × ℤ} (hp : p ∈ gridSite S x y z w) : 2 * (dia S p : ℤ) = S + p.1 - p.2 ∧ dia S p ≤ S ∧ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    p.1 ≤ x + y ∧ p.2 ≤ z + w ∧ (S : ℤ) ≤ p.1 + p.2 ∧ 1 / 2 < row p := by
  rw [mem_gridSite] at hp
  have h1 : (1 : ℤ) ≤ p.1 + p.2 := by omega
  have h2 : (1 : ℝ) ≤ p.1 + p.2 := by exact_mod_cast h1
  refine ⟨?_, ?_, by omega, by omega, by omega, by omega, by omega, by unfold row; linarith⟩ <;> unfold dia <;> omega

/-- **The grid in the coordinates diagonal and row.** -/
theorem grid_vec (hS : 0 < S) {f : ℕ → ℝ → ℂ} (f0 : ∀ N, f 0 N = 0) (f1 : ∀ N, f (S + 2) N = 0) (p : gridSite S x y z w) :
    ∑ q : gridSite S x y z w, (gridMatrix 2 2 S x y z w p q : ℂ) * vec S f q =
      Complex.I ^ ((p.1.1 + p.1.2 - S) / 2) * (wt S (dia S p) (row p) : ℂ) * (2 * row p : ℝ) * Complex.I * star S x y z w f p := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨hd, hdS, p1, p2, p3, p4, p5, hr⟩ := site_facts hS hp
  have par := (mem_gridSite.1 hp).2.2.2.2.2
  rw [sum_grid (vec S f) ⟨p, hp⟩]
  dsimp only
  set n := dia S p with hn
  set N := row p with hN
  set κ := (p.1 + p.2 - S) / 2 with hκ
  have hdR : 2 * (n : ℝ) = S + p.1 - p.2 := by exact_mod_cast hd
  have p1' : (0 : ℝ) ≤ p.1 := by exact_mod_cast p1
  have p2' : (0 : ℝ) ≤ p.2 := by exact_mod_cast p2
  have p3' : (p.1 : ℝ) ≤ x + y := by exact_mod_cast p3
  have p4' : (p.2 : ℝ) ≤ z + w := by exact_mod_cast p4
  have p5' : (S : ℝ) ≤ p.1 + p.2 := by exact_mod_cast p5
  have hSR : (0 : ℝ) < S := by exact_mod_cast hS
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hdS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hN0 : 0 < N := by linarith
  have hNe : N = ((p.1 : ℝ) + p.2) / 4 + 1 / 2 := rfl
  have F1 : gridF (S / 2) (((p.1 : ℝ) - p.2) / 2 + 1 / 2) = (S - n) * (n + 1) := by
    unfold gridF; rw [show ((p.1 : ℝ) - p.2) / 2 = n - S / 2 by linarith]; ring
  have F2 : gridF (S / 2) (((p.1 : ℝ) - p.2) / 2 - 1 / 2) = n * (S - n + 1) := by
    unfold gridF; rw [show ((p.1 : ℝ) - p.2) / 2 = n - S / 2 by linarith]; ring
  have F1' : 0 ≤ gridF (S / 2) (((p.1 : ℝ) - p.2) / 2 + 1 / 2) := by rw [F1]; exact mul_nonneg (by linarith) (by linarith)
  have F2' : 0 ≤ gridF (S / 2) (((p.1 : ℝ) - p.2) / 2 - 1 / 2) := by rw [F2]; exact mul_nonneg hn0 (by linarith)
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hIi : Complex.I⁻¹ = -Complex.I := Complex.inv_I
  -- the links up in the diagonal
  have L1 : ((2 * gridX S x y (p.1 + 2, p.2) : ℝ) : ℂ) * vec S f (p.1 + 2, p.2) = Complex.I ^ κ * (wt S n N : ℂ) * (2 * N : ℝ) * Complex.I *
      (((n : ℂ) + 1) * ((sd (((x : ℝ) + y) / 2 + 1) (p.1 / 2 + 1) * om (((x : ℝ) - y) / 2) (p.1 / 2 + 1) (S / 2) (2 * N) : ℝ) * f (n + 2) (N + 1 / 2))) := by
    rcases hdS.lt_or_eq with h | h
    · have e1 : dia S (p.1 + 2, p.2) = n + 1 := by unfold dia; dsimp only; omega
      have e2 : (p.1 + 2 + p.2 - S) / 2 = κ + 1 := by omega
      have e3 : row (p.1 + 2, p.2) = N + 1 / 2 := by unfold row; rw [hNe]; push_cast; ring
      have key := link_wt (S := S) (x := x) (y := y) (L := p.1 / 2 + 1) (u := ((p.1 : ℝ) + p.2) / 2 + 1) (t := ((p.1 : ℝ) - p.2) / 2 + 1 / 2) (N := N)
        (N' := N + 1 / 2) (ch := (√(S.choose n))⁻¹) (ch' := (√(S.choose (n + 1)))⁻¹) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith) (by linarith) F1'
        (by rw [hNe]; ring) hN0 (by linarith) (by rw [F1]; exact coef_up h) rfl
      rw [show ((p.1 : ℝ) + p.2) / 2 + 1 = 2 * N by rw [hNe]; ring] at key
      rw [← show ((p.1 : ℝ) + p.2) / 2 + 1 = 2 * N by rw [hNe]; ring, ← gridX_right, show ((p.1 : ℝ) + p.2) / 2 + 1 = 2 * N by rw [hNe]; ring] at key
      have key' := congrArg (fun r : ℝ => (r : ℂ)) key
      unfold vec
      dsimp only
      rw [e1, e2, e3, zpow_add₀ hI, zpow_one]
      unfold wt
      push_cast at key' ⊢
      linear_combination (Complex.I ^ κ * Complex.I * f (n + 2) (N + 1 / 2)) * key'
    · have e0 : f (n + 2) (N + 1 / 2) = 0 := by rw [h]; exact f1 _
      have e1 : gridX S x y (p.1 + 2, p.2) = 0 := by
        rw [gridX_right, F1, h, sub_self, zero_mul, zero_mul, sqrt_zero, mul_zero]
      rw [e0, e1]; simp
  have L4 : ((2 * gridD S z w p : ℝ) : ℂ) * vec S f (p.1, p.2 - 2) = Complex.I ^ κ * (wt S n N : ℂ) * (2 * N : ℝ) * Complex.I *
      (-(((n : ℂ) + 1) * ((sd (((z : ℝ) + w) / 2 + 1) (p.2 / 2) * om (((z : ℝ) - w) / 2) (p.2 / 2) (S / 2) (2 * N - 1) : ℝ) * f (n + 2) (N - 1 / 2)))) := by
    rcases hdS.lt_or_eq with h | h
    · have e1 : dia S (p.1, p.2 - 2) = n + 1 := by unfold dia; dsimp only; omega
      have e2 : (p.1 + (p.2 - 2) - S) / 2 = κ + -1 := by omega
      have e3 : row (p.1, p.2 - 2) = N - 1 / 2 := by unfold row; rw [hNe]; push_cast; ring
      have key := link_wt (S := S) (x := z) (y := w) (L := p.2 / 2) (u := ((p.1 : ℝ) + p.2) / 2) (t := ((p.1 : ℝ) - p.2) / 2 + 1 / 2) (N := N)
        (N' := N - 1 / 2) (ch := (√(S.choose n))⁻¹) (ch' := (√(S.choose (n + 1)))⁻¹) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith) (by linarith) F1'
        (by rw [hNe]; ring) hN0 (by linarith) (by rw [F1]; exact coef_up h) rfl
      have key2 : 2 * gridD S z w p * ((√(N - 1 / 2))⁻¹ * (√(S.choose (n + 1)))⁻¹) = _ := key
      rw [show ((p.1 : ℝ) + p.2) / 2 = 2 * N - 1 by rw [hNe]; ring] at key2
      have key' := congrArg (fun r : ℝ => (r : ℂ)) key2
      unfold vec
      dsimp only
      rw [e1, e2, e3, zpow_add₀ hI, zpow_neg, zpow_one, hIi]
      unfold wt
      push_cast at key' ⊢
      linear_combination (-(Complex.I ^ κ * Complex.I * f (n + 2) (N - 1 / 2))) * key'
    · have e0 : f (n + 2) (N - 1 / 2) = 0 := by rw [h]; exact f1 _
      have e1 : gridD S z w p = 0 := by
        rw [gridD, F1, h, sub_self, zero_mul, zero_mul, sqrt_zero, mul_zero]
      rw [e0, e1]; simp
  -- the links down in the diagonal
  have L2 : ((2 * gridX S x y p : ℝ) : ℂ) * vec S f (p.1 - 2, p.2) = Complex.I ^ κ * (wt S n N : ℂ) * (2 * N : ℝ) * Complex.I *
      (-(((S : ℂ) - n + 1) * ((sd (((x : ℝ) + y) / 2 + 1) (p.1 / 2) * om (((x : ℝ) - y) / 2) (p.1 / 2) (S / 2) (2 * N - 1) : ℝ) * f n (N - 1 / 2)))) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have e1 : gridX S x y p = 0 := by
        rw [gridX, F2, h, Nat.cast_zero, zero_mul, zero_mul, sqrt_zero, mul_zero]
      rw [e1, h, f0]; simp
    · have e1 : dia S (p.1 - 2, p.2) = n - 1 := by unfold dia; dsimp only; omega
      have e2 : (p.1 - 2 + p.2 - S) / 2 = κ + -1 := by omega
      have e3 : row (p.1 - 2, p.2) = N - 1 / 2 := by unfold row; rw [hNe]; push_cast; ring
      have e4 : n - 1 + 1 = n := by omega
      have key := link_wt (S := S) (x := x) (y := y) (L := p.1 / 2) (u := ((p.1 : ℝ) + p.2) / 2) (t := ((p.1 : ℝ) - p.2) / 2 - 1 / 2) (N := N)
        (N' := N - 1 / 2) (ch := (√(S.choose n))⁻¹) (ch' := (√(S.choose (n - 1)))⁻¹) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith) (by linarith) F2'
        (by rw [hNe]; ring) hN0 (by linarith) (by rw [F2]; exact coef_down h hdS) rfl
      have key2 : 2 * gridX S x y p * ((√(N - 1 / 2))⁻¹ * (√(S.choose (n - 1)))⁻¹) = _ := key
      rw [show ((p.1 : ℝ) + p.2) / 2 = 2 * N - 1 by rw [hNe]; ring] at key2
      have key' := congrArg (fun r : ℝ => (r : ℂ)) key2
      unfold vec
      dsimp only
      rw [e1, e2, e3, e4, zpow_add₀ hI, zpow_neg, zpow_one, hIi]
      unfold wt
      push_cast at key' ⊢
      linear_combination (-(Complex.I ^ κ * Complex.I * f n (N - 1 / 2))) * key'
  have L3 : ((2 * gridD S z w (p.1, p.2 + 2) : ℝ) : ℂ) * vec S f (p.1, p.2 + 2) = Complex.I ^ κ * (wt S n N : ℂ) * (2 * N : ℝ) * Complex.I *
      (((S : ℂ) - n + 1) * ((sd (((z : ℝ) + w) / 2 + 1) (p.2 / 2 + 1) * om (((z : ℝ) - w) / 2) (p.2 / 2 + 1) (S / 2) (2 * N) : ℝ) * f n (N + 1 / 2))) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have e1 : gridD S z w (p.1, p.2 + 2) = 0 := by
        rw [gridD_up, F2, h, Nat.cast_zero, zero_mul, zero_mul, sqrt_zero, mul_zero]
      rw [e1, h, f0]; simp
    · have e1 : dia S (p.1, p.2 + 2) = n - 1 := by unfold dia; dsimp only; omega
      have e2 : (p.1 + (p.2 + 2) - S) / 2 = κ + 1 := by omega
      have e3 : row (p.1, p.2 + 2) = N + 1 / 2 := by unfold row; rw [hNe]; push_cast; ring
      have e4 : n - 1 + 1 = n := by omega
      have key := link_wt (S := S) (x := z) (y := w) (L := p.2 / 2 + 1) (u := ((p.1 : ℝ) + p.2) / 2 + 1) (t := ((p.1 : ℝ) - p.2) / 2 - 1 / 2) (N := N)
        (N' := N + 1 / 2) (ch := (√(S.choose n))⁻¹) (ch' := (√(S.choose (n - 1)))⁻¹) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by linarith) (by linarith) F2'
        (by rw [hNe]; ring) hN0 (by linarith) (by rw [F2]; exact coef_down h hdS) rfl
      rw [← gridD_up, show ((p.1 : ℝ) + p.2) / 2 + 1 = 2 * N by rw [hNe]; ring] at key
      have key' := congrArg (fun r : ℝ => (r : ℂ)) key
      unfold vec
      dsimp only
      rw [e1, e2, e3, e4, zpow_add₀ hI, zpow_one]
      unfold wt
      push_cast at key' ⊢
      linear_combination (Complex.I ^ κ * Complex.I * f n (N + 1 / 2)) * key'
  rw [L1, L2, L3, L4]
  unfold star
  simp only [Complex.real_smul, ← hn, ← hN]
  ring

end

end TwoReflections.Mode
