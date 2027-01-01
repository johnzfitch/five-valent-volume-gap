/-
"Two Reflections at Fixed Common Spin", the low levels, part 1: a vector on the sources (the sites with an odd diagonal) as a family of sequences, and the
output of the grid matrix in these coordinates. The source on the diagonal `n` with the number `k` lies in the row `N = S / 4 + 1 + k`, the output on the
diagonal `n` with the number `k` in the row `N + 1 / 2`.
-/
import TwoReflections.ModeGrid

namespace TwoReflections.Low

open Finset Real VolumeGap Mode

/-- The row of the sources with the number `k`. -/
noncomputable def rk (S k : ℕ) : ℝ := S / 4 + 1 + k

/-- The source on the diagonal `n` with the number `k`. -/
def srcSite (S n k : ℕ) : ℤ × ℤ := (n + 1 + 2 * k, S - n + 1 + 2 * k)

/-- The output on the diagonal `n` with the number `k`. -/
def outSite (S n k : ℕ) : ℤ × ℤ := (n + 2 + 2 * k, S - n + 2 + 2 * k)

lemma rk_pos (S k : ℕ) : 0 < rk S k := by unfold rk; positivity

lemma row_src (S n k : ℕ) : row (srcSite S n k) = rk S k := by unfold row srcSite rk; push_cast; ring

lemma row_out (S n k : ℕ) : row (outSite S n k) = rk S k + 1 / 2 := by unfold row outSite rk; push_cast; ring

lemma dia_src (S n k : ℕ) : dia S (srcSite S n k) = n := by unfold dia srcSite; dsimp only; omega

lemma dia_out (S n k : ℕ) : dia S (outSite S n k) = n := by unfold dia outSite; dsimp only; omega

/-- The amplitude of a vector at a source. -/
noncomputable def amp (S : ℕ) (F : ℤ × ℤ → ℝ) (n k : ℕ) : ℝ := (-1) ^ k * (√(rk S k) * √(S.choose n)) * F (srcSite S n k)

/-- The functions on the sources. -/
def IsSrc (S x y z w : ℕ) (F : ℤ × ℤ → ℝ) : Prop := ∀ p, ¬(p ∈ gridSite S x y z w ∧ HalfStrip.isSource S p = true) → F p = 0

/-- The amplitudes as functions of the row. -/
noncomputable def fn (S : ℕ) (F : ℤ × ℤ → ℝ) (m : ℕ) (N : ℝ) : ℂ :=
  if m = 0 then 0 else if N = rk S ⌊N - S / 4 - 1⌋₊ then -Complex.I * (amp S F (m - 1) ⌊N - S / 4 - 1⌋₊ : ℝ) else 0

lemma fn_rk (S : ℕ) (F : ℤ × ℤ → ℝ) (n k : ℕ) : fn S F (n + 1) (rk S k) = -Complex.I * (amp S F n k : ℝ) := by
  have h : ⌊rk S k - S / 4 - 1⌋₊ = k := by rw [show rk S k - S / 4 - 1 = (k : ℝ) by unfold rk; ring, Nat.floor_natCast]
  rw [fn, ite_eq_right (Nat.succ_ne_zero n), h, ite_eq_left rfl, Nat.add_sub_cancel]

/-- `(M₁² - L²)^{1/2}` times the correction, for the two links with the lower pair spin `L`. -/
noncomputable def lk (S x y : ℕ) (L u : ℝ) : ℝ := sd (((x : ℝ) + y) / 2 + 1) L * om (((x : ℝ) - y) / 2) L (S / 2) u

/-- The pair spins at the output between two sources of the diagonal `n`. -/
noncomputable def pl (n k : ℕ) : ℝ := (n + 3 + 2 * k) / 2

noncomputable def ql (S n k : ℕ) : ℝ := (S - n + 3 + 2 * k) / 2

/-- The row variable of the lower of the two links. -/
noncomputable def uk (S k : ℕ) : ℝ := S / 2 + 2 + 2 * k

variable {S x y z w : ℕ}

/-- The part of the output on the diagonal `n - 1` from the diagonal `n`. -/
noncomputable def Tm (S x y z w : ℕ) (a : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ := lk S x y (pl n k) (uk S k + 1) * a n (k + 1) - lk S z w (ql S n k) (uk S k) * a n k

/-- The part of the output on the diagonal `n + 1` from the diagonal `n`. -/
noncomputable def Tp (S x y z w : ℕ) (a : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ := lk S x y (pl n k) (uk S k) * a n k - lk S z w (ql S n k) (uk S k + 1) * a n (k + 1)

/-- The output on the diagonal `n`. -/
noncomputable def out (S x y z w : ℕ) (a : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  (n + 1) * Tm S x y z w a (n + 1) k - if n = 0 then 0 else (S - n + 1) * Tp S x y z w a (n - 1) k

lemma amp_zero_of (F : ℤ × ℤ → ℝ) (hF : IsSrc S x y z w F) {n k : ℕ} (h : srcSite S n k ∉ gridSite S x y z w) : amp S F n k = 0 := by
  rw [amp, hF _ fun h1 => h h1.1, mul_zero]

/-- A source site in the coordinates. -/
lemma exists_src {p : ℤ × ℤ} (hS : 0 < S) (hp : p ∈ gridSite S x y z w) (h : HalfStrip.isSource S p = true) : ∃ k : ℕ, p = srcSite S (dia S p) k := by
  obtain ⟨h1, h2, -, -, -, -, h3, -⟩ := site_facts hS hp
  have h4 := (mem_gridSite.1 hp).2.2.2.2.2
  unfold HalfStrip.isSource at h
  simp only [decide_eq_true_eq] at h
  refine ⟨((p.1 + p.2 - S) / 2 / 2).toNat, Prod.ext ?_ ?_⟩ <;> unfold srcSite <;> dsimp only <;> omega

/-- An output site in the coordinates; the first row of outputs has no number. -/
lemma src_or_out {p : ℤ × ℤ} (hS : 0 < S) (hp : p ∈ gridSite S x y z w) (h : HalfStrip.isSource S p = false) :
    ((p.1 + p.2 - S) / 2 = 0) ∨ ∃ k : ℕ, p = outSite S (dia S p) k := by
  obtain ⟨h1, h2, -, -, -, -, h3, -⟩ := site_facts hS hp
  have h4 := (mem_gridSite.1 hp).2.2.2.2.2
  unfold HalfStrip.isSource at h
  simp only [decide_eq_false_iff_not] at h
  by_cases h0 : (p.1 + p.2 - S) / 2 = 0
  · exact .inl h0
  · right
    refine ⟨((p.1 + p.2 - S) / 2 / 2 - 1).toNat, Prod.ext ?_ ?_⟩ <;> unfold outSite <;> dsimp only <;> omega

/-- The vector from its amplitudes. -/
lemma vec_fn (hS : 0 < S) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {p : ℤ × ℤ} (hp : p ∈ gridSite S x y z w) : vec S (fn S F) p = (F p : ℝ) := by
  by_cases h : HalfStrip.isSource S p = true
  · obtain ⟨k, hk⟩ := exists_src hS hp h
    have hn := (site_facts hS hp).2.1
    generalize dia S p = n at hk hn
    subst hk
    rw [vec, dia_src, row_src, fn_rk]
    have e : ((srcSite S n k).1 + (srcSite S n k).2 - S) / 2 = 2 * (k : ℤ) + 1 := by unfold srcSite; dsimp only; omega
    have h1 : 0 < √(rk S k) := sqrt_pos.2 (rk_pos _ _)
    have h2 : 0 < √(S.choose n : ℝ) := sqrt_pos.2 (by exact_mod_cast Nat.choose_pos hn)
    have h3 : Complex.I ^ (2 * (k : ℤ) + 1) = (-1) ^ k * Complex.I := by
      rw [show 2 * (k : ℤ) + 1 = ((2 * k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_succ, pow_mul, Complex.I_sq]
    have h4 : wt S n (rk S k) * amp S F n k = (-1) ^ k * F (srcSite S n k) := by unfold wt amp; field_simp
    have h5 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    have h6 := congrArg (fun r : ℝ => (r : ℂ)) h4
    push_cast at h6
    rw [e, h3]
    linear_combination (-(-1) ^ k * Complex.I ^ 2) * h6 - (-1) ^ k * (-1) ^ k * (F (srcSite S n k) : ℂ) * Complex.I_sq + (F (srcSite S n k) : ℂ) * h5
  · rw [hF p fun h1 => h h1.2, Complex.ofReal_zero, vec]
    have h' : HalfStrip.isSource S p = false := by simpa using h
    have h0 : fn S F (dia S p + 1) (row p) = 0 := by
      rw [fn, ite_eq_right (Nat.succ_ne_zero _), ite_eq_right]
      intro h1
      have h4 := (mem_gridSite.1 hp).2.2.2.2.2
      unfold HalfStrip.isSource at h'
      simp only [decide_eq_false_iff_not] at h'
      generalize ⌊row p - S / 4 - 1⌋₊ = k at h1
      unfold row rk at h1
      have h5 : ((p.1 + p.2 : ℤ) : ℝ) = ((S + 2 + 4 * k : ℤ) : ℝ) := by push_cast; linarith
      have h6 : p.1 + p.2 = S + 2 + 4 * k := by exact_mod_cast h5
      omega
    rw [h0, mul_zero]

/-- **The output of the grid matrix.** -/
theorem out_eq (hS : 0 < S) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) (hd : S % 2 = (z + w) % 2) {n k : ℕ} (hp : outSite S n k ∈ gridSite S x y z w) :
    (∑ q : gridSite S x y z w, gridMatrix 2 2 S x y z w ⟨outSite S n k, hp⟩ q * F q) ^ 2 =
      4 * (rk S k + 1 / 2) * (out S x y z w (amp S F) n k) ^ 2 / S.choose n := by
  have hn : n ≤ S := by have := (site_facts hS hp).2.1; rwa [dia_out] at this
  have f1 : ∀ N, fn S F (S + 2) N = 0 := fun N => by
    rw [fn, ite_eq_right (by omega)]
    split_ifs
    · have : S.choose (S + 2 - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [amp, this]; simp
    · rfl
  have h1 := grid_vec hS (f := fn S F) (fun N => by simp [fn]) f1 ⟨_, hp⟩
  have h2 : ∑ q : gridSite S x y z w, (gridMatrix 2 2 S x y z w ⟨outSite S n k, hp⟩ q : ℂ) * vec S (fn S F) q =
      ((∑ q : gridSite S x y z w, gridMatrix 2 2 S x y z w ⟨outSite S n k, hp⟩ q * F q : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun q _ => by rw [vec_fn hS hF q.2]
  have e1 : rk S k + 1 / 2 + 1 / 2 = rk S (k + 1) := by unfold rk; push_cast; ring
  have e2 : rk S k + 1 / 2 - 1 / 2 = rk S k := by ring
  have e3 : 2 * (rk S k + 1 / 2) = uk S k + 1 := by unfold rk uk; ring
  have h3 : Mode.star S x y z w (fn S F) (outSite S n k) = -Complex.I * (out S x y z w (amp S F) n k : ℝ) := by
    unfold Mode.star
    rw [dia_out, row_out, e1, e2, e3, show n + 2 = (n + 1) + 1 from rfl, fn_rk, fn_rk]
    have p1 : ((outSite S n k).1 : ℝ) / 2 + 1 = pl (n + 1) k := by unfold outSite pl; push_cast; ring
    have p2 : ((outSite S n k).2 : ℝ) / 2 = ql S (n + 1) k := by unfold outSite ql; push_cast; ring
    rw [show uk S k + 1 - 1 = uk S k by ring, p1, p2]
    unfold out Tm
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp only [fn, ↓reduceIte, smul_zero, sub_zero, mul_zero]
      unfold lk
      simp only [Complex.real_smul]
      push_cast; ring
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have p3 : ((outSite S (j + 1) k).1 : ℝ) / 2 = pl j k := by unfold outSite pl; push_cast; ring
      have p4 : ql S (j + 1 + 1) k + 1 = ql S j k := by unfold ql; push_cast; ring
      rw [p3, p4, fn_rk, fn_rk, ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
      unfold Tp lk
      simp only [Complex.real_smul]
      push_cast; ring
  rw [h2, h3] at h1
  dsimp only at h1
  rw [dia_out, row_out] at h1
  have h4 := congrArg (fun v : ℂ => ‖v‖ ^ 2) h1
  have hI : ∀ e : ℤ, ‖Complex.I ^ e‖ = 1 := fun e => by rw [norm_zpow, Complex.norm_I, one_zpow]
  simp only [norm_mul, hI, Complex.norm_real, norm_neg, Complex.norm_I, one_mul, mul_one, Real.norm_eq_abs, mul_pow, sq_abs] at h4
  rw [h4]
  have hr : 0 < rk S k + 1 / 2 := by linarith [rk_pos S k]
  have hc : (0 : ℝ) < S.choose n := by exact_mod_cast Nat.choose_pos hn
  have hw : wt S n (rk S k + 1 / 2) ^ 2 = (rk S k + 1 / 2)⁻¹ * (S.choose n : ℝ)⁻¹ := by unfold wt; rw [mul_pow, inv_pow, inv_pow, sq_sqrt hr.le, sq_sqrt hc.le]
  rw [hw]
  field_simp
  ring

end TwoReflections.Low
