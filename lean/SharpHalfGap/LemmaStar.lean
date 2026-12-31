/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemma 3.1 at the right end, the pointwise part: (3.14).
-/
import SharpHalfGap.LemmaApproxL

namespace SharpHalfGap

open Finset MeasureTheory

variable {d M n : ℕ}

/-- `∑_{j ≤ n} 1/(p - j)`. -/
noncomputable def sP (M n : ℕ) : ℝ := ∑ j ∈ range n, 1 / ((M : ℝ) - j)

/-- `∑_{j ≤ n} 1/(p + j)`. -/
noncomputable def sQ (M n : ℕ) : ℝ := ∑ j ∈ range n, 1 / ((M : ℝ) + 2 + j)

lemma log_unit_step {k : ℝ} (hk : 0 < k) : 1 / (k + 1) ≤ Real.log (k + 1) - Real.log k ∧
    Real.log (k + 1) - Real.log k ≤ 1 / k := by
  rw [← Real.log_div (by linarith) hk.ne']
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (show 0 < (k + 1) / k by positivity)
    refine le_trans (le_of_eq ?_) h
    field_simp; ring
  · refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp; ring

lemma sP_bounds (h : n ≤ M) :
    Real.log ((M : ℝ) + 1) - Real.log ((M : ℝ) + 1 - n) ≤ sP M n ∧
    sP M n ≤ Real.log ((M : ℝ) + 1) - Real.log ((M : ℝ) + 1 - n) + 1 / ((M : ℝ) + 1 - n) - 1 / ((M : ℝ) + 1) := by
  induction n with
  | zero => simp [sP]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hn : (n : ℝ) + 1 ≤ M := by exact_mod_cast h
    have hs : sP M (n + 1) = sP M n + 1 / ((M : ℝ) - n) := by unfold sP; rw [sum_range_succ]
    obtain ⟨s1, s2⟩ := log_unit_step (show 0 < (M : ℝ) - n by linarith)
    rw [hs]; push_cast
    rw [show (M : ℝ) + 1 - (n + 1) = M - n by ring]
    rw [show (M : ℝ) + 1 - n = M - n + 1 by ring] at h1 h2
    constructor <;> linarith

lemma sQ_bounds (h : n ≤ M) :
    Real.log (2 * ((M : ℝ) + 1)) - Real.log ((M : ℝ) + 1 + n) - 1 / ((M : ℝ) + 1 + n) ≤ sQ M M - sQ M n ∧
    sQ M M - sQ M n ≤ Real.log (2 * ((M : ℝ) + 1)) - Real.log ((M : ℝ) + 1 + n) ∧
    Real.log ((M : ℝ) + 1 + n) - Real.log ((M : ℝ) + 1) - 1 / ((M : ℝ) + 1) ≤ sQ M n ∧
    sQ M n ≤ Real.log ((M : ℝ) + 1 + n) - Real.log ((M : ℝ) + 1) := by
  have hs : ∀ n, sQ M (n + 1) = sQ M n + 1 / ((M : ℝ) + 2 + n) := fun n => by unfold sQ; rw [sum_range_succ]
  have st : ∀ n : ℕ, 1 / ((M : ℝ) + 2 + n) ≤ Real.log ((M : ℝ) + 2 + n) - Real.log ((M : ℝ) + 1 + n) ∧
      Real.log ((M : ℝ) + 2 + n) - Real.log ((M : ℝ) + 1 + n) ≤ 1 / ((M : ℝ) + 1 + n) := fun n => by
    have := log_unit_step (show 0 < (M : ℝ) + 1 + n by positivity)
    rwa [show (M : ℝ) + 1 + n + 1 = M + 2 + n by ring] at this
  have a : ∀ n : ℕ, Real.log ((M : ℝ) + 1 + n) - Real.log ((M : ℝ) + 1) - 1 / ((M : ℝ) + 1) +
      1 / ((M : ℝ) + 1 + n) ≤ sQ M n ∧ sQ M n ≤ Real.log ((M : ℝ) + 1 + n) - Real.log ((M : ℝ) + 1) := fun n => by
    induction n with
    | zero => simp [sQ]
    | succ n ih =>
      obtain ⟨s1, s2⟩ := st n
      rw [hs]; push_cast
      rw [show (M : ℝ) + 1 + (n + 1) = M + 2 + n by ring]
      constructor <;> linarith [ih.1, ih.2]
  have b : Real.log (2 * ((M : ℝ) + 1)) - Real.log ((M : ℝ) + 1 + n) - 1 / ((M : ℝ) + 1 + n) ≤ sQ M M - sQ M n ∧
      sQ M M - sQ M n ≤ Real.log ((M : ℝ) + 1 + M) - Real.log ((M : ℝ) + 1 + n) := by
    have key : ∀ m, n ≤ m → Real.log ((M : ℝ) + 2 + m) - Real.log ((M : ℝ) + 2 + n) ≤ sQ M m - sQ M n ∧
        sQ M m - sQ M n ≤ Real.log ((M : ℝ) + 1 + m) - Real.log ((M : ℝ) + 1 + n) := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
        obtain ⟨s1, -⟩ := st m
        obtain ⟨-, s2⟩ := st (m + 1)
        rw [hs]; push_cast at s2 ⊢
        rw [show (M : ℝ) + 1 + (m + 1) = M + 2 + m by ring] at s2 ⊢
        constructor <;> linarith [ih.1, ih.2]
    obtain ⟨k1, k2⟩ := key M h
    refine ⟨?_, k2⟩
    rw [show (M : ℝ) + 2 + M = 2 * (M + 1) by ring] at k1
    linarith [(st n).2]
  refine ⟨b.1, b.2.trans ?_, ?_, (a n).2⟩
  · have := Real.log_le_log (show 0 < (M : ℝ) + 1 + M by positivity) (show (M : ℝ) + 1 + M ≤ 2 * (M + 1) by linarith)
    linarith
  · have : 0 < 1 / ((M : ℝ) + 1 + n) := by positivity
    linarith [(a n).1]

lemma hn_diff (h1 : 1 ≤ n) (h : n ≤ M) :
    Real.log ((M : ℝ) + 1) - Real.log n - 1 / n ≤ hn M - hn n ∧
    hn M - hn n ≤ Real.log ((M : ℝ) + 1) - Real.log n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have key : Real.log ((M : ℝ) + 1) - Real.log ((n : ℝ) + 1) ≤ hn M - hn n ∧
      hn M - hn n ≤ Real.log M - Real.log n := by
    induction M, h using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      obtain ⟨s1, -⟩ := log_unit_step hm0
      obtain ⟨-, s2⟩ := log_unit_step (show 0 < (m : ℝ) + 1 by linarith)
      rw [hn_succ]; push_cast
      constructor <;> linarith [ih.1, ih.2]
  have s := (log_unit_step hn0).2
  have hM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have := Real.log_le_log hM (show (M : ℝ) ≤ M + 1 by linarith)
  constructor <;> linarith [key.1, key.2]

lemma dF_one (h : n ≤ M) : dF 1 M n = sP M n + sQ M n := by
  induction n with
  | zero => simp [dF, dh, sP, sQ]
  | succ n ih =>
    rw [dF_succ, ih (by omega), sP, sP, sQ, sQ, sum_range_succ, sum_range_succ, fRho_eq (by omega), fB]; ring

lemma dF_two (h : n ≤ M) : dF 2 M n = (sP M n - sQ M n) / 2 - 1 / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp [dF, dh, sP, sQ]
  | succ n ih =>
    have h0 := sub_pos' (show n < M by omega)
    rw [dF_succ, ih (by omega), sP, sP, sQ, sQ, sum_range_succ, sum_range_succ]
    unfold phRho phMu
    simp only [OfNat.ofNat_ne_one, ite_false]
    have h1 := h0.ne'
    push_cast; field_simp; ring

/-- `B_*(t) = b(Y_*(t))` and the two estimates (3.14) at `u_n`, `t = n/p`. -/
lemma right_star (hd : d = 1 ∨ d = 2) (h1 : 1 ≤ n) (h : n < M) : ∃ Y : ℝ,
    ((M : ℝ) + 1 - n) / (2 * (M + 1)) ≤ Y ∧ |lenL d M - uF d M n - Y| ≤ 2 / n ∧
    |dF d M n - coefB d Y| ≤ 2 * (1 / (n : ℝ) + 1 / ((M : ℝ) + 1 - n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
  have hnM : (n : ℝ) + 1 ≤ M := by exact_mod_cast h
  obtain ⟨p, hp⟩ : ∃ p, p = (M : ℝ) + 1 := ⟨_, rfl⟩
  have p0 : 0 < p := by linarith
  have pn : 1 < p - n := by linarith
  obtain ⟨a1, a2⟩ := sP_bounds h.le
  obtain ⟨b1, b2, b3, b4⟩ := sQ_bounds h.le
  obtain ⟨c1, c2⟩ := hn_diff h1 h.le
  rw [← hp] at a1 a2 b1 b2 b3 b4 c1 c2 ⊢
  have i1 : 0 < 1 / (n : ℝ) := by positivity
  have i2 : 0 < 1 / (p - n) := by positivity
  have i3 : 1 / p ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn0 (by linarith)
  have i4 : 1 / (p + n) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn0 (by linarith)
  have i5 : 0 < 1 / p := by positivity
  have i7 : 0 < 1 / (p + n) := by positivity
  have e2 : 2 / (n : ℝ) = 2 * (1 / n) := by ring
  rw [e2]
  rcases hd with rfl | rfl
  · refine ⟨Real.log ((p + n) / (2 * n)), ?_, ?_, ?_⟩
    · have := Real.one_sub_inv_le_log_of_pos (show 0 < (p + n) / (2 * n) by positivity)
      refine le_trans ?_ this
      rw [inv_div, one_sub_div (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · have eL : lenL 1 M - uF 1 M n = (hn M - hn n) - (sQ M M - sQ M n) := by
        have : ∀ k, uF 1 M k = hn k - sQ M k := fun k => by
          rw [uF_first, fU, hn, sQ, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => fMu_eq M i
        rw [lenL, this, this]; ring
      rw [eL, Real.log_div (by linarith) (by linarith), Real.log_mul (by norm_num) hn0.ne']
      rw [Real.log_mul (by norm_num) p0.ne'] at b1 b2
      rw [abs_le]; constructor <;> linarith
    · have eB : coefB 1 (Real.log ((p + n) / (2 * n))) = Real.log (p + n) - Real.log (p - n) := by
        unfold coefB
        rw [Nat.cast_one, one_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div,
          one_sub_div (by linarith), show p + n - 2 * n = p - n by ring, Real.log_div (by linarith) (by linarith)]
        ring
      rw [eB, dF_one h.le, abs_le]; constructor <;> linarith
  · refine ⟨Real.log (p / n), ?_, ?_, ?_⟩
    · have := Real.one_sub_inv_le_log_of_pos (show 0 < p / n by positivity)
      refine le_trans ?_ this
      rw [inv_div, one_sub_div p0.ne', div_le_div_iff₀ (by linarith) p0]
      nlinarith
    · have eu : ∀ k, uF 2 M k = vL 2 k := fun k => by
        rw [uF_eq_vL, sum_eq_zero, sub_zero]
        intro i _; simp [mI, phMu]
      have j1 : 0 < 1 / 2 / ((n : ℝ) + 1) := by positivity
      have j2 : 1 / 2 / ((n : ℝ) + 1) ≤ 1 / n := by
        rw [div_div, div_le_div_iff₀ (by positivity) hn0]; linarith
      have j3 : 1 / 2 / ((M : ℝ) + 1) ≤ 1 / n := by
        rw [div_div, div_le_div_iff₀ (by positivity) hn0]; linarith
      have j4 : 0 < 1 / 2 / ((M : ℝ) + 1) := by positivity
      have e : lenL 2 M - uF 2 M n = (hn M - hn n) + (1 / 2 / ((M : ℝ) + 1) - 1 / 2 / ((n : ℝ) + 1)) := by
        rw [lenL, eu, eu]; unfold vL hL
        simp only [OfNat.ofNat_ne_one, ite_false]; ring
      rw [e, Real.log_div p0.ne' hn0.ne', abs_le]
      constructor <;> linarith
    · have eB : coefB 2 (Real.log (p / n)) = -(1 / 2) * (Real.log (p - n) + Real.log (p + n) - 2 * Real.log p) := by
        unfold coefB
        have : Real.exp (-(((2 : ℕ) : ℝ) * Real.log (p / n))) = (n / p) ^ 2 := by
          rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
        rw [this, show 1 - (n / p) ^ 2 = (p - n) * (p + n) / p ^ 2 by field_simp; ring,
          Real.log_div (mul_pos (by linarith) (by linarith)).ne' (by positivity),
          Real.log_mul (by linarith) (by linarith), Real.log_pow]
        push_cast; ring
      have j1 : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      have j2 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / n := one_div_le_one_div_of_le hn0 (by linarith)
      rw [eB, dF_two h.le, abs_le]; constructor <;> linarith

/-- The remaining masses. -/
lemma tail_mass (h : n < M) : ((M : ℝ) + 1 - n) / (4 * (M + 1)) ≤ lenL d M - uF d M n := by
  have hnM : (n : ℝ) + 1 ≤ M := by exact_mod_cast h
  have hm : ∀ i < M, 1 / (2 * ((M : ℝ) + 1)) ≤ phMu d M i := fun i hi => by
    have hi : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
    have i0 := i.cast_nonneg (α := ℝ)
    unfold phMu; split_ifs
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hi (show (M : ℝ) + 2 + i ≤ 2 * (M + 1) by linarith) (by positivity) (by positivity)]
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have key : ∀ m, n ≤ m → m ≤ M → ((m : ℝ) - n) * (1 / (2 * ((M : ℝ) + 1))) ≤ uF d M m - uF d M n := by
    intro m hm'
    induction m, hm' using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      intro hmM
      have := ih (by omega); have := hm m (by omega)
      rw [uF_succ]; push_cast; linarith
  refine le_trans ?_ (key M h.le le_rfl)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- `|D(x) - b(L - x)| = O(1/i + 1/(p - i))`, and the same with a logarithm for the squares. -/
lemma right_point (hd : d = 1 ∨ d = 2) {i : ℕ} (hi : i + 1 < M) {x : ℝ}
    (hx : x ∈ Set.Ioo (uF d M i) (uF d M (i + 1))) :
    |coefD d M x - coefB d (lenL d M - x)| + |coefD d M x ^ 2 - coefB d (lenL d M - x) ^ 2| ≤
      600 * Real.log ((M : ℝ) + 1) * (1 / ((i : ℝ) + 1) + 1 / ((M : ℝ) - i)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨Y, y1, y2, y3⟩ := right_star hd (show 1 ≤ i + 1 by omega) hi
  have t1 := tail_mass (d := d) hi
  have hiM : (i : ℝ) + 1 + 1 ≤ M := by exact_mod_cast hi
  have i0 := i.cast_nonneg (α := ℝ)
  push_cast at y1 y2 y3 t1
  rw [show (M : ℝ) + 1 - (i + 1) = M - i by ring] at y1 y3 t1
  obtain ⟨p, hp⟩ : ∃ p, p = (M : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = lenL d M - x := ⟨_, rfl⟩
  have hD := coefD_cell' (by omega) hx
  have m1 := phMu_le d M i
  have m2 := uF_succ d M i
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨R, hR⟩ : ∃ R, R = 1 / ((i : ℝ) + 1) + 1 / ((M : ℝ) - i) := ⟨_, rfl⟩
  have k1 : 1 / ((i : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have k2 : 1 / ((M : ℝ) - i) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have k3 : 0 < 1 / ((M : ℝ) - i) := by have : 0 < (M : ℝ) - i := by linarith
                                        positivity
  have k4 : 0 < 1 / ((i : ℝ) + 1) := by positivity
  rw [← hp] at y1 t1 ⊢
  rw [← hR] at y3 ⊢
  rw [← hy]
  have p3 : 3 ≤ p := by linarith
  have c0 : 0 < ((M : ℝ) - i) / (4 * p) := div_pos (by linarith) (by linarith)
  have hy0 : ((M : ℝ) - i) / (4 * p) ≤ y := by linarith
  have hY0 : ((M : ℝ) - i) / (4 * p) ≤ Y := by
    refine le_trans ?_ y1
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hyY : |y - Y| ≤ 3 * (1 / ((i : ℝ) + 1)) := by
    have : 2 / ((i : ℝ) + 1) = 2 * (1 / (i + 1)) := by ring
    rw [this] at y2
    have := abs_le.1 y2
    rw [abs_le]; constructor <;> linarith
  have e4 : 3 * (1 / ((i : ℝ) + 1)) / (((M : ℝ) - i) / (4 * p)) = 12 * R := by
    have : (M : ℝ) - i ≠ 0 := by linarith
    rw [hR, hp]; field_simp; ring
  have bb : |coefB d y - coefB d Y| ≤ 12 * R := by
    rw [← e4]
    rcases le_total y Y with h | h
    · obtain ⟨q1, q2⟩ := coefB_sub hd1 (c0.trans_le hy0) h
      rw [abs_of_nonneg q1]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hyY
      exact q2.trans (div_le_div₀ (by linarith) hyY c0 hy0)
    · obtain ⟨q1, q2⟩ := coefB_sub hd1 (c0.trans_le hY0) h
      rw [abs_sub_comm, abs_of_nonneg q1]
      rw [abs_of_nonneg (by linarith)] at hyY
      exact q2.trans (div_le_div₀ (by linarith) hyY c0 hY0)
  have hδ : |coefD d M x - coefB d y| ≤ 15 * R := by
    rw [hD]
    have a1 := abs_le.1 y3
    have a2 := abs_le.1 bb
    rw [abs_le]; constructor <;> linarith
  have hl : 1 ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hb : |coefB d y| ≤ 3 * Real.log p := by
    obtain ⟨q1, q2⟩ := coefB_le_log hd1 (c0.trans_le hy0)
    rw [abs_of_nonneg q1]
    refine q2.trans ?_
    rw [show 3 * Real.log p = Real.log (p ^ 3) by rw [Real.log_pow]; norm_num]
    have y0 := c0.trans_le hy0
    have h1 := Real.add_one_le_exp y
    refine Real.log_le_log (by have : 0 < Real.exp y - 1 := by linarith
                               positivity) ?_
    have h2 : 1 / (Real.exp y - 1) ≤ 4 * p := by
      rw [div_le_iff₀ (by linarith)]
      have : 1 / (4 * p) ≤ y := le_trans (div_le_div_of_nonneg_right (by linarith) (by linarith)) hy0
      rw [div_le_iff₀ (by linarith)] at this
      nlinarith
    nlinarith [mul_nonneg (show 0 ≤ p - 3 by linarith) (sq_nonneg p)]
  have R0 : 0 < R := by rw [hR]; positivity
  have R2 : R ≤ 2 := by rw [hR]; linarith
  generalize coefD d M x = D at *
  generalize coefB d y = b at *
  have hs : |D + b| ≤ 30 + 6 * Real.log p := by
    have := abs_add_le (D - b) (2 * b)
    rw [show D - b + 2 * b = D + b by ring, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at this
    linarith
  rw [show D ^ 2 - b ^ 2 = (D - b) * (D + b) by ring, abs_mul]
  have := mul_le_mul hδ hs (abs_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hl R0.le]

end SharpHalfGap
