/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the truncated identities behind the program of the upper
certificate. The reference solution telescopes on the triangle `i + l ≤ H` (`sum_trunc`), so that the residual `e(z)` needs
only the rows `B_i` and one boundary term (`res_eq`); the cost of the trial vector is a pairing (`certV_eq`).
-/
import LowerDegrees.DiskValue

namespace LowerDegrees.Disk

open Finset

/-- multiplication by `z^m` -/
def mz (m : ℕ) (u : ℕ → ℚ) (n : ℕ) : ℚ := if m ≤ n then u (n - m) else 0

theorem mz_shift (m : ℕ) (u : ℕ → ℚ) (n : ℕ) : mz m (shift u) n = mz (m + 1) u n := by
  unfold mz shift
  by_cases h : m ≤ n
  · by_cases h2 : m + 1 ≤ n
    · rw [ite_eq_left h, ite_eq_left h2, ite_eq_right (by omega), Nat.sub_sub]
    · rw [ite_eq_left h, ite_eq_right h2, ite_eq_left (by omega)]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- the first `m` coefficients -/
def trc (m : ℕ) (u : ℕ → ℚ) (l : ℕ) : ℚ := if l < m then u l else 0

theorem cv_trc_succ (u v : ℕ → ℚ) (m n : ℕ) : cv u (trc (m + 1) v) n = cv u (trc m v) n + v m * mz m u n := by
  have h : ∀ j ∈ range (n + 1), u j * trc (m + 1) v (n - j) = u j * trc m v (n - j) + if n - j = m then u j * v m else 0 := by
    intro j _
    unfold trc
    rcases lt_trichotomy (n - j) m with h | h | h
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
    · subst h; simp
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  unfold cv
  rw [sum_congr rfl h, sum_add_distrib]
  congr 1
  unfold mz
  split_ifs with hm
  · rw [sum_eq_single (n - m)]
    · rw [ite_eq_left (by omega)]; ring
    · intro j hj hne; have := mem_range.1 hj; exact ite_eq_right (by omega)
    · intro hj; exact absurd (mem_range.2 (by omega)) hj
  · rw [mul_zero]; exact sum_eq_zero fun j _ => ite_eq_right (by omega)

/-- the boundary term of the telescoping sum -/
def bW (n H i : ℕ) : ℚ := certT i (H - i) *
  (((i : ℚ) + 3) / (i + 3 / 2) * mz (H - i) (certB (i + 1)) n - mz (H + 1 - i) (certB i) n)

theorem layer (n H : ℕ) : ∑ i ∈ range (H + 2), certX i (H + 1 - i) * mz (H + 1 - i) (certB i) n =
    certB (H + 1) n + ∑ i ∈ range (H + 2), bW n (H + 1) i - ∑ i ∈ range (H + 1), bW n H i := by
  have hd : ∑ i ∈ range (H + 2), (if H + 1 - i = 0 then (1 : ℚ) else 0) * mz (H + 1 - i) (certB i) n = certB (H + 1) n := by
    rw [sum_eq_single (H + 1)]
    · simp [mz]
    · intro i hi hne; have := mem_range.1 hi; rw [ite_eq_right (by omega), zero_mul]
    · simp
  have hb : ∑ i ∈ range (H + 2), shift (certT i) (H + 1 - i) * mz (H + 1 - i) (certB i) n =
      ∑ i ∈ range (H + 1), certT i (H - i) * mz (H + 1 - i) (certB i) n := by
    rw [sum_range_succ, Nat.sub_self]
    simp only [shift, ↓reduceIte, zero_mul, add_zero]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [ite_eq_right (by omega), show H + 1 - i - 1 = H - i by omega]
  have hc : ∑ i ∈ range (H + 2), ((i : ℚ) + 2) / (i + 1 / 2) * certT (i - 1) (H + 1 - i) * mz (H + 1 - i) (certB i) n =
      ∑ i ∈ range (H + 1), certT i (H - i) * (((i : ℚ) + 3) / (i + 3 / 2) * mz (H - i) (certB (i + 1)) n) := by
    rw [sum_range_succ']
    simp only [Nat.zero_sub, certT_zero, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel, Nat.add_sub_add_right]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    rw [show (i : ℚ) + 1 + 2 = i + 3 by ring, show (i : ℚ) + 1 + 1 / 2 = i + 3 / 2 by ring]; ring
  have he : ∑ i ∈ range (H + 2), ((i : ℚ) + 1) / (i + 5 / 2) * shift (certT (i + 1)) (H + 1 - i) * mz (H + 1 - i) (certB i) n =
      ∑ i ∈ range (H + 2), certT i (H + 1 - i) * ((i : ℚ) / (i + 3 / 2) * mz (H + 1 - i) (shift (certB (i - 1))) n) := by
    rw [sum_range_succ, Nat.sub_self, sum_range_succ' _ (H + 1)]
    have h0 : ∀ u : ℕ → ℚ, shift u 0 = 0 := fun u => rfl
    simp only [h0, zero_mul, mul_zero, add_zero, certT_zero, Nat.add_sub_cancel, Nat.add_sub_add_right]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    have h2 := mz_shift (H - i) (certB i) n
    have h3 : shift (certT (i + 1)) (H + 1 - i) = certT (i + 1) (H + 1 - i - 1) := ite_eq_right (by omega)
    rw [h3, h2, show H + 1 - i - 1 = H - i by omega, show H - i + 1 = H + 1 - i by omega]
    push_cast
    rw [show (i : ℚ) + 1 + 3 / 2 = i + 5 / 2 by ring]; ring
  have hr : ∀ i ∈ range (H + 2), certT i (H + 1 - i) * mz (H + 1 - i) (certB i) n -
      certT i (H + 1 - i) * ((i : ℚ) / (i + 3 / 2) * mz (H + 1 - i) (shift (certB (i - 1))) n) = bW n (H + 1) i := by
    intro i hi
    have h1 := mem_range.1 hi
    unfold bW
    rw [show H + 1 + 1 - i = H + 1 - i + 1 by omega, ← mz_shift]
    unfold mz
    split_ifs with h
    · have := certB_rec i (n - (H + 1 - i))
      linear_combination certT i (H + 1 - i) * this
    · ring
  have hW : ∑ i ∈ range (H + 1), bW n H i =
      ∑ i ∈ range (H + 1), certT i (H - i) * (((i : ℚ) + 3) / (i + 3 / 2) * mz (H - i) (certB (i + 1)) n) -
        ∑ i ∈ range (H + 1), certT i (H - i) * mz (H + 1 - i) (certB i) n := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by unfold bW; ring
  rw [← sum_congr rfl hr, sum_sub_distrib, ← he, hW, ← hc, ← hb, ← hd, ← sum_sub_distrib, ← sum_add_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [certX_eq]; ring

/-- **Telescoping on the triangle.** -/
theorem sum_trunc (n H : ℕ) : ∑ i ∈ range (H + 1), cv (certB i) (trc (H + 1 - i) (certX i)) n =
    ∑ i ∈ range (H + 1), certB i n + ∑ i ∈ range (H + 1), bW n H i := by
  induction H with
  | zero =>
    have h : cv (certB 0) (trc 0 (certX 0)) n = 0 := sum_eq_zero fun j _ => by simp [trc]
    simp only [zero_add, sum_range_one, Nat.sub_zero, bW, certT_zero, zero_mul, add_zero]
    have h2 := cv_trc_succ (certB 0) (certX 0) 0 n
    rw [zero_add] at h2
    rw [h2, h]
    simp [mz, certX, certT_zero]
  | succ H ih =>
    have h1 : ∑ i ∈ range (H + 1 + 1), cv (certB i) (trc (H + 1 + 1 - i) (certX i)) n =
        ∑ i ∈ range (H + 2), cv (certB i) (trc (H + 1 - i) (certX i)) n +
          ∑ i ∈ range (H + 2), certX i (H + 1 - i) * mz (H + 1 - i) (certB i) n := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [show H + 1 + 1 - i = H + 1 - i + 1 by omega, cv_trc_succ]
    have h2 : cv (certB (H + 1)) (trc 0 (certX (H + 1))) n = 0 := sum_eq_zero fun j _ => by simp [trc]
    rw [h1, layer, sum_range_succ _ (H + 1), Nat.sub_self, h2, add_zero, ih, sum_range_succ (fun i => certB i n) (H + 1)]
    ring

/-- the coefficients of the boundary terms -/
def muQ (H i : ℕ) : ℚ := 2 * (3 * (i : ℚ) ^ 3 + 6 * i ^ 2 + 4 - 10 * i) / ((2 * i + 1) * H ^ 2)
def cQ (H : ℕ) : ℚ := 4 * (H : ℚ) * (H + 3) / (2 * H + 3)

theorem certT_diag {H i : ℕ} (hi : i ≤ H) : certT i (H - i) = 2 * (i : ℚ) ^ 3 / H ^ 2 := by
  unfold certT
  split_ifs with h
  · subst h; simp
  · rw [Nat.cast_sub hi]; congr 2; ring

theorem sum_bW {n H : ℕ} (hH : 0 < H) (hn : n ≤ H) : ∑ i ∈ range (H + 1), bW n H i =
    cQ H * certB (H + 1) n - ∑ i ∈ range (H + 1), muQ H i * mz (H + 1 - i) (certB i) n := by
  have hH' : (0 : ℚ) < H := by exact_mod_cast hH
  have h1 : ∑ i ∈ range (H + 1), bW n H i =
      ∑ i ∈ range (H + 1), 2 * (i : ℚ) ^ 3 / H ^ 2 * (((i : ℚ) + 3) / (i + 3 / 2) * mz (H - i) (certB (i + 1)) n) -
      ∑ i ∈ range (H + 1), 2 * (i : ℚ) ^ 3 / H ^ 2 * mz (H + 1 - i) (certB i) n := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    unfold bW
    rw [certT_diag (by simpa [Nat.lt_succ_iff] using hi)]; ring
  have h0 : mz (H + 1 - 0) (certB 0) n = 0 := by unfold mz; exact ite_eq_right (by omega)
  have h2 : mz 0 (certB (H + 1)) n = certB (H + 1) n := by simp [mz]
  rw [h1, sum_range_succ, Nat.sub_self, h2, sum_range_succ' _ H, sum_range_succ' _ H, h0]
  have h3 : ∑ i ∈ range H, 2 * (i : ℚ) ^ 3 / H ^ 2 * (((i : ℚ) + 3) / (i + 3 / 2) * mz (H - i) (certB (i + 1)) n) -
      ∑ i ∈ range H, 2 * ((i + 1 : ℕ) : ℚ) ^ 3 / H ^ 2 * mz (H + 1 - (i + 1)) (certB (i + 1)) n =
      -∑ i ∈ range H, muQ H (i + 1) * mz (H + 1 - (i + 1)) (certB (i + 1)) n := by
    rw [← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right]; unfold muQ; push_cast
    field_simp; ring
  have h4 : 2 * (H : ℚ) ^ 3 / H ^ 2 * (((H : ℚ) + 3) / (H + 3 / 2) * certB (H + 1) n) = cQ H * certB (H + 1) n := by
    unfold cQ; field_simp; ring
  rw [h4]; linear_combination h3

/-- the trial polynomial of the row `i` -/
def rq (H : ℕ) (t : ℕ → ℚ) (i : ℕ) : ℕ → ℚ := trc (H + 1 - i) fun l => cv (certB i) t (i + l)

theorem certB_symm {i j : ℕ} (h : j ≤ i) : certB i (i - j) = certB i j := by
  unfold certB
  rw [ite_eq_left h, ite_eq_left (Nat.sub_le i j), Nat.sub_sub_self h]; ring

theorem certB_zero {i j : ℕ} (h : i < j) : certB i j = 0 := by unfold certB; exact ite_eq_right (by omega)

theorem cv_row (t : ℕ → ℚ) (i l : ℕ) : cv (certB i) t (i + l) = ∑ j ∈ range (i + 1), certB i j * t (j + l) := by
  unfold cv
  rw [show i + l + 1 = i + 1 + l by ring, sum_range_add, sum_eq_zero (s := range l) fun j _ => by
    rw [certB_zero (by omega), zero_mul], add_zero, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ i := by simpa [Nat.lt_succ_iff] using hj
  rw [show i + 1 - 1 - j = i - j by omega, certB_symm hj', show i + l - (i - j) = j + l by omega]

/-- the pairing polynomial, `∑ (2i + 3) B_i(z) r_i(z)` -/
def wq (H : ℕ) (t : ℕ → ℚ) (n : ℕ) : ℚ := ∑ i ∈ range (H + 1), (2 * (i : ℚ) + 3) * cv (certB i) (rq H t i) n

/-- **The residual.** -/
theorem res_eq {n H : ℕ} (hH : 0 < H) (hn : n ≤ H) (t : ℕ → ℚ) : res H t n =
    (∑ i ∈ range (H + 1), certB i n + cQ H * certB (H + 1) n) -
      (wq H t n + ∑ i ∈ range (H + 1), muQ H i * mz (H + 1 - i) (certB i) n) := by
  have h1 : res H t n = ∑ i ∈ range (H + 1), cv (certB i) (trc (H + 1 - i) fun l => certX i l - certx t i l) n := by
    unfold res cv
    rw [sum_comm (s := range (H + 1))]
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    rw [show n + 1 - 1 - j = n - j by omega, Nat.sub_sub_self hj']
    refine sum_subset_zero_on_sdiff (range_mono (by omega)) ?_ ?_
    · intro i hi
      simp only [mem_sdiff, mem_range] at hi
      unfold trc; rw [ite_eq_right (by omega), mul_zero]
    · intro i hi
      have := mem_range.1 hi
      unfold trc; rw [ite_eq_left (by omega)]; ring
  have h2 : ∀ i, cv (certB i) (trc (H + 1 - i) fun l => certX i l - certx t i l) n =
      cv (certB i) (trc (H + 1 - i) (certX i)) n - (2 * (i : ℚ) + 3) * cv (certB i) (rq H t i) n := by
    intro i
    unfold cv
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold rq trc certx
    split_ifs
    · beta_reduce; rw [cv_row]; ring
    · ring
  rw [h1, sum_congr rfl fun i _ => h2 i, sum_sub_distrib, sum_trunc, sum_bW hH hn]
  unfold wq; ring

/-- **The cost as a pairing.** -/
theorem certV_eq (H : ℕ) (t : ℕ → ℚ) : certV H t = ∑ n ∈ range (H + 1), t n * wq H t n := by
  unfold certV wq
  simp only [mul_sum]
  rw [sum_comm (s := range (H + 1)) (t := range (H + 1))]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ H := by simpa [Nat.lt_succ_iff] using hi
  have h1 : ∑ n ∈ range (H + 1), t n * ((2 * (i : ℚ) + 3) * cv (certB i) (rq H t i) n) =
      ∑ n ∈ range (H + 1), ∑ j ∈ range (n + 1),
        (fun j l => t (j + l) * ((2 * (i : ℚ) + 3) * (certB i j * rq H t i l))) j (n - j) := by
    refine sum_congr rfl fun n _ => ?_
    unfold cv
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
    simp only [Nat.add_sub_cancel' this]
  rw [h1, sum_tri H fun j l => t (j + l) * ((2 * (i : ℚ) + 3) * (certB i j * rq H t i l))]
  have h2 : ∀ j ∈ range (H + 1), ∑ l ∈ range (H - j + 1), t (j + l) * ((2 * (i : ℚ) + 3) * (certB i j * rq H t i l)) =
      ∑ l ∈ range (H - i + 1), if j < i + 1 then t (j + l) * ((2 * (i : ℚ) + 3) * (certB i j * rq H t i l)) else 0 := by
    intro j hj
    by_cases h : j < i + 1
    · simp only [h, ↓reduceIte]
      refine (sum_subset (range_mono (by omega)) fun l _ hl => ?_).symm
      have : ¬ l < H - i + 1 := by simpa using hl
      unfold rq trc; rw [ite_eq_right (by omega)]; ring
    · simp only [h, ↓reduceIte, sum_const_zero]
      exact sum_eq_zero fun l _ => by rw [certB_zero (by omega)]; ring
  rw [sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_range.1 hl
  rw [← sum_filter, show (range (H + 1)).filter (fun j => j < i + 1) = range (i + 1) by
    ext j; simp only [mem_filter, mem_range]; omega]
  have h3 : rq H t i l = ∑ j ∈ range (i + 1), certB i j * t (j + l) := by
    unfold rq trc; rw [ite_eq_left (by omega)]; exact cv_row t i l
  have h4 : ∑ j ∈ range (i + 1), t (j + l) * ((2 * (i : ℚ) + 3) * (certB i j * rq H t i l)) =
      (2 * (i : ℚ) + 3) * rq H t i l * ∑ j ∈ range (i + 1), certB i j * t (j + l) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h4, ← h3]; unfold certx; rw [← h3]
  have : (2 * (i : ℚ) + 3) ≠ 0 := by positivity
  field_simp

end LowerDegrees.Disk
