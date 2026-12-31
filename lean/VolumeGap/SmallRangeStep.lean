/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: one pivot of the elimination, and the
quadratic form of the window.
-/
import VolumeGap.SmallRangePivot

namespace VolumeGap.SmallRange

open Finset

/-- The factor of the pivot `m + 128`. -/
def qf (m : ℕ) : ℕ := Nat.succ (Nat.div 17179869184 (Nat.add m 128))

lemma qf_le (m : ℕ) : qf m ≤ 2 ^ 27 + 1 := by
  unfold qf
  have : 17179869184 / (m + 128) ≤ 17179869184 / 128 := Nat.div_le_div_left (by omega) (by norm_num)
  change 17179869184 / (m + 128) + 1 ≤ _
  omega

lemma qf_mul (m : ℕ) : (1 : ℝ) ≤ qf m / 2 ^ 34 * (m + 128) := by
  have h : 17179869184 < (17179869184 / (m + 128) + 1) * (m + 128) := by
    have := Nat.lt_div_mul_add (a := 17179869184) (show 0 < m + 128 by omega)
    linarith
  have h1 : (17179869184 : ℝ) < qf m * (m + 128) := by
    change (17179869184 : ℝ) < ((17179869184 / (m + 128) + 1 : ℕ) : ℝ) * (m + 128)
    exact_mod_cast h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

lemma ent_abs {n lam m : ℕ} {v : ℕ → ℕ} (hv : ∀ i < n + 1, v i < 2 ^ 25) (hm : v n = m + 1 + (lam + 16777343)) {i : ℕ}
    (hi : i < n + 1) : |ent n lam v i| ≤ 2 ^ 24 := by
  have h1 := hv i hi
  unfold ent
  rw [abs_le]
  split_ifs with h
  · subst h; push_cast; constructor <;> omega
  · constructor <;> omega

/-- One pivot. -/
lemma piv_win {n E lam m : ℕ} {e : ℕ → ℕ → ℤ} {v : ℕ → ℕ} (h : Win n E e) (hb : Bd n e) (hn1 : 1 ≤ n) (hn : n ≤ 20)
    (hv : ∀ i < n + 1, v i < 2 ^ 25) (hm : v n = m + 1 + (lam + 16777343)) {u : ℕ} (hu : u = lan 81 (n + 1) v) :
    ∃ f : ℕ → ℕ → ℤ, Win n (Nat.shiftLeft (Nat.land (Nat.sub E (Nat.mul (Nat.mul (qf m)
        (Nat.sub u (16777216 * ones 81 (n + 1) + Nat.shiftLeft lam (81 * n))))
        (Nat.sub (Nat.land (Nat.mul u (ones (81 * n) (n + 1))) (2417851639229258349412351 * ones (81 * (n + 1)) (n + 1)))
          (16777216 * ones (81 * (n + 1)) (n + 1) + Nat.shiftLeft lam (81 * (n + 1) * n)))))
        (2417851639229241169543168 * (ones 81 n * ones (81 * (n + 1)) n))) (81 * (n + 2)) +
      (1208925819614629174706176 * (ones 81 (n + 1) + ones (81 * (n + 1)) (n + 1) - 1) + m)) (shf f) ∧ Bd n (shf f) ∧
      ∀ i < n, ∀ j < n, |(f i j : ℝ) - (e i j - qf m / 2 ^ 34 * (ent n lam v i * ent n lam v j))| ≤ 1 := by
  obtain ⟨g, hg, rfl⟩ := h
  subst hu
  have hbias : 16777216 + lam + 1 ≤ v n := by omega
  have hmlt : m < 2 ^ 34 := by have := hv n (by omega); omega
  rw [col_lanes hn1 hn hv]
  set w := ent n lam v with hw
  have hX : ((Nat.mul (Nat.mul (qf m) (Nat.sub (lan 81 (n + 1) v) (16777216 * ones 81 (n + 1) + Nat.shiftLeft lam (81 * n))))
      (Nat.sub (lan (81 * (n + 1)) (n + 1) v) (16777216 * ones (81 * (n + 1)) (n + 1) +
        Nat.shiftLeft lam (81 * (n + 1) * n))) : ℕ) : ℤ) =
      ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1), (qf m * (w i * w j)) * 2 ^ (81 * i + 81 * (n + 1) * j) := by
    change ((qf m * Nat.sub _ _ * Nat.sub _ _ : ℕ) : ℤ) = _
    rw [Nat.cast_mul, Nat.cast_mul, sub_bias (by norm_num) hbias, sub_bias (by omega) hbias, mul_assoc, sum_mul_sum, sum_comm,
      mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_add]; ring
  have hq : ∀ i < n + 1, ∀ j < n + 1, |(qf m : ℤ) * (w i * w j)| ≤ (2 ^ 27 + 1) * 2 ^ 48 := fun i hi j hj => by
    rw [abs_mul, abs_mul, Nat.abs_cast]
    have h1 := ent_abs hv hm hi
    have h2 := ent_abs hv hm hj
    have h3 : (qf m : ℤ) ≤ 2 ^ 27 + 1 := by exact_mod_cast qf_le m
    calc (qf m : ℤ) * (|w i| * |w j|) ≤ (2 ^ 27 + 1) * (2 ^ 24 * 2 ^ 24) := by gcongr
      _ = _ := by norm_num
  have hwl : ∀ i < n + 1, ∀ j < n + 1, (wl e g i j : ℤ) = 2 ^ 80 + 2 ^ 34 * e i j + if i = 0 ∧ j = 0 then (g : ℤ) else 0 :=
    fun i hi j hj => by
      have h1 := abs_le.1 (hb.small hn (Nat.lt_succ_iff.1 hi) (Nat.lt_succ_iff.1 hj))
      unfold wl
      rw [Nat.cast_add, Nat.cast_mul, Int.toNat_of_nonneg (by omega)]
      split_ifs <;> push_cast <;> ring
  set y : ℕ → ℕ → ℤ := fun i j => (wl e g i j : ℤ) - qf m * (w i * w j) with hy
  have hy0 : ∀ i < n + 1, ∀ j < n + 1, 0 ≤ y i j ∧ y i j < 2 ^ 81 := fun i hi j hj => by
    have h1 := abs_le.1 (hb.small hn (Nat.lt_succ_iff.1 hi) (Nat.lt_succ_iff.1 hj))
    have h2 := abs_le.1 (hq i hi j hj)
    simp only [hy]
    rw [hwl i hi j hj]
    generalize (qf m : ℤ) * (w i * w j) = t at h2 ⊢
    split_ifs <;> constructor <;> omega
  rw [L2_sub hX fun i hi j hj => (hy0 i hi j hj).1, step_mask fun i hi j hj => by
    have := hy0 i hi j hj; simp only [hy] at this; omega]
  set f : ℕ → ℕ → ℤ := fun i j => (2 ^ 34 * e i j - qf m * (w i * w j) + if i = 0 ∧ j = 0 then (g : ℤ) else 0) / 2 ^ 34 with hf
  have hfe : ∀ i < n, ∀ j < n, 2 ^ 34 * f i j ≤ 2 ^ 34 * e i j - qf m * (w i * w j) + (if i = 0 ∧ j = 0 then (g : ℤ) else 0) ∧
      2 ^ 34 * e i j - qf m * (w i * w j) + (if i = 0 ∧ j = 0 then (g : ℤ) else 0) < 2 ^ 34 * f i j + 2 ^ 34 :=
    fun i _ j _ => by simp only [hf]; constructor <;> omega
  have hg' : ∀ i j : ℕ, 0 ≤ (if i = 0 ∧ j = 0 then (g : ℤ) else 0) ∧ (if i = 0 ∧ j = 0 then (g : ℤ) else 0) < 2 ^ 34 :=
    fun i j => by split_ifs <;> constructor <;> omega
  refine ⟨f, ⟨m, hmlt, L2_congr fun i hi j hj => nxt_wl (fun i hi j hj => ?_) hi hj⟩, hb.shf (fun i j => ?_) fun i hi j hj => ?_,
    fun i hi j hj => ?_⟩
  · rw [ite_eq_left ⟨hi, hj⟩]
    have h0 := hy0 i (by omega) j (by omega)
    simp only [hy] at h0
    rw [hwl i (by omega) j (by omega)] at h0 ⊢
    have h1 := hfe i hi j hj
    generalize (qf m : ℤ) * (w i * w j) = t at h0 h1 ⊢
    omega
  · simp only [hf]
    rw [hb.symm i j, mul_comm (w i)]
    simp only [and_comm (a := i = 0)]
  · have h1 := hfe i hi j hj
    have h2 := abs_le.1 (hq i (by omega) j (by omega))
    have h3 := hg' i j
    have h4 := le_abs_self (e i j)
    have h5 := neg_abs_le (e i j)
    rw [abs_le]
    generalize (qf m : ℤ) * (w i * w j) = t at h1 h2 ⊢
    generalize |e i j| = a at h4 h5 ⊢
    constructor <;> omega
  · have h1 := hfe i hi j hj
    have h3 := hg' i j
    have h4 : (2 : ℝ) ^ 34 * f i j ≤ 2 ^ 34 * e i j - qf m * (w i * w j) + ((if i = 0 ∧ j = 0 then (g : ℤ) else 0 : ℤ) : ℝ) := by
      exact_mod_cast h1.1
    have h5 : (2 : ℝ) ^ 34 * e i j - qf m * (w i * w j) + ((if i = 0 ∧ j = 0 then (g : ℤ) else 0 : ℤ) : ℝ) < 2 ^ 34 * f i j + 2 ^ 34 := by
      exact_mod_cast h1.2
    have h6 : (0 : ℝ) ≤ ((if i = 0 ∧ j = 0 then (g : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast h3.1
    have h7 : ((if i = 0 ∧ j = 0 then (g : ℤ) else 0 : ℤ) : ℝ) < 2 ^ 34 := by exact_mod_cast h3.2
    have e1 : (qf m : ℝ) / 2 ^ 34 * (w i * w j) = (qf m * (w i * w j)) / 2 ^ 34 := by ring
    rw [e1, abs_le]
    constructor
    · rw [neg_le_sub_iff_le_add, sub_le_iff_le_add, ← sub_le_iff_le_add']
      have : (2 : ℝ) ^ 34 * (e i j - (f i j + 1)) ≤ 2 ^ 34 * (qf m * (w i * w j) / 2 ^ 34) := by
        rw [mul_div_cancel₀ _ (by positivity)]; linarith
      have := le_of_mul_le_mul_left this (by positivity)
      linarith
    · have : (2 : ℝ) ^ 34 * (qf m * (w i * w j) / 2 ^ 34) ≤ 2 ^ 34 * (1 + e i j - f i j) := by
        rw [mul_div_cancel₀ _ (by positivity)]; linarith
      have := le_of_mul_le_mul_left this (by positivity)
      linarith

/-! ### The quadratic form -/

/-- Elimination of one variable: `d x² + 2 x ∑ w z + ∑ e z z ≥ ∑ f z z - n ∑ z²`. -/
lemma elim_form {n : ℕ} {e f : ℕ → ℕ → ℝ} {w z : ℕ → ℝ} {d q x : ℝ} (hq : 1 ≤ q * d) (hd : 0 < d)
    (hf : ∀ i < n, ∀ j < n, |f i j - (e i j - q * (w i * w j))| ≤ 1) :
    ∑ i ∈ range n, ∑ j ∈ range n, f i j * (z i * z j) - n * ∑ i ∈ range n, z i ^ 2 ≤
      d * x ^ 2 + 2 * x * ∑ i ∈ range n, w i * z i + ∑ i ∈ range n, ∑ j ∈ range n, e i j * (z i * z j) := by
  have h1 : ∑ i ∈ range n, ∑ j ∈ range n, f i j * (z i * z j) ≤ ∑ i ∈ range n, ∑ j ∈ range n, e i j * (z i * z j) -
      q * (∑ i ∈ range n, w i * z i) ^ 2 + (∑ i ∈ range n, |z i|) ^ 2 := by
    rw [pow_two, pow_two, sum_mul_sum, sum_mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    have h2 := hf i (mem_range.1 hi) j (mem_range.1 hj)
    have h3 : (f i j - (e i j - q * (w i * w j))) * (z i * z j) ≤ 1 * (|z i| * |z j|) := by
      rw [← abs_mul]
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    linarith
  have h4 : (∑ i ∈ range n, |z i|) ^ 2 ≤ n * ∑ i ∈ range n, z i ^ 2 := by
    have := _root_.sq_sum_le_card_mul_sum_sq (s := range n) (f := fun i => |z i|)
    simpa using this
  have h5 : 0 ≤ d * x ^ 2 + 2 * x * ∑ i ∈ range n, w i * z i + q * (∑ i ∈ range n, w i * z i) ^ 2 := by
    set s := ∑ i ∈ range n, w i * z i
    have h6 : 0 ≤ (d * x + s) ^ 2 := sq_nonneg _
    have h7 : 0 ≤ (q * d - 1) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h8 : 0 ≤ d * (d * x ^ 2 + 2 * x * s + q * s ^ 2) := by nlinarith
    exact (mul_nonneg_iff_of_pos_left hd).1 h8
  linarith

end VolumeGap.SmallRange
