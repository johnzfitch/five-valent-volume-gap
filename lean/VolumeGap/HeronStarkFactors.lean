/-
"The Volume Gap at Five-Valent Vertices", Lemma 6.4 (the cost of the rescaling): the statements
about sequences behind it. A positive sequence `f` with `f n f (n + 1) = (n + 1) (S - n)` is the
factor `φ` along the diagonals `d = n - s`, and `w` with `w n w (n + 1) = (n + 1) (S + 2 + n)` is
the factor `ω` along the antidiagonals `u = s + n`.
-/
import Mathlib.Analysis.Real.Pi.Wallis

namespace VolumeGap

open Finset

/-- A positive sequence with `g n * g (n + 2) = c n`. -/
noncomputable def stepTwo (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => c n / stepTwo c n

lemma stepTwo_pos {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) (n : ℕ) : 0 < stepTwo c n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [stepTwo]
  | one => simp [stepTwo]
  | more n h _ => rw [stepTwo]; exact div_pos (hc n) h

lemma stepTwo_mul {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) (n : ℕ) :
    stepTwo c n * stepTwo c (n + 2) = c n := by
  rw [stepTwo, mul_div_cancel₀ _ (stepTwo_pos hc n).ne']

section Phi

variable {S : ℕ} {f : ℕ → ℝ}

/-- The factors increase in steps of two up to the middle. -/
lemma phi_up (h0 : ∀ n ≤ S, 0 < f n) (hf : ∀ n < S, f n * f (n + 1) = ((n : ℝ) + 1) * (S - n))
    (n : ℕ) (hn : n ≤ S) (h : 2 * n ≤ S + 2) : f (n % 2) ≤ f n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih _ =>
    have h1 := ih (by omega) (by omega)
    rw [show (n + 2) % 2 = n % 2 by omega]
    refine h1.trans ?_
    have e1 := hf n (by omega)
    have e2 := hf (n + 1) (by omega)
    have p := h0 (n + 1) (by omega)
    have hS : 2 * ((n : ℝ) + 2) ≤ S + 2 := by exact_mod_cast h
    refine le_of_mul_le_mul_right ?_ p
    push_cast at e2
    nlinarith

/-- Reading the sequence from its other end. -/
lemma phi_rev (hf : ∀ n < S, f n * f (n + 1) = ((n : ℝ) + 1) * (S - n)) :
    ∀ n < S, f (S - n) * f (S - (n + 1)) = ((n : ℝ) + 1) * (S - n) := fun n hn => by
  obtain ⟨d, rfl⟩ : ∃ d, S = n + 1 + d := ⟨S - (n + 1), by omega⟩
  have := hf d (by omega)
  rw [show n + 1 + d - n = d + 1 by omega, show n + 1 + d - (n + 1) = d by omega, mul_comm, this]
  push_cast; ring

/-- For even `S` the two end values agree. -/
lemma phi_end_even (h0 : ∀ n ≤ S, 0 < f n)
    (hf : ∀ n < S, f n * f (n + 1) = ((n : ℝ) + 1) * (S - n)) (hS : Even S) :
    ∀ n ≤ S, f (S - n) = f n := by
  obtain ⟨r, rfl⟩ := hS
  have key : ∀ k ≤ r, f (r + r - (r - k)) = f (r - k) := by
    intro k
    induction k with
    | zero => intro _; congr 1; omega
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have e1 := hf (r - (k + 1)) (by omega)
      have e2 := phi_rev hf (r - (k + 1)) (by omega)
      rw [show r - (k + 1) + 1 = r - k by omega] at e1 e2
      rw [h1] at e2
      exact mul_right_cancel₀ (h0 (r - k) (by omega)).ne' (e2.trans e1.symm)
  intro n hn
  rcases le_total n r with h | h
  · have := key (r - n) (by omega)
    rwa [show r - (r - n) = n by omega] at this
  · have := key (n - r) (by omega)
    rw [show r - (n - r) = r + r - n by omega] at this
    rw [← this]; congr 1; omega

/-- For odd `S = 2K + 1` the end values of the two classes differ by Wallis's product. -/
lemma phi_end_odd {K : ℕ} (hS : S = 2 * K + 1) (h0 : ∀ n ≤ S, 0 < f n)
    (hf : ∀ n < S, f n * f (n + 1) = ((n : ℝ) + 1) * (S - n)) :
    f 0 * f S * ∏ l ∈ range K, 4 * ((l : ℝ) + 1) ^ 2 / (4 * ((l : ℝ) + 1) ^ 2 - 1) = S := by
  have step : ∀ j ≤ K, f (2 * j + 1) = f 1 * ((∏ i ∈ range j, (2 * (i : ℝ) + 3) / (2 * i + 2)) *
      ∏ i ∈ range j, (2 * ((K : ℝ) - 1 - i) + 1) / (2 * (K - 1 - i) + 2)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e1 := hf (2 * j + 1) (by omega)
      have e2 := hf (2 * j + 2) (by omega)
      have p1 := h0 (2 * j + 1) (by omega)
      have p2 := h0 (2 * j + 2) (by omega)
      have hK : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
      have hS' : (S : ℝ) = 2 * K + 1 := by rw [hS]; push_cast; ring
      rw [prod_range_succ, prod_range_succ]
      have : f (2 * (j + 1) + 1) = f (2 * j + 1) * ((2 * (j : ℝ) + 3) / (2 * j + 2) *
          ((2 * ((K : ℝ) - 1 - j) + 1) / (2 * (K - 1 - j) + 2))) := by
        have d1 : 2 * (j : ℝ) + 2 ≠ 0 := by positivity
        have d2 : 2 * ((K : ℝ) - 1 - j) + 2 ≠ 0 := by linarith
        rw [hS'] at e1 e2
        push_cast at e1 e2
        rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by ring]
        rw [show 2 * j + 1 + 1 = 2 * j + 2 by ring] at e1
        rw [div_mul_div_comm, mul_div_assoc', eq_div_iff (mul_ne_zero d1 d2)]
        refine mul_left_cancel₀ p2.ne' ?_
        linear_combination (2 * (j : ℝ) + 2) * (2 * (K - 1 - j) + 2) * e2
          - (2 * (j : ℝ) + 3) * (2 * (K - 1 - j) + 1) * e1
      rw [this, ih (by omega)]
      ring
  have h1 := step K le_rfl
  have hrefl : ∏ i ∈ range K, (2 * ((K : ℝ) - 1 - i) + 1) / (2 * (K - 1 - i) + 2)
      = ∏ i ∈ range K, (2 * (i : ℝ) + 1) / (2 * i + 2) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.1 hi
    rw [show ((K - 1 - i : ℕ) : ℝ) = K - 1 - i by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring]
    congr 1 <;> ring
  rw [hrefl, ← prod_mul_distrib] at h1
  have e0 := hf 0 (by omega)
  rw [← hS] at h1
  rw [h1]
  have : (∏ i ∈ range K, (2 * (i : ℝ) + 3) / (2 * i + 2) * ((2 * i + 1) / (2 * i + 2))) *
      ∏ l ∈ range K, 4 * ((l : ℝ) + 1) ^ 2 / (4 * ((l : ℝ) + 1) ^ 2 - 1) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    have d : 4 * ((i : ℝ) + 1) ^ 2 - 1 = (2 * i + 1) * (2 * i + 3) := by ring
    rw [d]
    field_simp
    ring
  rw [show ∀ a b c d : ℝ, a * (b * c) * d = a * b * (c * d) by intros; ring, this, mul_one]
  simpa using e0

/-- Wallis's product, in the form of the paper, is the one of Mathlib. -/
lemma wallis_prod_eq (K : ℕ) :
    ∏ l ∈ range K, 4 * ((l : ℝ) + 1) ^ 2 / (4 * ((l : ℝ) + 1) ^ 2 - 1) = Real.Wallis.W K := by
  refine prod_congr rfl fun i _ => ?_
  have d : 4 * ((i : ℝ) + 1) ^ 2 - 1 = (2 * i + 1) * (2 * i + 3) := by ring
  rw [d, div_mul_div_comm]
  congr 1; ring

lemma one_le_W (K : ℕ) : 1 ≤ Real.Wallis.W K := by
  induction K with
  | zero => simp [Real.Wallis.W]
  | succ K ih =>
    rw [Real.Wallis.W_succ]
    refine one_le_mul_of_one_le_of_one_le ih ?_
    rw [div_mul_div_comm, one_le_div (by positivity)]
    nlinarith

/-- **Lemma 6.4**, the factor `φ`: two values at places of different parity have product at least
`Φ_s`. -/
theorem phi_mul_ge (h0 : ∀ n ≤ S, 0 < f n)
    (hf : ∀ n < S, f n * f (n + 1) = ((n : ℝ) + 1) * (S - n)) {n k : ℕ} (hn : n ≤ S) (hk : k ≤ S)
    (hnk : (n + k) % 2 = 1) :
    (if Even S then (S : ℝ) else S / Real.Wallis.W ((S - 1) / 2)) ≤ f n * f k := by
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hS1 : 1 ≤ S := by omega
  have hΦ : (if Even S then (S : ℝ) else S / Real.Wallis.W ((S - 1) / 2)) ≤ S := by
    split_ifs
    · exact le_rfl
    · exact div_le_self hS0 (one_le_W _)
  have h0' : ∀ n ≤ S, 0 < f (S - n) := fun n _ => h0 _ (by omega)
  have hf' := phi_rev hf
  have up := phi_up h0 hf
  have dn := phi_up (f := fun n => f (S - n)) h0' hf'
  have e01 : f 0 * f 1 = S := by simpa using hf 0 (by omega)
  have eSS : f S * f (S - 1) = S := by simpa using hf' 0 (by omega)
  have p0 := h0 0 (by omega)
  have p1 := h0 1 hS1
  have pS := h0 S le_rfl
  have pS1 := h0 (S - 1) (by omega)
  wlog hle : n ≤ k generalizing n k
  · rw [mul_comm]; exact this hk hn (by omega) (by omega)
  have pn := h0 n hn
  have pk := h0 k hk
  by_cases h1 : 2 * k ≤ S + 2
  · -- both on the rising side
    refine hΦ.trans ?_
    have a := up n hn (by omega)
    have b := up k hk h1
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h] at a; rw [show k % 2 = 1 by omega] at b
      rw [← e01]; exact mul_le_mul a b p1.le pn.le
    · rw [h] at a; rw [show k % 2 = 0 by omega] at b
      rw [← e01, mul_comm (f 0)]; exact mul_le_mul a b p0.le pn.le
  have b := dn (S - k) (by omega) (by omega)
  rw [show S - (S - k) = k by omega] at b
  by_cases h2 : 2 * n ≤ S + 2
  · have a := up n hn h2
    by_cases hE : Even S
    · rw [ite_eq_left hE]
      have eS := phi_end_even h0 hf hE
      obtain ⟨r, hr⟩ := hE
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [h] at a; rw [show (S - k) % 2 = 1 by omega, eS 1 hS1] at b
        rw [← e01]; exact mul_le_mul a b p1.le pn.le
      · rw [h] at a; rw [show (S - k) % 2 = 0 by omega, eS 0 (by omega)] at b
        rw [← e01, mul_comm (f 0)]; exact mul_le_mul a b p0.le pn.le
    · rw [ite_eq_right hE]
      obtain ⟨K, hK⟩ := Nat.not_even_iff_odd.1 hE
      have eW := phi_end_odd hK h0 hf
      rw [wallis_prod_eq] at eW
      have hW := Real.Wallis.W_pos K
      have hW1 := one_le_W K
      rw [show (S - 1) / 2 = K by omega]
      have e0S : f 0 * f S = S / Real.Wallis.W K := by rw [← eW]; field_simp
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [h] at a; rw [show (S - k) % 2 = 0 by omega, Nat.sub_zero] at b
        rw [← e0S]; exact mul_le_mul a b pS.le pn.le
      · rw [h] at a; rw [show (S - k) % 2 = 1 by omega] at b
        have h3 : f 1 * f (S - 1) ≤ f n * f k := mul_le_mul a b pS1.le pn.le
        refine (div_le_self hS0 hW1).trans (le_trans ?_ h3)
        have hS' : (0 : ℝ) < S := by exact_mod_cast hS1
        have h4 : f 0 * f S ≤ S := e0S.trans_le (div_le_self hS0 hW1)
        have h5 : (f 0 * f S) * (f 1 * f (S - 1)) = S * S := by
          linear_combination (f S * f (S - 1)) * e01 + (S : ℝ) * eSS
        by_contra hcon
        push Not at hcon
        have := mul_lt_mul' h4 hcon (mul_pos p1 pS1).le hS'
        linarith
  · -- both on the falling side
    refine hΦ.trans ?_
    have a := dn (S - n) (by omega) (by omega)
    rw [show S - (S - n) = n by omega] at a
    rcases Nat.mod_two_eq_zero_or_one (S - n) with h | h
    · rw [h, Nat.sub_zero] at a; rw [show (S - k) % 2 = 1 by omega] at b
      rw [← eSS]; exact mul_le_mul a b pS1.le pn.le
    · rw [h] at a; rw [show (S - k) % 2 = 0 by omega, Nat.sub_zero] at b
      rw [← eSS, mul_comm (f S)]; exact mul_le_mul a b pS.le pn.le

end Phi

/-- **Lemma 6.4**, the factor `ω`: two values at places of different parity have product at least
`2s + 2`. -/
theorem omega_mul_ge {S : ℕ} {w : ℕ → ℝ} (h0 : ∀ n, 0 < w n)
    (hw : ∀ n, w n * w (n + 1) = ((n : ℝ) + 1) * (S + 2 + n)) {n k : ℕ} (hnk : (n + k) % 2 = 1) :
    (S : ℝ) + 2 ≤ w n * w k := by
  have up : ∀ n, w (n % 2) ≤ w n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih _ =>
      rw [show (n + 2) % 2 = n % 2 by omega]
      refine ih.trans ?_
      have e1 := hw n
      have e2 := hw (n + 1)
      refine le_of_mul_le_mul_right ?_ (h0 (n + 1))
      push_cast at e2
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
  have e01 : w 0 * w 1 = S + 2 := by simpa using hw 0
  have a := up n
  have b := up k
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [h] at a; rw [show k % 2 = 1 by omega] at b
    rw [← e01]; exact mul_le_mul a b (h0 1).le (h0 n).le
  · rw [h] at a; rw [show k % 2 = 0 by omega] at b
    rw [← e01, mul_comm (w 0)]; exact mul_le_mul a b (h0 0).le (h0 n).le

end VolumeGap
