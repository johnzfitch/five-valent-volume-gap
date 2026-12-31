/-
The first interval check of Section 6, `FirstStepCheck`, in the kernel: on each of 24 intervals the
expression is bounded by its monotone parts, with rational bounds for the square roots.
-/
import SharpSlope.ExtFirst

namespace SharpSlope

open Finset

/-- Rational data for the interval `[lo, hi]`: bounds `dl ≤ d ≤ dh`, `Ql ≤ Q`, `Rl ≤ √(8Q)`. -/
structure Box where
  (lo hi dl dh Ql Rl : ℚ)

/-- Rational lower bounds for `√i`, `2 ≤ i ≤ 10`. -/
def cq : ℕ → ℚ
  | 2 => 141421 / 100000
  | 3 => 173205 / 100000
  | 4 => 200000 / 100000
  | 5 => 223606 / 100000
  | 6 => 244948 / 100000
  | 7 => 264575 / 100000
  | 8 => 282842 / 100000
  | 9 => 300000 / 100000
  | 10 => 316227 / 100000
  | _ => 1

namespace Box
variable (B : Box)

def hl : ℚ := B.lo ^ 4
def hh : ℚ := B.hi ^ 4

/-- Upper bound for `P_i`. -/
def cP : ℕ → ℚ
  | 0 => 1
  | i + 1 => cP i * ((1 - B.dl) / (1 + B.dl) * ((2 - (i + 2) * B.hl) / (2 + (i + 1) * B.hl)))

/-- Upper bound for `L_i`. -/
def cL (i : ℕ) : ℚ := 3 / 20 / ((i + 1) * (cq (i + 2) + cq (i + 1))) +
  B.hi / 2 * (2 * (i + 1) / ((2 * i + 1) * (2 * i + 3)) +
    (i + 1) * B.hh * (3 / 2 - 1 / (2 * (2 * i + 1) * (2 * i + 3))) + (i + 2) * B.hh)

/-- Upper bound for `T_8`. -/
def cT : ℚ := 3 / 20 / 3 + (1 - B.dl) / (8 * B.Rl) +
  B.hi / 2 * (1 - B.dl) * (1 + (56 * B.dh + 3 * (1 + B.dh)) / (4 * B.Ql ^ 2))

def cU : ℚ := 3 / 20 * (141422 / 100000) + B.hi * ((1 + 2 * B.hh) / 3 + (B.dh + B.hh)) +
  (B.cP 1 * (B.cL 1 + B.hi * B.dh) + B.cP 2 * (B.cL 2 + B.hi * B.dh) +
   B.cP 3 * (B.cL 3 + B.hi * B.dh) + B.cP 4 * (B.cL 4 + B.hi * B.dh) +
   B.cP 5 * (B.cL 5 + B.hi * B.dh) + B.cP 6 * (B.cL 6 + B.hi * B.dh) +
   B.cP 7 * (B.cL 7 + B.hi * B.dh) + B.cP 8 * (B.cL 8 + B.hi * B.dh)) + B.cP 8 * B.cT

/-- The test of one interval. -/
def Test : Prop := 0 ≤ B.lo ∧ 0 ≤ B.hi ∧ B.hh ≤ 1 / 20 ∧ 0 ≤ B.dl ∧ B.dl ≤ 1 ∧ 0 ≤ B.dh ∧
  B.dl ^ 2 ≤ 3 * B.hl - 9 * B.hl ^ 2 / 4 ∧ 3 * B.hh - 9 * B.hh ^ 2 / 4 ≤ B.dh ^ 2 ∧
  0 < B.Ql ∧ B.Ql ^ 2 ≤ 3 - 9 * B.hh / 4 ∧ 0 < B.Rl ∧ B.Rl ^ 2 ≤ 8 * B.Ql ∧
  (1 - B.hl / 2) * B.cU < 579 / 1000 * (1 + B.dl)

instance : Decidable B.Test := by unfold Test; infer_instance

end Box

def boxes : List Box :=
  [⟨0 / 1024, 126 / 1024, 0 / 100000, 2623 / 100000, 173190 / 100000, 372225 / 100000⟩,
   ⟨126 / 1024, 172 / 1024, 2622 / 100000, 4886 / 100000, 173153 / 100000, 372185 / 100000⟩,
   ⟨172 / 1024, 207 / 1024, 4885 / 100000, 7074 / 100000, 173096 / 100000, 372124 / 100000⟩,
   ⟨207 / 1024, 237 / 1024, 7073 / 100000, 9269 / 100000, 173018 / 100000, 372040 / 100000⟩,
   ⟨237 / 1024, 264 / 1024, 9268 / 100000, 11494 / 100000, 172917 / 100000, 371932 / 100000⟩,
   ⟨264 / 1024, 289 / 1024, 11493 / 100000, 13764 / 100000, 172792 / 100000, 371797 / 100000⟩,
   ⟨289 / 1024, 312 / 1024, 13763 / 100000, 16028 / 100000, 172644 / 100000, 371638 / 100000⟩,
   ⟨312 / 1024, 333 / 1024, 16027 / 100000, 18240 / 100000, 172477 / 100000, 371458 / 100000⟩,
   ⟨333 / 1024, 352 / 1024, 18239 / 100000, 20360 / 100000, 172295 / 100000, 371262 / 100000⟩,
   ⟨352 / 1024, 369 / 1024, 20359 / 100000, 22349 / 100000, 172106 / 100000, 371059 / 100000⟩,
   ⟨369 / 1024, 385 / 1024, 22348 / 100000, 24300 / 100000, 171902 / 100000, 370839 / 100000⟩,
   ⟨385 / 1024, 399 / 1024, 24299 / 100000, 26069 / 100000, 171701 / 100000, 370622 / 100000⟩,
   ⟨399 / 1024, 411 / 1024, 26068 / 100000, 27630 / 100000, 171511 / 100000, 370417 / 100000⟩,
   ⟨411 / 1024, 422 / 1024, 27629 / 100000, 29097 / 100000, 171321 / 100000, 370211 / 100000⟩,
   ⟨422 / 1024, 431 / 1024, 29096 / 100000, 30321 / 100000, 171154 / 100000, 370031 / 100000⟩,
   ⟨431 / 1024, 439 / 1024, 30320 / 100000, 31429 / 100000, 170996 / 100000, 369860 / 100000⟩,
   ⟨439 / 1024, 446 / 1024, 31428 / 100000, 32411 / 100000, 170851 / 100000, 369703 / 100000⟩,
   ⟨446 / 1024, 452 / 1024, 32410 / 100000, 33264 / 100000, 170721 / 100000, 369562 / 100000⟩,
   ⟨452 / 1024, 457 / 1024, 33263 / 100000, 33981 / 100000, 170608 / 100000, 369440 / 100000⟩,
   ⟨457 / 1024, 461 / 1024, 33980 / 100000, 34560 / 100000, 170516 / 100000, 369341 / 100000⟩,
   ⟨461 / 1024, 464 / 1024, 34559 / 100000, 34997 / 100000, 170444 / 100000, 369263 / 100000⟩,
   ⟨464 / 1024, 467 / 1024, 34996 / 100000, 35436 / 100000, 170372 / 100000, 369185 / 100000⟩,
   ⟨467 / 1024, 470 / 1024, 35435 / 100000, 35877 / 100000, 170298 / 100000, 369104 / 100000⟩,
   ⟨470 / 1024, 472 / 1024, 35876 / 100000, 36172 / 100000, 170247 / 100000, 369049 / 100000⟩]

theorem boxes_test : ∀ B ∈ boxes, B.Test := by decide +kernel

/-- The intervals cover `[0, 59/128]`. -/
theorem boxes_cover {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 59 / 128) :
    ∃ B ∈ boxes, (B.lo : ℝ) ≤ τ ∧ τ ≤ (B.hi : ℝ) := by
  have key : ∀ (l : List Box) (e : ℚ), l.IsChain (fun A B => A.hi = B.lo) → (∀ B ∈ l.head?, (B.lo : ℝ) ≤ τ) →
      (l.getLast?.map Box.hi = some e) → τ ≤ (e : ℝ) → ∃ B ∈ l, (B.lo : ℝ) ≤ τ ∧ τ ≤ (B.hi : ℝ) := by
    intro l
    induction l with
    | nil => intro e _ _ h; simp at h
    | cons A l ih =>
      intro e hc hh hl he
      have hA : (A.lo : ℝ) ≤ τ := hh A (by simp)
      rcases le_total τ (A.hi : ℝ) with h | h
      · exact ⟨A, by simp, hA, h⟩
      · cases l with
        | nil =>
          have : A.hi = e := by simpa using hl
          exact ⟨A, by simp, hA, by rw [this]; exact he⟩
        | cons A' l =>
          rw [List.isChain_cons_cons] at hc
          obtain ⟨B, hB, h2⟩ := ih e hc.2 (fun B hB => by
            have : A' = B := by simpa using hB
            rw [← this, ← hc.1]; exact h) (by simpa using hl) he
          exact ⟨B, List.mem_cons_of_mem _ hB, h2⟩
  refine key boxes (59 / 128) (by decide +kernel) ?_ (by decide +kernel) (by push_cast; exact h1)
  intro B hB
  have : B.lo = 0 := by
    have h : ∀ B ∈ boxes.head?, B.lo = 0 := by decide +kernel
    exact h B hB
  rw [this]; simpa using h0

/-! ### Soundness -/

theorem cq_le {i : ℕ} (h2 : 2 ≤ i) (h10 : i ≤ 10) : 0 < (cq i : ℝ) ∧ (cq i : ℝ) ≤ √i := by
  have h : ∀ j ∈ Icc 2 10, 0 < cq j ∧ cq j ^ 2 ≤ j := by decide +kernel
  obtain ⟨a, b⟩ := h i (by rw [mem_Icc]; exact ⟨h2, h10⟩)
  exact ⟨by exact_mod_cast a, Real.le_sqrt_of_sq_le (by exact_mod_cast b)⟩

theorem cL_sound {B : Box} {τ : ℝ} (t0 : 0 ≤ τ) (hh : τ ≤ (B.hi : ℝ)) (t2 : τ ^ 4 ≤ (B.hh : ℝ)) {i : ℕ}
    (h1 : 1 ≤ i) (h8 : i ≤ 8) : 0 ≤ fL τ i ∧ fL τ i ≤ (B.cL i : ℝ) := by
  obtain ⟨q1, q2⟩ := cq_le (i := i + 2) (by omega) (by omega)
  obtain ⟨q3, q4⟩ := cq_le (i := i + 1) (by omega) (by omega)
  push_cast at q2 q4
  have h0 : 0 ≤ τ ^ 4 := by positivity
  unfold fL Box.cL fb
  push_cast
  generalize τ ^ 4 = h at *
  generalize (B.hh : ℝ) = hu at *
  generalize (B.hi : ℝ) = τu at *
  generalize (cq (i + 2) : ℝ) = x at *
  generalize (cq (i + 1) : ℝ) = y at *
  have hc : (0 : ℝ) ≤ 3 / 2 - 1 / (2 * (2 * i + 1) * (2 * i + 3)) := by
    have : (1 : ℝ) / (2 * (2 * i + 1) * (2 * i + 3)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [(by positivity : (0 : ℝ) ≤ i)]
    linarith
  generalize (3 : ℝ) / 2 - 1 / (2 * (2 * i + 1) * (2 * i + 3)) = w at *
  have c : (3 : ℝ) / 20 / ((i + 1) * (√(i + 2) + √(i + 1))) ≤ 3 / 20 / ((i + 1) * (x + y)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have e1 : ((i : ℝ) + 1) * h * w ≤ (i + 1) * hu * w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t2 (by positivity)) hc
  have e2 : ((i : ℝ) + 2) * h ≤ (i + 2) * hu := mul_le_mul_of_nonneg_left t2 (by positivity)
  refine ⟨by positivity, add_le_add c (mul_le_mul (by linarith) (by linarith) (by positivity)
    (by linarith))⟩

set_option maxHeartbeats 800000 in
-- one long chain of monotone estimates
theorem box_sound {B : Box} (hB : B.Test) {τ : ℝ} (hl : (B.lo : ℝ) ≤ τ) (hh : τ ≤ (B.hi : ℝ)) :
    (1 - τ ^ 4 / 2) * firstU τ / (1 + fd τ) < 579 / 1000 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := hB
  have b1 : (0 : ℝ) ≤ B.lo := by exact_mod_cast a1
  have b3 : (B.hh : ℝ) ≤ 1 / 20 := by
    have := (Rat.cast_le (K := ℝ)).2 a3
    push_cast at this; exact this
  have b4 : (0 : ℝ) ≤ B.dl := by exact_mod_cast a4
  have b5 : (B.dl : ℝ) ≤ 1 := by exact_mod_cast a5
  have b6 : (0 : ℝ) ≤ B.dh := by exact_mod_cast a6
  have b7 : (B.dl : ℝ) ^ 2 ≤ 3 * B.hl - 9 * B.hl ^ 2 / 4 := by exact_mod_cast a7
  have b8 : 3 * (B.hh : ℝ) - 9 * B.hh ^ 2 / 4 ≤ B.dh ^ 2 := by exact_mod_cast a8
  have b9 : (0 : ℝ) < B.Ql := by exact_mod_cast a9
  have b10 : (B.Ql : ℝ) ^ 2 ≤ 3 - 9 * B.hh / 4 := by exact_mod_cast a10
  have b11 : (0 : ℝ) < B.Rl := by exact_mod_cast a11
  have b12 : (B.Rl : ℝ) ^ 2 ≤ 8 * B.Ql := by exact_mod_cast a12
  have b13 : (1 - (B.hl : ℝ) / 2) * B.cU < 579 / 1000 * (1 + B.dl) := by
    have := (Rat.cast_lt (K := ℝ)).2 a13
    push_cast at this; exact this
  have t0 : 0 ≤ τ := b1.trans hl
  have t1 : (B.hl : ℝ) ≤ τ ^ 4 := by
    unfold Box.hl; push_cast; exact pow_le_pow_left₀ b1 hl 4
  have t2 : τ ^ 4 ≤ (B.hh : ℝ) := by
    unfold Box.hh; push_cast; exact pow_le_pow_left₀ t0 hh 4
  have t3 : (0 : ℝ) ≤ B.hl := by unfold Box.hl; push_cast; positivity
  have h0 : 0 ≤ τ ^ 4 := by positivity
  have hhi : (0 : ℝ) ≤ B.hi := t0.trans hh
  -- `Q` and `d`
  have hQ2 : fQ τ ^ 2 = 3 - 9 * τ ^ 4 / 4 := Real.sq_sqrt (by linarith)
  have hQ : (B.Ql : ℝ) ≤ fQ τ := Real.le_sqrt_of_sq_le (by linarith)
  have hQ0 : 0 < fQ τ := b9.trans_le hQ
  have hd2 : fd τ ^ 2 = 3 * τ ^ 4 - 9 * (τ ^ 4) ^ 2 / 4 := by
    have : fd τ ^ 2 = τ ^ 4 * fQ τ ^ 2 := by unfold fd; ring
    rw [this, hQ2]; ring
  have hd0 : 0 ≤ fd τ := mul_nonneg (by positivity) hQ0.le
  have hdl : (B.dl : ℝ) ≤ fd τ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero hd0 ?_
    rw [hd2]; nlinarith
  have hdh : fd τ ≤ B.dh := by
    refine le_of_pow_le_pow_left₀ two_ne_zero b6 ?_
    rw [hd2]; nlinarith
  have hd1 : fd τ ≤ 1 := by
    refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_one ?_
    rw [hd2]; nlinarith
  have hρ0 : 0 ≤ fρ τ := div_nonneg (by linarith) (by linarith)
  have hρ : fρ τ ≤ (1 - B.dl) / (1 + B.dl) := by
    unfold fρ; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  -- `P_i`
  have hP : ∀ i ≤ 8, 0 ≤ fP τ i ∧ fP τ i ≤ (B.cP i : ℝ) := by
    intro i
    induction i with
    | zero => intro _; simp [fP, Box.cP]
    | succ i ih =>
      intro hi
      obtain ⟨p0, p1⟩ := ih (by omega)
      have hi' : (i : ℝ) + 1 ≤ 8 := by exact_mod_cast hi
      have hi0 : (0 : ℝ) ≤ i := by positivity
      have r0 : 0 ≤ fR τ (i + 1) := by
        unfold fR; push_cast
        exact div_nonneg (by nlinarith) (by positivity)
      have r1 : fR τ (i + 1) ≤ (2 - (i + 2) * B.hl) / (2 + (i + 1) * B.hl) := by
        unfold fR; push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [fP_succ]
      refine ⟨by positivity, ?_⟩
      unfold Box.cP; push_cast
      exact mul_le_mul p1 (mul_le_mul hρ r1 r0 (hρ0.trans hρ)) (by positivity) (p0.trans p1)
  -- `L_i`
  have hL : ∀ i, 1 ≤ i → i ≤ 8 → 0 ≤ fL τ i ∧ fL τ i ≤ (B.cL i : ℝ) :=
    fun i h1 h8 => cL_sound t0 hh t2 h1 h8
  have hterm : ∀ i, 1 ≤ i → i ≤ 8 → fP τ i * (fL τ i + τ * fd τ) ≤
      B.cP i * (B.cL i + B.hi * B.dh) := by
    intro i h1 h8
    obtain ⟨p0, p1⟩ := hP i h8
    obtain ⟨l0, l1⟩ := hL i h1 h8
    have := mul_le_mul hh hdh hd0 hhi
    exact mul_le_mul p1 (by linarith) (by positivity) (p0.trans p1)
  -- the tail
  have hT : 0 ≤ fT τ ∧ fT τ ≤ (B.cT : ℝ) := by
    have hR : (B.Rl : ℝ) ≤ √(8 * fQ τ) := Real.le_sqrt_of_sq_le (by linarith)
    have hd1' : 0 ≤ 1 - fd τ := by linarith
    have hdl' : (0 : ℝ) ≤ 1 - B.dl := by linarith
    unfold fT Box.cT
    refine ⟨by positivity, ?_⟩
    push_cast
    gcongr
  have hs2 : √2 ≤ 141422 / 100000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hU : firstU τ ≤ (B.cU : ℝ) := by
    rw [firstU_eq, sum_Icc_one]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd]
    have e := mul_le_mul (hP 8 le_rfl).2 hT.2 hT.1 ((hP 8 le_rfl).1.trans (hP 8 le_rfl).2)
    have e2 : τ * ((1 + 2 * τ ^ 4) / 3 + (fd τ + τ ^ 4)) ≤
        B.hi * ((1 + 2 * B.hh) / 3 + (B.dh + B.hh)) :=
      mul_le_mul hh (by linarith) (by positivity) hhi
    have i1 := hterm 1 (by norm_num) (by norm_num)
    have i2 := hterm 2 (by norm_num) (by norm_num)
    have i3 := hterm 3 (by norm_num) (by norm_num)
    have i4 := hterm 4 (by norm_num) (by norm_num)
    have i5 := hterm 5 (by norm_num) (by norm_num)
    have i6 := hterm 6 (by norm_num) (by norm_num)
    have i7 := hterm 7 (by norm_num) (by norm_num)
    have i8 := hterm 8 (by norm_num) (by norm_num)
    unfold Box.cU
    push_cast
    linarith
  have hU0 : 0 ≤ firstU τ := by
    rw [firstU_eq]
    have : 0 ≤ ∑ i ∈ Icc 1 8, fP τ i * (fL τ i + τ * fd τ) := sum_nonneg fun i hi => by
      rw [mem_Icc] at hi
      have := (hL i hi.1 hi.2).1
      have := (hP i hi.2).1
      positivity
    have := mul_nonneg (hP 8 le_rfl).1 hT.1
    positivity
  rw [div_lt_iff₀ (by linarith)]
  have f1 := mul_le_mul (by linarith : 1 - τ ^ 4 / 2 ≤ 1 - (B.hl : ℝ) / 2) hU hU0 (by linarith)
  linarith

/-- **The first interval check of Section 6.** -/
theorem firstStepCheck : FirstStepCheck := by
  intro τ h0 h1
  obtain ⟨B, hB, h2, h3⟩ := boxes_cover h0 h1
  exact box_sound (boxes_test B hB) h2 h3

end SharpSlope
