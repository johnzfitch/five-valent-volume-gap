/-
The numerical constants of "What the Three Pairings Measure" and of "The Other Conserved Quantity": the tails of the series and the three values.
-/
import PairingMeasurements.ConstNum

namespace PairingMeasurements.ConstNum

open Filter Topology Finset

/-- A series between two telescoping series. -/
lemma tail_bounds {f Gl Gu : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hl : ∀ n, Gl n - Gl (n + 1) ≤ f n) (hu : ∀ n, f n ≤ Gu n - Gu (n + 1))
    (hGl : Tendsto Gl atTop (𝓝 0)) (hGu : Tendsto Gu atTop (𝓝 0)) : Summable f ∧ Gl 0 ≤ ∑' n, f n ∧ ∑' n, f n ≤ Gu 0 := by
  have h1 : ∀ n, ∑ i ∈ range n, f i ≤ Gu 0 - Gu n := fun n => by
    rw [← sum_range_sub' Gu n]; exact sum_le_sum fun i _ => hu i
  have h2 : ∀ n, Gl 0 - Gl n ≤ ∑ i ∈ range n, f i := fun n => by
    rw [← sum_range_sub' Gl n]; exact sum_le_sum fun i _ => hl i
  have h3 : Antitone Gu := antitone_nat_of_succ_le fun n => by linarith [hf n, hu n]
  have h4 : ∀ n, 0 ≤ Gu n := fun n => h3.le_of_tendsto hGu n
  have hs : Summable f := summable_of_sum_range_le (c := Gu 0) hf fun n => by linarith [h1 n, h4 n]
  have ht := hs.hasSum.tendsto_sum_nat
  refine ⟨hs, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto' (by simpa using hGl.const_sub (Gl 0)) ht h2
  · exact le_of_tendsto_of_tendsto' ht (by simpa using hGu.const_sub (Gu 0)) h1

/-- The telescoping functions. -/
noncomputable def poly (a b c d e x : ℝ) : ℝ := a * (1 / x ^ 1) + b * (1 / x ^ 2) + c * (1 / x ^ 3) + d * (1 / x ^ 4) + e * (1 / x ^ 5)

lemma tendsto_poly (a b c d e x : ℝ) : Tendsto (fun n : ℕ => poly a b c d e (x + n)) atTop (𝓝 0) := by
  unfold poly
  simpa only [mul_zero, add_zero, Nat.reduceAdd, zero_add] using ((((((tendsto_shift_pow x 0).const_mul a).add ((tendsto_shift_pow x 1).const_mul b)).add
    ((tendsto_shift_pow x 2).const_mul c)).add ((tendsto_shift_pow x 3).const_mul d)).add ((tendsto_shift_pow x 4).const_mul e))

/-- The term of the series for `C`, as a function of `x = l + 1`. -/
noncomputable def term (x : ℝ) : ℝ := lg x + 1 / (2 * x * (x - 1))

/-- The weight. -/
noncomputable def wt (x : ℝ) : ℝ := (2 * x - 1) / (x * (x - 1))

lemma wt_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ wt x := div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))

lemma low_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ 1 / (2 * x) + 1 / (12 * x ^ 2) - 1 / (120 * x ^ 4) + 1 / (2 * x * (x - 1)) := by
  have h1 : 1 / (120 * x ^ 4) ≤ 1 / (12 * x ^ 2) := one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ x ^ 2 - 1 by nlinarith)])
  have h2 : 0 ≤ 1 / (2 * x * (x - 1)) := one_div_nonneg.2 (mul_nonneg (by linarith) (by linarith))
  have h3 : 0 ≤ 1 / (2 * x) := one_div_nonneg.2 (by linarith)
  linarith

lemma term_bounds {x : ℝ} (hx : 2 ≤ x) : 1 / (2 * x) + 1 / (12 * x ^ 2) - 1 / (120 * x ^ 4) + 1 / (2 * x * (x - 1)) ≤ term x ∧
    term x ≤ 1 / (2 * x) + 1 / (12 * x ^ 2) + 1 / (2 * x * (x - 1)) :=
  ⟨by unfold term; linarith [le_lg (x := x) (by linarith)], by unfold term; linarith [lg_le (x := x) (by linarith)]⟩

lemma term_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ term x := (low_nonneg hx).trans (term_bounds hx).1

set_option maxHeartbeats 800000 in
lemma tail_C (n : ℕ) : poly 1 (4 / 3) (61 / 36) (21 / 10) (4517 / 1800) (20 + n) - poly 1 (4 / 3) (61 / 36) (21 / 10) (4517 / 1800) (20 + (n + 1 : ℕ)) ≤ wt (20 + n) * term (20 + n) ∧
    wt (20 + n) * term (20 + n) ≤ poly 1 (4 / 3) (61 / 36) (101 / 48) (221 / 72) (20 + n) - poly 1 (4 / 3) (61 / 36) (101 / 48) (221 / 72) (20 + (n + 1 : ℕ)) := by
  have hy : (0 : ℝ) ≤ n := n.cast_nonneg
  push_cast
  generalize (n : ℝ) = y at hy
  have h20 : 2 ≤ 20 + y := by linarith
  have b := term_bounds h20
  have w := wt_nonneg h20
  have e1 : 20 + (y + 1) = 21 + y := by ring
  have e2 : 20 + y - 1 = 19 + y := by ring
  rw [e1]
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left b.1 w), (mul_le_mul_of_nonneg_left b.2 w).trans ?_⟩
  · rw [← sub_nonneg, wt, poly, poly, e2]
    have : (2 * (20 + y) - 1) / ((20 + y) * (19 + y)) * (1 / (2 * (20 + y)) + 1 / (12 * (20 + y) ^ 2) - 1 / (120 * (20 + y) ^ 4) + 1 / (2 * (20 + y) * (19 + y))) -
        (1 * (1 / (20 + y) ^ 1) + 4 / 3 * (1 / (20 + y) ^ 2) + 61 / 36 * (1 / (20 + y) ^ 3) + 21 / 10 * (1 / (20 + y) ^ 4) + 4517 / 1800 * (1 / (20 + y) ^ 5) -
          (1 * (1 / (21 + y) ^ 1) + 4 / 3 * (1 / (21 + y) ^ 2) + 61 / 36 * (1 / (21 + y) ^ 3) + 21 / 10 * (1 / (21 + y) ^ 4) + 4517 / 1800 * (1 / (21 + y) ^ 5))) =
        (450 * y ^ 6 + 87090 * y ^ 5 + 6037160 * y ^ 4 + 206620505 * y ^ 3 + 3795227588 * y ^ 2 + 36021600159 * y + 139247403448) / (1800 * (20 + y) ^ 5 * (19 + y) ^ 2 * (21 + y) ^ 5) := by
      field_simp; ring
    rw [this]; positivity
  · rw [← sub_nonneg, wt, poly, poly, e2]
    have : (1 * (1 / (20 + y) ^ 1) + 4 / 3 * (1 / (20 + y) ^ 2) + 61 / 36 * (1 / (20 + y) ^ 3) + 101 / 48 * (1 / (20 + y) ^ 4) + 221 / 72 * (1 / (20 + y) ^ 5) -
          (1 * (1 / (21 + y) ^ 1) + 4 / 3 * (1 / (21 + y) ^ 2) + 61 / 36 * (1 / (21 + y) ^ 3) + 101 / 48 * (1 / (21 + y) ^ 4) + 221 / 72 * (1 / (21 + y) ^ 5))) -
        (2 * (20 + y) - 1) / ((20 + y) * (19 + y)) * (1 / (2 * (20 + y)) + 1 / (12 * (20 + y) ^ 2) + 1 / (2 * (20 + y) * (19 + y))) =
        (360 * y ^ 6 + 40542 * y ^ 5 + 1891547 * y ^ 4 + 46754753 * y ^ 3 + 644933963 * y ^ 2 + 4699560549 * y + 14102530222) / (144 * (20 + y) ^ 5 * (19 + y) ^ 2 * (21 + y) ^ 5) := by
      field_simp; ring
    rw [this]; positivity

set_option maxHeartbeats 800000 in
lemma tail_V (n : ℕ) : poly 0 (1 / 4) (13 / 18) (421 / 288) (4399 / 1800) (20 + n) - poly 0 (1 / 4) (13 / 18) (421 / 288) (4399 / 1800) (20 + (n + 1 : ℕ)) ≤ wt (20 + n) * term (20 + n) ^ 2 ∧
    wt (20 + n) * term (20 + n) ^ 2 ≤ poly 0 (1 / 4) (13 / 18) (421 / 288) (1079 / 360) (20 + n) - poly 0 (1 / 4) (13 / 18) (421 / 288) (1079 / 360) (20 + (n + 1 : ℕ)) := by
  have hy : (0 : ℝ) ≤ n := n.cast_nonneg
  push_cast
  generalize (n : ℝ) = y at hy
  have h20 : 2 ≤ 20 + y := by linarith
  have b := term_bounds h20
  have w := wt_nonneg h20
  have e1 : 20 + (y + 1) = 21 + y := by ring
  have e2 : 20 + y - 1 = 19 + y := by ring
  rw [e1]
  refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (low_nonneg h20) b.1 2) w), (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (term_nonneg h20) b.2 2) w).trans ?_⟩
  · rw [← sub_nonneg, wt, poly, poly, e2]
    have : (2 * (20 + y) - 1) / ((20 + y) * (19 + y)) * (1 / (2 * (20 + y)) + 1 / (12 * (20 + y) ^ 2) - 1 / (120 * (20 + y) ^ 4) + 1 / (2 * (20 + y) * (19 + y))) ^ 2 -
        (0 * (1 / (20 + y) ^ 1) + 1 / 4 * (1 / (20 + y) ^ 2) + 13 / 18 * (1 / (20 + y) ^ 3) + 421 / 288 * (1 / (20 + y) ^ 4) + 4399 / 1800 * (1 / (20 + y) ^ 5) -
          (0 * (1 / (21 + y) ^ 1) + 1 / 4 * (1 / (21 + y) ^ 2) + 13 / 18 * (1 / (21 + y) ^ 3) + 421 / 288 * (1 / (21 + y) ^ 4) + 4399 / 1800 * (1 / (21 + y) ^ 5))) =
        (3600 * y ^ 11 + 1118180 * y ^ 10 + 144482590 * y ^ 9 + 10631479222 * y ^ 8 + 503859955193 * y ^ 7 + 16311518904895 * y ^ 6 + 370347874113143 * y ^ 5 + 5921575237619167 * y ^ 4 +
          65530519001761387 * y ^ 3 + 479003737468722445 * y ^ 2 + 2084674154734177399 * y + 4097166794836545979) / (14400 * (20 + y) ^ 9 * (19 + y) ^ 3 * (21 + y) ^ 5) := by
      field_simp; ring
    rw [this]; positivity
  · rw [← sub_nonneg, wt, poly, poly, e2]
    have : (0 * (1 / (20 + y) ^ 1) + 1 / 4 * (1 / (20 + y) ^ 2) + 13 / 18 * (1 / (20 + y) ^ 3) + 421 / 288 * (1 / (20 + y) ^ 4) + 1079 / 360 * (1 / (20 + y) ^ 5) -
          (0 * (1 / (21 + y) ^ 1) + 1 / 4 * (1 / (21 + y) ^ 2) + 13 / 18 * (1 / (21 + y) ^ 3) + 421 / 288 * (1 / (21 + y) ^ 4) + 1079 / 360 * (1 / (21 + y) ^ 5))) -
        (2 * (20 + y) - 1) / ((20 + y) * (19 + y)) * (1 / (2 * (20 + y)) + 1 / (12 * (20 + y) ^ 2) + 1 / (2 * (20 + y) * (19 + y))) ^ 2 =
        (3600 * y ^ 7 + 467310 * y ^ 6 + 25828475 * y ^ 5 + 787002260 * y ^ 4 + 14255908156 * y ^ 3 + 153203068572 * y ^ 2 + 901877264953 * y + 2234501513954) /
          (1440 * (20 + y) ^ 5 * (19 + y) ^ 3 * (21 + y) ^ 5) := by
      field_simp; ring
    rw [this]; positivity

/-- The sum over `x = k + 2` from its first `18` terms and a bound for the rest. -/
lemma sum_split {f : ℝ → ℝ} {lo hi : ℝ} (h : Summable (fun n : ℕ => f (20 + n)) ∧ lo ≤ ∑' n : ℕ, f (20 + n) ∧ ∑' n : ℕ, f (20 + n) ≤ hi) :
    Summable (fun k : ℕ => f (k + 2)) ∧ ∑ k ∈ range 18, f (k + 2) + lo ≤ ∑' k : ℕ, f (k + 2) ∧ ∑' k : ℕ, f (k + 2) ≤ ∑ k ∈ range 18, f (k + 2) + hi := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun k : ℕ => f (k + 2) := ⟨_, rfl⟩
  have e : (fun n : ℕ => f (20 + n)) = fun n : ℕ => g (n + 18) := by
    funext n
    have h : (20 : ℝ) + n = ((n + 18 : ℕ) : ℝ) + 2 := by push_cast; ring
    rw [hg, h]
  rw [e] at h
  have e2 : ∑ k ∈ range 18, f (k + 2) = ∑ k ∈ range 18, g k := by rw [hg]
  rw [e2, ← hg]
  have hs : Summable g := (summable_nat_add_iff 18).1 h.1
  have h3 : ∑ k ∈ range 18, g k + ∑' n, g (n + 18) = ∑' n, g n := hs.sum_add_tsum_nat_add 18
  generalize ∑ k ∈ range 18, g k = x at h3 ⊢
  exact ⟨hs, by linarith [h.2.1], by linarith [h.2.2]⟩

set_option maxHeartbeats 800000 in
lemma sum_C : Summable (fun k : ℕ => wt (k + 2) * term (k + 2)) ∧ 1.368077 ≤ ∑' k : ℕ, wt (k + 2) * term (k + 2) ∧ ∑' k : ℕ, wt (k + 2) * term (k + 2) ≤ 1.368079 := by
  have h20 : ∀ n : ℕ, (2 : ℝ) ≤ 20 + n := fun n => by linarith [n.cast_nonneg (α := ℝ)]
  obtain ⟨h1, h2, h3⟩ := sum_split (f := fun x => wt x * term x) (tail_bounds (fun n => mul_nonneg (wt_nonneg (h20 n)) (term_nonneg (h20 n))) (fun n => (tail_C n).1)
    (fun n => (tail_C n).2) (tendsto_poly _ _ _ _ _ _) (tendsto_poly _ _ _ _ _ _))
  refine ⟨h1, le_trans ?_ h2, h3.trans ?_⟩
  all_goals
    simp only [sum_range_succ, sum_range_zero, wt, term, poly]
    norm_num
    linarith [L2.1, L2.2, L3.1, L3.2, L4.1, L4.2, L5.1, L5.2, L6.1, L6.2, L7.1, L7.2, L8.1, L8.2, L9.1, L9.2, L10.1, L10.2, L11.1, L11.2, L12.1, L12.2, L13.1, L13.2, L14.1, L14.2, L15.1, L15.2, L16.1, L16.2, L17.1, L17.2, L18.1, L18.2, L19.1, L19.2]

lemma sq_bounds {a b x e : ℝ} (ha : 0 ≤ a) (he : 0 ≤ e) (h : a ≤ x ∧ x ≤ b) : (a + e) ^ 2 ≤ (x + e) ^ 2 ∧ (x + e) ^ 2 ≤ (b + e) ^ 2 :=
  ⟨pow_le_pow_left₀ (by linarith) (by linarith [h.1]) 2, pow_le_pow_left₀ (by linarith [h.1]) (by linarith [h.2]) 2⟩

set_option maxHeartbeats 800000 in
lemma sum_V : 0.498611 ≤ ∑' k : ℕ, wt (k + 2) * term (k + 2) ^ 2 ∧ ∑' k : ℕ, wt (k + 2) * term (k + 2) ^ 2 ≤ 0.498619 := by
  have h20 : ∀ n : ℕ, (2 : ℝ) ≤ 20 + n := fun n => by linarith [n.cast_nonneg (α := ℝ)]
  obtain ⟨-, h2, h3⟩ := sum_split (f := fun x => wt x * term x ^ 2) (tail_bounds (fun n => mul_nonneg (wt_nonneg (h20 n)) (sq_nonneg _)) (fun n => (tail_V n).1)
    (fun n => (tail_V n).2) (tendsto_poly _ _ _ _ _ _) (tendsto_poly _ _ _ _ _ _))
  have q2 := sq_bounds (e := 1 / (2 * 2 * (2 - 1))) (by norm_num) (by norm_num) L2
  have q3 := sq_bounds (e := 1 / (2 * 3 * (3 - 1))) (by norm_num) (by norm_num) L3
  have q4 := sq_bounds (e := 1 / (2 * 4 * (4 - 1))) (by norm_num) (by norm_num) L4
  have q5 := sq_bounds (e := 1 / (2 * 5 * (5 - 1))) (by norm_num) (by norm_num) L5
  have q6 := sq_bounds (e := 1 / (2 * 6 * (6 - 1))) (by norm_num) (by norm_num) L6
  have q7 := sq_bounds (e := 1 / (2 * 7 * (7 - 1))) (by norm_num) (by norm_num) L7
  have q8 := sq_bounds (e := 1 / (2 * 8 * (8 - 1))) (by norm_num) (by norm_num) L8
  have q9 := sq_bounds (e := 1 / (2 * 9 * (9 - 1))) (by norm_num) (by norm_num) L9
  have q10 := sq_bounds (e := 1 / (2 * 10 * (10 - 1))) (by norm_num) (by norm_num) L10
  have q11 := sq_bounds (e := 1 / (2 * 11 * (11 - 1))) (by norm_num) (by norm_num) L11
  have q12 := sq_bounds (e := 1 / (2 * 12 * (12 - 1))) (by norm_num) (by norm_num) L12
  have q13 := sq_bounds (e := 1 / (2 * 13 * (13 - 1))) (by norm_num) (by norm_num) L13
  have q14 := sq_bounds (e := 1 / (2 * 14 * (14 - 1))) (by norm_num) (by norm_num) L14
  have q15 := sq_bounds (e := 1 / (2 * 15 * (15 - 1))) (by norm_num) (by norm_num) L15
  have q16 := sq_bounds (e := 1 / (2 * 16 * (16 - 1))) (by norm_num) (by norm_num) L16
  have q17 := sq_bounds (e := 1 / (2 * 17 * (17 - 1))) (by norm_num) (by norm_num) L17
  have q18 := sq_bounds (e := 1 / (2 * 18 * (18 - 1))) (by norm_num) (by norm_num) L18
  have q19 := sq_bounds (e := 1 / (2 * 19 * (19 - 1))) (by norm_num) (by norm_num) L19
  refine ⟨le_trans ?_ h2, h3.trans ?_⟩
  all_goals
    simp only [sum_range_succ, sum_range_zero, wt, term, poly]
    norm_num at q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 ⊢
    linarith [q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2, q7.1, q7.2, q8.1, q8.2, q9.1, q9.2, q10.1, q10.2, q11.1, q11.2, q12.1, q12.2, q13.1, q13.2, q14.1, q14.2, q15.1, q15.2, q16.1, q16.2, q17.1, q17.2, q18.1, q18.2, q19.1, q19.2]

/-- The telescoping part of the series. -/
lemma sum_half : HasSum (fun k : ℕ => wt (k + 2) * (1 / (2 * ((k : ℝ) + 2) * (k + 2 - 1)))) (1 / 2) := by
  have h : ∀ k : ℕ, wt (k + 2) * (1 / (2 * ((k : ℝ) + 2) * (k + 2 - 1))) = 1 / 2 * (1 / (1 + (k : ℝ)) ^ (1 + 1)) - 1 / 2 * (1 / (1 + ((k + 1 : ℕ) : ℝ)) ^ (1 + 1)) := fun k => by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h2 : (k : ℝ) + 2 - 1 = k + 1 := by ring
    unfold wt
    rw [h2]; push_cast
    have h3 : (1 : ℝ) + (k + 1) = k + 2 := by ring
    rw [h3]; field_simp; ring
  simp_rw [h]
  have t := (tendsto_shift_pow 1 1).const_mul (1 / 2)
  rw [mul_zero] at t
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · simp_rw [sum_range_sub' (fun k : ℕ => 1 / 2 * (1 / (1 + (k : ℝ)) ^ (1 + 1)))]
    have t2 := t.const_sub (1 / 2)
    rw [sub_zero] at t2
    refine t2.congr fun n => ?_
    norm_num
  · intro k
    rw [← h]
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    exact mul_nonneg (wt_nonneg (by linarith)) (one_div_nonneg.2 (mul_nonneg (by linarith) (by linarith)))

lemma sum_lg : HasSum (fun k : ℕ => wt (k + 2) * lg (k + 2)) (∑' k : ℕ, wt (k + 2) * term (k + 2) - 1 / 2) := by
  refine (sum_C.1.hasSum.sub sum_half).congr_fun fun k => ?_
  unfold term; ring

lemma gamma_eq : Real.eulerMascheroniConstant = lg 1 := by
  rw [lg, Real.log_one, logDeriv_apply, Real.hasDerivAt_Gamma_one.deriv, Real.Gamma_one]; ring

end PairingMeasurements.ConstNum
