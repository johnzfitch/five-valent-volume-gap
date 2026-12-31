/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: what the program of the upper certificate computes, as
values of polynomials with natural coefficients (`upRows_eq`, `digs_eq`), and the size of these coefficients.
-/
import LowerDegrees.DiskLow

namespace LowerDegrees.Disk

open Finset ThreeSpin.Sh Polynomial

/-! ### The polynomials -/

/-- the row `i`, rounded down -/
noncomputable def pP (S i : ℕ) : ℕ[X] := poly (i + 1) (bt S i)
noncomputable def pO (i : ℕ) : ℕ[X] := poly (i + 1) fun _ => 1
/-- the row `i`, rounded up -/
noncomputable def pQ (S i : ℕ) : ℕ[X] := pP S i + C 2 * pO i
/-- the coefficients `i, …, H` of `p` -/
noncomputable def pcut (H i : ℕ) (p : ℕ[X]) : ℕ[X] := poly (H - i + 1) fun l => p.coeff (i + l)
noncomputable def pw (H : ℕ) (T : ℕ[X]) (i : ℕ) (p : ℕ[X]) : ℕ[X] := C (2 * i + 3) * (p * pcut H i (p * T))
noncomputable def pm (H i m : ℕ) (p : ℕ[X]) : ℕ[X] := C m * X ^ (H + 1 - i) * p

theorem pO_eval (i x : ℕ) : (pO i).eval x = ∑ j ∈ range (i + 1), x ^ j := by simp [pO, poly_eval]

theorem pO_div {x : ℕ} (hx : 2 ≤ x) (i : ℕ) : (pO (i + 1)).eval x / x = (pO i).eval x := by
  rw [pO_eval, pO_eval, sum_range_succ', pow_zero]
  simp only [pow_succ, ← sum_mul]
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]

theorem muT_eq (T H i : ℕ) : muT T H i = 2 * (3 * i ^ 3 + 6 * i ^ 2 + 4 - 10 * i) * T / ((2 * i + 1) * H ^ 2) := rfl

theorem rowR_eq {x H i : ℕ} (p T : ℕ[X]) (h : ∀ k, (p * T).coeff k < x) :
    rowR x (T.eval x) H i (p.eval x) = (pcut H i (p * T)).eval x := by
  have e : rowR x (T.eval x) H i (p.eval x) = p.eval x * T.eval x / x ^ i % x ^ (H - i + 1) := rfl
  rw [e, ← eval_mul, cut _ h, pcut, poly_eval]

theorem pP_eval {S x i m : ℕ} (h : i ≤ m) : ∑ j ∈ range (m + 1), bt S i j * x ^ j = (pP S i).eval x := by
  rw [pP, poly_eval]
  refine (sum_subset (range_mono (by omega)) fun j _ hj => ?_).symm
  have : ¬ j < i + 1 := by simpa using hj
  unfold bt; rw [ite_eq_right (by omega), zero_mul]

/-- **The rows.** -/
theorem upRows_eq {x S Tt H : ℕ} {D : List ℕ} (T : ℕ[X]) (hx : 2 ≤ x) (hH : H < 1311) (hD : IsFwd S (H + 1) D)
    (hP : ∀ r ≤ H, ∀ k, (pP S r * T).coeff k < x) (hQ : ∀ r ≤ H, ∀ k, (pQ S r * T).coeff k < x) (k : Acc → Bool) (n : ℕ) :
    ∀ (i : ℕ) (E : List ℕ) (F O Wl Wh Ml Mh : ℕ), n ≤ i + 1 → i ≤ H → IsRev S i E →
      upRows x (x ^ 32) S (T.eval x) Tt H D n i E ((pO i).eval x) (x ^ (H + 1 - i)) ⟨F, O, Wl, Wh, Ml, Mh⟩ k =
        k ⟨F + ∑ u ∈ range n, (pP S (i - u)).eval x, O + ∑ u ∈ range n, (pO (i - u)).eval x,
          Wl + ∑ u ∈ range n, (pw H T (i - u) (pP S (i - u))).eval x,
          Wh + ∑ u ∈ range n, (pw H T (i - u) (pQ S (i - u))).eval x,
          Ml + ∑ u ∈ range n, (pm H (i - u) (muT Tt H (i - u)) (pP S (i - u))).eval x,
          Mh + ∑ u ∈ range n, (pm H (i - u) (muT Tt H (i - u) + 1) (pQ S (i - u))).eval x⟩ := by
  induction n with
  | zero => intro i E F O Wl Wh Ml Mh _ _ _; rfl
  | succ n ih =>
    intro i E F O Wl Wh Ml Mh hi hiH hE
    set o := (pO i).eval x with ho
    have e : upRows x (x ^ 32) S (T.eval x) Tt H D (n + 1) i E o (x ^ (H + 1 - i)) ⟨F, O, Wl, Wh, Ml, Mh⟩ k =
      fN (pkb x (x ^ 32) (den S i) 32 41 D E) fun P => fN (P + 2 * o) fun Q => fN (2 * i + 3) fun c =>
      fN (muT Tt H i) fun μ => fN (F + P) fun F => fN (O + o) fun O =>
      fN (Wl + c * (P * rowR x (T.eval x) H i P)) fun Wl => fN (Wh + c * (Q * rowR x (T.eval x) H i Q)) fun Wh =>
      fN (Ml + μ * x ^ (H + 1 - i) * P) fun Ml => fN (Mh + (μ + 1) * x ^ (H + 1 - i) * Q) fun Mh =>
      fN (i - 1) fun i' => fN (o / x) fun o => fN (x ^ (H + 1 - i) * x) fun P1 =>
        upRows x (x ^ 32) S (T.eval x) Tt H D n i' (drop' 1 E) o P1 ⟨F, O, Wl, Wh, Ml, Mh⟩ k := rfl
    have h1 : pkb x (x ^ 32) (den S i) 32 41 D E = (pP S i).eval x := by
      rw [pkb_row hD hE (by omega), pP_eval (by omega)]
    have h2 : (pP S i).eval x + 2 * o = (pQ S i).eval x := by simp [pQ, ho]
    rw [e]
    simp only [fN_eq]
    rw [h1, h2, rowR_eq _ _ (hP i hiH), rowR_eq _ _ (hQ i hiH)]
    have e1 : (2 * i + 3) * ((pP S i).eval x * (pcut H i (pP S i * T)).eval x) = (pw H T i (pP S i)).eval x := by
      simp [pw]
    have e2 : (2 * i + 3) * ((pQ S i).eval x * (pcut H i (pQ S i * T)).eval x) = (pw H T i (pQ S i)).eval x := by
      simp [pw]
    have e3 : muT Tt H i * x ^ (H + 1 - i) * (pP S i).eval x = (pm H i (muT Tt H i) (pP S i)).eval x := by simp [pm]
    have e4 : (muT Tt H i + 1) * x ^ (H + 1 - i) * (pQ S i).eval x = (pm H i (muT Tt H i + 1) (pQ S i)).eval x := by
      simp [pm]
    rw [e1, e2, e3, e4]
    simp only [sum_range_succ' _ n, Nat.sub_zero]
    cases n with
    | zero => simp [upRows, ho]
    | succ n =>
      obtain ⟨i, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      rw [ho, pO_div hx, Nat.add_sub_cancel, ← pow_succ, show H + 1 - (i + 1) + 1 = H + 1 - i by omega,
        ih i _ _ _ _ _ _ _ (by omega) (by omega) hE.tail]
      simp only [Nat.add_sub_add_right]
      congr 2 <;> ring

theorem digs_eq (x : ℕ) (k : ℕ → ℕ → Bool) (t : List ℕ) : ∀ Pl Ph Nl Nh Wh V E : ℕ, digs x t Pl Ph Nl Nh Wh V E k =
    k (V + ∑ j ∈ range t.length, t.getD j 0 * (Wh / x ^ j % x))
      (E + ∑ j ∈ range t.length, ((Ph / x ^ j % x - Nl / x ^ j % x) + (Nh / x ^ j % x - Pl / x ^ j % x)) ^ 2) := by
  induction t with
  | nil => intros; rfl
  | cons a t ih =>
    intro Pl Ph Nl Nh Wh V E
    have e : digs x (a :: t) Pl Ph Nl Nh Wh V E k = fN (V + a * (Wh % x)) fun V =>
      fN ((Ph % x - Nl % x) + (Nh % x - Pl % x)) fun e => fN (E + e * e) fun E =>
      fN (Pl / x) fun Pl => fN (Ph / x) fun Ph => fN (Nl / x) fun Nl => fN (Nh / x) fun Nh =>
      fN (Wh / x) fun Wh => digs x t Pl Ph Nl Nh Wh V E k := rfl
    rw [e]
    simp only [fN_eq]
    rw [ih, List.length_cons, sum_range_succ' _ t.length, sum_range_succ' _ t.length]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, Nat.div_one, Nat.div_div_eq_div_mul, pow_succ']
    congr 1 <;> ring

/-! ### The sizes -/

theorem pcut_le (H i : ℕ) (p : ℕ[X]) : (pcut H i p).eval 1 ≤ p.eval 1 := by
  have h1 : p.eval 1 = ∑ j ∈ range (i + (H - i + 1 + (p.natDegree + 1))), p.coeff j * 1 ^ j :=
    eval_eq_sum_range' (by omega) 1
  rw [h1, sum_range_add, sum_range_add, pcut, poly_eval]
  simp only [one_pow, mul_one]
  omega

theorem pP_one {S : ℕ} (hS : 1 ≤ S) {i N : ℕ} (h : i < N) : (pP S i).eval 1 ≤ N * (S + 2) := by
  rw [pP, poly_eval]
  refine (sum_le_card_nsmul _ _ (S + 2) fun j _ => ?_).trans (by
    rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ h)
  have := bt_le hS i j
  simp only [one_pow, mul_one]; omega

theorem pQ_one {S : ℕ} (hS : 1 ≤ S) {i N : ℕ} (h : i < N) : (pQ S i).eval 1 ≤ N * (S + 2) := by
  have e : (pQ S i).eval 1 = ∑ j ∈ range (i + 1), (bt S i j + 2) := by
    rw [pQ, pP, pO, eval_add, eval_mul, eval_C, poly_eval, poly_eval, mul_sum, ← sum_add_distrib]
    simp
  rw [e]
  refine (sum_le_card_nsmul _ _ (S + 2) fun j _ => ?_).trans (by
    rw [card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ h)
  have := bt_le hS i j
  omega

theorem pw_one {H i M T1 : ℕ} {T p : ℕ[X]} (hi : i ≤ H) (hp : p.eval 1 ≤ M) (hT : T.eval 1 ≤ T1) :
    (pw H T i p).eval 1 ≤ (2 * H + 3) * (M * (M * T1)) := by
  rw [pw, eval_mul, eval_mul, eval_C]
  have h1 := pcut_le H i (p * T)
  rw [eval_mul] at h1
  have := h1.trans (Nat.mul_le_mul hp hT)
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp this)

theorem muT_le (Tt : ℕ) {H i : ℕ} (hi : i ≤ H) (hH : 1 ≤ H) : muT Tt H i ≤ 26 * H ^ 3 * Tt := by
  rw [muT_eq]
  refine (Nat.div_le_self _ _).trans (Nat.mul_le_mul_right _ ?_)
  have h1 : i ^ 3 ≤ H ^ 3 := Nat.pow_le_pow_left hi 3
  have h2 : i ^ 2 ≤ H ^ 3 := (Nat.pow_le_pow_left hi 2).trans (Nat.pow_le_pow_right hH (by norm_num))
  have h3 : 1 ≤ H ^ 3 := Nat.one_le_pow _ _ hH
  omega

theorem pm_one {H i m m' M : ℕ} {p : ℕ[X]} (hm : m ≤ m') (hp : p.eval 1 ≤ M) : (pm H i m p).eval 1 ≤ m' * M := by
  rw [pm, eval_mul, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]; exact Nat.mul_le_mul hm hp

end LowerDegrees.Disk
