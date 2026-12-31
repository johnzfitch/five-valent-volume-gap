/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: what the programs of `DiskCode` compute.
-/
import LowerDegrees.DiskCode
import LowerDegrees.DiskOne
import ThreeSpin.ShellsWedge
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Choose.Central

namespace LowerDegrees.Disk

open Finset ThreeSpin.Sh Polynomial

/-! ### The table -/

/-- `⌊S d_j⌋` -/
def dn (S j : ℕ) : ℕ := S * (2 * j + 1) * j.centralBinom / 4 ^ j

theorem certD_central (j : ℕ) : certD j = (2 * j + 1) * j.centralBinom / 4 ^ j := by
  induction j with
  | zero => simp [certD]
  | succ j ih =>
    have h : (((j + 1) * (j + 1).centralBinom : ℕ) : ℚ) = ((2 * (2 * j + 1) * j.centralBinom : ℕ) : ℚ) := by
      rw [Nat.succ_mul_centralBinom_succ]
    push_cast at h
    have h2 : ((j + 1).centralBinom : ℚ) = 2 * (2 * j + 1) * j.centralBinom / (j + 1) := by
      rw [eq_div_iff (by positivity)]; linarith
    rw [certD_succ, ih, h2]; push_cast; field_simp; ring

theorem dn_le (S j : ℕ) : (dn S j : ℚ) ≤ S * certD j := by
  unfold dn
  refine Nat.cast_div_le.trans (le_of_eq ?_)
  rw [certD_central]; push_cast; ring

theorem lt_dn (S j : ℕ) : S * certD j < dn S j + 1 := by
  have h := Nat.lt_div_mul_add (a := S * (2 * j + 1) * j.centralBinom) (b := 4 ^ j) (by positivity)
  have h2 : ((S * (2 * j + 1) * j.centralBinom : ℕ) : ℚ) < ((dn S j * 4 ^ j + 4 ^ j : ℕ) : ℚ) := by exact_mod_cast h
  rw [certD_central]
  push_cast at h2
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  linarith

/-- `E = [D_n, …, D_0]` -/
def IsRev (S n : ℕ) (E : List ℕ) : Prop := ∀ j, E.getD j 0 = if j ≤ n then dn S (n - j) else 0
/-- `D = [D_0, …, D_n]` -/
def IsFwd (S n : ℕ) (D : List ℕ) : Prop := ∀ j, D.getD j 0 = if j ≤ n then dn S j else 0

theorem dtab_loop (S : ℕ) (k : List ℕ → Bool) (n : ℕ) : ∀ (j : ℕ) (l : List ℕ),
    dloop S n j j.centralBinom l k = k (((List.range n).map fun i => dn S (j + i)).reverse ++ l) := by
  induction n with
  | zero => intro j l; rfl
  | succ n ih =>
    intro j l
    have e : dloop S (n + 1) j j.centralBinom l k =
      fN (S * (2 * j + 1) * j.centralBinom / 4 ^ j) fun d => fN (j.centralBinom * (4 * j + 2) / (j + 1)) fun c =>
        fN (j + 1) fun j => dloop S n j c (d :: l) k := rfl
    have h : j.centralBinom * (4 * j + 2) / (j + 1) = (j + 1).centralBinom := by
      refine Nat.div_eq_of_eq_mul_right (Nat.succ_pos j) ?_
      have := Nat.succ_mul_centralBinom_succ j
      rw [this]; ring
    rw [e, fN_eq, fN_eq, fN_eq, h, ih]
    congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, List.append_assoc]
    have h2 : (fun i => dn S (j + 1 + i)) = (fun i => dn S (j + i)) ∘ Nat.succ := by
      funext i; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; ring
    rw [h2]; rfl

theorem dtab_sound {S n : ℕ} {k : List ℕ → Bool} (h : dtab S n k = true) : ∃ E, IsRev S n E ∧ k E = true := by
  have h1 := dtab_loop S k (n + 1) 0 []
  rw [show dtab S n k = _ from h1] at h
  refine ⟨_, fun j => ?_, h⟩
  rw [List.append_nil, List.getD_eq_getElem?_getD]
  split_ifs with hj
  · rw [List.getElem?_reverse (by simpa [Nat.lt_succ_iff] using hj)]
    simp only [List.length_map, List.length_range]
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, zero_add]
    congr 1
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem rev'_eq (D acc : List ℕ) : rev' D acc = D.reverse ++ acc := by
  induction D generalizing acc with
  | nil => rfl
  | cons d D ih => rw [List.reverse_cons, List.append_assoc]; exact ih (d :: acc)

theorem drop'_eq (n : ℕ) (D : List ℕ) : drop' n D = D.drop n := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih => cases D with
    | nil => rfl
    | cons d D => exact ih D

theorem getD_drop (n j : ℕ) (D : List ℕ) : (D.drop n).getD j 0 = D.getD (n + j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem IsRev.tail {S n : ℕ} {E : List ℕ} (h : IsRev S (n + 1) E) : IsRev S n (drop' 1 E) := fun j => by
  rw [drop'_eq, getD_drop, h]
  by_cases hj : j ≤ n
  · rw [ite_eq_left hj, ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right hj, ite_eq_right (by omega)]

theorem getD_reverse (E : List ℕ) (j : ℕ) (h : j < E.length) : E.reverse.getD j 0 = E.getD (E.length - 1 - j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse h]

theorem dtab_sound' {S n : ℕ} {k : List ℕ → Bool} (h : dtab S n k = true) :
    ∃ E, IsRev S n E ∧ IsFwd S n (rev' E []) ∧ k E = true := by
  have h1 := dtab_loop S k (n + 1) 0 []
  rw [show dtab S n k = _ from h1] at h
  obtain ⟨E, hE, _⟩ := dtab_sound (S := S) (n := n) (k := fun _ => true) (by
    rw [show dtab S n (fun _ => true) = _ from dtab_loop S _ (n + 1) 0 []])
  refine ⟨_, ?_, fun j => ?_, h⟩
  · obtain ⟨E', hE', hk⟩ := dtab_sound (S := S) (n := n)
      (k := fun l => decide (l = ((List.range (n + 1)).map fun i => dn S (0 + i)).reverse ++ [])) (by
        rw [show dtab S n _ = _ from dtab_loop S _ (n + 1) 0 []]; simp)
    rw [← of_decide_eq_true hk]; exact hE'
  · rw [rev'_eq, List.append_nil, List.append_nil, List.reverse_reverse, List.getD_eq_getElem?_getD, List.getElem?_map]
    split_ifs with hj
    · rw [List.getElem?_range (by omega)]; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-! ### The rows -/

theorem pk_eq (X q n : ℕ) (D E : List ℕ) :
    pk X q n D E = ∑ j ∈ range n, D.getD j 0 * E.getD j 0 / q * X ^ j := by
  induction n generalizing D E with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ']
    cases D with
    | nil => simp [pk]
    | cons d D => cases E with
      | nil => simp [pk]
      | cons e E =>
        have : pk X q (n + 1) (d :: D) (e :: E) = d * e / q + X * pk X q n D E := rfl
        rw [this, ih, mul_sum, add_comm]
        congr 1
        · exact sum_congr rfl fun j _ => by simp only [List.getD_cons_succ]; ring
        · simp

theorem pkb_eq (X q c n : ℕ) (D E : List ℕ) :
    pkb X (X ^ c) q c n D E = ∑ j ∈ range (n * c), D.getD j 0 * E.getD j 0 / q * X ^ j := by
  induction n generalizing D E with
  | zero => simp [pkb]
  | succ n ih =>
    cases E with
    | nil => simp [pkb]
    | cons e E =>
      have : pkb X (X ^ c) q c (n + 1) D (e :: E) =
        pk X q c D (e :: E) + X ^ c * pkb X (X ^ c) q c n (drop' c D) (drop' c (e :: E)) := rfl
      rw [this, ih, pk_eq, show (n + 1) * c = c + n * c by ring, sum_range_add, mul_sum, drop'_eq, drop'_eq]
      congr 1
      exact sum_congr rfl fun j _ => by rw [getD_drop, getD_drop, pow_add]; ring

/-- the computed coefficient of the row -/
def bt (S i j : ℕ) : ℕ := if j ≤ i then dn S j * dn S (i - j) / den S i else 0

theorem den_eq (S i : ℕ) : den S i = 2 * S * ((i + 1) * (i + 2)) := rfl

theorem pkb_row {X S b i c n : ℕ} {D E : List ℕ} (hD : IsFwd S b D) (hE : IsRev S i E) (h : min b i < n * c) :
    pkb X (X ^ c) (den S i) c n D E = ∑ j ∈ range (b + 1), bt S i j * X ^ j := by
  rw [pkb_eq]
  have e : ∀ j, D.getD j 0 * E.getD j 0 / den S i * X ^ j = if j ≤ b then bt S i j * X ^ j else 0 := by
    intro j
    rw [hD, hE]; unfold bt
    split_ifs <;> simp
  simp only [e]
  rw [← sum_filter]
  have h2 : ∑ j ∈ range (b + 1), bt S i j * X ^ j = ∑ j ∈ range (b + 1) with j < n * c, bt S i j * X ^ j := by
    rw [sum_filter]
    refine sum_congr rfl fun j hj => ?_
    split_ifs with h3
    · rfl
    · have : ¬ j ≤ i := by have := mem_range.1 hj; omega
      simp [bt, this]
  rw [h2]
  refine sum_congr ?_ fun _ _ => rfl
  ext j; simp only [mem_filter, mem_range]; omega

theorem certD_le (j : ℕ) : certD j ≤ j + 1 := by
  refine (pow_le_pow_iff_left₀ (certD_pos j).le (by positivity) two_ne_zero).1 ((certD_sq_le j).trans ?_)
  have : (0 : ℚ) ≤ j := by positivity
  nlinarith

/-- **The rounding of a coefficient.** -/
theorem bt_bounds {S : ℕ} (hS : 1 ≤ S) (i j : ℕ) :
    (bt S i j : ℚ) ≤ S * certB i j ∧ S * certB i j ≤ if j ≤ i then (bt S i j : ℚ) + 2 else 0 := by
  unfold bt certB
  split_ifs with h
  · have hS' : (1 : ℚ) ≤ S := by exact_mod_cast hS
    have hq : 0 < den S i := by rw [den_eq]; positivity
    have hq' : (0 : ℚ) < den S i := by exact_mod_cast hq
    have eq : (den S i : ℚ) = 2 * S * ((i + 1) * (i + 2)) := by rw [den_eq]; push_cast; ring
    have e : S * (certD j * certD (i - j) / (2 * ((i : ℚ) + 1) * (i + 2))) = S * certD j * (S * certD (i - j)) / den S i := by
      rw [eq]; field_simp
    rw [e]
    have a1 := dn_le S j
    have a2 := dn_le S (i - j)
    have b1 := (lt_dn S j).le
    have b2 := (lt_dn S (i - j)).le
    have c1 : (0 : ℚ) ≤ dn S j := by positivity
    have c2 : (0 : ℚ) ≤ dn S (i - j) := by positivity
    have p1 := certD_pos j
    have p2 := certD_pos (i - j)
    constructor
    · refine Nat.cast_div_le.trans ?_
      push_cast; gcongr
    · have h1 := Nat.lt_div_mul_add (a := dn S j * dn S (i - j)) hq
      have h1 : ((dn S j * dn S (i - j) : ℕ) : ℚ) < ((dn S j * dn S (i - j) / den S i * den S i + den S i : ℕ) : ℚ) := by
        exact_mod_cast h1
      push_cast at h1
      rw [div_le_iff₀ hq']
      have h2 : S * certD j * (S * certD (i - j)) ≤ (dn S j + 1) * (dn S (i - j) + 1) :=
        mul_le_mul b1 b2 (by positivity) (by positivity)
      have h3 : (dn S j : ℚ) + dn S (i - j) + 1 ≤ den S i := by
        have d1 : certD j ≤ i + 1 := (certD_mono h).trans (certD_le i)
        have d2 : certD (i - j) ≤ i + 1 := (certD_mono (Nat.sub_le i j)).trans (certD_le i)
        have : (0 : ℚ) ≤ i := by positivity
        calc _ ≤ S * ((i : ℚ) + 1) + S * (i + 1) + S := by
              have := mul_le_mul_of_nonneg_left d1 (by positivity : (0 : ℚ) ≤ S)
              have := mul_le_mul_of_nonneg_left d2 (by positivity : (0 : ℚ) ≤ S)
              linarith
          _ = S * (2 * i + 3) := by ring
          _ ≤ S * (2 * ((i + 1) * (i + 2))) := by gcongr; nlinarith
          _ = _ := by rw [eq]; ring
      nlinarith
  · simp

theorem bt_le {S : ℕ} (hS : 1 ≤ S) (i j : ℕ) : bt S i j ≤ S := by
  have h := (bt_bounds hS i j).1
  have h2 : certB i j ≤ 1 := by
    unfold certB
    split_ifs with h
    · rw [div_le_one (by positivity)]
      have := mul_le_mul ((certD_mono h).trans (certD_le i)) ((certD_mono (Nat.sub_le i j)).trans (certD_le i))
        (certD_pos _).le (by positivity)
      have hi : (0 : ℚ) ≤ i := by positivity
      nlinarith
    · norm_num
  have : (bt S i j : ℚ) ≤ S := h.trans (mul_le_of_le_one_right (by positivity) h2)
  exact_mod_cast this

/-! ### Digits -/

/-- the polynomial with coefficients `f 0, …, f (n - 1)` -/
noncomputable def poly (n : ℕ) (f : ℕ → ℕ) : ℕ[X] := ∑ j ∈ range n, C (f j) * X ^ j

theorem poly_coeff (n : ℕ) (f : ℕ → ℕ) (k : ℕ) : (poly n f).coeff k = if k < n then f k else 0 := by
  unfold poly
  simp only [finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp

theorem poly_eval (n : ℕ) (f : ℕ → ℕ) (x : ℕ) : (poly n f).eval x = ∑ j ∈ range n, f j * x ^ j := by
  simp [poly, eval_finset_sum]

theorem coeff_le_eval_one (p : ℕ[X]) (k : ℕ) : p.coeff k ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  rcases Nat.lt_or_ge p.natDegree k with h | h
  · rw [coeff_eq_zero_of_natDegree_lt h]; exact Nat.zero_le _
  · exact single_le_sum (f := fun i => p.coeff i) (fun _ _ => Nat.zero_le _) (by simpa [Nat.lt_succ_iff] using h)

theorem sum_digits_lt {x : ℕ} (f : ℕ → ℕ) (hf : ∀ k, f k < x) (n : ℕ) : ∑ j ∈ range n, f j * x ^ j < x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have := Nat.mul_le_mul_right (x ^ n) (hf n)
    calc _ < x ^ n + f n * x ^ n := by omega
      _ = (f n + 1) * x ^ n := by ring
      _ ≤ x * x ^ n := this
      _ = _ := by ring

theorem sum_shift (f : ℕ → ℕ) (x i n : ℕ) :
    ∑ j ∈ range n, f (i + j) * x ^ (i + j) = x ^ i * ∑ j ∈ range n, f (i + j) * x ^ j := by
  rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [pow_add]; ring

/-- cutting a number written with small digits -/
theorem cut (p : ℕ[X]) {x : ℕ} (hp : ∀ k, p.coeff k < x) (i m : ℕ) :
    p.eval x / x ^ i % x ^ m = ∑ l ∈ range m, p.coeff (i + l) * x ^ l := by
  have hx : 0 < x := (Nat.zero_le _).trans_lt (hp 0)
  have h1 : p.eval x = ∑ j ∈ range (i + (m + (p.natDegree + 1))), p.coeff j * x ^ j :=
    eval_eq_sum_range' (by omega) x
  rw [h1, sum_range_add, sum_shift, Nat.add_mul_div_left _ _ (pow_pos hx i), Nat.div_eq_of_lt (sum_digits_lt _ hp i),
    zero_add, sum_range_add, sum_shift (fun j => p.coeff (i + j)), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (sum_digits_lt _ (fun k => hp (i + k)) m)]

theorem digit (p : ℕ[X]) {x : ℕ} (hp : ∀ k, p.coeff k < x) (i : ℕ) : p.eval x / x ^ i % x = p.coeff i := by
  have := cut p hp i 1
  simpa using this

end LowerDegrees.Disk
