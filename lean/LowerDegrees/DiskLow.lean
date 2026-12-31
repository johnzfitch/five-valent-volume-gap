/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 8: the program of the lower certificate is sound
(`lowPiece_sound`, `lowPen_sound`).
-/
import LowerDegrees.DiskEval

namespace LowerDegrees.Disk

open Finset ThreeSpin.Sh Polynomial

theorem evl_eq (X : ℕ) (l : List ℕ) : evl X l = ∑ j ∈ range l.length, l.getD j 0 * X ^ j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : evl X (a :: l) = a + X * evl X l := rfl
    rw [this, ih, List.length_cons, sum_range_succ', mul_sum, add_comm]
    congr 1
    · exact sum_congr rfl fun j _ => by simp only [List.getD_cons_succ]; ring
    · simp

theorem evl_eq' {X n : ℕ} {l : List ℕ} (h : ∀ j, n ≤ j → l.getD j 0 = 0) : evl X l = ∑ j ∈ range n, l.getD j 0 * X ^ j := by
  rw [evl_eq]
  rcases le_total n l.length with h1 | h1
  · refine (sum_subset (range_mono h1) fun j _ hj => ?_).symm
    rw [h j (by simpa using hj), zero_mul]
  · refine sum_subset (range_mono h1) fun j _ hj => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hj)]; simp

theorem ones_eq {X : ℕ} (hX : 3 ≤ X) (n : ℕ) : X ^ n / (X - 1) = ∑ j ∈ range n, X ^ j := by
  have h := Nat.geomSum_eq (by omega : 2 ≤ X) n
  have h2 : (∑ j ∈ range n, X ^ j) * (X - 1) + 1 = X ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h3 := ih (Nat.geomSum_eq (by omega : 2 ≤ X) n)
      obtain ⟨Z, rfl⟩ : ∃ Z, X = Z + 1 := ⟨X - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at h3 ⊢
      rw [sum_range_succ, pow_succ, ← h3]; nlinarith
  rw [← h2]
  refine Nat.div_eq_of_lt_le (by omega) ?_
  rw [Nat.add_mul, one_mul]; omega

theorem sqs_eq (X n N acc : ℕ) (k : ℕ → Bool) : sqs X n N acc k = k (acc + ∑ j ∈ range n, (N / X ^ j % X) ^ 2) := by
  induction n generalizing N acc with
  | zero => rfl
  | succ n ih =>
    have e : sqs X (n + 1) N acc k = fN (N % X) fun d => fN (acc + d * d) fun acc => fN (N / X) fun N => sqs X n N acc k := rfl
    rw [e, fN_eq, fN_eq, fN_eq, ih, sum_range_succ']
    congr 1
    simp only [pow_zero, Nat.div_one, Nat.div_div_eq_div_mul, pow_succ']
    ring

/-- `p_l = ∑_j a_j y_{j + l}` for `l ≤ b` -/
def corr (b : ℕ) (a y : ℕ → ℕ) (l : ℕ) : ℕ := ∑ j ∈ range (b - l + 1), a j * y (j + l)

/-- The digits of a product with the reversed dual vector. -/
theorem sum_digits {X b : ℕ} {a : ℕ → ℕ} {y : List ℕ} (hy : y.length = b + 1)
    (hX : (∑ j ∈ range (b + 1), a j) * (∑ j ∈ range (b + 1), y.getD j 0) < X) :
    ∑ j ∈ range (b + 1), ((∑ j ∈ range (b + 1), a j * X ^ j) * evl X (rev' y []) / X ^ j % X) ^ 2 =
      ∑ l ∈ range (b + 1), corr b a (fun j => y.getD j 0) l ^ 2 := by
  have hT : evl X (rev' y []) = (poly (b + 1) fun k => y.getD (b - k) 0).eval X := by
    rw [rev'_eq, List.append_nil, evl_eq, List.length_reverse, hy, poly_eval]
    refine sum_congr rfl fun j hj => ?_
    rw [getD_reverse _ _ (by rw [hy]; simpa using hj), hy, Nat.add_sub_cancel]
  rw [hT, ← poly_eval, ← eval_mul]
  set p := poly (b + 1) a * poly (b + 1) fun k => y.getD (b - k) 0 with hp
  have h1 : ∀ k, p.coeff k < X := fun k => by
    refine (coeff_le_eval_one p k).trans_lt (lt_of_le_of_lt (le_of_eq ?_) hX)
    rw [hp, eval_mul, poly_eval, poly_eval]
    simp only [one_pow, mul_one]
    congr 1
    exact sum_range_reflect (fun j => y.getD j 0) (b + 1)
  simp only [digit p h1]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun l hl => ?_
  have hl' : l ≤ b := by simpa [Nat.lt_succ_iff] using hl
  congr 1
  rw [hp, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold corr
  rw [show b + 1 - 1 - l = b - l by omega]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ b - l := by simpa [Nat.lt_succ_iff] using hj
  simp only [poly_coeff]
  rw [ite_eq_left (by omega), ite_eq_left (by omega), show b - (b - l - j) = j + l by omega]

/-- the computed upper bound of a row -/
def rowN (S b : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ := (2 * i + 3) * ∑ l ∈ range (b + 1), corr b (fun j => bt S i j + 2) y l ^ 2

theorem lowRows_eq {X S b : ℕ} {D y : List ℕ} (hS : 1 ≤ S) (hb : b < 224) (hD : IsFwd S b D) (hy : y.length = b + 1)
    (hX3 : 3 ≤ X) (hX : ((b + 1) * (S + 2)) * (∑ j ∈ range (b + 1), y.getD j 0) < X) (k : ℕ → Bool) (n : ℕ) :
    ∀ (i : ℕ) (E : List ℕ) (acc : ℕ), n ≤ i + 1 → IsRev S i E →
      lowRows X (X ^ 32) S (2 * (X ^ (b + 1) / (X - 1))) (evl X (rev' y [])) (b + 1) D n i E acc k =
        k (acc + ∑ u ∈ range n, rowN S b (fun j => y.getD j 0) (i - u)) := by
  induction n with
  | zero => intro i E acc _ _; rfl
  | succ n ih =>
    intro i E acc hi hE
    have e : lowRows X (X ^ 32) S (2 * (X ^ (b + 1) / (X - 1))) (evl X (rev' y [])) (b + 1) D (n + 1) i E acc k =
      fN ((pkb X (X ^ 32) (den S i) 32 7 D E + 2 * (X ^ (b + 1) / (X - 1))) * evl X (rev' y [])) fun Q =>
        sqs X (b + 1) Q 0 fun s => fN (acc + (2 * i + 3) * s) fun acc => fN (i - 1) fun i =>
          lowRows X (X ^ 32) S (2 * (X ^ (b + 1) / (X - 1))) (evl X (rev' y [])) (b + 1) D n i (drop' 1 E) acc k := rfl
    have h1 : pkb X (X ^ 32) (den S i) 32 7 D E + 2 * (X ^ (b + 1) / (X - 1)) =
        ∑ j ∈ range (b + 1), (bt S i j + 2) * X ^ j := by
      rw [pkb_row hD hE (by omega), ones_eq hX3, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h2 : (∑ j ∈ range (b + 1), (bt S i j + 2)) * (∑ j ∈ range (b + 1), y.getD j 0) < X := by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hX
      refine (sum_le_card_nsmul _ _ (S + 2) fun j _ => ?_).trans (by simp)
      have := bt_le hS i j; omega
    rw [e, fN_eq, sqs_eq, fN_eq, fN_eq, zero_add, h1, sum_digits hy h2, sum_range_succ' _ n]
    have h3 : acc + (2 * i + 3) * ∑ l ∈ range (b + 1), corr b (fun j => bt S i j + 2) (fun j => y.getD j 0) l ^ 2 =
      acc + rowN S b (fun j => y.getD j 0) i := rfl
    rw [h3]
    cases n with
    | zero => simp [lowRows]
    | succ n =>
      obtain ⟨i, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      rw [Nat.add_sub_cancel, ih i _ _ (by omega) hE.tail]
      congr 1
      rw [Nat.sub_zero, add_comm (∑ u ∈ range (n + 1), _), ← add_assoc]
      congr 1
      exact sum_congr rfl fun u _ => by congr 1; omega

/-- the row of the certificate for `y_j = Y_j / T` -/
def rowQ (b : ℕ) (y : ℕ → ℚ) (i : ℕ) : ℚ :=
  (2 * (i : ℚ) + 3) * ∑ l ∈ range (b + 1), (∑ j ∈ range (b - l + 1), certB i j * y (j + l)) ^ 2

theorem corr_le {S T b l : ℕ} (hT : 0 < T) {a y : ℕ → ℕ} {c : ℕ → ℚ} (hc : ∀ j, 0 ≤ c j) (h : ∀ j, S * c j ≤ a j) :
    (∑ j ∈ range (b - l + 1), c j * ((y (j + l) : ℚ) / T)) ^ 2 * (S * T) ^ 2 ≤ ((corr b a y l ^ 2 : ℕ) : ℚ) := by
  have hT' : (0 : ℚ) < T := by exact_mod_cast hT
  rw [← mul_pow]; push_cast
  refine pow_le_pow_left₀ (mul_nonneg (sum_nonneg fun j _ => mul_nonneg (hc j) (by positivity)) (by positivity)) ?_ 2
  unfold corr
  rw [sum_mul]; push_cast
  refine sum_le_sum fun j _ => ?_
  calc _ = S * c j * y (j + l) := by field_simp
    _ ≤ _ := by gcongr; exact h j

theorem rowQ_le {S T : ℕ} (hS : 1 ≤ S) (hT : 0 < T) (b : ℕ) (y : ℕ → ℕ) (i : ℕ) :
    rowQ b (fun j => (y j : ℚ) / T) i * (S * T) ^ 2 ≤ (rowN S b y i : ℚ) := by
  unfold rowQ rowN
  rw [mul_assoc, sum_mul]; push_cast
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) (by positivity)
  have := corr_le (b := b) (l := l) (S := S) (y := y) (a := fun j => bt S i j + 2) hT (certB_nonneg i) fun j => by
    refine (bt_bounds hS i j).2.trans ?_
    split_ifs
    · push_cast; exact le_rfl
    · positivity
  push_cast at this
  exact this

/-- **One piece of the rows.** -/
theorem lowPiece_sound {X S T b n i c : ℕ} {y : List ℕ} (hS : 1 ≤ S) (hT : 0 < T) (hb : b < 224) (hy : y.length = b + 1)
    (hX3 : 3 ≤ X) (hX : ((b + 1) * (S + 2)) * (∑ j ∈ range (b + 1), y.getD j 0) < X) (hn : n ≤ i + 1)
    (h : lowPiece X S y b n i c = true) :
    ∑ r ∈ Ico (i + 1 - n) (i + 1), rowQ b (fun j => (y.getD j 0 : ℚ) / T) r * (S * T) ^ 2 ≤ c := by
  have e : lowPiece X S y b n i c = fN X fun X => fN S fun S => fN (X ^ 32) fun Y => fN (b + 1) fun b1 =>
    fN (2 * (X ^ b1 / (X - 1))) fun o => fN (evl X (rev' y [])) fun T =>
      dtab S b fun D => fLN (rev' D []) fun D => dtab S i fun E => lowRows X Y S o T b1 D n i E 0 fun a => Nat.ble a c := rfl
  rw [e] at h
  simp only [fN_eq] at h
  obtain ⟨D, _, hD, h⟩ := dtab_sound' h
  rw [fLN_eq] at h
  obtain ⟨E, hE, h⟩ := dtab_sound h
  rw [lowRows_eq hS hb hD hy hX3 hX _ n i E 0 hn hE, zero_add] at h
  have h := Nat.le_of_ble_eq_true h
  have h1 : ∑ r ∈ Ico (i + 1 - n) (i + 1), rowN S b (fun j => y.getD j 0) r =
      ∑ u ∈ range n, rowN S b (fun j => y.getD j 0) (i - u) := by
    rw [sum_Ico_eq_sum_range, show i + 1 - (i + 1 - n) = n by omega, ← sum_range_reflect]
    refine sum_congr rfl fun u hu => ?_
    have := mem_range.1 hu
    congr 1; omega
  calc _ ≤ ∑ r ∈ Ico (i + 1 - n) (i + 1), (rowN S b (fun j => y.getD j 0) r : ℚ) :=
        sum_le_sum fun r _ => rowQ_le hS hT b _ r
    _ ≤ c := by rw [← h1] at h; exact_mod_cast h

/-- **The last term.** -/
theorem lowPen_sound {X S T b c : ℕ} {y : List ℕ} (hT : 0 < T) (hy : y.length = b + 1)
    (hX3 : 3 ≤ X) (hX : ((b + 1) * (S * (b + 1) + 1)) * (∑ j ∈ range (b + 1), y.getD j 0) < X)
    (h : lowPen X S y b c = true) :
    (∑ l ∈ range (b + 1), (∑ j ∈ range (b - l + 1), certD j * |(y.getD (j + l) 0 : ℚ) / T|) ^ 2) * (S * T) ^ 2 ≤ c := by
  have e : lowPen X S y b c = fN X fun X => fN S fun S => fN (b + 1) fun b1 =>
    fN (X ^ b1 / (X - 1)) fun o => fN (evl X (rev' y [])) fun T => dtab S b fun D =>
      fN ((evl X (rev' D []) + o) * T) fun Q => sqs X b1 Q 0 fun s => Nat.ble s c := rfl
  rw [e] at h
  simp only [fN_eq] at h
  obtain ⟨D, _, hD, h⟩ := dtab_sound' h
  have h1 : evl X (rev' D []) + X ^ (b + 1) / (X - 1) = ∑ j ∈ range (b + 1), (dn S j + 1) * X ^ j := by
    rw [evl_eq' (n := b + 1) fun j hj => by rw [hD, ite_eq_right (by omega)], ones_eq hX3, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [hD, ite_eq_left (by simpa [Nat.lt_succ_iff] using hj)]; ring
  have h2 : (∑ j ∈ range (b + 1), (dn S j + 1)) * (∑ j ∈ range (b + 1), y.getD j 0) < X := by
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ ?_) hX
    refine (sum_le_card_nsmul _ _ (S * (b + 1) + 1) fun j hj => ?_).trans (by simp)
    have hj' : j ≤ b := by simpa [Nat.lt_succ_iff] using hj
    have h3 : (dn S j : ℚ) ≤ ((S * (b + 1) : ℕ) : ℚ) := by
      refine (dn_le S j).trans ?_
      push_cast
      gcongr
      refine (certD_le j).trans ?_
      have : (j : ℚ) ≤ b := by exact_mod_cast hj'
      linarith
    have h3 : dn S j ≤ S * (b + 1) := by exact_mod_cast h3
    omega
  rw [sqs_eq, zero_add, h1, sum_digits hy h2] at h
  have h := Nat.le_of_ble_eq_true h
  rw [sum_mul]
  calc _ ≤ ∑ l ∈ range (b + 1), ((corr b (fun j => dn S j + 1) (fun j => y.getD j 0) l ^ 2 : ℕ) : ℚ) := by
        refine sum_le_sum fun l _ => ?_
        have h4 := corr_le (b := b) (l := l) (S := S) (y := fun j => y.getD j 0) (a := fun j => dn S j + 1) hT
          (fun j => (certD_pos j).le) fun j => by push_cast; exact (lt_dn S j).le
        refine le_trans (le_of_eq ?_) h4
        congr 2
        exact sum_congr rfl fun j _ => by rw [abs_of_nonneg (by positivity)]
    _ ≤ c := by exact_mod_cast h

end LowerDegrees.Disk
