/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the checker `checkA` proves the
polynomial test `ShellTest` at all degrees.
-/
import ThreeSpin.ShellsSteps
import Mathlib.Data.Nat.Choose.Basic

namespace ThreeSpin.Sh

open Finset

/-! ### The tables of the weights -/

theorem RepN.congr {xs l : List ℕ} {f f' : ℕ → ℚ} (h : RepN xs l f) (e : ∀ x ∈ xs, f x = f' x) : RepN xs l f' := by
  unfold RepN at *
  rw [h]; exact List.map_congr_left e

theorem RepN.of_map {xs : List ℕ} {n : ℕ → ℕ} {f : ℕ → ℚ} (e : ∀ x ∈ xs, ((n x : ℕ) : ℚ) = f x) :
    RepN xs (xs.map n) f := by
  unfold RepN
  rw [List.map_map]; exact List.map_congr_left e

theorem fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : fact (n + 1) = (n + 1) * fact n := rfl
    rw [e, ih, Nat.factorial_succ]

theorem chz_eq {a k : ℕ} (h : k ≤ a) : chz a k = a.choose k := by
  unfold chz
  rw [fact_eq, fact_eq, fact_eq, Nat.choose_eq_factorial_div_factorial h]

theorem rayZ_neg {a x : ℕ} (h1 : x ≤ a) (h2 : x % 2 = a % 2) : rayZ a (-(x : ℤ)) = rayZ a x := by
  unfold rayZ
  congr 1
  rw [← Nat.choose_symm (show (((a : ℤ) + x) / 2).toNat ≤ a by omega)]
  congr 1
  omega

theorem rayZ_pos {a : ℕ} {x : ℤ} (h : x ∈ nodes a) : 0 < rayZ a x := by
  simp only [nodes, mem_filter, mem_Icc] at h
  unfold rayZ
  exact_mod_cast Nat.choose_pos (by omega)

theorem zList_rep (a : ℕ) : RepN (half a) (zList a) fun x => (dbl x 1 : ℕ) * rayZ a x := by
  refine RepN.of_map fun x hx => ?_
  obtain ⟨h1, h2⟩ := mem_half hx
  rw [dbl_cast, chz_eq (by omega)]
  unfold rayZ
  rw [show (((a : ℤ) + (x : ℤ)) / 2).toNat = (a + x) / 2 by omega]

theorem wList_rep (b m : ℕ) : RepN (half b) (wList b m) fun x => rayW b m x :=
  RepN.of_map fun _ hx => rWn_cast (mem_half hx).1 m

theorem half_prefix (a k : ℕ) : ∃ l, half (a + 2 * k) = half a ++ l := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l ++ [a + 2 * k + 2], ?_⟩
    rw [show a + 2 * (k + 1) = a + 2 * k + 2 by ring, half_succ, hl, List.append_assoc]

theorem dList_rep {a b : ℕ} (m : ℕ) (hab : a ≤ b) (hp : b % 2 = a % 2) :
    RepN (half a) (mulLN (wList b m) (zList a)) fun x => (dbl x 1 : ℕ) * (rayW b m x * rayZ a x) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 2 * k := ⟨(b - a) / 2, by omega⟩
  obtain ⟨l, hl⟩ := half_prefix a k
  have e : wList (a + 2 * k) m = (half a).map (fun x => rWn (a + 2 * k) x m) ++ l.map (fun x => rWn (a + 2 * k) x m) := by
    unfold wList; rw [hl, List.map_append]
  rw [e, mulLN_append _ _ _ (by simp [zList])]
  refine (mulLN_rep _ _ _ (RepN.of_map (f := fun x => rayW (a + 2 * k) m x) fun x hx => ?_) (zList_rep a)).congr
    fun x _ => by ring
  exact rWn_cast ((mem_half hx).1.trans (by omega)) m

/-! ### The chain of an orthogonal family -/

theorem normOP_zero (N : Finset ℤ) (W : ℤ → ℚ) : normOP N W 0 = ∑ y ∈ N, W y := by
  unfold normOP; simp [monicOP]

theorem normOP_nonneg {N : Finset ℤ} {W : ℤ → ℚ} (h : ∀ x ∈ N, 0 < W x) (i : ℕ) : 0 ≤ normOP N W i :=
  Finset.sum_nonneg fun x hx => mul_nonneg (h x hx).le (sq_nonneg _)

theorem normOP_zero_pos {b : ℕ} {W : ℤ → ℚ} (h : ∀ x ∈ nodes b, 0 < W x) : 0 < normOP (nodes b) W 0 := by
  rw [normOP_zero]
  refine Finset.sum_pos h ⟨b, ?_⟩
  simp [nodes]

theorem sumN_norm {b : ℕ} {W : ℤ → ℚ} {l : List ℕ} (hev : ∀ x : ℕ, x ≤ b → x % 2 = b % 2 → W (-x) = W x)
    (hl : RepN (half b) l fun x => (dbl x 1 : ℕ) * W x) : ((sumN l : ℕ) : ℚ) = normOP (nodes b) W 0 := by
  rw [normOP_zero, sum_half _ b hev, sumN_rep _ _ hl]

/-- The links, with the value `0` at `0`. -/
def lk (h : ℕ → ℚ) (i : ℕ) : ℚ := if i = 0 then 0 else h i / h (i - 1)

theorem chain_op {N : Finset ℤ} {W : ℤ → ℚ} {n : ℕ} (hpos : ∀ i ≤ n, 0 < normOP N W i) (y : ℤ) :
    Chain y (fun i => monicOP N W i y) (normOP N W) (lk (normOP N W)) n where
  one := by simp [monicOP]
  rec' i := by rw [monicOP_rec]; simp [lk]
  norm i hi := by
    have := (hpos i hi.le).ne'
    simp only [lk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    field_simp
  pos := hpos

/-! ### The checks of the closed links -/

theorem udn_cast {m i : ℕ} (hi : 1 ≤ i) : 0 < udn m i := by
  have e : udn m i = 4 * (i + m) ^ 2 - 1 := rfl
  have : 1 ≤ (i + m) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem chkP_sound {norm : ℕ → ℚ} (hn : ∀ i, 0 ≤ norm i) (b m : ℕ) : ∀ (l : List (ℕ × ℕ)) (i : ℕ), 0 < norm i →
    LinksOK norm i l → chkP b m l (i + 1) = true → ∀ j < l.length,
      0 < norm (i + j + 1) ∧ norm (i + j + 1) * (udn m (i + j + 1) : ℕ) = (unn b m (i + j + 1) : ℕ) * norm (i + j) := by
  intro l
  induction l with
  | nil => intro i _ _ _ j hj; simp at hj
  | cons w l ih =>
    intro i hi hl hc j hj
    obtain ⟨h1, hc⟩ := cond_true hc
    obtain ⟨h2, hc⟩ := cond_true hc
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 : w.1 * udn m (i + 1) = w.2 * unn b m (i + 1) := Nat.eq_of_beq_eq_true h2
    obtain ⟨p1, p2, -⟩ := d_pos_next (d := norm) hi h1 hl.1 (hn _)
    cases j with
    | zero =>
      refine ⟨p1, ?_⟩
      have h2 : (w.1 : ℚ) * (udn m (i + 1) : ℕ) = w.2 * (unn b m (i + 1) : ℕ) := by exact_mod_cast h2
      refine mul_left_cancel₀ p2.ne' ?_
      calc _ = (norm (i + 1) * w.2) * (udn m (i + 1) : ℕ) := by simp only [add_zero]; ring
        _ = (w.1 * (udn m (i + 1) : ℕ)) * norm i := by rw [hl.1]; ring
        _ = _ := by rw [h2]; simp only [add_zero]; ring
    | succ j =>
      have := ih (i + 1) p1 (hl.2 h1) hc j (by simpa using hj)
      rwa [show i + 1 + j = i + (j + 1) by ring] at this

theorem chkY_sound {norm : ℕ → ℚ} (hn : ∀ i, 0 ≤ norm i) (a : ℕ) : ∀ (l : List (ℕ × ℕ)) (i : ℕ), 0 < norm i →
    LinksOK norm i l → chkY a l (i + 1) = true → ∀ j < l.length,
      0 < norm (i + j + 1) ∧ norm (i + j + 1) = (vv a (i + j + 1) : ℕ) * norm (i + j) := by
  intro l
  induction l with
  | nil => intro i _ _ _ j hj; simp at hj
  | cons w l ih =>
    intro i hi hl hc j hj
    obtain ⟨h1, hc⟩ := cond_true hc
    obtain ⟨h2, hc⟩ := cond_true hc
    have h1 := Nat.le_of_ble_eq_true h1
    have h2 : w.1 = w.2 * vv a (i + 1) := Nat.eq_of_beq_eq_true h2
    obtain ⟨p1, p2, -⟩ := d_pos_next (d := norm) hi h1 hl.1 (hn _)
    cases j with
    | zero =>
      refine ⟨p1, ?_⟩
      have h2 : (w.1 : ℚ) = w.2 * (vv a (i + 1) : ℕ) := by exact_mod_cast h2
      refine mul_left_cancel₀ p2.ne' ?_
      calc _ = norm (i + 1) * w.2 := by simp only [add_zero]; ring
        _ = _ := by rw [hl.1, h2]; simp only [add_zero]; ring
    | succ j =>
      have := ih (i + 1) p1 (hl.2 h1) hc j (by simpa using hj)
      rwa [show i + 1 + j = i + (j + 1) by ring] at this

theorem lcmL_dvd : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → 0 < lcmL l ∧ ∀ x ∈ l, x ∣ lcmL l := by
  intro l
  induction l with
  | nil => intro _; exact ⟨Nat.one_pos, by simp⟩
  | cons x l ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun y hy => h y (by simp [hy])
    have e : lcmL (x :: l) = Nat.lcm x (lcmL l) := by
      have e : lcmL (x :: l) = x * (lcmL l / Nat.gcd x (lcmL l)) := rfl
      rw [e, Nat.lcm, Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]
    rw [e]
    refine ⟨Nat.lcm_pos (h x (by simp)) h1, fun y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Nat.dvd_lcm_left _ _
    · exact (h2 y hy).trans (Nat.dvd_lcm_right _ _)

theorem gd_range_map (f : ℕ → ℕ) {n i : ℕ} (h : i < n) : gd ((List.range n).map f) i = f i := by
  unfold gd
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]; rfl

/-! ### The soundness of the checker -/

theorem test_of_res {a b m R r : ℕ} (hr : r ≤ a) (hR : R = (m * (b + m + 1)) ^ 5 * m ^ 2)
    (hP : ∀ i ≤ a / 2, 0 < normOP (nodes b) (rayW b m) i) (hQ : ∀ i ≤ a, 0 < normOP (nodes a) (rayZ a) i)
    (h : ResOK m R (fun y i => monicOP (nodes b) (rayW b m) i y) (fun y i => monicOP (nodes a) (rayZ a) i y)
      (fun y i => monicOP (nodes a) (fun x => rayW b m x * rayZ a x) i y) (normOP (nodes b) (rayW b m)) (normOP (nodes a) (rayZ a))
      (normOP (nodes a) (fun x => rayW b m x * rayZ a x)) r) :
    ∃ t : ℕ → ℚ, ShellTest b m a r fun i => (t i : ℝ) := by
  obtain ⟨hd, z, hz, hE⟩ := h
  set hh := normOP (nodes b) (rayW b m)
  set gg := normOP (nodes a) (rayZ a)
  set dd := normOP (nodes a) (fun x => rayW b m x * rayZ a x)
  refine ⟨fun i => dd r * z i / (hh i * gg (r - i)), fun y _ => ?_, ?_⟩
  · have := (hz y).eq
    simp only [] at this
    rw [this, mul_sum]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    ring
  · have e : ∑ i ∈ range (r / 2 + 1), ((m : ℚ) + i) * (m + i + 1) * (dd r * z i / (hh i * gg (r - i))) ^ 2 *
        (hh i * gg (r - i)) = dd r * (dd r * ∑ i ∈ range (r / 2 + 1), ((m : ℚ) + i) * (m + i + 1) * z i ^ 2 /
          (hh i * gg (r - i))) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      have h1 := hP i (by omega)
      have h2 := hQ (r - i) (by omega)
      field_simp
    have H : (∑ i ∈ range (r / 2 + 1), ((m : ℚ) + i) * (m + i + 1) * (dd r * z i / (hh i * gg (r - i))) ^ 2 *
        (hh i * gg (r - i))) ^ 4 ≤ dd r ^ 4 * ((m : ℚ) * (b + m + 1)) ^ 5 * m ^ 2 := by
      rw [e, mul_pow, mul_assoc]
      refine mul_le_mul_of_nonneg_left (hE.trans ?_) (by positivity)
      rw [hR]; push_cast; exact le_rfl
    have H' := (Rat.cast_le (K := ℝ)).2 H
    push_cast at H' ⊢
    exact H'

theorem frac_red (x : ℕ) {y : ℕ} (h : 1 ≤ y / Nat.gcd x y) :
    0 < y ∧ ((x / Nat.gcd x y : ℕ) : ℚ) / ((y / Nat.gcd x y : ℕ) : ℚ) = x / y := by
  have hy : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h0 | h0
    · rw [h0, Nat.zero_div] at h; omega
    · exact h0
  have hg : (0 : ℚ) < Nat.gcd x y := by exact_mod_cast Nat.gcd_pos_of_pos_right x hy
  have h1 : ((x / Nat.gcd x y : ℕ) : ℚ) * Nat.gcd x y = x := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have h2 : ((y / Nat.gcd x y : ℕ) : ℚ) * Nat.gcd x y = y := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  refine ⟨hy, ?_⟩
  conv_rhs => rw [← h1, ← h2]
  rw [mul_div_mul_right _ _ hg.ne']

theorem rep_zero {P Q F h g d z : ℕ → ℚ} (hP : P 0 = 1) (hQ : Q 0 = 1) (hF : F 0 = 1) (h0 : 0 < h 0) (g0 : 0 < g 0)
    (d0 : 0 < d 0) (hz : z 0 = h 0 * g 0 / d 0) : Rep P Q F h g d 0 z := by
  constructor <;> simp only [Nat.zero_div, zero_add, sum_range_one, Nat.sub_zero, hP, hQ, hF, hz] <;> field_simp

theorem rep_one {y : ℚ} {P Q F h g d z : ℕ → ℚ} (hP : P 0 = 1) (hQ : Q 1 = y) (hF : F 1 = y) (h0 : 0 < h 0)
    (g0 : 0 < g 1) (d0 : 0 < d 1) (hz : z 0 = h 0 * g 1 / d 1) : Rep P Q F h g d 1 z := by
  constructor <;> simp only [Nat.reduceDiv, zero_add, sum_range_one, Nat.sub_zero, hP, hQ, hF, hz] <;> field_simp

theorem check_sound {a b m : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hp : b % 2 = a % 2)
    (hY : chkY a (links (half a) (zList a) a) 1 = true) (h : check a (half a) (zList a) b m = true) :
    ∀ r ≤ a, ∃ t : ℕ → ℚ, ShellTest b m a r fun i => (t i : ℝ) := by
  -- the weights
  have evW : ∀ x : ℕ, rayW b m (-x) = rayW b m x := fun x => rayW_sq (by ring)
  have posW : ∀ x ∈ nodes b, 0 < rayW b m x := fun x hx => rayW_pos (by
    simp only [nodes, mem_filter, mem_Icc] at hx
    exact sq_le_sq' (by omega) (by omega))
  have posD : ∀ x ∈ nodes a, 0 < rayW b m x * rayZ a x := fun x hx => mul_pos (posW x (by
    simp only [nodes, mem_filter, mem_Icc] at hx ⊢; omega)) (rayZ_pos hx)
  have repY := zList_rep a
  have repD := dList_rep m hab hp
  have repP : RepN (half b) (mulLN (wList b m) ((half b).map fun x => dbl x 1))
      fun x => (dbl x 1 : ℕ) * rayW b m x :=
    (mulLN_rep _ _ _ (wList_rep b m) (RepN.of_map (f := fun x => ((dbl x 1 : ℕ) : ℚ)) fun _ _ => rfl)).congr
      fun x _ => by ring
  have evD : ∀ x : ℕ, x ≤ a → x % 2 = a % 2 → rayW b m (-x) * rayZ a (-x) = rayW b m x * rayZ a x := by
    intro x h1 h2; rw [evW, rayZ_neg h1 h2]
  have h0P := normOP_zero_pos posW
  have h0Y := normOP_zero_pos fun x hx => rayZ_pos (a := a) hx
  have h0D := normOP_zero_pos posD
  have LP := links_op (fun x _ _ => evW x) repP h0P (a / 2)
  have LY := links_op (fun x h1 h2 => rayZ_neg h1 h2) repY h0Y a
  have LD := links_op (W := fun x => rayW b m x * rayZ a x) evD repD h0D a
  have sP := sumN_norm (fun x _ _ => evW x) repP
  have sY := sumN_norm (fun x h1 h2 => rayZ_neg h1 h2) repY
  have sD := sumN_norm (W := fun x => rayW b m x * rayZ a x) evD repD
  have nY := chkY_sound (normOP_nonneg fun x hx => rayZ_pos (a := a) hx) a _ 0 h0Y LY hY
  have lenD : (links (half a) (mulLN (wList b m) (zList a)) a).length = a := chain_length _ _ _ _ _ _ _
  rw [show (links (half a) (zList a) a).length = a from chain_length _ _ _ _ _ _ _] at nY
  -- the checks
  unfold check at h
  simp only [fN_eq, fLN_eq] at h
  obtain ⟨hcP, h⟩ := cond_true h
  have nP := chkP_sound (normOP_nonneg posW) b m _ 0 h0P LP hcP
  rw [show (links (half b) (mulLN (wList b m) ((half b).map fun x => dbl x 1)) (a / 2)).length = a / 2 from
    chain_length _ _ _ _ _ _ _] at nP
  simp only [zero_add] at nP nY
  have dv : ∀ x y, Nat.div x y = x / y := fun _ _ => rfl
  simp only [dv, Nat.mul_eq, Nat.pow_eq, Nat.add_eq, Nat.succ_eq_add_one] at h
  generalize sumN (mulLN (wList b m) ((half b).map fun x => dbl x 1)) = h0 at *
  generalize sumN (zList a) = g0 at *
  generalize sumN (mulLN (wList b m) (zList a)) = d0 at *
  generalize links (half a) (mulLN (wList b m) (zList a)) a = lD at *
  set hh := normOP (nodes b) (rayW b m) with hhd
  set gg := normOP (nodes a) (rayZ a) with hgd
  set dd := normOP (nodes a) (fun x => rayW b m x * rayZ a x) with hdd
  have hhpos : ∀ i ≤ a / 2, 0 < hh i := fun i hi => by
    cases i with
    | zero => exact h0P
    | succ i => exact (nP i (by omega)).1
  have ggpos : ∀ i ≤ a, 0 < gg i := fun i hi => by
    cases i with
    | zero => exact h0Y
    | succ i => exact (nY i (by omega)).1
  -- the common denominator
  have hUd := lcmL_dvd ((List.range (a / 2)).map fun i => udn m (i + 1)) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact udn_cast (by omega))
  generalize lcmL ((List.range (a / 2)).map fun i => udn m (i + 1)) = U at *
  have huu : ∀ i ≤ a / 2, gd (0 :: (List.range (a / 2)).map fun i => U / udn m (i + 1) * unn b m (i + 1)) i =
      U * lk hh i := by
    intro i hi
    cases i with
    | zero => simp [lk]
    | succ i =>
      rw [gd_cons_succ, gd_range_map _ (by omega)]
      have h1 := (nP i (by omega)).2
      have h2 := hhpos i (by omega)
      have h3 : ((U / udn m (i + 1) : ℕ) : ℚ) * (udn m (i + 1) : ℕ) = U := by
        exact_mod_cast Nat.div_mul_cancel (hUd.2 _ (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩))
      have h4 : (0 : ℚ) < (udn m (i + 1) : ℕ) := by exact_mod_cast udn_cast (m := m) (i := i + 1) (by omega)
      simp only [lk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      rw [mul_div_assoc', eq_div_iff h2.ne', ← h3, Nat.cast_mul]
      linear_combination (-((U / udn m (i + 1) : ℕ) : ℚ)) * h1
  generalize (0 :: (List.range (a / 2)).map fun i => U / udn m (i + 1) * unn b m (i + 1)) = uu at *
  obtain ⟨c1, h⟩ := cond_true h
  obtain ⟨c2, h⟩ := cond_true h
  have c1 := Nat.le_of_ble_eq_true c1
  have X : Ctx a U uu (fun y i => monicOP (nodes b) (rayW b m) i y) (fun y i => monicOP (nodes a) (rayZ a) i y)
      (fun y i => monicOP (nodes a) (fun x => rayW b m x * rayZ a x) i y) hh gg dd (lk hh) (lk gg) :=
    { hP := fun y => chain_op hhpos y
      hQ := fun y => chain_op ggpos y
      one := fun y => by simp [monicOP]
      rec' := fun y i => rfl
      hu0 := by simp [lk]
      hU := hUd.1
      huu := huu
      hv := fun j h1 h2 => by
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have h3 := ggpos j (by omega)
        simp only [lk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
        rw [(nY j (by omega)).2]
        field_simp }
  -- the degree `0`
  obtain ⟨-, e0⟩ := frac_red _ c1
  have R0 : ∀ y : ℤ, Rep (fun i => monicOP (nodes b) (rayW b m) i y) (fun i => monicOP (nodes a) (rayZ a) i y)
      (fun i => monicOP (nodes a) (fun x => rayW b m x * rayZ a x) i y) hh gg dd 0
      (fun i => gd [h0 * g0 / (h0 * g0).gcd d0] i / ((d0 / (h0 * g0).gcd d0 : ℕ) : ℚ)) := fun y => by
    refine rep_zero rfl rfl rfl h0P h0Y h0D ?_
    rw [gd_cons_zero, e0, Nat.cast_mul, sP, sY, sD]
  have r0 := res_of_ener X (Nat.zero_le a) h0D c1 rfl R0 c2
  -- the degree `1`
  cases lD with
  | nil => simp at h
  | cons w ws =>
    simp only [] at h
    obtain ⟨c3, h⟩ := cond_true h
    obtain ⟨c4, h⟩ := cond_true h
    have c3 := Nat.le_of_ble_eq_true c3
    obtain ⟨p1, e1⟩ := frac_red _ c3
    have hw : 0 < w.1 := Nat.pos_of_mul_pos_left p1
    obtain ⟨q1, q2, -⟩ := d_pos_next (d := dd) h0D hw LD.1 (normOP_nonneg posD _)
    have hwq : (0 : ℚ) < w.1 := by exact_mod_cast hw
    have R1 : ∀ y : ℤ, Rep (fun i => monicOP (nodes b) (rayW b m) i y) (fun i => monicOP (nodes a) (rayZ a) i y)
        (fun i => monicOP (nodes a) (fun x => rayW b m x * rayZ a x) i y) hh gg dd 1
        (fun i => gd [h0 * g0 / (h0 * g0).gcd d0 * a * w.2 / Nat.gcd (h0 * g0 / (h0 * g0).gcd d0 * a * w.2) (d0 / (h0 * g0).gcd d0 * w.1)] i /
          ((d0 / (h0 * g0).gcd d0 * w.1 / Nat.gcd (h0 * g0 / (h0 * g0).gcd d0 * a * w.2) (d0 / (h0 * g0).gcd d0 * w.1) : ℕ) : ℚ)) := fun y => by
      refine rep_one (y := (y : ℚ)) rfl (by simp [monicOP]) (by simp [monicOP]) h0P (ggpos 1 ha) q1 ?_
      rw [gd_cons_zero, e1]
      have f1 := (nY 0 (by omega)).2
      have f2 : ((vv a (0 + 1) : ℕ) : ℚ) = a := by
        have e : vv a (0 + 1) = 1 * (a + 1 - 1) := rfl
        rw [e, one_mul, Nat.add_sub_cancel]
      have f3 : dd 1 = w.1 * dd 0 / w.2 := by rw [← LD.1]; field_simp
      have f0 : (0 : ℚ) < ((d0 / (h0 * g0).gcd d0 : ℕ) : ℚ) := by exact_mod_cast c1
      rw [f2, zero_add] at f1
      rw [f1, f3]
      push_cast
      have e0' : ((h0 * g0 / (h0 * g0).gcd d0 : ℕ) : ℚ) = hh 0 * gg 0 / dd 0 * ((d0 / (h0 * g0).gcd d0 : ℕ) : ℚ) := by
        rw [← sP, ← sY, ← sD, ← Nat.cast_mul, ← e0]; field_simp
      rw [e0']
      field_simp
    have r1 := res_of_ener X ha q1 c3 rfl R1 c4
    have r2 := mainL_sound X (normOP_nonneg posD) ws 0 0 2 _ _ _ _ [] [] 1 _ h (.inl rfl) rfl
      (by simp only [List.length_cons] at lenD; omega)
      (fun i hi => by
        rcases Nat.eq_zero_or_pos i with rfl | h
        · exact h0D
        · obtain rfl : i = 1 := by omega
          exact q1) (LD.2 hw) c3 c1 rfl rfl R1 R0 ⟨rfl, rfl, one_pos, fun k' hk' => by omega⟩
      (fun i => by rw [gd_tl, add_comm])
    intro r hr
    refine test_of_res hr rfl hhpos ggpos ?_
    match r, hr with
    | 0, _ => exact r0
    | 1, _ => exact r1
    | r + 2, hr => exact r2 (r + 2) (by omega) hr

theorem checkA_sound {a : ℕ} {l : List (ℕ × ℕ)} (ha : 1 ≤ a) (h : checkA a l = true) {b m : ℕ} (hl : (b, m) ∈ l)
    (hab : a ≤ b) (hp : b % 2 = a % 2) : ∀ r ≤ a, ∃ t : ℕ → ℚ, ShellTest b m a r fun i => (t i : ℝ) := by
  unfold checkA at h
  simp only [fLN_eq] at h
  obtain ⟨h1, h2⟩ := cond_true h
  exact check_sound ha hab hp h1 (List.all_eq_true.1 h2 _ hl)

end ThreeSpin.Sh
