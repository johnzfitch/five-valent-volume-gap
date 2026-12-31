/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: the linear forms of `LaterCode`
enclose the real numbers, so that a program which returns `true` proves its tests (`prog_sound`).
-/
import SharpSlope.LaterCode
import ThreeSpin.ShellsWedge
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SharpSlope.Later

open ThreeSpin.Sh

/-- The arithmetic of the real numbers. -/
@[reducible] noncomputable def rlOps : Ops ℝ Prop where
  add a b k := k (a + b)
  sub a b k := k (a - b)
  mul a b k := k (a * b)
  sq a k := k (a ^ 2)
  inv a k := k a⁻¹
  sqrt a k := k (√a)
  addc n a k := k (a + n)
  subc n a k := k (n - a)
  mulc n a k := k (n * a)
  divc n a k := k (a / (n + 1))
  pos a k := 0 < a ∧ k
  ok := True

/-! ### The integer operations -/

theorem ia_eq (x y : ℤ) : ia x y = x + y := by
  cases x <;> cases y <;>
    simp only [ia, Int.subNatNat_eq_coe, Nat.add_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.succ_eq_add_one] <;>
    push_cast <;> ring
theorem ineg_eq (x : ℤ) : ineg x = -x := by
  cases x <;> simp [ineg, Int.negOfNat_eq, Int.negSucc_eq]
theorem im_eq (x y : ℤ) : im x y = x * y := by
  cases x <;> cases y <;>
    simp only [im, Int.negOfNat_eq, Nat.mul_eq, Int.ofNat_eq_natCast, Int.negSucc_eq, Nat.succ_eq_add_one] <;>
    push_cast <;> ring
theorem iabs_eq (x : ℤ) : ((iabs x : ℕ) : ℝ) = |(x : ℝ)| := by
  cases x with
  | ofNat n => simp [iabs]
  | negSucc n =>
    have : ((Int.negSucc n : ℤ) : ℝ) = -((n : ℝ) + 1) := by rw [Int.negSucc_eq]; push_cast; ring
    rw [this, abs_neg, abs_of_nonneg (by positivity)]
    simp [iabs]
theorem idv_err (k : ℕ) (hk : 0 < k) (x : ℤ) : |(x : ℝ) / k - (idv k x : ℤ)| ≤ 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h : ∀ n : ℕ, ((n / k : ℕ) : ℝ) ≤ n / k ∧ (n : ℝ) / k ≤ (n / k : ℕ) + 1 - 1 / k := by
    intro n
    refine ⟨Nat.cast_div_le, ?_⟩
    have := Nat.lt_div_mul_add (a := n) hk
    have : (n : ℝ) + 1 ≤ ((n / k : ℕ) : ℝ) * k + k := by exact_mod_cast this
    rw [div_le_iff₀ hk', sub_mul, one_div, inv_mul_cancel₀ hk'.ne']
    linarith
  have h1 : 0 ≤ 1 / (k : ℝ) := by positivity
  cases x with
  | ofNat n =>
    have := h n
    have e : idv k (Int.ofNat n) = Int.ofNat (n / k) := rfl
    rw [e, abs_le]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    constructor <;> linarith
  | negSucc n =>
    have := h n
    have e : idv k (Int.negSucc n) = Int.negSucc (n / k) := rfl
    have e1 : ∀ n : ℕ, ((Int.negSucc n : ℤ) : ℝ) = -((n : ℝ) + 1) := fun n => by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [e, e1, e1, abs_le]
    have e2 : -((n : ℝ) + 1) / k = -((n : ℝ) / k) - 1 / k := by ring
    rw [e2]
    constructor <;> linarith
theorem nat_div_err (n : ℕ) {k : ℕ} (hk : 0 < k) : (n : ℝ) / k ≤ (n / k : ℕ) + 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have := Nat.lt_div_mul_add (a := n) hk
  have : (n : ℝ) + 1 ≤ ((n / k : ℕ) : ℝ) * k + k := by exact_mod_cast this
  rw [div_le_iff₀ hk']
  linarith

/-! ### The enclosure -/

/-- the normalised coordinates of a point of the box -/
structure Eps where
  (p q r : ℝ)
  hp : |p| ≤ 1
  hq : |q| ≤ 1
  hr : |r| ≤ 1

variable (ε : Eps)

/-- the linear part -/
def lin (a b d : ℝ) : ℝ := a * ε.p + b * ε.q + d * ε.r

theorem lin_le (a b d : ℝ) : |lin ε a b d| ≤ |a| + |b| + |d| := by
  unfold lin
  have h : ∀ x y : ℝ, |y| ≤ 1 → |x * y| ≤ |x| := fun x y h => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h
  calc _ ≤ |a * ε.p| + |b * ε.q| + |d * ε.r| := abs_add_three _ _ _
    _ ≤ _ := add_le_add_three (h _ _ ε.hp) (h _ _ ε.hq) (h _ _ ε.hr)

/-- `s` encloses `r`. -/
def Rel (s : TM) (r : ℝ) : Prop := |r * U - (s.c + lin ε s.a s.b s.d)| ≤ s.e

theorem U_pos : (0 : ℝ) < U := by norm_num [U]
theorem U_pos' : 0 < U := by norm_num [U]

variable {ε}

theorem rad_eq (s : TM) : ((rad s : ℕ) : ℝ) = |(s.a : ℝ)| + |(s.b : ℝ)| + |(s.d : ℝ)| + s.e := by
  obtain ⟨c, a, b, d, e⟩ := s
  have : rad ⟨c, a, b, d, e⟩ = iabs a + iabs b + (iabs d + e) := rfl
  rw [this]; push_cast; rw [iabs_eq, iabs_eq, iabs_eq]; ring

theorem Rel.rad {s : TM} {r : ℝ} (h : Rel ε s r) : |r * U - s.c| ≤ rad s := by
  rw [rad_eq]
  have h1 := lin_le ε s.a s.b s.d
  have : r * U - s.c = (r * U - (s.c + lin ε s.a s.b s.d)) + lin ε s.a s.b s.d := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  unfold Rel at h
  linarith

theorem mk_eq (c a b d : ℤ) (e : ℕ) (k : TM → Bool) : mk c a b d e k = k ⟨c, a, b, d, e⟩ := by simp [mk]

/-- Rounded coefficients. -/
theorem rel_of {s : TM} {r c a b d δc δ E : ℝ} (h : |r * U - (c + lin ε a b d)| ≤ E) (hc : |c - s.c| ≤ δc)
    (hab : |a - s.a| + |b - s.b| + |d - s.d| ≤ δ) (he : E + δc + δ ≤ s.e) : Rel ε s r := by
  unfold Rel
  have h1 := lin_le ε (a - s.a) (b - s.b) (d - s.d)
  have : r * U - (s.c + lin ε s.a s.b s.d) = (r * U - (c + lin ε a b d)) + (c - s.c) +
      lin ε (a - s.a) (b - s.b) (d - s.d) := by unfold lin; ring
  rw [this]
  refine (abs_add_three _ _ _).trans ?_
  linarith

section ops
variable {s t : TM} {r r' : ℝ} {k : TM → Bool} {k' : ℝ → Prop}

theorem add_sound (hs : Rel ε s r) (ht : Rel ε t r') (H : ∀ u q, Rel ε u q → k u = true → k' q) :
    tmOps.add s t k = true → rlOps.add r r' k' := by
  obtain ⟨c, a, b, d, e⟩ := s
  obtain ⟨c', a', b', d', e'⟩ := t
  intro h
  have E : tadd ⟨c, a, b, d, e⟩ ⟨c', a', b', d', e'⟩ k = mk (ia c c') (ia a a') (ia b b') (ia d d') (e + e') k := rfl
  replace h := E.symm.trans h
  rw [mk_eq] at h
  refine H _ _ ?_ h
  unfold Rel at *
  simp only [ia_eq] at *
  have : (r + r') * U - (((c + c' : ℤ) : ℝ) + lin ε ((a + a' : ℤ) : ℝ) ((b + b' : ℤ) : ℝ) ((d + d' : ℤ) : ℝ)) =
      (r * U - (c + lin ε a b d)) + (r' * U - (c' + lin ε a' b' d')) := by unfold lin; push_cast; ring
  rw [this]; push_cast
  exact (abs_add_le _ _).trans (add_le_add hs ht)

theorem sub_sound (hs : Rel ε s r) (ht : Rel ε t r') (H : ∀ u q, Rel ε u q → k u = true → k' q) :
    tmOps.sub s t k = true → rlOps.sub r r' k' := by
  obtain ⟨c, a, b, d, e⟩ := s
  obtain ⟨c', a', b', d', e'⟩ := t
  intro h
  have E : tsub ⟨c, a, b, d, e⟩ ⟨c', a', b', d', e'⟩ k =
    mk (ia c (ineg c')) (ia a (ineg a')) (ia b (ineg b')) (ia d (ineg d')) (e + e') k := rfl
  replace h := E.symm.trans h
  rw [mk_eq] at h
  refine H _ _ ?_ h
  unfold Rel at *
  simp only [ia_eq, ineg_eq] at *
  have : (r - r') * U - (((c + -c' : ℤ) : ℝ) + lin ε ((a + -a' : ℤ) : ℝ) ((b + -b' : ℤ) : ℝ) ((d + -d' : ℤ) : ℝ)) =
      (r * U - (c + lin ε a b d)) - (r' * U - (c' + lin ε a' b' d')) := by unfold lin; push_cast; ring
  rw [this]; push_cast
  exact (abs_sub _ _).trans (add_le_add hs ht)

theorem mul_sound (hs : Rel ε s r) (ht : Rel ε t r') (H : ∀ u q, Rel ε u q → k u = true → k' q) :
    tmOps.mul s t k = true → rlOps.mul r r' k' := by
  intro h
  have hs2 := hs.rad
  have ht2 := ht.rad
  obtain ⟨c, a, b, d, e⟩ := s
  obtain ⟨c', a', b', d', e'⟩ := t
  set S : TM := ⟨c, a, b, d, e⟩
  set T : TM := ⟨c', a', b', d', e'⟩
  have E : tmul S T k = fN (rad S) fun rs => fN (rad T) fun rt =>
    mk (idv U (im c c')) (idv U (ia (im c a') (im c' a))) (idv U (ia (im c b') (im c' b)))
      (idv U (ia (im c d') (im c' d))) ((iabs c * e' + iabs c' * e + rs * rt) / U + 5) k := rfl
  replace h := E.symm.trans h
  rw [fN_eq, fN_eq, mk_eq] at h
  refine H _ _ ?_ h
  have hU := U_pos
  simp only [ia_eq, im_eq]
  have i1 := idv_err U U_pos' (c * c')
  have i2 := idv_err U U_pos' (c * a' + c' * a)
  have i3 := idv_err U U_pos' (c * b' + c' * b)
  have i4 := idv_err U U_pos' (c * d' + c' * d)
  have i5 := nat_div_err (iabs c * e' + iabs c' * e + rad S * rad T) U_pos'
  refine rel_of (δc := 1) (δ := 3) (E := (((iabs c * e' + iabs c' * e + rad S * rad T : ℕ) : ℝ)) / U) ?_ i1
    (by linarith) (by push_cast at i5 ⊢; linarith)
  have e1 : r * r' * U - (((c * c' : ℤ) : ℝ) / U + lin ε (((c * a' + c' * a : ℤ) : ℝ) / U)
      (((c * b' + c' * b : ℤ) : ℝ) / U) (((c * d' + c' * d : ℤ) : ℝ) / U)) =
      (c * (r' * U - (c' + lin ε a' b' d')) + c' * (r * U - (c + lin ε a b d)) + (r * U - c) * (r' * U - c')) / U := by
    unfold lin; push_cast; field_simp; ring
  rw [e1, abs_div, abs_of_pos hU]
  refine div_le_div_of_nonneg_right ?_ hU.le
  push_cast
  rw [iabs_eq, iabs_eq]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  unfold Rel at hs ht
  have h1 : 0 ≤ ((rad S : ℕ) : ℝ) := by positivity
  gcongr

theorem sq_sound (hs : Rel ε s r) (H : ∀ u q, Rel ε u q → k u = true → k' q) :
    tmOps.sq s k = true → rlOps.sq r k' := by
  intro h
  have hs2 := hs.rad
  obtain ⟨c, a, b, d, e⟩ := s
  set S : TM := ⟨c, a, b, d, e⟩
  have E : tsq S k = fN (rad S) fun rs => fI (ia c c) fun cc =>
    mk (idv U (im c c)) (idv U (im cc a)) (idv U (im cc b)) (idv U (im cc d)) ((iabs cc * e + rs * rs) / U + 5) k := rfl
  replace h := E.symm.trans h
  rw [fN_eq, fI_eq, mk_eq] at h
  refine H _ _ ?_ h
  have hU := U_pos
  simp only [ia_eq, im_eq]
  have i1 := idv_err U U_pos' (c * c)
  have i2 := idv_err U U_pos' ((c + c) * a)
  have i3 := idv_err U U_pos' ((c + c) * b)
  have i4 := idv_err U U_pos' ((c + c) * d)
  have i5 := nat_div_err (iabs (c + c) * e + rad S * rad S) U_pos'
  refine rel_of (δc := 1) (δ := 3) (E := (((iabs (c + c) * e + rad S * rad S : ℕ) : ℝ)) / U) ?_ i1
    (by linarith) (by push_cast at i5 ⊢; linarith)
  have e1 : r ^ 2 * U - (((c * c : ℤ) : ℝ) / U + lin ε ((((c + c) * a : ℤ) : ℝ) / U)
      ((((c + c) * b : ℤ) : ℝ) / U) ((((c + c) * d : ℤ) : ℝ) / U)) =
      (((c + c : ℤ) : ℝ) * (r * U - (c + lin ε a b d)) + (r * U - c) * (r * U - c)) / U := by
    unfold lin; push_cast; field_simp; ring
  rw [e1, abs_div, abs_of_pos hU]
  refine div_le_div_of_nonneg_right ?_ hU.le
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, iabs_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  unfold Rel at hs
  have h1 : 0 ≤ ((rad S : ℕ) : ℝ) := by positivity
  gcongr

theorem addc_sound (n : ℤ) (hs : Rel ε s r) (H : ∀ u q, Rel ε u q → k u = true → k' q) :
    tmOps.addc n s k = true → rlOps.addc n r k' := by
  obtain ⟨c, a, b, d, e⟩ := s
  intro h
  have E : taddc n ⟨c, a, b, d, e⟩ k = fI (ia (im n (Int.ofNat U)) c) fun c => k ⟨c, a, b, d, e⟩ := rfl
  replace h := E.symm.trans h
  rw [fI_eq] at h
  refine H _ _ ?_ h
  unfold Rel at *
  simp only [ia_eq, im_eq] at *
  have : (r + n) * U - (((n * Int.ofNat U + c : ℤ) : ℝ) + lin ε a b d) = r * U - (c + lin ε a b d) := by
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  rw [this]; exact hs

theorem subc_sound (n : ℤ) (hs : Rel ε s r) (H : ∀ u q, Rel ε u q → k u = true → k' q) :
    tmOps.subc n s k = true → rlOps.subc n r k' := by
  obtain ⟨c, a, b, d, e⟩ := s
  intro h
  have E : tsubc n ⟨c, a, b, d, e⟩ k = mk (ia (im n (Int.ofNat U)) (ineg c)) (ineg a) (ineg b) (ineg d) e k := rfl
  replace h := E.symm.trans h
  rw [mk_eq] at h
  refine H _ _ ?_ h
  unfold Rel at *
  simp only [ia_eq, im_eq, ineg_eq] at *
  have : (n - r) * U - (((n * Int.ofNat U + -c : ℤ) : ℝ) + lin ε ((-a : ℤ) : ℝ) ((-b : ℤ) : ℝ) ((-d : ℤ) : ℝ)) =
      -(r * U - (c + lin ε a b d)) := by
    simp only [Int.ofNat_eq_natCast]; unfold lin; push_cast; ring
  rw [this, abs_neg]; exact hs

theorem mulc_sound (n : ℕ) (hs : Rel ε s r) (H : ∀ u q, Rel ε u q → k u = true → k' q) :
    tmOps.mulc n s k = true → rlOps.mulc n r k' := by
  obtain ⟨c, a, b, d, e⟩ := s
  intro h
  have E : tmulc n ⟨c, a, b, d, e⟩ k =
    mk (im (Int.ofNat n) c) (im (Int.ofNat n) a) (im (Int.ofNat n) b) (im (Int.ofNat n) d) (n * e) k := rfl
  replace h := E.symm.trans h
  rw [mk_eq] at h
  refine H _ _ ?_ h
  unfold Rel at *
  simp only [im_eq, Int.ofNat_eq_natCast] at *
  have : (n * r) * U - (((n * c : ℤ) : ℝ) + lin ε ((n * a : ℤ) : ℝ) ((n * b : ℤ) : ℝ) ((n * d : ℤ) : ℝ)) =
      n * (r * U - (c + lin ε a b d)) := by unfold lin; push_cast; ring
  rw [this, abs_mul, Nat.abs_cast]; push_cast
  gcongr

theorem divc_sound (n : ℕ) (hs : Rel ε s r) (H : ∀ u q, Rel ε u q → k u = true → k' q) :
    tmOps.divc n s k = true → rlOps.divc n r k' := by
  obtain ⟨c, a, b, d, e⟩ := s
  intro h
  have E : tdivc n ⟨c, a, b, d, e⟩ k =
    mk (idv (n + 1) c) (idv (n + 1) a) (idv (n + 1) b) (idv (n + 1) d) (e / (n + 1) + 5) k := rfl
  replace h := E.symm.trans h
  rw [mk_eq] at h
  refine H _ _ ?_ h
  have hn : 0 < n + 1 := by omega
  have hn' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have i1 := idv_err (n + 1) hn c
  have i2 := idv_err (n + 1) hn a
  have i3 := idv_err (n + 1) hn b
  have i4 := idv_err (n + 1) hn d
  have i5 := nat_div_err e hn
  refine rel_of (δc := 1) (δ := 3) (E := (e : ℝ) / (n + 1 : ℕ)) ?_ i1 (by linarith)
    (by rw [Nat.cast_add (e / (n + 1))]; push_cast at i5 ⊢; linarith)
  have e1 : r / (n + 1) * U - ((c : ℝ) / (n + 1 : ℕ) + lin ε ((a : ℝ) / (n + 1 : ℕ)) ((b : ℝ) / (n + 1 : ℕ))
      ((d : ℝ) / (n + 1 : ℕ))) = (r * U - (c + lin ε a b d)) / (n + 1 : ℕ) := by
    unfold lin; push_cast; field_simp
  rw [e1, abs_div, abs_of_pos hn']
  exact div_le_div_of_nonneg_right hs hn'.le

theorem pos_sound {l : Bool} {l' : Prop} (hs : Rel ε s r) (H : l = true → l') :
    tmOps.pos s l = true → rlOps.pos r l' := by
  intro h
  have hs2 := hs.rad
  obtain ⟨c, a, b, d, e⟩ := s
  obtain ⟨h1, h2⟩ := ThreeSpin.Sh.cond_true (show cond _ l false = true from h)
  refine ⟨?_, H h2⟩
  cases c with
  | negSucc c => exact absurd h1 (by simp)
  | ofNat c =>
    have h1 : rad ⟨Int.ofNat c, a, b, d, e⟩ < c := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h1)
    have h1 : ((rad ⟨Int.ofNat c, a, b, d, e⟩ : ℕ) : ℝ) < c := by exact_mod_cast h1
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hs2 h1
    have := (abs_le.1 hs2).1
    exact pos_of_mul_pos_left (show 0 < r * U by linarith) U_pos.le

theorem inv_sound (hs : Rel ε s r) (H : ∀ u q, Rel ε u q → k u = true → k' q) :
    tmOps.inv s k = true → rlOps.inv r k' := by
  intro h
  have hs2 := hs.rad
  have hra := rad_eq s
  obtain ⟨c, a, b, d, e⟩ := s
  cases c with
  | negSucc c => 
    have h' : fN (rad ⟨Int.negSucc c, a, b, d, e⟩) (fun _ => false) = true := h
    simp at h'
  | ofNat c =>
    set S : TM := ⟨Int.ofNat c, a, b, d, e⟩ with hS
    set j := U * (U * U) / (c * c) with hj
    set w := rad S with hw
    have E : tinv S k = fN w fun r => cond (Nat.blt r c) (fN (U * (U * U) / (c * c)) fun j => fN (j + 1) fun j1 =>
      mk (Int.ofNat (U * U / c)) (ineg (idv U (im (Int.ofNat j) a))) (ineg (idv U (im (Int.ofNat j) b)))
        (ineg (idv U (im (Int.ofNat j) d))) (e * j1 / U + r * r * j1 / (U * (c - r)) + (r / U + 8)) k) false := rfl
    replace h := E.symm.trans h
    rw [fN_eq] at h
    obtain ⟨h1, h⟩ := ThreeSpin.Sh.cond_true h
    rw [fN_eq, fN_eq, mk_eq] at h
    have h1 : w < c := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h1)
    refine H _ _ ?_ h
    have hU := U_pos
    have hwc : (w : ℝ) < c := by exact_mod_cast h1
    have hw0 : (0 : ℝ) ≤ w := by positivity
    have hc : (0 : ℝ) < c := by linarith
    have hc' : 0 < c := by omega
    have hs2 : |r * U - (c : ℝ)| ≤ (w : ℝ) := by
      have t := hs2
      change |r * U - ((c : ℤ) : ℝ)| ≤ _ at t
      rwa [Int.cast_natCast] at t
    have hs : |r * U - ((c : ℝ) + lin ε a b d)| ≤ (e : ℝ) := by
      have t := hs
      change |r * U - (((c : ℤ) : ℝ) + lin ε a b d)| ≤ _ at t
      rwa [Int.cast_natCast] at t
    have hra : (w : ℝ) = |(a : ℝ)| + |(b : ℝ)| + |(d : ℝ)| + e := hra
    set ρ := r * U - c with hρ
    have hρ1 := (abs_le.1 hs2).1
    have hcρ : (c : ℝ) - w ≤ c + ρ := by linarith
    have hcρ0 : 0 < (c : ℝ) + ρ := by linarith
    have hr : r = (c + ρ) / U := by rw [hρ]; field_simp; ring
    set J : ℝ := U ^ 3 / c ^ 2 with hJ
    have hJ0 : 0 ≤ J := by positivity
    have j1 : (j : ℝ) ≤ J := by
      have : ((j : ℕ) : ℝ) ≤ ((U * (U * U) : ℕ) : ℝ) / ((c * c : ℕ) : ℝ) := Nat.cast_div_le
      refine this.trans (le_of_eq ?_); rw [hJ]; push_cast; ring
    have j2 : J ≤ j + 1 := by
      have := nat_div_err (U * (U * U)) (k := c * c) (by positivity)
      refine le_trans (le_of_eq ?_) this; rw [hJ]; push_cast; ring
    simp only [im_eq, ineg_eq, Int.ofNat_eq_natCast]
    have R : ∀ a : ℤ, |(-(J / U * a)) - ((-(idv U (j * a)) : ℤ) : ℝ)| ≤ |(a : ℝ)| / U + 1 := by
      intro a
      have i := idv_err U U_pos' (j * a)
      have : (-(J / U * a)) - ((-(idv U (j * a)) : ℤ) : ℝ) =
        -((J - j) * a / U) - ((((j * a : ℤ) : ℝ)) / U - (idv U (j * a) : ℤ)) := by push_cast; ring
      rw [this]
      refine (abs_sub _ _).trans (add_le_add ?_ i)
      rw [abs_neg, abs_div, abs_of_pos hU, abs_mul, abs_of_nonneg (by linarith : 0 ≤ J - j)]
      refine div_le_div_of_nonneg_right ?_ hU.le
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    have i1 : |((U : ℝ) ^ 2 / c) - (((U * U / c : ℕ) : ℤ) : ℝ)| ≤ 1 := by
      have := nat_div_err (U * U) hc'
      have t : ((U * U / c : ℕ) : ℝ) ≤ ((U * U : ℕ) : ℝ) / c := Nat.cast_div_le
      push_cast at this t
      rw [Int.cast_natCast, abs_le, pow_two]
      push_cast
      constructor <;> linarith
    have k1 := nat_div_err (e * (j + 1)) U_pos'
    have k2 := nat_div_err (w * w * (j + 1)) (k := U * (c - w)) (Nat.mul_pos U_pos' (by omega))
    have k3 := nat_div_err w U_pos'
    have hsum : (|(a : ℝ)| + |(b : ℝ)| + |(d : ℝ)|) / U ≤ w / U :=
      div_le_div_of_nonneg_right (by rw [hra]; linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) hU.le
    refine rel_of (c := (U : ℝ) ^ 2 / c) (a := -(J / U * a)) (b := -(J / U * b)) (d := -(J / U * d))
      (δc := 1) (δ := (|(a : ℝ)| + |(b : ℝ)| + |(d : ℝ)|) / U + 3)
      (E := (e * (j + 1) : ℕ) / U + (w * w * (j + 1) : ℕ) / ((U * (c - w) : ℕ) : ℝ)) ?_ i1 ?_ ?_
    · have e1 : r⁻¹ * U - ((U : ℝ) ^ 2 / c + lin ε (-(J / U * a)) (-(J / U * b)) (-(J / U * d))) =
          -(J / U * (r * U - (c + lin ε a b d))) + J / U * (ρ * ρ / (c + ρ)) := by
        have e2 : lin ε (-(J / U * a)) (-(J / U * b)) (-(J / U * d)) = -(J / U * lin ε a b d) := by unfold lin; ring
        have e3 : r * U = c + ρ := by rw [hρ]; ring
        have hr0 : r ≠ 0 := by
          intro h0; rw [h0, zero_mul] at e3; linarith
        have e4 : r⁻¹ * U = U ^ 2 / (c + ρ) := by rw [← e3]; field_simp
        rw [e2, e4, e3, hJ]
        field_simp
        ring
      rw [e1]
      have hJU : J / U ≤ (j + 1) / U := div_le_div_of_nonneg_right j2 hU.le
      have hJU0 : 0 ≤ J / U := by positivity
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg, abs_mul, abs_of_nonneg hJU0]
        calc _ ≤ ((j : ℝ) + 1) / U * e := mul_le_mul hJU hs (abs_nonneg _) (by positivity)
          _ = _ := by push_cast; ring
      · rw [abs_of_nonneg (mul_nonneg hJU0 (div_nonneg (mul_self_nonneg _) hcρ0.le))]
        have hρ2 : ρ * ρ ≤ w * w := by
          rw [← abs_mul_abs_self ρ]; exact mul_self_le_mul_self (abs_nonneg _) hs2
        have hcw : 0 < (c : ℝ) - w := by linarith
        calc J / U * (ρ * ρ / (c + ρ)) ≤ ((j : ℝ) + 1) / U * (w * w / (c - w)) :=
              mul_le_mul hJU (div_le_div₀ (by positivity) hρ2 hcw hcρ) (div_nonneg (mul_self_nonneg _) hcρ0.le)
                (by positivity)
          _ = _ := by push_cast [Nat.cast_sub h1.le]; field_simp
    · have := R a; have := R b; have := R d
      have e1 : (|(a : ℝ)| + |(b : ℝ)| + |(d : ℝ)|) / U + 3 =
        (|(a : ℝ)| / U + 1) + (|(b : ℝ)| / U + 1) + (|(d : ℝ)| / U + 1) := by ring
      rw [e1]
      simp only []
      linarith
    · simp only [Nat.cast_add, Nat.cast_ofNat]
      linarith

set_option maxHeartbeats 800000 in
theorem sqrt_sound (hs : Rel ε s r) (H : ∀ u q, Rel ε u q → k u = true → k' q) :
    tmOps.sqrt s k = true → rlOps.sqrt r k' := by
  intro h
  have hs2 := hs.rad
  obtain ⟨c, a, b, d, e⟩ := s
  cases c with
  | negSucc c => 
    have h' : fN (rad ⟨Int.negSucc c, a, b, d, e⟩) (fun _ => false) = true := h
    simp at h'
  | ofNat c =>
    set S : TM := ⟨Int.ofNat c, a, b, d, e⟩ with hS
    set w := rad S with hw
    have E : tsqrt S k = fN w fun r => cond (Nat.blt r c) (fN (U * c) fun N => fN (asqrt N) fun q =>
      cond (Nat.blt 0 q) (fN (2 * q) fun q2 => fN ((N - q * q) + (q * q - N)) fun E =>
      fN (U * (c - r) / q) fun m => fN (cond (Nat.ble m q) m q) fun m => fN ((E + U * r) / (q + m) + 1) fun D =>
      mk (Int.ofNat q) (idv q2 (im (Int.ofNat U) a)) (idv q2 (im (Int.ofNat U) b)) (idv q2 (im (Int.ofNat U) d))
        ((E + U * e + D * D) / q2 + 5) k) false) false := rfl
    replace h := E.symm.trans h
    rw [fN_eq] at h
    obtain ⟨h1, h⟩ := ThreeSpin.Sh.cond_true h
    rw [fN_eq, fN_eq] at h
    obtain ⟨h2, h⟩ := ThreeSpin.Sh.cond_true h
    simp only [fN_eq, mk_eq] at h
    generalize asqrt (U * c) = q at *
    have h1 : w < c := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h1)
    have h2 : 0 < q := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h2)
    set m := cond (Nat.ble (U * (c - w) / q) q) (U * (c - w) / q) q with hm
    set E := (U * c - q * q) + (q * q - U * c) with hE
    set D := (E + U * w) / (q + m) + 1 with hD
    refine H _ _ ?_ h
    have hU := U_pos
    have hwc : (w : ℝ) < c := by exact_mod_cast h1
    have hq : (0 : ℝ) < q := by exact_mod_cast h2
    have hs2 : |r * U - (c : ℝ)| ≤ (w : ℝ) := by
      have t := hs2
      change |r * U - ((c : ℤ) : ℝ)| ≤ _ at t
      rwa [Int.cast_natCast] at t
    have hs : |r * U - ((c : ℝ) + lin ε a b d)| ≤ (e : ℝ) := by
      have t := hs
      change |r * U - (((c : ℤ) : ℝ) + lin ε a b d)| ≤ _ at t
      rwa [Int.cast_natCast] at t
    set y := √r * U with hy
    have hr0 : 0 < r := by
      have := (abs_le.1 hs2).1
      exact pos_of_mul_pos_left (show 0 < r * U by linarith) hU.le
    have hy0 : 0 < y := mul_pos (Real.sqrt_pos.2 hr0) hU
    have hy2 : y * y = U * (r * U) := by
      rw [hy]; calc _ = (√r * √r) * (U * U) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hr0.le]; ring
    have hEq : (E : ℝ) = |(U : ℝ) * c - q * q| := by
      rw [hE]
      rcases le_total (U * c) (q * q) with g | g
      · rw [Nat.sub_eq_zero_of_le g, zero_add, Nat.cast_sub g, abs_of_nonpos]
        · push_cast; ring
        · have : ((U * c : ℕ) : ℝ) ≤ ((q * q : ℕ) : ℝ) := by exact_mod_cast g
          push_cast at this; linarith
      · rw [Nat.sub_eq_zero_of_le g, add_zero, Nat.cast_sub g, abs_of_nonneg]
        · push_cast; ring
        · have : ((q * q : ℕ) : ℝ) ≤ ((U * c : ℕ) : ℝ) := by exact_mod_cast g
          push_cast at this; linarith
    have hm1 : (m : ℝ) ≤ q := by
      rw [hm]
      by_cases g : Nat.ble (U * (c - w) / q) q = true
      · rw [g]; exact_mod_cast Nat.le_of_ble_eq_true g
      · rw [Bool.not_eq_true] at g; rw [g]; exact le_rfl
    have hm2 : (m : ℝ) ≤ U * (c - w) / q := by
      have t : ((U * (c - w) / q : ℕ) : ℝ) ≤ U * (c - w) / q := by
        refine Nat.cast_div_le.trans (le_of_eq ?_); push_cast [Nat.cast_sub h1.le]; ring
      rw [hm]
      by_cases g : Nat.ble (U * (c - w) / q) q = true
      · rw [g]; exact t
      · have g' : q < U * (c - w) / q := by
          by_contra hc; exact g (by rw [Nat.ble_eq]; exact not_lt.1 hc)
        rw [Bool.not_eq_true] at g; rw [g]
        exact le_trans (by exact_mod_cast g'.le) t
    have hym : (m : ℝ) ≤ y := by
      rcases le_total (q : ℝ) y with g | g
      · linarith
      · refine hm2.trans ?_
        rw [div_le_iff₀ hq]
        have := (abs_le.1 hs2).1
        calc (U : ℝ) * (c - w) ≤ U * (r * U) := by gcongr; linarith
          _ = y * y := hy2.symm
          _ ≤ y * q := by gcongr
    have hdiff : |y * y - q * q| ≤ E + U * w := by
      have : y * y - q * q = (U * c - q * q) + U * (r * U - c) := by rw [hy2]; ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [← hEq, abs_mul, abs_of_pos hU]
      gcongr
    have hD1 : |y - q| ≤ D := by
      have hqm : 0 < q + m := by omega
      have hqm' : (0 : ℝ) < ((q + m : ℕ) : ℝ) := by exact_mod_cast hqm
      have t := nat_div_err (E + U * w) hqm
      rw [hD]; push_cast at t ⊢
      refine le_trans ?_ t
      rw [le_div_iff₀ (by push_cast at hqm'; exact hqm')]
      calc |y - q| * (q + m) ≤ |y - q| * (y + q) := by gcongr |y - q| * ?_; linarith
        _ = |y * y - q * q| := by
          rw [show y * y - q * q = (y - q) * (y + q) by ring, abs_mul, abs_of_pos (show 0 < y + q by linarith)]
        _ ≤ _ := hdiff
    simp only [im_eq, Int.ofNat_eq_natCast]
    have hq2 : 0 < 2 * q := by omega
    have hq2' : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by exact_mod_cast hq2
    have i2 := idv_err (2 * q) hq2 (U * a)
    have i3 := idv_err (2 * q) hq2 (U * b)
    have i4 := idv_err (2 * q) hq2 (U * d)
    have i5 := nat_div_err (E + U * e + D * D) hq2
    refine rel_of (c := q) (δc := 0) (δ := 3) (E := ((E + U * e + D * D : ℕ) : ℝ) / (2 * q : ℕ)) ?_ (by simp)
      (by linarith) (by rw [Nat.cast_add ((E + U * e + D * D) / (2 * q))]; push_cast at i5 ⊢; linarith)
    have e1 : √r * U - ((q : ℝ) + lin ε (((U * a : ℤ) : ℝ) / (2 * q : ℕ)) (((U * b : ℤ) : ℝ) / (2 * q : ℕ))
        (((U * d : ℤ) : ℝ) / (2 * q : ℕ))) =
        ((U * c - q * q) + U * (r * U - (c + lin ε a b d)) - (y - q) * (y - q)) / (2 * q : ℕ) := by
      have t : U * (r * U) = y * y := hy2.symm
      rw [← hy, mul_sub, t]
      unfold lin; push_cast; field_simp; ring
    rw [e1, abs_div, abs_of_pos hq2']
    refine div_le_div_of_nonneg_right ?_ hq2'.le
    refine (abs_sub _ _).trans ?_
    push_cast
    refine add_le_add ((abs_add_le _ _).trans (add_le_add hEq.ge ?_)) ?_
    · rw [abs_mul, abs_of_pos hU]; gcongr
    · rw [abs_mul]; exact mul_self_le_mul_self (abs_nonneg _) hD1

end ops

/-- Two arithmetics, one of which encloses the other. -/
structure Encl (ε : Eps) (o : Ops TM Bool) (o' : Ops ℝ Prop) : Prop where
  add : ∀ {s t : TM} {r r' : ℝ} {k : TM → Bool} {k' : ℝ → Prop}, Rel ε s r → Rel ε t r' →
    (∀ u q, Rel ε u q → k u = true → k' q) →
    o.add s t k = true → o'.add r r' k'
  sub : ∀ {s t : TM} {r r' : ℝ} {k : TM → Bool} {k' : ℝ → Prop}, Rel ε s r → Rel ε t r' →
    (∀ u q, Rel ε u q → k u = true → k' q) →
    o.sub s t k = true → o'.sub r r' k'
  mul : ∀ {s t : TM} {r r' : ℝ} {k : TM → Bool} {k' : ℝ → Prop}, Rel ε s r → Rel ε t r' →
    (∀ u q, Rel ε u q → k u = true → k' q) →
    o.mul s t k = true → o'.mul r r' k'
  sq : ∀ {s : TM} {r : ℝ} {k : TM → Bool} {k' : ℝ → Prop}, Rel ε s r →
    (∀ u q, Rel ε u q → k u = true → k' q) →
    o.sq s k = true → o'.sq r k'
  inv : ∀ {s : TM} {r : ℝ} {k : TM → Bool} {k' : ℝ → Prop}, Rel ε s r →
    (∀ u q, Rel ε u q → k u = true → k' q) →
    o.inv s k = true → o'.inv r k'
  sqrt : ∀ {s : TM} {r : ℝ} {k : TM → Bool} {k' : ℝ → Prop}, Rel ε s r →
    (∀ u q, Rel ε u q → k u = true → k' q) →
    o.sqrt s k = true → o'.sqrt r k'
  addc : ∀ (n : ℤ) {s : TM} {r : ℝ} {k : TM → Bool} {k' : ℝ → Prop}, Rel ε s r →
    (∀ u q, Rel ε u q → k u = true → k' q) →
    o.addc n s k = true → o'.addc n r k'
  subc : ∀ (n : ℤ) {s : TM} {r : ℝ} {k : TM → Bool} {k' : ℝ → Prop}, Rel ε s r →
    (∀ u q, Rel ε u q → k u = true → k' q) →
    o.subc n s k = true → o'.subc n r k'
  mulc : ∀ (n : ℕ) {s : TM} {r : ℝ} {k : TM → Bool} {k' : ℝ → Prop}, Rel ε s r →
    (∀ u q, Rel ε u q → k u = true → k' q) →
    o.mulc n s k = true → o'.mulc n r k'
  divc : ∀ (n : ℕ) {s : TM} {r : ℝ} {k : TM → Bool} {k' : ℝ → Prop}, Rel ε s r →
    (∀ u q, Rel ε u q → k u = true → k' q) →
    o.divc n s k = true → o'.divc n r k'
  pos : ∀ {s : TM} {r : ℝ} {l : Bool} {l' : Prop}, Rel ε s r → (l = true → l') → o.pos s l = true → o'.pos r l'
  ok : o'.ok

theorem encl_tm : Encl ε tmOps rlOps where
  add := add_sound
  sub := sub_sound
  mul := mul_sound
  sq := sq_sound
  inv := inv_sound
  sqrt := sqrt_sound
  addc n := addc_sound n
  subc n := subc_sound n
  mulc n := mulc_sound n
  divc n := divc_sound n
  pos := pos_sound
  ok := trivial

set_option maxHeartbeats 800000 in
theorem prog_encl {o : Ops TM Bool} {o' : Ops ℝ Prop} (S : Encl ε o o') (fb : Bool) {n x z : TM} {n' x' z' : ℝ}
    (hn : Rel ε n n') (hx : Rel ε x x') (hz : Rel ε z z') : prog o fb n x z = true → prog o' fb n' x' z' := by
  cases fb <;> unfold prog
  all_goals
    repeat first
      | exact fun _ => S.ok
      | (refine S.mul (by assumption) (by assumption) ?_; intro _ _ _)
      | (refine S.add (by assumption) (by assumption) ?_; intro _ _ _)
      | (refine S.sub (by assumption) (by assumption) ?_; intro _ _ _)
      | (refine S.addc _ (by assumption) ?_; intro _ _ _)
      | (refine S.subc _ (by assumption) ?_; intro _ _ _)
      | (refine S.mulc _ (by assumption) ?_; intro _ _ _)
      | (refine S.divc _ (by assumption) ?_; intro _ _ _)
      | (refine S.sq (by assumption) ?_; intro _ _ _)
      | (refine S.inv (by assumption) ?_; intro _ _ _)
      | (refine S.sqrt (by assumption) ?_; intro _ _ _)
      | refine S.pos (by assumption) ?_

/-- **The program is sound.** -/
theorem prog_sound (fb : Bool) {n x z : TM} {n' x' z' : ℝ} (hn : Rel ε n n') (hx : Rel ε x x') (hz : Rel ε z z') :
    prog tmOps fb n x z = true → prog rlOps fb n' x' z' := prog_encl encl_tm fb hn hx hz

end SharpSlope.Later
