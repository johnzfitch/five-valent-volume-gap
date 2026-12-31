/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the shift and the mask of a number with
few lanes, and the rows of the elimination from the tables.
-/
import VolumeGap.SmallRangeTables

namespace VolumeGap.SmallRange

open Finset

lemma lan_zero' (k n : ℕ) (f : ℕ → ℕ) : lan k (n + 1) f = f 0 + 2 ^ k * lan k n fun i => f (i + 1) := by
  unfold lan
  rw [sum_range_succ', mul_zero, pow_zero, mul_one, add_comm, mul_sum]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)

/-- Shift and mask of the lanes. -/
lemma lan_shift_mask {n s : ℕ} {a : ℕ → ℕ} {p : ℕ → Bool} (hs : s ≤ 44) (ha : ∀ i < n, a i < 2 ^ 81)
    (hp : ∀ i < n, p i = true → a i < 2 ^ (s + 37)) :
    Nat.land (lan 81 n a >>> s) (lan 81 n fun i => cond (p i) (2 ^ 37 - 1) 0) = lan 81 n fun i => cond (p i) (a i >>> s) 0 := by
  rcases n with _ | m
  · exact land_zero' _
  have h2 : 0 < 2 ^ s := Nat.two_pow_pos s
  have hs' : 2 ^ 81 = 2 ^ s * 2 ^ (81 - s) := by rw [← pow_add]; congr 1; omega
  have h37 : 2 ^ (81 - s) = 2 ^ 37 * 2 ^ (44 - s) := by rw [← pow_add]; congr 1; omega
  set b : ℕ → ℕ := fun i => if i < m then a (i + 1) % 2 ^ s else 0 with hb
  have hb1 : ∀ i, b i < 2 ^ s := fun i => by
    simp only [hb]; split_ifs
    · exact Nat.mod_lt _ h2
    · exact h2
  have e1 : lan 81 (m + 1) a >>> s = lan 81 (m + 1) fun i => a i / 2 ^ s + 2 ^ (81 - s) * b i := by
    have e2 : lan 81 (m + 1) a = 2 ^ s * (lan 81 (m + 1) (fun i => a i / 2 ^ s + 2 ^ (81 - s) * b i)) + a 0 % 2 ^ s := by
      have e3 : lan 81 (m + 1) a = 2 ^ s * lan 81 (m + 1) (fun i => a i / 2 ^ s) + lan 81 (m + 1) fun i => a i % 2 ^ s := by
        rw [mul_lan, lan_add]; exact lan_congr fun i _ => (Nat.div_add_mod _ _).symm
      have e4 : lan 81 (m + 1) (fun i => 2 ^ (81 - s) * b i) = 2 ^ (81 - s) * lan 81 m fun i => a (i + 1) % 2 ^ s := by
        rw [lan_succ]
        have : b m = 0 := by simp [hb]
        rw [this, mul_zero, mul_zero, zero_add, mul_lan]
        exact lan_congr fun i hi => by simp only [hb]; rw [ite_eq_left hi]
      rw [e3, lan_zero' 81 m (fun i => a i % 2 ^ s), ← lan_add, e4, hs']; ring
    rw [Nat.shiftRight_eq_div_pow, e2, Nat.mul_add_div h2, Nat.div_eq_of_lt (Nat.mod_lt _ h2), add_zero]
  have h3 : ∀ i < m + 1, a i / 2 ^ s + 2 ^ (81 - s) * b i < 2 ^ 81 := fun i hi => by
    have h4 : a i / 2 ^ s < 2 ^ (81 - s) := by
      rw [Nat.div_lt_iff_lt_mul h2, mul_comm, ← hs']; exact ha i hi
    have h5 := Nat.mul_le_mul_left (2 ^ (81 - s)) (hb1 i)
    rw [hs', mul_comm (2 ^ s)]
    rw [Nat.mul_succ] at h5
    omega
  rw [e1, lan_land h3 fun i _ => by cases p i <;> norm_num]
  refine lan_congr fun i hi => ?_
  rcases h : p i with _ | _
  · exact land_zero' _
  · change Nat.land _ (2 ^ 37 - 1) = a i >>> s
    have h6 : a i / 2 ^ s < 2 ^ 37 := by
      rw [Nat.div_lt_iff_lt_mul h2, mul_comm, ← pow_add]; exact hp i hi h
    rw [land_mask, h37, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h6, Nat.shiftRight_eq_div_pow]

/-- Five lanes. -/
def sp {α : Type} (o : α) (w : ℕ) (a b c d e : α) (i : ℕ) : α :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = w then d else if i = w + 1 then e else o

lemma lan_sp {w : ℕ} (hw : 3 ≤ w) (a b c d e : ℕ) : lan 81 (w + 2) (sp 0 w a b c d e) =
    a + 2 ^ 81 * b + 2 ^ 162 * c + 2 ^ (81 * w) * d + 2 ^ (81 * (w + 1)) * e := by
  rw [lan_succ, lan_succ]
  have h1 : lan 81 w (sp 0 w a b c d e) = a + 2 ^ 81 * b + 2 ^ 162 * c := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hw
    induction v with
    | zero =>
      rw [lan_succ, lan_succ, lan_succ]
      have : lan 81 0 (sp 0 (3 + 0) a b c d e) = 0 := rfl
      rw [this]
      have s0 : sp 0 (3 + 0) a b c d e 0 = a := rfl
      have s1 : sp 0 (3 + 0) a b c d e 1 = b := rfl
      have s2 : sp 0 (3 + 0) a b c d e 2 = c := rfl
      simp only [s0, s1, s2]
      ring
    | succ v ih =>
      have h2 : lan 81 (3 + v) (sp 0 (3 + (v + 1)) a b c d e) = lan 81 (3 + v) (sp 0 (3 + v) a b c d e) :=
        lan_congr fun i hi => by unfold sp; split_ifs <;> first | rfl | omega
      have h3 : sp 0 (3 + (v + 1)) a b c d e (3 + v) = 0 := by
        unfold sp; split_ifs <;> first | rfl | omega
      rw [show 3 + (v + 1) = 3 + v + 1 from rfl] at h2 h3 ⊢
      rw [lan_succ, h2, h3, ih (by omega), mul_zero, zero_add]
  have h4 : sp 0 w a b c d e w = d := by unfold sp; split_ifs <;> first | rfl | omega
  have h5 : sp 0 w a b c d e (w + 1) = e := by
    unfold sp
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  rw [h1, h4, h5]; ring

lemma sp_cond {w : ℕ} (p0 p1 p2 p3 p4 : Bool) (a b c d e : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    cond (sp false w p0 p1 p2 p3 p4 i) (f (sp 0 w a b c d e i)) 0 =
      sp 0 w (cond p0 (f a) 0) (cond p1 (f b) 0) (cond p2 (f c) 0) (cond p3 (f d) 0) (cond p4 (f e) 0) i := by
  unfold sp; split_ifs <;> rfl

/-- Shift and mask of a number with five lanes. -/
lemma sp_shift_mask {w s : ℕ} (hw : 3 ≤ w) (hs : s ≤ 44) {a b c d e : ℕ} (p0 p1 p2 p3 p4 : Bool) (ha : a < 2 ^ 81) (hb : b < 2 ^ 81)
    (hc : c < 2 ^ 81) (hd : d < 2 ^ 81) (he : e < 2 ^ 81) (ha' : p0 = true → a < 2 ^ (s + 37)) (hb' : p1 = true → b < 2 ^ (s + 37))
    (hc' : p2 = true → c < 2 ^ (s + 37)) (hd' : p3 = true → d < 2 ^ (s + 37)) (he' : p4 = true → e < 2 ^ (s + 37)) :
    Nat.land ((a + 2 ^ 81 * b + 2 ^ 162 * c + 2 ^ (81 * w) * d + 2 ^ (81 * (w + 1)) * e) >>> s)
        (cond p0 (2 ^ 37 - 1) 0 + 2 ^ 81 * cond p1 (2 ^ 37 - 1) 0 + 2 ^ 162 * cond p2 (2 ^ 37 - 1) 0 +
          2 ^ (81 * w) * cond p3 (2 ^ 37 - 1) 0 + 2 ^ (81 * (w + 1)) * cond p4 (2 ^ 37 - 1) 0) =
      cond p0 (a >>> s) 0 + 2 ^ 81 * cond p1 (b >>> s) 0 + 2 ^ 162 * cond p2 (c >>> s) 0 +
          2 ^ (81 * w) * cond p3 (d >>> s) 0 + 2 ^ (81 * (w + 1)) * cond p4 (e >>> s) 0 := by
  rw [← lan_sp hw, ← lan_sp hw, ← lan_sp hw]
  have e1 := lan_shift_mask (n := w + 2) (a := sp 0 w a b c d e) (p := sp false w p0 p1 p2 p3 p4) hs
    (fun i _ => by unfold sp; split_ifs <;> first | assumption | norm_num)
    (fun i _ => by unfold sp; split_ifs <;> first | assumption | simp)
  refine Eq.trans ?_ (e1.trans (lan_congr fun i _ => sp_cond _ _ _ _ _ _ _ _ _ _ (fun x => x >>> s) i))
  refine congrArg _ (lan_congr fun i _ => (sp_cond _ _ _ _ _ a b c d e (fun _ => 2 ^ 37 - 1) i).symm)

end VolumeGap.SmallRange
