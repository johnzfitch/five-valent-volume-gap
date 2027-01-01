/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: `base_fam`, a family of solutions at the patterns where the grid begins at one site.
-/
import TwoReflections.LeftFamily

namespace TwoReflections.Left

open Polynomial

attribute [local irreducible] gen

variable {S : ℕ} {a dn : ℤ}

lemma east_eastV {J m n x l t w s c : ℂ} (h : (l + t + J + 1) * ((l + 1 + m) * (J + 1 + (l - t)) * (l + t + J + 2)) ≠ 0) :
    East J m n x l t (eastV J m n x l t w s c) w s c := by
  unfold East eastV
  rw [mul_div_cancel₀ _ h]

lemma north_northV {J m n x l t w s c : ℂ} (h : (l + t + J + 1) * ((t + 1 + n) * (J + 1 - (l - t)) * (l + t + J + 2)) ≠ 0) :
    North J m n x l t (northV J m n x l t w s c) w s c := by
  unfold North northV
  rw [mul_div_cancel₀ _ h]

lemma baseFun_row {x : ℂ} {i k : ℤ} {N : ℕ} (h : i + k = 2 * a - (S + S % 2) / 2 - 1 + N) :
    baseFun S a dn x i k = gen S (-a) dn a (2 * a - (S + S % 2) / 2 - 1) x N i := by
  rw [baseFun, h, add_sub_cancel_left, Int.toNat_natCast]

/-- A number that is half of a nonzero integer. -/
lemma ne_of_half {z : ℂ} (c : ℤ) (h : z = c / 2) (hc : c ≠ 0) : z ≠ 0 := by
  rw [h]; exact div_ne_zero (Int.cast_ne_zero.2 hc) two_ne_zero

section Facts

variable (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (ha : |dn| + S + 2 ≤ 2 * a) (x : ℂ)
include hS hpar ha

lemma base_supp (i k : ℤ) (h : ¬OnGrid S (-a) dn i k) : baseFun S a dn x i k = 0 := by
  by_cases h0 : i + k < 2 * a - (S + S % 2) / 2 - 1
  · rw [baseFun, Int.toNat_of_nonpos (by omega), gen]
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i + k - (2 * a - (S + S % 2) / 2 - 1) by omega)
  rw [baseFun_row (N := N) (by omega)]
  match N, hN with
  | 0, _ => rw [gen]
  | 1, hN =>
    rw [gen, ite_eq_right]
    rintro rfl
    refine h ?_
    unfold OnGrid
    grind
  | N + 2, hN =>
    rw [gen, ite_eq_right]
    rwa [show 2 * a - ((S : ℤ) + S % 2) / 2 - 1 + N + 2 - i = k by push_cast at hN; omega]

lemma base_east {i k : ℤ} (h : OnGrid S (-a) dn i k) (hd : 2 * i - (2 * k + S % 2) = S) (hi : i ≠ a) : EastAt S (-a) dn x (baseFun S a dn x) i k := by
  have b1 : a < i := by unfold OnGrid at h; grind
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i + k - (2 * a - (S + S % 2) / 2 - 1) - 2 by omega)
  have hk : 2 * a - ((S : ℤ) + S % 2) / 2 - 1 + N + 2 - i = k := by omega
  unfold EastAt
  rw [baseFun_row (i := i) (k := k) (N := N + 2) (by push_cast; omega), baseFun_row (i := i - 2) (N := N) (by omega),
    baseFun_row (i := i - 1) (k := k - 1) (N := N) (by omega), baseFun_row (i := i - 1) (k := k) (N := N + 1) (by push_cast; omega),
    gen, hk, ite_eq_left h, ite_eq_left hd]
  refine east_eastV ?_
  have e1 := sum_eq (S := S) (i := i) (k := k) rfl
  have e2 := diff_eq (S := S) (i := i) (k := k) rfl
  have b2 : 0 ≤ k := by unfold OnGrid at h; grind
  refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · exact ne_of_half (2 * i + (2 * k + S % 2) + S) (by push_cast at e1 ⊢; linear_combination e1) (by omega)
  · exact ne_of_half (2 * (i - a)) (by push_cast; ring) (by omega)
  · exact ne_of_half (2 * i - (2 * k + S % 2) + S) (by push_cast at e2 ⊢; linear_combination e2) (by omega)
  · exact ne_of_half (2 * i + (2 * k + S % 2) + S + 2) (by push_cast at e1 ⊢; linear_combination e1) (by omega)

lemma base_north {i k : ℤ} (h : OnGrid S (-a) dn i k) (hd : 2 * i - (2 * k + S % 2) ≠ S) : NorthAt S (-a) dn x (baseFun S a dn x) i k := by
  have b1 : 2 * a - (S + S % 2) / 2 + 1 ≤ i + k ∧ 0 < 2 * k + S % 2 + dn ∧ 2 * i - (2 * k + S % 2) < S ∧ 0 ≤ k ∧ 0 < i := by unfold OnGrid at h; grind
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i + k - (2 * a - (S + S % 2) / 2 - 1) - 2 by omega)
  have hk : 2 * a - ((S : ℤ) + S % 2) / 2 - 1 + N + 2 - i = k := by omega
  unfold NorthAt
  rw [baseFun_row (i := i) (k := k) (N := N + 2) (by push_cast; omega), baseFun_row (i := i - 1) (k := k - 1) (N := N) (by omega),
    baseFun_row (i := i) (k := k - 2) (N := N) (by omega), baseFun_row (i := i) (k := k - 1) (N := N + 1) (by push_cast; omega),
    gen, hk, ite_eq_left h, ite_eq_right hd]
  refine north_northV ?_
  have e1 := sum_eq (S := S) (i := i) (k := k) rfl
  have e2 := diff_eq (S := S) (i := i) (k := k) rfl
  have e3 := snd_eq (S := S) (k := k) rfl
  refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
  · exact ne_of_half (2 * i + (2 * k + S % 2) + S) (by push_cast at e1 ⊢; linear_combination e1) (by omega)
  · exact ne_of_half (2 * k + S % 2 + dn) (by push_cast at e3 ⊢; linear_combination e3) (by omega)
  · exact ne_of_half (S - (2 * i - (2 * k + S % 2))) (by push_cast at e2 ⊢; linear_combination -e2) (by omega)
  · exact ne_of_half (2 * i + (2 * k + S % 2) + S + 2) (by push_cast at e1 ⊢; linear_combination e1) (by omega)

/-- The first-order system holds at all centres in the upper half plane. -/
lemma base_ops {i k : ℤ} (hi : 0 < i) (hk : 0 ≤ k) : opM (off S) (S / 2) ((-a : ℤ) : ℂ) (dn / 2) (baseFun S a dn x) i k = S * x * baseFun S a dn x i k ∧
    lower' (off S) (S / 2) ((-a : ℤ) : ℂ) (dn / 2) (baseFun S a dn x) i k = 0 := by
  have hs := base_supp hS hpar ha x
  have F := first_order (x := x) hS hpar ha hs (fun i k h1 h2 h3 => base_east hS hpar ha x h1 h2 h3) (fun i k h1 h2 => base_north hS hpar ha x h1 h2)
    (i + k + 2 - a).toNat
  have hE := (F (i + 1) k (by omega)).1
  have hN := (F i (k + 1) (by omega)).2
  unfold EastAt at hE
  unfold NorthAt at hN
  have e1 := sum_eq (S := S) (i := i) (k := k) rfl
  have e3 := snd_eq (S := S) (k := k) rfl
  have := of_east_north (β := off S) (J := S / 2) (m := ((-a : ℤ) : ℂ)) (n := dn / 2) (x := x) (g := baseFun S a dn x) (i := i) (k := k)
    (ne_of_half (2 * (2 * k + S % 2 + 1)) (by push_cast at e3 ⊢; linear_combination 2 * e3) (by omega))
    (ne_of_half (2 * i + (2 * k + S % 2) + S + 2) (by push_cast at e1 ⊢; linear_combination e1) (by omega))
    (by convert hE using 1 <;> first | (push_cast; ring) | (congr 1; ring))
    (by convert hN using 1 <;> first | (push_cast; ring) | (congr 1; ring))
  exact ⟨by rw [this.1]; ring, this.2⟩

end Facts

/-- **Solutions at the patterns where the grid begins at one site.** -/
theorem base_fam (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (ha : |dn| + S + 2 ≤ 2 * a) : Fam S (-a) dn (baseFun S a dn) := by
  have two : ∀ {i k : ℤ}, OnGrid S (-a) dn i k → 2 ≤ 2 * k + S % 2 ∧ 1 < i := fun h => by unfold OnGrid at h; grind
  refine ⟨base_supp hS hpar ha, fun x i k h => ?_, fun x i k h => ?_, fun x i k h => ?_, fun i k => gen_poly _ _ _ _ _ _ i, fun x i k => ?_⟩
  · exact (base_ops hS hpar ha x (by have := two h; omega) (by have := two h; omega)).1
  · obtain ⟨h1, h2⟩ := two h
    have e3 := snd_eq (S := S) (k := k) rfl
    have R := raise_low (J := S / 2) (m := ((-a : ℤ) : ℂ)) (n := dn / 2) (off S) (baseFun S a dn x) i k
      (ne_of_half (2 * (2 * k + S % 2 + 1)) (by push_cast at e3 ⊢; linear_combination 2 * e3) (by omega))
      (ne_of_half (2 * (2 * k + S % 2 - 1)) (by push_cast at e3 ⊢; linear_combination 2 * e3) (by omega))
      (ne_of_half (2 * (2 * k + S % 2 + 3)) (by push_cast at e3 ⊢; linear_combination 2 * e3) (by omega))
    have B := fun i k hi hk => base_ops (i := i) (k := k) hS hpar ha x hi hk
    rw [raise, (B (i - 1) k (by omega) (by omega)).2, (B (i + 1) k (by omega) (by omega)).2, (B i (k + 1) (by omega) (by omega)).2] at R
    have z : rS ((dn : ℂ) / 2) (off S + k) * lower' (off S) (S / 2) ((-a : ℤ) : ℂ) (dn / 2) (baseFun S a dn x) i (k - 1) = 0 := by
      rw [(B i (k - 1) (by omega) (by omega)).2, mul_zero]
    have M : opM (off S) (S / 2) ((-a : ℤ) : ℂ) (dn / 2) (opM (off S) (S / 2) ((-a : ℤ) : ℂ) (dn / 2) (baseFun S a dn x)) i k =
        (S * x) ^ 2 * baseFun S a dn x i k := by
      rw [opM, (B (i - 1) k (by omega) (by omega)).1, (B (i + 1) k (by omega) (by omega)).1, (B i (k + 1) (by omega) (by omega)).1,
        (B i (k - 1) (by omega) (by omega)).1]
      have := (B i k (by omega) (by omega)).1
      rw [opM] at this
      linear_combination S * x * this
    rw [z, M] at R
    have hS' : (S : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.2 hS.ne')
    refine mul_left_cancel₀ hS' ?_
    linear_combination R
  · exact (base_ops hS hpar ha x (by have := two h; omega) (by have := two h; omega)).2
  · by_cases h : OnGrid S (-a) dn i k
    swap
    · rw [base_supp hS hpar ha _ _ _ h, base_supp hS hpar ha _ _ _ h, mul_zero]
    obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i + k - (2 * a - (S + S % 2) / 2 - 1) - 1 by unfold OnGrid at h; grind)
    have e : (2 * (i + k) + S % 2 - first S (-a) dn) / 2 = N := by unfold first; grind
    rw [baseFun_row (N := N + 1) (by push_cast; omega), baseFun_row (N := N + 1) (by push_cast; omega), gen_par, e, zpow_natCast]
    ring

end TwoReflections.Left
