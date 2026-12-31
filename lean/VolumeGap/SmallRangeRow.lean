/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the row of the elimination at a site,
from the entries of the two tables.
-/
import VolumeGap.SmallRangeApprox

namespace VolumeGap.SmallRange

/-- The masks of the checker. -/
def m1N (w : ℕ) : ℕ := 137438953471 * (1 + Nat.shiftLeft 1 (81 * (w + 1)))
def m2N (w : ℕ) : ℕ := 137438953471 * (Nat.shiftLeft 1 162 + Nat.shiftLeft 1 (81 * (w + 1)))
def m3N (w : ℕ) : ℕ := 137438953471 * (2417851639229258349412352 + Nat.shiftLeft 1 (81 * w))

lemma shl1 (n : ℕ) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = _
  rw [Nat.shiftLeft_eq, one_mul]

lemma land_congr {x y : ℕ} (s m : ℕ) (h : x = y) : Nat.land (x >>> s) m = Nat.land (y >>> s) m := by rw [h]

lemma land_congr' {x y : ℕ} (s m : ℕ) (h : x = y) : Nat.land (Nat.shiftRight x s) m = Nat.land (y >>> s) m := by rw [h]; rfl

/-- The row, with the lanes `0`, `1`, `2`, `w`, `w + 1`. -/
lemma row_int {w e : ℕ} (hw : 3 ≤ w) (he : 4 ≤ e) (he' : e ≤ 8) {h h' rr t k k' rr' s2 s0 a1 b1 c1 a2 b2 c2 G H τ z5 z1 z2 : ℕ}
    (H1 : rr * c1 < 2 ^ 77) (H2 : h * a1 + h' * b1 < 2 ^ 77) (H3 : τ * (k + k' + rr') < 2 ^ 81) (H4 : rr' * c2 < 2 ^ 77)
    (H5 : k * a2 + k' * b2 < 2 ^ 77) (H6 : τ * (s2 + s0) < 2 ^ 81) (H7 : s2 * G < 2 ^ 81) (H8 : s0 * H < 2 ^ 81)
    (H9 : t < 2 ^ 49) (H10 : t * ((s2 * G) >>> 44) < 2 ^ 77) (H11 : t * ((s0 * H) >>> 44) < 2 ^ 77) :
    (pe (36 + e) (m1N w) (a1 <<< (81 * (w + 1)), b1 <<< (81 * (w + 1)), c1, z1, z2) (h, h', rr, t, z5)).1 +
      ((qe (36 + e) (m2N w) (m3N w) (a2 <<< (81 * (w + 1)) + τ, b2 <<< (81 * (w + 1)) + τ, c2 <<< 162 + τ, G <<< 81 + τ,
          H <<< (81 * w) + τ) (k, k', rr', s2, s0)).1 +
        Nat.land (Nat.shiftRight (t * (qe (36 + e) (m2N w) (m3N w) (a2 <<< (81 * (w + 1)) + τ, b2 <<< (81 * (w + 1)) + τ,
          c2 <<< 162 + τ, G <<< 81 + τ, H <<< (81 * w) + τ) (k, k', rr', s2, s0)).2) (36 + e)) (m3N w)) =
    lan 81 (w + 2) (sp 0 w ((rr * c1) >>> (36 + e)) ((t * ((s2 * G) >>> 44)) >>> (36 + e)) ((rr' * c2) >>> (36 + e))
      ((t * ((s0 * H) >>> 44)) >>> (36 + e)) ((h * a1 + h' * b1) >>> (36 + e) + (k * a2 + k' * b2) >>> (36 + e))) := by
  have hs : 36 + e ≤ 44 := by omega
  have h77 : ∀ {n : ℕ}, n < 2 ^ 77 → n < 2 ^ (36 + e + 37) := fun h => lt_of_lt_of_le h (Nat.pow_le_pow_right two_pos (by omega))
  have h81 : ∀ {n : ℕ}, n < 2 ^ 77 → n < 2 ^ 81 := fun h => h.trans (by norm_num)
  have e1 := sp_shift_mask hw hs (a := rr * c1) (b := 0) (c := 0) (d := 0) (e := h * a1 + h' * b1) true false false false true
    (h81 H1) (by norm_num) (by norm_num) (by norm_num) (h81 H2) (fun _ => h77 H1) (by simp) (by simp) (by simp) (fun _ => h77 H2)
  have e2 := sp_shift_mask hw hs (a := τ * (k + k' + rr')) (b := 0) (c := rr' * c2) (d := 0) (e := k * a2 + k' * b2) false false true
    false true H3 (by norm_num) (h81 H4) (by norm_num) (h81 H5) (by simp) (by simp) (fun _ => h77 H4) (by simp) (fun _ => h77 H5)
  have e3 := sp_shift_mask hw (le_refl 44) (a := τ * (s2 + s0)) (b := s2 * G) (c := 0) (d := s0 * H) (e := 0) false true false true
    false H6 H7 (by norm_num) H8 (by norm_num) (by simp) (fun _ => H7) (by simp) (fun _ => H8) (by simp)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Nat.land (k * (a2 <<< (81 * (w + 1)) + τ) + (k' * (b2 <<< (81 * (w + 1)) + τ) + rr' * (c2 <<< 162 + τ)))
    4294967295 := ⟨_, rfl⟩
  have hρ1 : ρ < 2 ^ 32 := by rw [hρ]; exact land_tag' _
  have e4 := sp_shift_mask hw hs (a := t * ρ) (b := t * ((s2 * G) >>> 44)) (c := 0) (d := t * ((s0 * H) >>> 44)) (e := 0) false true
    false true false (lt_of_lt_of_le (Nat.mul_lt_mul'' H9 hρ1) (by norm_num)) (h81 H10) (by norm_num) (h81 H11) (by norm_num) (by simp)
    (fun _ => h77 H10) (by simp) (fun _ => h77 H11) (by simp)
  simp only [mul_zero, add_zero, zero_add, Bool.cond_true, Bool.cond_false] at e1 e2 e3 e4
  have p1 : m1N w = 2 ^ 37 - 1 + 2 ^ (81 * (w + 1)) * (2 ^ 37 - 1) := by unfold m1N; rw [shl1]; ring
  have p2 : m2N w = 2 ^ 162 * (2 ^ 37 - 1) + 2 ^ (81 * (w + 1)) * (2 ^ 37 - 1) := by unfold m2N; rw [shl1, shl1]; ring
  have p3 : m3N w = 2 ^ 81 * (2 ^ 37 - 1) + 2 ^ (81 * w) * (2 ^ 37 - 1) := by unfold m3N; rw [shl1]; ring
  rw [← p1] at e1
  rw [← p2] at e2
  rw [← p3] at e3 e4
  have q1 : (pe (36 + e) (m1N w) (a1 <<< (81 * (w + 1)), b1 <<< (81 * (w + 1)), c1, z1, z2) (h, h', rr, t, z5)).1 =
      (rr * c1) >>> (36 + e) + 2 ^ (81 * (w + 1)) * (h * a1 + h' * b1) >>> (36 + e) := by
    rw [← e1]; unfold pe
    simp only [Nat.shiftLeft_eq]
    exact land_congr _ _ (by ring)
  have q2 : (qe (36 + e) (m2N w) (m3N w) (a2 <<< (81 * (w + 1)) + τ, b2 <<< (81 * (w + 1)) + τ, c2 <<< 162 + τ, G <<< 81 + τ,
          H <<< (81 * w) + τ) (k, k', rr', s2, s0)).1 =
      2 ^ 162 * (rr' * c2) >>> (36 + e) + 2 ^ (81 * (w + 1)) * (k * a2 + k' * b2) >>> (36 + e) := by
    rw [← e2]; unfold qe
    simp only [Nat.shiftLeft_eq]
    exact land_congr _ _ (by ring)
  have q3 : (qe (36 + e) (m2N w) (m3N w) (a2 <<< (81 * (w + 1)) + τ, b2 <<< (81 * (w + 1)) + τ, c2 <<< 162 + τ, G <<< 81 + τ,
          H <<< (81 * w) + τ) (k, k', rr', s2, s0)).2 = 2 ^ 81 * (s2 * G) >>> 44 + 2 ^ (81 * w) * (s0 * H) >>> 44 + ρ := by
    rw [← e3, hρ]; unfold qe
    refine congrArg₂ (· + ·) ?_ rfl
    simp only [Nat.shiftLeft_eq]
    exact land_congr _ _ (by ring)
  have q4 : Nat.land (Nat.shiftRight (t * (2 ^ 81 * (s2 * G) >>> 44 + 2 ^ (81 * w) * (s0 * H) >>> 44 + ρ)) (36 + e)) (m3N w) =
      2 ^ 81 * (t * ((s2 * G) >>> 44)) >>> (36 + e) + 2 ^ (81 * w) * (t * ((s0 * H) >>> 44)) >>> (36 + e) := by
    rw [← e4]
    exact land_congr' _ _ (by ring)
  rw [q1, q2, q3, q4, lan_sp hw]; ring

end VolumeGap.SmallRange
