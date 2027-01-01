/-
"Two Reflections at Fixed Common Spin", Section 5: the exact number of the zero singular values for a half-odd common spin.
-/
import TwoReflections.NullMain

namespace TwoReflections.Null

open Finset FreeEnd FreeEnd.Nullity HalfStrip VolumeGap UniformGap NullFree NullLists

variable {S x y z w m dn : ℕ} {lam : ℤ}

/-- The number of the integers `i` with `0 ≤ i ≤ q` and `2 i + 1 ≤ d + q`. -/
def tick (q d : ℤ) : ℤ := max 0 (min (q + 1) ((d + q + 1) / 2))

theorem row_tick {m n s q : ℤ} (hm : 0 ≤ m) (hq : 0 ≤ q) (hn : 2 * n + 1 = |2 * s + 1|) :
    max 0 (min (q + 1) (min m ((m - n + q + 1) / 2))) = tick q (m - s) - tick q (-m - s) := by
  unfold tick
  rcases abs_cases (2 * s + 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show n = s by omega]
    rcases le_total s (q + 1 + m) with h | h <;> rcases le_total (q + m) s with h' | h' <;> omega
  · rw [show n = -s - 1 by omega]
    rcases le_total (-s) (q + 1 + m) with h | h <;> rcases le_total (q + m) (-s) with h' | h' <;> omega

theorem cntOdd_tick {m n s k q : ℤ} (hm : 0 ≤ m) (hq : 0 ≤ q) (hn : 2 * n + 1 = |2 * s + 1|) :
    cntOdd m n k q = tick q (k + 1) + tick q (m - s) - tick q (-m - s) - (q + 1) := by
  unfold cntOdd
  rw [row_tick hm hq hn]
  unfold tick
  rw [show k + 1 + q + 1 = k + q + 2 by ring]
  ring

theorem comOdd_full {m s k q : ℤ} (hm : 0 ≤ m) (hq : 0 ≤ q) (h : m - s ≤ k + 1) (h2 : (k + 1 - m + s) % 2 = 0) :
    comOdd m (-(2 * s + 1)) (2 * k + 1) q = tick q (m - s) - tick q (-m - s) := by
  unfold comOdd tick
  rw [show (2 * k + 1 - -(2 * s + 1) + 2 * m) / 4 = (k + 1 + s + m) / 2 by omega, show (2 * q + 1 - -(2 * s + 1) + 2 * m + 2) / 4 = (q + s + m + 2) / 2 by omega,
    show (2 * m - -(2 * s + 1) - (2 * q + 1) + 1) / 4 = (m + s - q) / 2 by omega]
  omega

theorem comOdd_part {m s k q : ℤ} (hm : 0 ≤ m) (hq : 0 ≤ q) (h : k + 1 ≤ m - s) (h1 : -m - s ≤ k + 1) (h2 : (k + 1 - m + s) % 2 = 0) :
    comOdd m (-(2 * s + 1)) (2 * k + 1) q = tick q (k + 1) - tick q (-m - s) := by
  unfold comOdd tick
  rw [show (2 * k + 1 - -(2 * s + 1) + 2 * m) / 4 = (k + 1 + s + m) / 2 by omega, show (2 * q + 1 - -(2 * s + 1) + 2 * m + 2) / 4 = (q + s + m + 2) / 2 by omega,
    show (2 * m - -(2 * s + 1) - (2 * q + 1) + 1) / 4 = (m + s - q) / 2 by omega]
  omega

theorem comOdd_none {m s k q : ℤ} (h : k + 1 ≤ -m - s) : comOdd m (-(2 * s + 1)) (2 * k + 1) q = 0 := by
  unfold comOdd
  omega
/-- `z` in the class of the first pair: the common frequencies and the count, by the spins. -/
theorem odd_one {q : ℕ} (h : Far (2 * q + 1) x y z w) (h1 : x ≤ y) (p1 : x % 2 = y % 2) (p2 : y % 2 = z % 2)
    (hp : HasPattern m dn lam x y z w) :
    ∃ n k : ℤ, 2 * n + 1 = |(z : ℤ) - w| ∧ 2 * k + 1 = (x : ℤ) + y - z - w ∧
      ((common (2 * q + 1) m dn lam).ncard : ℤ) = comOdd (((y : ℤ) - x) / 2) (z - w) (x + y - z - w) q ∧
      2 * (srcNull (2 * q + 1) x y z w : ℤ) = matNull (2 * q + 1) x y z w + cntOdd (((y : ℤ) - x) / 2) n k q := by
  obtain ⟨q1, q2⟩ := pattern_abs hp
  have q3 := hp.2.2
  have q4 := hp.2.1
  have hpar := h.even
  obtain ⟨n, rfl⟩ : ∃ n, dn = 2 * n + 1 := ⟨dn / 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, lam = 2 * k + 1 := ⟨lam / 2, by omega⟩
  refine ⟨n, k, by rw [q4]; push_cast; ring, by omega, ?_, ?_⟩
  · rw [common_odd (δ := (z : ℤ) - w) q4 (by omega) (by omega) (by omega)]
    unfold comOdd
    rw [show ((y : ℤ) - x) / 2 = m by omega, show (x : ℤ) + y - z - w = 2 * k + 1 by omega]
    push_cast
    rfl
  · rw [two_srcNull_odd h hp, show ((y : ℤ) - x) / 2 = m by omega]

/-- The value of the nullity of the matrix: `a`, `b`, `c` in one class and `e` in the other. -/
def valOdd (q a b c e : ℤ) : ℤ := q + 1 + tick q ((a + c - b - e + 1) / 2) - tick q ((a + b - c - e + 1) / 2) - tick q ((b + c - a - e + 1) / 2)

/-- The pairing of the free first row. -/
theorem ref_odd {q a b c e : ℕ} (h : Far (2 * q + 1) b c a e) (h1 : a ≤ b) (h2 : b ≤ c) (p1 : a % 2 = b % 2) (p2 : b % 2 = c % 2) :
    (matNull (2 * q + 1) b c a e : ℤ) = valOdd q a b c e := by
  have hpar := h.even
  have hp : HasPattern ((c - b) / 2) ((a : ℤ) - e).natAbs ((b : ℤ) + c - (a + e)) b c a e := pattern_le (by omega) h2
  have hd : |(a : ℤ) - e| = (((a : ℤ) - e).natAbs : ℕ) := Int.abs_eq_natAbs _
  obtain ⟨n, k, e1, e2, e3, e4⟩ := odd_one h h2 p2 (by omega) hp
  have hfree : NullFree.Free ⟨2 * q + 1, b, c, a, e⟩ := ⟨h1, h2, p1, p2, fun _ => by dsimp only; omega, fun ho => by rcases ho with ⟨r, hr⟩; dsimp only at hr; omega⟩
  have h5 : srcNull (2 * q + 1) b c a e = (NullKer.firstRow ⟨2 * q + 1, b, c, a, e⟩ ((c - b) / 2)).card := NullKer.gridKer_free hfree (m := (c - b) / 2) (by dsimp only; omega)
  have h7 := card_firstRow (S := 2 * q + 1) (dn := ((a : ℤ) - e).natAbs) (x := b) (y := c) (z := a) (w := e) (m := (c - b) / 2) (by omega) hd (h.bounds hp).2 hpar
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (e : ℤ) - a = 2 * s + 1 := ⟨((e : ℤ) - a) / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (c : ℤ) - b = 2 * m := ⟨((c : ℤ) - b) / 2, by omega⟩
  have hm0 : 0 ≤ m := by omega
  have hq0 : (0 : ℤ) ≤ q := by omega
  have hn : 2 * n + 1 = |2 * s + 1| := by rw [e1, ← hs, abs_sub_comm]
  rw [show ((c : ℤ) - b) / 2 = m by omega] at e3 e4
  rw [show (a : ℤ) - e = -(2 * s + 1) by omega, show (b : ℤ) + c - a - e = 2 * k + 1 by omega, comOdd_full hm0 hq0 (by omega) (by omega)] at e3
  rw [cntOdd_tick hm0 hq0 hn] at e4
  have h8 : (srcNull (2 * q + 1) b c a e : ℤ) = tick q (m - s) - tick q (-m - s) := by
    have h9 : ((((a : ℤ) - e).natAbs : ℕ) : ℤ) = 2 * n + 1 := by rw [← hd, e1]
    have h10 : (((c - b) / 2 : ℕ) : ℤ) = m := by omega
    rw [h5, h7, ← row_tick hm0 hq0 hn, h9, h10, show (((2 * q + 1 : ℕ) : ℤ) + 1) / 2 = q + 1 by omega,
      show (((2 * q + 1 : ℕ) : ℤ) + 2 * m + 2 - (2 * n + 1)) / 4 = (m - n + q + 1) / 2 by omega, min_comm ((m - n + q + 1) / 2), min_left_comm]
  unfold valOdd
  rw [show ((a : ℤ) + c - b - e + 1) / 2 = m - s by omega, show ((a : ℤ) + b - c - e + 1) / 2 = -m - s by omega,
    show ((b : ℤ) + c - a - e + 1) / 2 = k + 1 by omega]
  linarith

/-- Half-odd common spin, `z` in the residue class of the first pair, `x ≤ y`. -/
theorem fixed_odd {q : ℕ} (h : Far (2 * q + 1) x y z w) (h1 : x ≤ y) (p1 : x % 2 = y % 2) (p2 : y % 2 = z % 2) (hp : HasPattern m dn lam x y z w) :
    srcNull (2 * q + 1) x y z w = (common (2 * q + 1) m dn lam).ncard := by
  have hpar := h.even
  obtain ⟨n, k, e1, e2, e3, e4⟩ := odd_one h h1 p1 p2 hp
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (w : ℤ) - z = 2 * s + 1 := ⟨((w : ℤ) - z) / 2, by omega⟩
  obtain ⟨m', hm⟩ : ∃ m : ℤ, (y : ℤ) - x = 2 * m := ⟨((y : ℤ) - x) / 2, by omega⟩
  have hm0 : 0 ≤ m' := by omega
  have hq0 : (0 : ℤ) ≤ q := by omega
  have hn : 2 * n + 1 = |2 * s + 1| := by rw [e1, ← hs, abs_sub_comm]
  rw [show ((y : ℤ) - x) / 2 = m' by omega] at e3 e4
  rw [show (z : ℤ) - w = -(2 * s + 1) by omega, show (x : ℤ) + y - z - w = 2 * k + 1 by omega] at e3
  rw [cntOdd_tick hm0 hq0 hn] at e4
  have ho : (x ≤ y ∧ y ≤ z) ∨ (x ≤ z ∧ z ≤ y) ∨ (z ≤ x ∧ x ≤ y) := by omega
  rcases ho with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have e5 : matNull (2 * q + 1) y z x w = matNull (2 * q + 1) x y z w := matNull_order (2 * q + 1) ![x, y, z, w] ![1, 2, 0, 3] (by decide)
    have e7 : Far (2 * q + 1) y z x w := Far.perm (o := ![x, y, z, w]) h ![1, 2, 0, 3] (by decide)
    have e6 := ref_odd e7 a1 a2 p1 p2
    rw [comOdd_none (by omega)] at e3
    replace e6 := (congrArg Nat.cast e5.symm).trans e6
    unfold valOdd at e6
    rw [show ((x : ℤ) + z - y - w + 1) / 2 = -m' - s by omega, show ((x : ℤ) + y - z - w + 1) / 2 = k + 1 by omega,
      show ((y : ℤ) + z - x - w + 1) / 2 = m' - s by omega] at e6
    omega
  · have e5 : matNull (2 * q + 1) z y x w = matNull (2 * q + 1) x y z w := matNull_order (2 * q + 1) ![x, y, z, w] ![2, 1, 0, 3] (by decide)
    have e7 : Far (2 * q + 1) z y x w := Far.perm (o := ![x, y, z, w]) h ![2, 1, 0, 3] (by decide)
    have e6 := ref_odd e7 a1 a2 (p1.trans p2) p2.symm
    rw [comOdd_part hm0 hq0 (by omega) (by omega) (by omega)] at e3
    replace e6 := (congrArg Nat.cast e5.symm).trans e6
    unfold valOdd at e6
    rw [show ((x : ℤ) + y - z - w + 1) / 2 = k + 1 by omega, show ((x : ℤ) + z - y - w + 1) / 2 = -m' - s by omega,
      show ((z : ℤ) + y - x - w + 1) / 2 = m' - s by omega] at e6
    omega
  · have e6 := ref_odd h a1 a2 (p2.symm.trans p1.symm) p1
    rw [comOdd_full hm0 hq0 (by omega) (by omega)] at e3
    unfold valOdd at e6
    rw [show ((z : ℤ) + y - x - w + 1) / 2 = m' - s by omega, show ((z : ℤ) + x - y - w + 1) / 2 = -m' - s by omega,
      show ((x : ℤ) + y - z - w + 1) / 2 = k + 1 by omega] at e6
    omega

end TwoReflections.Null
