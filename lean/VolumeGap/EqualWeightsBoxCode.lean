/-
The slices `j₁ = 3/2` and `j₁ = 2`, middle range: the integer checker of the row weights on boxes of the doubled
variables. `fI` only forces the evaluation of an argument, so that the kernel evaluates the checker fast.
-/
import VolumeGap.EqualWeightsBoxCore

namespace VolumeGap

noncomputable section

/-- `fI z k = k z`, after `z` is evaluated. -/
def fN {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
def fI {α : Type} (z : ℤ) (k : ℤ → α) : α :=
  Int.rec (fun n => fN n fun n => k (Int.ofNat n)) (fun n => fN n fun n => k (Int.negSucc n)) z

lemma fN_eq {α : Type} (n : ℕ) (k : ℕ → α) : fN n k = k n := by cases n <;> rfl
lemma fI_eq {α : Type} (z : ℤ) (k : ℤ → α) : fI z k = k z := by
  cases z <;> simp [fI, fN_eq]

/-- `0 ≤ z`. -/
def nnB (z : ℤ) : Bool := Int.rec (fun _ => true) (fun _ => false) z

lemma nnB_iff {z : ℤ} : nnB z = true ↔ 0 ≤ z := by
  cases z with
  | ofNat n => simp [nnB]
  | negSucc n => simp [nnB]

/-- A line `π ≥ κ + ℓ`, `16 ℓ = e.1 C - e.2`; at the corner `l` the lower bound of `16 (ℓ - κ / c)`. -/
def lineD (C0 C1 s l m o : ℤ) : ℤ := fI (m - l) fun d => lmZ C0 C1 d - o + l * s

/-- One corner: `kk` bounds of `32 κ / l`, times `K`. -/
def corner (kk0 kk1 W0 W1 H R2 l X : ℤ) : Bool :=
  fI (X - R2) fun y => nnB (lmZ (l * kk0) (l * kk1) H + 2 * lmZ W0 W1 y)

/-- The test of the segments between consecutive corners, `none` for the line `π ≥ κ + κ / c`. -/
def segT (f : ℤ → Option (ℤ × ℤ) → Bool) (lines : List (Option (ℤ × ℤ))) : List ℤ → Bool :=
  List.rec true fun p r ih => List.rec true (fun q _ _ => and (lines.any fun e => and (f p e) (f q e)) ih) r

/-- The lower bound `max 2 (v0 - C1)` of `v - C`. -/
def lowA (v0 C1 : ℤ) : ℤ := Int.rec (fun n => Int.ofNat n + 2) (fun _ => 2) (v0 - C1 - 2)

/-- The corner test of a box, for a coefficient `H`, a gain `t`, a corner `l` and a line. -/
def boxT (a K s v0 v1 C0 C1 A0 A1 kk0 kk1 : ℤ) (k : (ℤ → ℤ → ℤ → Option (ℤ × ℤ) → Bool) → Bool) : Bool :=
  fI (v0 * A0 * (a * K + 4 * C0)) fun W0 => fI (v1 * A1 * (a * K + 4 * C1)) fun W1 =>
  fI (v1 * (A1 - 2) * (a * K + 4 * C1 + 8)) fun R => fI (K * A0 * (v0 + C0)) fun S0 => fI (K * A1 * (v1 + C1)) fun S1 =>
  fI (kk0 * K) fun k0 => fI (kk1 * K) fun k1 =>
  k fun H t l => Option.rec (corner k0 k1 W0 W1 H (2 * (R + t)) l 0) fun e =>
    fI (lineD C0 C1 s l e.1 e.2) fun d => corner k0 k1 W0 W1 H (2 * (R + t)) l (lmZ S0 S1 d)

def cornersL : List ℤ := [0, 2, 4, 6, 8]
def corners : List ℤ := [0, 8, 10]

/-- The first part of the coefficient of `κ`. -/
def headZ (a K v0 C0 C1 A0 : ℤ) : ℤ := 2 * a * K * v0 * A0 * A0 * (v0 + C0) / C1

/-- The first chain when the second pair has `N = n + s - 1`; `h = S - 2`. -/
def nearB (h G a K v0 v1 C0 C1 : ℤ) : Bool :=
  fI (lowA v0 C1) fun A0 => fI (v1 - C0) fun A1 =>
  boxT a K 0 v0 v1 C0 C1 A0 A1 (C0 * C0) (C1 * C1) fun f =>
  fI (32 * K * (G * v1 + 1000 * (C1 * C1)) / (1000 * (v0 - 1)) + 1) fun t =>
  fI (lmZ (2 * A0) (2 * A1) (v0 + C0 - h * (A1 - 2))) fun E =>
  fI (headZ a K v0 C0 C1 A0 + lmZ (v0 * (a * K + 4 * C0 + 8)) (v1 * (a * K + 4 * C1 + 8)) E -
    A1 * (v1 + C1 + 2 * h) * t) fun H =>
  segT (f H t) [none, some (8, 0)] corners

/-- The second chain; `κ ≤ (c - s/2)²` and `(C - s)² ≤ C (C - s')`. -/
def longB (s s' G z a K v0 v1 C0 C1 : ℤ) : Bool :=
  fI (lowA v0 C1) fun A0 => fI (v1 - C0) fun A1 =>
  boxT a K s' v0 v1 C0 C1 A0 A1 ((C0 - s) * (C0 - s)) ((C1 - s) * (C1 - s)) fun f =>
  fI (32 * K * G * (4 * v1 + z) / (1000 * z) + 1) fun t =>
  fI (headZ a K v0 C0 C1 A0 + v0 * (a * K + 4 * C0 + 8) * (2 * (A0 * (A0 + 2) + 4 * C0 - 4)) -
    (A1 * (v1 + C1) + 4 * C1 - 4) * t) fun H =>
  segT (f H t) [none, some (5, 0), some (8, 48)] cornersL

/-- The first chain when the first pair has the larger sum; `d = h`, `L1`, `L2` are the constants of the coupling. -/
def farB (h G L1 L2 z a K v0 v1 C0 C1 : ℤ) : Bool :=
  fI (lowA v0 C1) fun A0 => fI (v1 - C0) fun A1 =>
  boxT a K 0 v0 v1 C0 C1 A0 A1 (C0 * C0) (C1 * C1) fun f =>
  fI (32 * K * (8 * G * v1 + 500 * z * (L1 * (C1 * C1) + 2 * L2 * C1)) / (1000 * (8 * v0 - 3 * z)) + 1) fun t0 =>
  fI (64 * K * z * C1 * v1 * A1 / (8 * v0 - 3 * z) + 1) fun b1 =>
  fI (64 * K * z * C0 * v0 * A0 / (8 * v1 - 3 * z)) fun b0 =>
  fI (2 * h * C0 + h * h) fun D => fI (A1 * (v1 + C1) - D) fun Q => fI (2 * v0 * A0) fun m0 =>
  fI (v0 * (a * K + 4 * C0 + 8)) fun g =>
  fI (headZ a K v0 C0 C1 A0 + g * ((A0 - 2) * D + 2 * (A0 * (v0 + C0))) - Q * t0) fun base =>
  fI (g * (A0 - 2) * m0 - b1 * Q) fun slope =>
  fI (b0 * m0) fun c0 => fI (b1 * (2 * v1 * A1)) fun c1 =>
  List.rec true (fun pq _ ih => and
    (fI (base + slope * pq.1 / 16 + lmZ c0 c1 ((3 * pq.1 - pq.2) * (pq.1 + pq.2)) / 1024) fun Hp =>
     fI (base + slope * pq.2 / 16 + lmZ c0 c1 ((3 * pq.2 - pq.1) * (pq.1 + pq.2)) / 1024) fun Hq =>
     fI (t0 + b1 * pq.1 / 16 + 1) fun tp => fI (t0 + b1 * pq.2 / 16 + 1) fun tq =>
     segT (fun l e => and (f Hp tp l e) (f Hq tq l e)) [none, some (8, 0)] corners) ih)
    [((0 : ℤ), (2 : ℤ)), (2, 4), (4, 8), (8, 16)]

/-- A box is covered by the test or by its halves; `2 ≤ v - C` in the box. -/
def cover (T : ℤ → ℤ → ℤ → ℤ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ _ => false) fun _ ih v0 v1 C0 C1 =>
    cond (Nat.ble v1 (C0 + 1)) true <|
    fN (min C1 (v1 - 2)) fun C1 =>
    cond (T (Int.ofNat v0) (Int.ofNat v1) (Int.ofNat C0) (Int.ofNat C1)) true <|
    cond (and (Nat.blt C0 C1) (or (Nat.ble v1 v0) (Nat.ble ((v1 - v0) * C0) ((C1 - C0) * v0))))
      (fN ((C0 + C1) / 2) fun m => and (ih v0 v1 C0 m) (fN (m + 1) fun m' => ih v0 v1 m' C1))
      (cond (Nat.blt v0 v1)
        (fN ((v0 + v1) / 2) fun m => and (ih v0 m C0 C1) (fN (m + 1) fun m' => ih m' v1 C0 C1)) false)

end

end VolumeGap
