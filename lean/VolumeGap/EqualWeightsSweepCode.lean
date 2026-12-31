/-
The slices `j₁ = 3/2` and `j₁ = 2`, small legs: the integer checker that finds the weights of the two chains column by
column. All numbers are doubled spins; weights are integers over `64`.
-/
import VolumeGap.EqualWeightsBoxCode

namespace VolumeGap

noncomputable section

/-- `0 < z`. -/
def posB (z : ℤ) : Bool := nnB (z - 1)

lemma posB_iff {z : ℤ} : posB z = true ↔ 0 < z := by
  unfold posB; rw [nnB_iff]; omega

/-- The columns `B, B + 2, …` up to `last`: `u` is the bound from the left, `nd` the gain a column needs, `qn / qd` and
`pn / pd` are `64 q²` and `64 p²`. With `ex` a weight may be negative. -/
def runS (ex : Bool) (nd qn qd pn pd : ℤ → ℤ) (last : ℤ) : ℕ → ℤ → ℤ → Bool :=
  Nat.rec (fun _ _ => false) fun _ ih B u =>
    fI (u - nd B) fun w => fI (qd B) fun d => fI (qn B + d * w) fun D =>
    and (posB D) (and (or ex (posB w)) (cond (nnB (last - B - 2))
      (fI (w * pn B * d / (pd B * D)) fun u' => fI (B + 2) fun B' => ih B' u') true))

/-- `(n² - C²) (C² - m²)`. -/
def zT (n m C : ℤ) : ℤ := (n * n - C * C) * (C * C - m * m)

/-- The gain a column of the first chain needs, for `ε = e1 / e2`. -/
def ndA (S G v m N M e1 e2 B : ℤ) : ℤ :=
  fI ((B + 1) * (B + 3)) fun d1 => fI ((B + S - 1) * (B + S - 3)) fun d2 =>
  64 * (S * e2 * G * 16 * (d1 * d2) + 2000 * e1 * (S - 1) *
    ((zT v m (B + 2) * B * (B + S + 1) - zT v m B * (B + S) * (B + 3)) * d2 -
      (zT N M (B + S) * B * (B + S - 3) - zT N M (B + S - 2) * (B + S) * (B - 1)) * d1)) /
    (16000 * (d1 * d2) * (e2 * S - 2 * e1 * (S - 1))) + 1

def swA (ex : Bool) (S G v m N0 N1 M e1 e2 B0 : ℤ) : Bool :=
  fI (min (v - 2) (N1 - S)) fun last => and (posB (e2 * S - 2 * e1 * (S - 1)))
  (cond (nnB (last - B0)) (runS ex (ndA S G v m N0 M e1 e2) (fun B => 4 * zT N1 M (B + S) * B) (fun B => B + S - 1)
      (fun B => 4 * zT v m (B + 2) * (B + S + 2)) (fun B => B + 3) last 40 B0
      (4 * zT v m B0 * (B0 + S) / (B0 + 1))) true)

/-- The factor of `q²` in the second chain, numerator and denominator. -/
def enZ (S B : ℤ) : ℤ := cond (nnB (S - 4)) ((B + 3) * (B - 2)) (B + 2)
def edZ (S B : ℤ) : ℤ := cond (nnB (S - 4)) ((B - 1) * (B + 1)) B

def swX (ex : Bool) (S G v m N1 M e1 e2 B0 : ℤ) : Bool :=
  fI (min (v - 2) (N1 - S + 4)) fun last =>
  cond (nnB (last - B0)) (fI (64 * G * (e1 + e2) / (1000 * e1) + 1) fun nd =>
    runS ex (fun _ => nd) (fun B => 4 * zT N1 M (B + S - 4) * enZ S B) (edZ S)
      (fun B => 4 * zT v m (B + 2) * ((B + S) * (B - 1))) (fun B => (B + 1) * (B + 3)) last 40 B0
      (4 * zT v m B0 * ((B0 - 2 + S) * (B0 - 3)) / ((B0 - 1) * (B0 + 1)))) true

/-- Both chains, for one of the values `ε = 2 x / (y v)`. -/
def blk (ex : Bool) (S G G' v m N0 N1 M B0 B1 : ℤ) (ths : List (ℤ × ℤ)) : Bool :=
  ths.any fun e => fI (e.2 * v) fun e2 => and (and (posB e.1) (posB e2)) (
    and (swX ex S G' v m N1 M (2 * e.1) e2 B1) (swA ex S G v m N0 N1 M (2 * e.1) e2 B0))

/-- All pairs of differences for one sum `v - 2` of the first pair, `S = 3`. -/
def famT (v : ℕ) : Bool := (List.range (v - 3)).all fun m => cond (Nat.beq (m % 2) (v % 2))
  (fI (Int.ofNat v) fun V => fI (Int.ofNat m) fun m => fI (cond (nnB (m - 1)) (m + 3) 1) fun M =>
    fI (cond (nnB (m - 1)) (m + 6) 4) fun B1 =>
    and (blk false 3 1141 1141 V m (M + 2) (V - 1) M (m + 2) B1 [(3, 4), (3, 1), (1, 2), (3, 2)])
      (blk false 3 1141 1141 V m (V + 1) (V + 1) M (m + 2) B1 [(3, 4), (3, 1), (1, 2), (3, 2)])) true

/-- The same for `S = 4`. -/
def famD (v : ℕ) : Bool := (List.range (v - 3)).all fun m => cond (Nat.beq (m % 2) (v % 2))
  (fI (Int.ofNat v) fun V => fI (Int.ofNat m) fun m =>
    cond (nnB (m - 1))
      (and (blk false 4 1299 866 V m (m + 6) V (m + 4) (m + 2) (m + 6) [(1, 2), (2, 1), (1, 3), (3, 2), (3, 4)])
        (blk false 4 1299 866 V m (V + 2) (V + 2) (m + 4) (m + 2) (m + 6) [(1, 2), (2, 1), (1, 3), (3, 2), (3, 4)]))
      (and (and (blk false 4 1299 866 V 0 2 (V / 2) 0 2 4 [(1, 2), (2, 1), (1, 3), (3, 2), (3, 4)])
          (blk false 4 1299 866 V 0 (V / 2) V 0 2 4 [(1, 2), (2, 1), (1, 3), (3, 2), (3, 4)]))
        (blk false 4 1299 866 V 0 (V + 2) (V + 2) 2 2 4 [(1, 2), (2, 1), (1, 3), (3, 2), (3, 4)]))) true

/-- The second pair has a slightly larger sum, `S = 3`. -/
def shortT (v m : ℤ) : Bool :=
  blk false 3 1141 1141 v m (v + 3) (v + 3) (cond (nnB (m - 1)) (m + 3) 1) (m + 2) (cond (nnB (m - 1)) (m + 6) 4)
    [(3, 4), (3, 1), (1, 2), (3, 2)]

/-- The legs `(k, k + 1, l, l + 1)`, `S = 4`. -/
def pairD (v N : ℤ) : Bool := blk true 4 1299 866 v 1 N N 1 1 3 [(1, 2)]

end

end VolumeGap
