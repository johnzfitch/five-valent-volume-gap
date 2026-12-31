/-
"The Volume Gap at Five-Valent Vertices", Appendix G, three bounded legs: the integer checker. One certificate
covers an interval `S0 ≤ S ≤ S1` of doubled common spins on the ray `d = S - M`. The definitions use recursors and
the arithmetic of `Nat`, so that the kernel evaluates them fast. `blkF` and `blkFI` only force the evaluation
of an argument.

A point of the rectangle has the coordinates `m = idx % W`, `n = idx / W`; the site is `x = 2b = b₂ - a₂ + 2 m`,
`y = 2c = S + j - i` with `i = U + m - (32 + n)`, `j = V + m + n - 32`.
-/
import Mathlib.Data.Nat.Notation

namespace VolumeGap

noncomputable section

def blkF {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n
def blkFI {α : Type} (z : Int) (k : Int → α) : α :=
  Int.rec (fun n => blkF n fun n => k (Int.ofNat n)) (fun n => blkF n fun n => k (Int.negSucc n)) z

/-! ### The elimination -/

/-- `a - b`, for a natural number `b`. -/
def blkSub (a : Int) (b : Nat) : Int :=
  Int.rec (fun a => Int.subNatNat a b) (fun a => Int.negSucc (Nat.add a b)) a
/-- `a + b`, for a natural number `b`. -/
def blkAdd (a : Int) (b : Nat) : Int :=
  Int.rec (fun a => Int.ofNat (Nat.add a b)) (fun a => Int.subNatNat b (Nat.succ a)) a
/-- `a - p q / d`, with the quotient rounded towards zero. -/
def blkStep (d : Nat) (a p q : Int) : Int :=
  Int.rec
    (fun p => Int.rec (fun q => blkSub a (Nat.div (Nat.mul p q) d))
      (fun q => blkAdd a (Nat.div (Nat.mul p (Nat.succ q)) d)) q)
    (fun p => Int.rec (fun q => blkAdd a (Nat.div (Nat.mul (Nat.succ p) q) d))
      (fun q => blkSub a (Nat.div (Nat.mul (Nat.succ p) (Nat.succ q)) d)) q) p

/-- The row `as - p rs / d`. -/
def blkZip (d : Nat) (p : Int) (rs : List Int) : List Int → List Int :=
  List.rec (fun as => as) (fun r _ ih as =>
    List.rec (blkFI (blkStep d 0 p r) fun x => List.cons x (ih []))
      (fun a as _ => blkFI (blkStep d a p r) fun x => List.cons x (ih as)) as) rs

/-- The elimination of one variable from the later rows; `w` pays for the rounding. -/
def blkUpd (w d : Nat) (rs : List Int) : List (List Int) → List (List Int) :=
  List.rec (fun rows => rows) (fun r rs ih rows =>
    List.rec [] (fun row rows _ =>
      List.cons (List.rec (blkFI (blkSub (blkStep d 0 r r) w) fun x => List.cons x (blkZip d r rs []))
        (fun a as _ => blkFI (blkSub (blkStep d a r r) w) fun x => List.cons x (blkZip d r rs as)) row) (ih rows))
      rows) rs

/-- The test: all pivots are positive. -/
def blkPsd (fuel : Nat) : List (List Int) → Bool :=
  Nat.rec (fun rows => List.rec true (fun _ _ _ => false) rows) (fun _ ih rows =>
    List.rec true (fun row rows _ =>
      List.rec false (fun d rs _ =>
        Int.rec (fun d => Bool.rec false (ih (blkUpd (List.length rs) d rs rows)) (Nat.ble 1 d)) (fun _ => false) d)
        row) rows) fuel

/-! ### The links -/

/-- The integer square root, by Newton steps (not proved: its value is checked). -/
def blkSqrt (v : Nat) : Nat :=
  Nat.rec (Nat.shiftLeft 1 (Nat.succ (Nat.shiftRight (Nat.log2 v) 1)))
    (fun _ ih => blkF ih fun x => Nat.shiftRight (Nat.add x (Nat.div v x)) 1) 5

def blkGet (t idx : Nat) : Nat := Nat.mod (Nat.shiftRight t (Nat.mul 20 idx)) 1048576

def blkTab (f : Nat → Nat) (N : Nat) : Nat :=
  Nat.rec 0 (fun k ih => Nat.add ih (Nat.shiftLeft (f k) (Nat.mul 20 k))) N

/-- `f k` for all `k < N`. -/
def blkAll (f : Nat → Bool) (N : Nat) : Bool := Nat.rec true (fun k ih => and (f k) ih) N

/-- The point `(m, n)` is a site for the doubled common spin `S`. -/
def blkSite (a c U V S m n : Nat) : Bool :=
  and (Nat.ble m a) (and (Nat.ble n c) (and (Nat.ble (Nat.add 32 n) (Nat.add U m))
    (and (Nat.ble 32 (Nat.add V (Nat.add m n))) (and (Nat.ble (Nat.add U m) (Nat.add S (Nat.add 32 n)))
      (Nat.ble U (Nat.add S (Nat.add V n)))))))

/-- The part of the squared `X`-link that does not depend on `S`, times `1024²`. -/
def blkCX (a b m i j : Nat) : Nat :=
  Nat.mul 1048576 (Nat.mul (Nat.mul (Nat.mul (Nat.succ (Nat.sub a m)) (Nat.succ (Nat.add b m)))
    (Nat.mul m (Nat.add m (Nat.sub b a)))) (Nat.mul i j))
/-- The factors with `S`: the upper bound is `blkFX S0 S1`, the lower bound `blkFX S1 S0`. -/
def blkFX (S0 S1 i j : Nat) : Nat := Nat.mul (Nat.sub (Nat.succ S1) i) (Nat.succ (Nat.add S0 j))
/-- `x² - 1` -/
def blkNX (a b m : Nat) : Nat := Nat.pred (Nat.pow (Nat.add (Nat.sub b a) (Nat.mul 2 m)) 2)

/-- The part of the squared `D`-link that does not depend on `S`, times `1024²`. -/
def blkCD (c n i j : Nat) : Nat :=
  Nat.mul 1048576 (Nat.mul (Nat.mul (Nat.succ (Nat.sub c n)) n) (Nat.mul (Nat.succ i) j))
/-- The factors with `S`: the upper bound is `blkFD S0 S1 / blkND S0 S1`, the lower bound has `S0`, `S1`
exchanged. -/
def blkFD (c S0 S1 n i j : Nat) : Nat :=
  Nat.mul (Nat.mul (Nat.sub S1 i) (Nat.succ (Nat.add S0 j)))
    (Nat.mul (Nat.sub (Nat.add S0 (Nat.succ (Nat.add j (Nat.sub c n)))) i) (Nat.sub (Nat.add S1 j) (Nat.add i n)))
def blkND (S0 S1 i j : Nat) : Nat :=
  Nat.mul (Nat.sub (Nat.succ (Nat.add S0 j)) i) (Nat.sub (Nat.add S1 j) (Nat.succ i))

/-- `(t - e)² D ≤ L` and `H ≤ (t + e)² D'` -/
def blkEnc (t e L D H D' : Nat) : Bool :=
  and (Nat.ble (Nat.mul (Nat.pow (Nat.sub t e) 2) D) L) (Nat.ble H (Nat.mul (Nat.pow (Nat.add t e) 2) D'))

/-- A candidate for the `X`-link at `(m, n)`. -/
def blkCandX (a b U V S0 S1 m n : Nat) : Nat :=
  blkF (Nat.sub (Nat.add U m) (Nat.add 32 n)) fun i => blkF (Nat.sub (Nat.add V (Nat.add m n)) 32) fun j =>
    blkF (Nat.div (Nat.mul (blkCX a b m i j) (Nat.add (blkFX S0 S1 i j) (blkFX S1 S0 i j)))
      (Nat.mul (Nat.mul 2 (Nat.mul S0 S1)) (blkNX a b m))) blkSqrt
/-- A candidate for the `D`-link at `(m, n)`. -/
def blkCandD (c U V S0 S1 m n : Nat) : Nat :=
  blkF (Nat.sub (Nat.add U m) (Nat.add 32 n)) fun i => blkF (Nat.sub (Nat.add V (Nat.add m n)) 32) fun j =>
    blkF (Nat.div (Nat.mul (blkCD c n i j) (blkFD c S0 S1 n i j))
      (Nat.mul (Nat.mul S0 S1) (blkND S0 S1 i j))) blkSqrt

/-- The test of the two table entries at `(m, n)`. -/
def blkLink (a b c U V S0 S1 e m n t t' : Nat) : Bool :=
  Bool.rec (and (Nat.beq t 0) (Nat.beq t' 0))
    (blkF (Nat.sub (Nat.add U m) (Nat.add 32 n)) fun i => blkF (Nat.sub (Nat.add V (Nat.add m n)) 32) fun j =>
      and (Nat.rec (Nat.beq t 0) (fun m' _ => Bool.rec (Nat.beq t 0)
          (blkF (blkCX a b m i j) fun C => blkF (Nat.mul (Nat.mul S0 S1) (blkNX a b m)) fun D =>
            blkEnc t e (Nat.mul C (blkFX S1 S0 i j)) D (Nat.mul C (blkFX S0 S1 i j)) D)
          (blkSite a c U V S0 m' n)) m)
        (Nat.rec (Nat.beq t' 0) (fun n' _ => Bool.rec (Nat.beq t' 0)
          (blkF (blkCD c n i j) fun C => blkF (Nat.mul S0 S1) fun D =>
            blkEnc t' e (Nat.mul C (blkFD c S1 S0 n i j)) (Nat.mul D (blkND S1 S0 i j))
              (Nat.mul C (blkFD c S0 S1 n i j)) (Nat.mul D (blkND S0 S1 i j)))
          (blkSite a c U V S0 m n')) n))
    (blkSite a c U V S0 m n)

/-! ### The matrix -/

/-- The row of the variable `p` in the matrix of the squares; the offsets are `0, 1, (W-1)/2, (W+1)/2, W`. -/
def blkRow (W q tX tD p : Nat) (site : Bool) : List Int :=
  blkF (blkGet tX p) fun x0 => blkF (blkGet tX (Nat.succ p)) fun x1 =>
  blkF (blkGet tD (Nat.add p W)) fun d1 =>
  blkFI (Bool.rec (Int.ofNat 1048576) (Int.subNatNat (Nat.add (Nat.add (Nat.pow x0 2) (Nat.pow x1 2))
    (Nat.add (Nat.pow (blkGet tD p) 2) (Nat.pow d1 2))) q) site) fun d =>
  blkF (Nat.mul x1 (blkGet tX (Nat.add p 2))) fun e =>
  blkF (Nat.add (Nat.mul x0 (blkGet tD (Nat.pred (Nat.add p W)))) (Nat.mul d1 (blkGet tX (Nat.add p W)))) fun f =>
  blkF (Nat.add (Nat.mul x1 (blkGet tD (Nat.succ (Nat.add p W))))
    (Nat.mul d1 (blkGet tX (Nat.succ (Nat.add p W))))) fun g =>
  blkF (Nat.mul d1 (blkGet tD (Nat.add p (Nat.mul 2 W)))) fun h =>
  Bool.rec (Bool.rec
      [d, Int.ofNat e, Int.ofNat 0, Int.ofNat f, Int.ofNat g, Int.ofNat 0, Int.ofNat 0, Int.ofNat h]
      [d, Int.ofNat e, Int.ofNat f, Int.ofNat g, Int.ofNat 0, Int.ofNat h] (Nat.beq W 5))
    (blkF (Nat.add e f) fun e => [d, Int.ofNat e, Int.ofNat g, Int.ofNat h]) (Nat.beq W 3)

/-- The rows of the variables `r, …, r + n - 1` of the colour `τ`. -/
def blkRows (a c U V S0 W q tX tD τ : Nat) (n : Nat) : Nat → List (List Int) :=
  Nat.rec (fun _ => []) (fun _ ih r =>
    List.cons (blkF (Nat.add (Nat.mul 2 r) τ) fun p =>
      blkRow W q tX tD p (blkSite a c U V S0 (Nat.mod p W) (Nat.div p W))) (blkF (Nat.succ r) ih)) n

/-- The certificate of an interval. -/
def blkCheck (a b c U V W S0 S1 τ e : Nat) : Bool :=
  blkF (Nat.mul W (Nat.succ c)) fun N =>
  and (and (or (Nat.beq W 3) (or (Nat.beq W 5) (Nat.beq W 7))) (and (Nat.ble (Nat.succ a) W)
    (and (Nat.ble 1 S0) (and (Nat.ble τ 1) (Nat.ble 1 e))))) <|
  blkF (blkTab (fun k => Bool.rec 0 (blkCandX a b U V S0 S1 (Nat.mod k W) (Nat.div k W))
    (blkSite a c U V S0 (Nat.mod k W) (Nat.div k W))) N) fun tX =>
  blkF (blkTab (fun k => Bool.rec 0 (blkCandD c U V S0 S1 (Nat.mod k W) (Nat.div k W))
    (blkSite a c U V S0 (Nat.mod k W) (Nat.div k W))) N) fun tD =>
  and (blkAll (fun k => blkF (Nat.mod k W) fun m => blkF (Nat.div k W) fun n =>
      and (blkLink a b c U V S0 S1 e m n (blkGet tX k) (blkGet tD k))
        (Bool.rec (not (blkSite a c U V S1 m n)) true (blkSite a c U V S0 m n))) (Nat.add N W)) <|
  blkF (Nat.div (Nat.succ N) 2) fun K =>
  blkF (Nat.pow (Nat.add (Nat.succ (Nat.div 2333696 (Nat.mul 1000 S0))) (Nat.mul 4 e)) 2) fun q =>
  blkPsd K (blkRows a c U V S0 W q tX tD τ K 0)

/-! ### The chains of intervals

A certificate is the number `π + 4 τ + 8 S1 + 2048 e`; `π` says which two of the legs `a ≤ b ≤ c` form the first
pair. The ray `S - d = M` has the number `M' = M + 32`. -/

/-- The certificate `k` for the pairing `(a, b | c)`. -/
def blkOne (M' S S1 τ e a b c : Nat) : Bool :=
  blkF (Nat.div (Nat.add 32 (Nat.add (Nat.add (Nat.sub b a) c) M')) 2) fun U =>
  blkF (Nat.div (Nat.sub (Nat.add 96 (Nat.sub b a)) (Nat.add c M')) 2) fun V =>
  blkF (Nat.succ (Nat.mul 2 (Nat.div (Nat.succ a) 2))) fun W => blkCheck a b c U V W S S1 τ e

/-- The certificates `l` cover the interval from `S` to `226`. -/
def blkChain (a b c M' : Nat) (l : List Nat) : Nat → Bool :=
  List.rec (fun S => Nat.ble 227 S) (fun k _ ih S =>
    blkF (Nat.mod (Nat.div k 8) 256) fun S1 => blkF (Nat.mod (Nat.div k 4) 2) fun τ => blkF (Nat.div k 2048) fun e =>
    and (Bool.rec (Bool.rec (blkOne M' S S1 τ e b c a) (blkOne M' S S1 τ e a c b) (Nat.beq (Nat.mod k 4) 1))
      (blkOne M' S S1 τ e a b c) (Nat.beq (Nat.mod k 4) 0)) (blkF (Nat.succ S1) ih)) l

/-- The chains `T` belong to the rays `M', M' + 2, …`, up to the last one, `M = a + b + c`. -/
def blkRays (a b c : Nat) (T : List (List Nat)) : Nat → Bool :=
  List.rec (fun M' => Nat.ble (Nat.add 33 (Nat.add a (Nat.add b c))) M') (fun l _ ih M' =>
    and (blkChain a b c M' l (Bool.rec 3 (Nat.sub M' 30) (Nat.ble 33 M'))) (blkF (Nat.add M' 2) ih)) T

/-- The table `T` of the legs `a ≤ b ≤ c`. -/
def blkTriple (a b c : Nat) (T : List (List Nat)) : Bool :=
  and (and (Nat.ble a b) (and (Nat.ble b c) (Nat.ble c 6)))
    (blkRays a b c T (Nat.sub 32 (Nat.add a (Nat.add b c))))

end

end VolumeGap
