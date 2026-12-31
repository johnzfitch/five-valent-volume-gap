/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the integer checker.

The sites of one colour are numbered `k = d + w r` with `w = (S + 1) / 2`: the site `x = i + c`, `y = S + c - i` has
`i = 2 d + κ`, `c = 2 r + 1`. The Gram matrix of the block couples `k` to `k + 1`, `k + w - 1`, `k + w`, `k + w + 1`
only, so the elimination lives in a window of `W = w + 2` sites. The whole window is one natural number: the entry
`(i, j)` is the lane `i + W j` of `81` bits, with a bias; the pivot has the index `W - 1`. One elimination step is then
a fixed number of operations of `Nat`, which the kernel does with big numbers. The definitions use recursors, so that
the kernel evaluates them fast. The low `34` bits of the lane `0` carry a number without meaning: the kernel hashes a
big number by its low bits, and without that number they would be the same in all steps.
-/
import Mathlib.Data.Nat.Notation

namespace VolumeGap.SmallRange

noncomputable section

/-- The evaluation of `n` before `k`. The kernel gives a literal to `k`. -/
def frc {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k m) (Nat.add n 1)

/-- The same for `n - 1`. -/
def prd {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun m _ => k m) n

/-- The part of a row that comes from the first pair: `no` if the site is not in its range. -/
inductive PL where
  | nil : PL
  | no : PL → PL
  | yes : Nat → Nat → PL → PL

/-- `∑ i < n, 2 ^ (g * i)`. -/
def ones (g n : Nat) : Nat := Nat.rec 0 (fun i ih => Nat.add ih (Nat.shiftLeft 1 (Nat.mul g i))) n

/-- The elimination: `P` from the first pair, `Q` from the second, `E` the window. The number `U / 2 ^ 32` is the pivot
row with the bias `2 ^ 24`. A site that is not in the region only shifts the window. -/
def run (sr kb hm phi mp top kd kr jj cm kc ma sl ad : Nat) (P : PL) : PL → Nat → Bool :=
  PL.rec (fun _ _ => true)
    (fun _ ih Q E => PL.rec true
      (fun Q _ => prd (Nat.add (Nat.shiftLeft (Nat.land E ma) sl) (Nat.add ad (Nat.land E 4294967295))) (ih Q))
      (fun _ _ Q _ => prd (Nat.add (Nat.shiftLeft (Nat.land E ma) sl) (Nat.add ad (Nat.land E 4294967295)))
        (ih Q)) Q)
    (fun p t _ ih Q E => PL.rec true
      (fun Q _ => prd (Nat.add (Nat.shiftLeft (Nat.land E ma) sl) (Nat.add ad (Nat.land E 4294967295))) (ih Q))
      (fun q r Q _ => frc (Nat.add (Nat.shiftLeft (Nat.sub (Nat.add (Nat.shiftRight E sr) (Nat.add p (Nat.add q
        (Nat.land (Nat.shiftRight (Nat.mul t r) phi) mp)))) kb) 32) (Nat.land E 4294967295)) fun U =>
          Nat.rec (Nat.rec false (fun m _ =>
            prd (Nat.add (Nat.shiftLeft (Nat.land (Nat.sub E (Nat.mul (Nat.mul (Nat.succ (Nat.div 17179869184 (Nat.add m 128)))
                (Nat.sub (Nat.shiftRight U 32) kr)) (Nat.sub (Nat.land (Nat.mul (Nat.shiftRight U 32) jj) cm) kc))) ma) sl)
              (Nat.add ad m)) (ih Q))
            (Nat.sub (Nat.shiftRight (Nat.shiftRight U 32) top) kd))
          (fun _ _ => false) (Nat.land (Nat.shiftRight U 32) hm)) Q) P

/-- The sites before the first site of the region. -/
def start (R : PL → PL → Nat → Bool) (E : Nat) (P : PL) : PL → Bool :=
  PL.rec (fun _ => true)
    (fun _ ih Q => PL.rec true (fun Q _ => ih Q) (fun _ _ Q _ => ih Q) Q)
    (fun p t P ih Q => PL.rec true (fun Q _ => ih Q) (fun q r Q _ =>
      frc (Nat.add E (Nat.land (Nat.add t r) 4294967295)) (R (PL.yes p t P) (PL.yes q r Q))) Q) P

/-! ### The tables -/

/-- Newton steps for the square root. -/
def newt (n f : Nat) : Nat → Nat :=
  Nat.rec (fun r => r) (fun _ ih r => frc (Nat.div (Nat.add r (Nat.div n r)) 2) ih) f

/-- The square root of `n`, by Newton steps from `r`. The last branch is taken for `n = 0` only. -/
def sq (r n : Nat) (k : Nat → Bool) : Bool :=
  frc n fun n => frc (newt n 6 r) fun r => frc (Nat.div n r) fun q => cond (Nat.ble r q) (sqk n r k)
      (frc (Nat.div (Nat.add r q) 2) fun r => sqk n r k)
where
  sqk (n r : Nat) (k : Nat → Bool) : Bool :=
    cond (and (Nat.ble (Nat.mul r r) n) (Nat.ble (Nat.succ n) (Nat.mul (Nat.succ r) (Nat.succ r)))) (k r) (k (Nat.sqrt n))

/-- `√(p q) 2 ^ 30`. The start is the mean, with other low bits: the kernel hashes a number by its low bits. -/
def sqs (p q : Nat) (k : Nat → Bool) : Bool :=
  sq (Nat.add (Nat.shiftLeft (Nat.add p q) 29) p) (Nat.shiftLeft (Nat.mul p q) 60) k

/-- `h (x) 2 ^ g`, rounded down, for the pair `a`, `b`. -/
def hN (g a b x : Nat) : Nat :=
  Nat.div (Nat.shiftLeft (Nat.mul (Nat.sub (Nat.mul (Nat.add (Nat.add a b) 2) (Nat.add (Nat.add a b) 2)) (Nat.mul x x))
    (Nat.sub (Nat.mul x x) (Nat.mul (Nat.add (Nat.sub a b) (Nat.sub b a)) (Nat.add (Nat.sub a b) (Nat.sub b a))))) g)
    (Nat.sub (Nat.mul x x) 1)

/-- The factor of `F` at `i`, the factor of `G` at `c`. -/
def fN (S i : Nat) : Nat := Nat.mul i (Nat.sub (Nat.succ S) i)
def gN (S c : Nat) : Nat := Nat.mul c (Nat.add c (Nat.succ S))

/-- The numbers of a pair at the points `x`, `x + 2`, …: `h x`, `h (x + 2)`, `√(h (x + 2) h (x + 4))`, `√h (x + 2)`,
`√h x`. -/
inductive XL where
  | nil : XL
  | no : XL → XL
  | yes : Nat → Nat → Nat → Nat → Nat → XL → XL

/-- The numbers of the sites of a line, and the lines. -/
inductive SL where
  | nil : SL
  | cons : Nat → Nat → Nat → Nat → Nat → SL → SL

inductive LL where
  | nil : LL
  | cons : SL → LL → LL

/-- Is `x` in the range of the pair? -/
def inR (a b x : Nat) : Bool :=
  and (Nat.ble x (Nat.add a b)) (and (Nat.ble a (Nat.add x b)) (Nat.ble b (Nat.add x a)))

/-- The table of the pair `a`, `b` at the points `x0 + 2 i`, `i < n`; the arguments of the recursion are the numbers at
the point after the next. -/
def xtab (a b x0 n : Nat) (k : XL → Bool) : Bool :=
  Nat.rec (fun _ _ _ l => k l) (fun i ih h2 r2 r4 l => frc (Nat.add x0 (Nat.mul 2 i)) fun x =>
    cond (inR a b x)
      (frc (hN 36 a b x) fun h => sq (Nat.add r2 8589934592) (hN 60 a b x) fun r =>
        frc (Nat.shiftRight (Nat.mul r2 r4) 40) fun rr => ih h r r2 (XL.yes h h2 rr r2 r l))
      (ih 0 0 0 (XL.no l))) n 0 0 0 XL.nil

/-- A site that is not in the range; none are kept at the end of the list. -/
def consNo (l : PL) (k : PL → Bool) : Bool :=
  PL.rec (k PL.nil) (fun _ _ => k (PL.no l)) (fun _ _ _ _ => k (PL.no l)) l

/-- A line of the first pair: along the line `x` grows with the number of the site. -/
def lineP (phi m1 : Nat) : SL → XL → PL → (PL → Bool) → Bool :=
  SL.rec (fun _ l k => k l) (fun A B D _ _ _ ih X l k =>
    XL.rec (ih XL.nil l fun l => consNo l k) (fun X _ => ih X l fun l => consNo l k)
      (fun h h2 rr t _ X _ => ih X l fun l =>
        frc (Nat.land (Nat.shiftRight (Nat.add (Nat.mul h A) (Nat.add (Nat.mul h2 B) (Nat.mul rr D))) phi) m1) fun p =>
          k (PL.yes p t l)) X)

/-- The first pair, line by line. -/
def tabP (phi m1 : Nat) : LL → XL → (PL → Bool) → Bool :=
  LL.rec (fun _ k => k PL.nil) (fun s _ ih X k =>
    XL.rec (k PL.nil) (fun Y _ => ih Y fun l => lineP phi m1 s X l k) (fun _ _ _ _ _ Y _ => ih Y fun l => lineP phi m1 s X l k) X)

/-- A line of the second pair, from the last site to the first: `y` grows. -/
def lineQ (phi m2 m3 : Nat) : SL → XL → PL → (PL → Bool) → Bool :=
  SL.rec (fun _ l k => k l) (fun A B C G H _ ih X l k =>
    XL.rec (consNo l fun l => ih XL.nil l k) (fun X _ => consNo l fun l => ih X l k)
      (fun h h2 rr r2 r X _ =>
        frc (Nat.add (Nat.mul h A) (Nat.add (Nat.mul h2 B) (Nat.mul rr C))) fun v =>
        frc (Nat.land (Nat.shiftRight v phi) m2) fun q =>
        frc (Nat.add (Nat.land (Nat.shiftRight (Nat.add (Nat.mul r2 G) (Nat.mul r H)) 44) m3) (Nat.land v 4294967295)) fun r =>
          ih X (PL.yes q r l) k) X)

def tabQ (phi m2 m3 : Nat) : LL → XL → (PL → Bool) → Bool :=
  LL.rec (fun _ k => k PL.nil) (fun s _ ih X k =>
    XL.rec (k PL.nil) (fun Y _ => ih Y fun l => lineQ phi m2 m3 s X l k)
      (fun _ _ _ _ _ Y _ => ih Y fun l => lineQ phi m2 m3 s X l k) X)

/-- The numbers of the site `i`, `c` for the first and for the second pair; `gg = √(g (c + 1) g (c + 2))`. -/
def siteP (S D i c gg : Nat) (l : SL) (k : SL → Bool) : Bool :=
  sqs (fN S (Nat.add i 1)) (fN S (Nat.add i 2)) fun ff =>
    frc (Nat.shiftLeft (Nat.mul (fN S i) (gN S c)) D) fun A =>
    frc (Nat.shiftLeft (Nat.mul (fN S (Nat.add i 1)) (gN S (Nat.add c 1))) D) fun B =>
    frc (Nat.shiftRight (Nat.mul ff gg) 44) fun C => k (SL.cons A B C 0 0 l)

def siteQ (S D V i c gg : Nat) (l : SL) (k : SL → Bool) : Bool :=
  frc (Nat.add (Nat.mul 64 c) i) fun g =>
  sqs (fN S (Nat.sub i 1)) (fN S i) fun ff0 =>
  sqs (fN S (Nat.add i 1)) (fN S (Nat.add i 2)) fun ff =>
    frc (Nat.add (Nat.shiftLeft (Nat.mul (fN S (Nat.add i 1)) (gN S c)) D) g) fun A =>
    frc (Nat.add (Nat.shiftLeft (Nat.mul (fN S i) (gN S (Nat.add c 1))) D) g) fun B =>
    frc (Nat.add (Nat.shiftLeft (Nat.shiftRight (Nat.mul ff0 gg) 44) 162) g) fun C =>
    frc (Nat.add (Nat.shiftLeft (Nat.shiftRight (Nat.mul (Nat.add (fN S i) (fN S (Nat.add i 1))) gg) 10) 81) g) fun G =>
    frc (Nat.add (Nat.shiftLeft (Nat.shiftRight (Nat.mul (Nat.add (gN S c) (gN S (Nat.add c 1))) ff) 10) V) g) fun H =>
      k (SL.cons A B C G H l)

/-- The lines `r < n`, with the sites `i = 2 d + κ`, `d < w`, in the order of `d` for the first pair and in the opposite
order for the second. -/
def linesP (S D κ w n : Nat) (k : LL → Bool) : Bool :=
  Nat.rec (fun L => k L) (fun r ih L => frc (Nat.succ (Nat.mul 2 r)) fun c =>
    sqs (gN S (Nat.add c 1)) (gN S (Nat.add c 2)) fun gg =>
      Nat.rec (fun l => ih (LL.cons l L)) (fun d ih' l => frc (Nat.add (Nat.mul 2 d) κ) fun i =>
        siteP S D i c gg l ih') w SL.nil) n LL.nil

def linesQ (S D V κ w n : Nat) (k : LL → Bool) : Bool :=
  Nat.rec (fun L => k L) (fun r ih L => frc (Nat.succ (Nat.mul 2 r)) fun c =>
    sqs (gN S (Nat.add c 1)) (gN S (Nat.add c 2)) fun gg =>
      Nat.rec (fun l => ih (LL.cons l L)) (fun d ih' l => frc (Nat.add (Nat.mul 2 (Nat.sub (Nat.pred w) d)) κ) fun i =>
        siteQ S D V i c gg l ih') w SL.nil) n LL.nil

/-- The constants for `w = (S + 1) / 2`. -/
def cst (w e : Nat) (k : (PL → PL → Nat → Bool) → Nat → Nat → Nat → Bool) : Bool :=
  frc (Nat.add w 2) fun W => frc (ones 81 W) fun J => frc (ones (Nat.mul 81 W) W) fun JW =>
  frc (ones (Nat.mul 81 (Nat.succ w)) W) fun jj => frc (Nat.mul 81 (Nat.succ w)) fun top =>
  frc (Nat.add (Nat.add (Nat.succ (Nat.shiftRight 84 e)) (Nat.mul W W)) 60) fun lam =>
  frc (Nat.mul 81 (Nat.mul W (Nat.succ w))) fun col =>
  frc (Nat.add col 34) fun sr => frc (Nat.mul 70368727400448 J) fun kb =>
  frc (Nat.mul 2417851639229258315857920 J) fun hm => frc (Nat.add 36 e) fun phi =>
  frc (Nat.mul 137438953471 (Nat.add 2417851639229258349412352 (Nat.shiftLeft 1 (Nat.mul 81 w)))) fun mp =>
  frc (Nat.add lam 16777343) fun kd =>
  frc (Nat.add (Nat.mul 16777216 J) (Nat.shiftLeft lam top)) fun kr =>
  frc (Nat.mul 2417851639229258349412351 JW) fun cm =>
  frc (Nat.add (Nat.mul 16777216 JW) (Nat.shiftLeft lam col)) fun kc =>
  frc (Nat.mul 2417851639229241169543168 (Nat.mul (ones 81 (Nat.succ w)) (ones (Nat.mul 81 W) (Nat.succ w)))) fun ma =>
  frc (Nat.mul 81 (Nat.succ W)) fun sl =>
  frc (Nat.succ (Nat.mul 1208925819614629174706176 (Nat.sub (Nat.add J JW) 1))) fun ad =>
  frc (Nat.mul 1208925819614629174706176 (Nat.mul J JW)) fun E =>
    k (run sr kb hm phi mp top kd kr jj cm kc ma sl ad) phi mp E

/-! ### The tuples -/

def odd (n : Nat) : Bool := Nat.beq (Nat.mod n 2) 1

/-- `|a - b|`. -/
def dist (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

/-- A colour class is closed, for the pairing `a b | c d`, and Lemma 6.5 applies. -/
def clo (S a b c d : Nat) : Bool :=
  and (odd (Nat.add (Nat.min a b) (Nat.min c d)))
    (frc (dist a b) fun m => frc (dist c d) fun n => frc (Nat.add a b) fun s =>
      or (and (Nat.ble (Nat.add c d) (Nat.add m S)) (or (odd s) (Nat.ble S (Nat.add m n))))
        (and (Nat.ble s (Nat.add n S)) (or (not (odd s)) (Nat.ble S (Nat.add m n)))))

/-- The tuples with the smallest leg `a`, the second pair `a, z` and the first pair `u, v` that must be computed. -/
def need (S a z u v : Nat) : Bool :=
  and (Nat.ble a u) (and (cond (odd (Nat.add a z)) (and (odd (Nat.add a u)) (Nat.ble v z))
      (cond (odd (Nat.add a u)) (and (odd S) (Nat.ble z v)) (Nat.ble z u)))
    (and (and (Nat.ble 7 v) (or (Nat.ble 7 u) (Nat.ble 7 z)))
      (and (and (Nat.ble v (Nat.add (Nat.add a z) (Nat.add u S)))
          (and (Nat.ble z (Nat.add (Nat.add a v) (Nat.add u S))) (Nat.ble S (Nat.add (Nat.add a z) (Nat.add u v)))))
        (or (not (odd S)) (not (or (clo S u v a z) (or (clo S a u z v) (clo S a v z u))))))))

/-- The second pairs with their tables. -/
inductive QT where
  | nil : QT
  | cons : Nat → Nat → PL → QT → QT

/-- The tables that a first pair needs. -/
def sel (S u v : Nat) (T : QT) : QT :=
  QT.rec QT.nil (fun a z Q _ ih => cond (need S a z u v) (QT.cons a z Q ih) ih) T

/-- The number of the points `x0`, `x0 + 2`, … up to `a + b`. -/
def len (a b x0 : Nat) : Nat := Nat.div (Nat.sub (Nat.add (Nat.add a b) 2) x0) 2

/-- All second pairs `a, z` with `a = a0 + i`, `i < n`, `z ≤ 38`, and `a + z` of the parity `t`. -/
def buildQ (phi m2 m3 y0 t : Nat) (LQ : LL) (a0 n : Nat) (k : QT → Bool) : Bool :=
  Nat.rec (fun T => k T) (fun i ih T => frc (Nat.add a0 i) fun a =>
    Nat.rec (fun T => ih T) (fun j ih' T => frc (Nat.add a j) fun z =>
      cond (Nat.beq (Nat.mod j 2) t) (xtab a z y0 (len a z y0) fun X => tabQ phi m2 m3 LQ X fun Q => ih' (QT.cons a z Q T))
        (ih' T)) (Nat.sub 39 a) T) n QT.nil

/-- The first pair `u`, `v` against the tables that it needs. -/
def runs (K : PL → PL → Nat → Bool) (phi E m1 x0 u v : Nat) (LP : LL) (T : QT) : Bool :=
  QT.rec true (fun a z Q T _ => xtab u v x0 (len u v x0) fun X => tabP phi m1 LP X fun P =>
    QT.rec true (fun _ _ Q _ ih => and (start K E P Q) ih) (QT.cons a z Q T)) T

/-- The block: the first pairs `u, v` with `u = u0 + i`, `i < m`, against the second pairs. -/
def block (S e t a0 n u0 m : Nat) : Bool :=
  frc (Nat.div (Nat.succ S) 2) fun w => frc (Nat.mod (Nat.succ (Nat.add S t)) 2) fun κ =>
  frc (Nat.mul 81 (Nat.succ w)) fun D => frc (Nat.mul 81 w) fun V =>
  frc (Nat.mul 137438953471 (Nat.add 1 (Nat.shiftLeft 1 D))) fun m1 =>
  frc (Nat.mul 137438953471 (Nat.add (Nat.shiftLeft 1 162) (Nat.shiftLeft 1 D))) fun m2 =>
  frc (Nat.sub (Nat.add S 3) (Nat.add κ (Nat.mul 2 w))) fun y0 => frc (Nat.mod (Nat.add S t) 2) fun t' =>
  linesP S D κ w 38 fun LP => linesQ S D V κ w 38 fun LQ =>
  cst w e fun K phi m3 E => buildQ phi m2 m3 y0 t LQ a0 n fun T =>
    Nat.rec true (fun i ih => and ih (frc (Nat.add u0 i) fun u =>
      Nat.rec true (fun j ih' => and ih' (frc (Nat.add u j) fun v =>
        cond (Nat.beq (Nat.mod j 2) t') (runs K phi E m1 (Nat.succ κ) u v LP (sel S u v T)) true)) (Nat.sub 39 u))) m

end

end VolumeGap.SmallRange
