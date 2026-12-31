/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: the kernel checker.

A quantity on a box is enclosed by a linear form `(c + a₁ ε₁ + a₂ ε₂ + a₃ ε₃ ± e) / 2^40` with integers `c, aᵢ`
and a natural number `e`, where `εᵢ ∈ [-1, 1]` are the normalised coordinates of the box (`TM`). The program
`prog` of the tests is written once, for an abstract arithmetic `Ops`; `tmOps` runs it on such forms and `rlOps`
(in `LaterSound`) on real numbers.
-/
import ThreeSpin.ShellsCode

namespace SharpSlope.Later

open ThreeSpin.Sh

/-- An arithmetic with continuations; `R` is the type of the answer. -/
structure Ops (A R : Type) where
  add : A → A → (A → R) → R
  sub : A → A → (A → R) → R
  mul : A → A → (A → R) → R
  sq : A → (A → R) → R
  inv : A → (A → R) → R
  sqrt : A → (A → R) → R
  /-- `t + k` -/
  addc : Int → A → (A → R) → R
  /-- `k - t` -/
  subc : Int → A → (A → R) → R
  /-- `k * t` -/
  mulc : Nat → A → (A → R) → R
  /-- `t / (k + 1)` -/
  divc : Nat → A → (A → R) → R
  /-- test `0 < t`, then go on -/
  pos : A → R → R
  ok : R

/-- The tests of Section 6 at the point `(n, x, z)`; with `fb` the four inequalities (5.8) in place of `0 < N₀`. -/
@[reducible] def prog {A R : Type} (o : Ops A R) (fb : Bool) (n x z : A) : R :=
  o.mul n x fun a => o.sq z fun y => o.sq y fun y2 => o.sq x fun x2 => o.mul x2 y2 fun w =>
  o.mul n w fun nw => o.addc 1 a fun h =>
  -- d, d'
  o.subc 2 nw fun t => o.addc 2 a fun a2 => o.inv a2 fun ia2 => o.mul t ia2 fun d => o.divc 1 d fun d =>
  o.subc 2 a fun t' => o.inv t' fun t' => o.mul t t' fun dm => o.divc 1 dm fun dm =>
  -- b, e, l
  o.subc 1 n fun n1 => o.sqrt n1 fun b2 => o.sqrt b2 fun b => o.subc 1 nw fun t => o.sqrt t fun e2 =>
  o.sqrt e2 fun e => o.inv b2 fun ib2 => o.mul e2 ib2 fun l =>
  -- L
  o.addc 1 l fun t => o.mul n1 t fun t => o.inv t fun t => o.subc 1 w fun w1 => o.mul w1 t fun L =>
  -- Q
  o.addc 1 e fun e1 => o.addc 1 e2 fun t => o.mul e1 t fun t => o.inv t fun t => o.add e1 e2 fun t' =>
  o.mul t' t fun t => o.mul w t fun q1 =>
  o.addc 1 b fun b1 => o.addc 1 b2 fun t => o.mul b1 t fun t => o.mul b2 b fun b3 => o.mul b3 n1 fun b7 =>
  o.mul t b7 fun t => o.inv t fun t => o.add b1 b2 fun s3 => o.mul n1 s3 fun t' => o.add s3 b3 fun t'' =>
  o.add t' t'' fun t' => o.mul t' t fun t => o.add q1 t fun t => o.mul e e2 fun e3 => o.inv e3 fun e3 =>
  o.mul t e3 fun Q => o.pos Q <|
  -- A, v
  o.mul n1 w fun t => o.add t n fun t => o.subc 2 t fun t' => o.mul y2 h fun t'' => o.add t' t'' fun t' =>
  o.mul t' ia2 fun A => o.divc 1 n fun hn => o.addc 1 hn fun hn1 => o.sq hn1 fun t' => o.mul t' w fun t' =>
  o.sub n t' fun t' => o.addc 2 t' fun t' => o.sqrt t' fun t' => o.mul y t' fun t' => o.add A t' fun t' =>
  o.divc 1 t' fun v => o.mul x v fun V =>
  -- g
  o.sq a fun aa => o.divc 1 aa fun t' => o.subc 3 t' fun t' => o.mul t' y2 fun t' => o.addc (-2) t fun t =>
  o.add t' t fun t' => o.subc 4 aa fun t => o.inv t fun t => o.mul t' t fun g =>
  -- p, p'
  o.mul n Q fun nQ => o.mul a x fun t => o.mul t g fun t => o.mulc 2 V fun V2 => o.sub V2 t fun t =>
  o.addc 1 t fun t => o.mul nQ t fun t => o.divc 1 t fun t => o.addc 1 t fun t => o.subc 1 a fun t' =>
  o.mul t' g fun ag => o.mul ag t fun pg => o.sub v n fun t => o.mul Q t fun t => o.addc (-2) t fun t =>
  o.mul v t fun t => o.sub t pg fun p =>
  o.add v v fun t => o.sub t n fun t => o.mul a ag fun t' => o.sub t t' fun t => o.mul Q t fun t =>
  o.addc (-2) t fun p' =>
  -- G, J, F, C, K, W
  o.sqrt h fun sh => o.inv sh fun ish => o.mul a d fun ad => o.subc 1 ad fun t => o.inv t fun t =>
  o.mul l t fun l0 => o.addc 1 sh fun t => o.inv t fun t => o.sub dm d fun t' => o.mul a dm fun t'' =>
  o.subc 1 t'' fun t'' => o.inv t'' fun t'' => o.mul t' t'' fun t' => o.sub t t' fun t => o.mul l0 ish fun t' =>
  o.mul t' t fun G => o.pos G <|
  o.mul l0 d fun J => o.mul x J fun t => o.add L t fun F => o.mul z ish fun t => o.mulc 20 t fun t =>
  o.divc 2 t fun C => o.mul Q h fun K => o.mul C K fun W =>
  o.mul C p fun t => o.sub t G fun r => o.mul C p' fun r1 =>
  o.mul n d fun t => o.sub v t fun vm => o.addc 1 V fun V1 => o.add v vm fun vv => o.mul x vv fun t =>
  o.add t V1 fun H =>
  -- D₀, D₁, D₂
  o.mul vm F fun vF => o.mul v vm fun vvm => o.mul W V1 fun WV => o.subc 1 V fun Vm =>
  o.mul V1 J fun t => o.mul V1 t fun t' => o.mul Vm vF fun t'' => o.add t' t'' fun t' => o.mul WV vvm fun t'' =>
  o.add t' t'' fun D0 =>
  o.mul x t fun t => o.mulc 2 t fun t => o.sub ad V2 fun t' => o.addc 1 t' fun t' => o.mul t' F fun t' =>
  o.add t t' fun t => o.mul x vvm fun t' => o.mul V1 vv fun t'' => o.add t' t'' fun t' => o.mul W t' fun t' =>
  o.add t t' fun D1 =>
  o.mul W H fun t => o.mul x L fun t' => o.sub t t' fun D2 =>
  o.mul Vm J fun t => o.add vF t fun I0 =>
  o.mulc 3 V fun V3 => o.addc 2 V3 fun t => o.mul v t fun S1 => o.addc 1 V3 fun S2 =>
  -- N₁
  o.sq v fun t => o.mul t V1 fun S0 => o.mul F J fun FJ => o.mul S1 I0 fun t => o.mul S0 L fun t' =>
  o.add t t' fun t => o.mul W t fun t => o.mulc 4 FJ fun t' => o.add t t' fun t => o.mul r D1 fun t' =>
  o.add t t' fun t => o.mul r1 D0 fun t' => o.add t t' fun N1 => o.pos N1 <|
  -- N₂
  o.mul S2 I0 fun t => o.mul S1 L fun t' => o.add t t' fun t => o.mul G H fun t' => o.sub t t' fun t =>
  o.mul K t fun t => o.mul p D2 fun t' => o.add t t' fun t => o.mul p' D1 fun t' => o.add t t' fun t =>
  o.mul Q D0 fun t' => o.add t t' fun t => o.pos t <|
  -- N₃
  o.mul r x fun t => o.mul x I0 fun t' => o.add t t' fun t => o.mul S2 L fun t' => o.add t t' fun t =>
  o.mul K t fun t => o.mul p' D2 fun t' => o.add t t' fun t => o.mul Q D1 fun t' => o.add t t' fun t => o.pos t <|
  -- N₄
  o.mul p' x fun t => o.mul Q H fun t' => o.add t t' fun t => o.pos t <|
  -- N₀
  o.mul r D0 fun t => o.mul v FJ fun t' => o.mulc 4 t' fun t' => o.add t t' fun t => o.mul S0 I0 fun t' =>
  o.mul W t' fun t' => o.add t t' fun N0 =>
  match fb with
  | false => o.pos N0 o.ok
  | true =>
    o.mul nQ v fun t => o.mul t V1 fun t => o.add t pg fun t => o.mulc 2 v fun t' => o.add t t' fun t =>
    o.mul C t fun t => o.add t G fun δ => o.pos δ <|
    o.mul W vvm fun t => o.add t I0 fun t => o.mul δ t fun M => o.pos M <|
    o.mul x A fun t => o.mulc 20 t fun t => o.mulc 19 V fun t' => o.sub t t' fun t => o.addc (-1) t fun t =>
    o.mul M t fun t => o.divc 99 t fun t => o.add N0 t fun t => o.pos t <|
    o.mul M x fun t => o.mulc 19 t fun t => o.divc 99 t fun t => o.sub N1 t fun t => o.pos t o.ok

/-! ### Linear forms with integer coefficients -/

structure TM where
  c : Int
  a : Int
  b : Int
  d : Int
  e : Nat

noncomputable section

def ia (x y : Int) : Int :=
  Int.rec (fun x => Int.rec (fun y => Int.ofNat (Nat.add x y)) (fun y => Int.subNatNat x (Nat.succ y)) y)
    (fun x => Int.rec (fun y => Int.subNatNat y (Nat.succ x)) (fun y => Int.negSucc (Nat.succ (Nat.add x y))) y) x
def ineg (x : Int) : Int := Int.rec (fun x => Int.negOfNat x) (fun x => Int.ofNat (Nat.succ x)) x
def im (x y : Int) : Int :=
  Int.rec (fun x => Int.rec (fun y => Int.ofNat (Nat.mul x y)) (fun y => Int.negOfNat (Nat.mul x (Nat.succ y))) y)
    (fun x => Int.rec (fun y => Int.negOfNat (Nat.mul (Nat.succ x) y))
      (fun y => Int.ofNat (Nat.mul (Nat.succ x) (Nat.succ y))) y) x
def iabs (x : Int) : Nat := Int.rec (fun x => x) (fun x => Nat.succ x) x
/-- `⌊x / k⌋` -/
def idv (k : Nat) (x : Int) : Int := Int.rec (fun x => Int.ofNat (Nat.div x k)) (fun x => Int.negSucc (Nat.div x k)) x

/-- the unit is `1 / 2^40` -/
def U : Nat := 1099511627776

def mk (c a b d : Int) (e : Nat) (k : TM → Bool) : Bool :=
  fI c fun c => fI a fun a => fI b fun b => fI d fun d => fN e fun e => k ⟨c, a, b, d, e⟩
def rad (s : TM) : Nat := TM.rec (fun _ a b d e => Nat.add (Nat.add (iabs a) (iabs b)) (Nat.add (iabs d) e)) s

def tadd (s t : TM) (k : TM → Bool) : Bool :=
  TM.rec (fun c a b d e => TM.rec (fun c' a' b' d' e' =>
    mk (ia c c') (ia a a') (ia b b') (ia d d') (Nat.add e e') k) t) s
def tsub (s t : TM) (k : TM → Bool) : Bool :=
  TM.rec (fun c a b d e => TM.rec (fun c' a' b' d' e' =>
    mk (ia c (ineg c')) (ia a (ineg a')) (ia b (ineg b')) (ia d (ineg d')) (Nat.add e e') k) t) s
def tmul (s t : TM) (k : TM → Bool) : Bool :=
  fN (rad s) fun rs => fN (rad t) fun rt =>
  TM.rec (fun c a b d e => TM.rec (fun c' a' b' d' e' =>
    mk (idv U (im c c')) (idv U (ia (im c a') (im c' a))) (idv U (ia (im c b') (im c' b)))
      (idv U (ia (im c d') (im c' d)))
      (Nat.add (Nat.div (Nat.add (Nat.add (Nat.mul (iabs c) e') (Nat.mul (iabs c') e)) (Nat.mul rs rt)) U) 5) k) t) s
def tsq (s : TM) (k : TM → Bool) : Bool :=
  fN (rad s) fun rs => TM.rec (fun c a b d e => fI (ia c c) fun cc =>
    mk (idv U (im c c)) (idv U (im cc a)) (idv U (im cc b)) (idv U (im cc d))
      (Nat.add (Nat.div (Nat.add (Nat.mul (iabs cc) e) (Nat.mul rs rs)) U) 5) k) s
def tinv (s : TM) (k : TM → Bool) : Bool :=
  fN (rad s) fun r => TM.rec (fun c a b d e => Int.rec (fun c =>
    cond (Nat.blt r c) (fN (Nat.div (Nat.mul U (Nat.mul U U)) (Nat.mul c c)) fun j => fN (Nat.succ j) fun j1 =>
      mk (Int.ofNat (Nat.div (Nat.mul U U) c)) (ineg (idv U (im (Int.ofNat j) a))) (ineg (idv U (im (Int.ofNat j) b)))
        (ineg (idv U (im (Int.ofNat j) d)))
        (Nat.add (Nat.add (Nat.div (Nat.mul e j1) U) (Nat.div (Nat.mul (Nat.mul r r) j1) (Nat.mul U (Nat.sub c r))))
          (Nat.add (Nat.div r U) 8)) k) false) (fun _ => false) c) s
/-- an approximate square root, by Newton's method; nothing is proved about it -/
def asqrt (N : Nat) : Nat :=
  Nat.rec (fun q => q) (fun _ ih q => fN (Nat.div (Nat.add q (Nat.div N q)) 2) ih) 6
    (Nat.pow 2 (Nat.div (Nat.succ (Nat.log2 N)) 2))
def tsqrt (s : TM) (k : TM → Bool) : Bool :=
  fN (rad s) fun r => TM.rec (fun c a b d e => Int.rec (fun c =>
    cond (Nat.blt r c) (fN (Nat.mul U c) fun N => fN (asqrt N) fun q => cond (Nat.blt 0 q) (
      fN (Nat.mul 2 q) fun q2 =>
      fN (Nat.add (Nat.sub N (Nat.mul q q)) (Nat.sub (Nat.mul q q) N)) fun E =>
      fN (Nat.div (Nat.mul U (Nat.sub c r)) q) fun m => fN (cond (Nat.ble m q) m q) fun m =>
      fN (Nat.succ (Nat.div (Nat.add E (Nat.mul U r)) (Nat.add q m))) fun D =>
      mk (Int.ofNat q) (idv q2 (im (Int.ofNat U) a)) (idv q2 (im (Int.ofNat U) b)) (idv q2 (im (Int.ofNat U) d))
        (Nat.add (Nat.div (Nat.add (Nat.add E (Nat.mul U e)) (Nat.mul D D)) q2) 5) k) false) false)
      (fun _ => false) c) s
def taddc (n : Int) (s : TM) (k : TM → Bool) : Bool :=
  TM.rec (fun c a b d e => fI (ia (im n (Int.ofNat U)) c) fun c => k ⟨c, a, b, d, e⟩) s
def tsubc (n : Int) (s : TM) (k : TM → Bool) : Bool :=
  TM.rec (fun c a b d e => mk (ia (im n (Int.ofNat U)) (ineg c)) (ineg a) (ineg b) (ineg d) e k) s
def tmulc (n : Nat) (s : TM) (k : TM → Bool) : Bool :=
  TM.rec (fun c a b d e => mk (im (Int.ofNat n) c) (im (Int.ofNat n) a) (im (Int.ofNat n) b) (im (Int.ofNat n) d)
    (Nat.mul n e) k) s
def tdivc (n : Nat) (s : TM) (k : TM → Bool) : Bool :=
  TM.rec (fun c a b d e => mk (idv (Nat.succ n) c) (idv (Nat.succ n) a) (idv (Nat.succ n) b) (idv (Nat.succ n) d)
    (Nat.add (Nat.div e (Nat.succ n)) 5) k) s
def tpos (s : TM) (k : Bool) : Bool :=
  cond (TM.rec (fun c _ _ _ _ => Int.rec (fun c => Nat.blt (rad s) c) (fun _ => false) c) s) k false

@[reducible] def tmOps : Ops TM Bool where
  add := tadd
  sub := tsub
  mul := tmul
  sq := tsq
  inv := tinv
  sqrt := tsqrt
  addc := taddc
  subc := tsubc
  mulc := tmulc
  divc := tdivc
  pos := tpos
  ok := true

end
end SharpSlope.Later
