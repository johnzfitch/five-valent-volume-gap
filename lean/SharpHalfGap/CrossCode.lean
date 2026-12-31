/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels below `50000`.
The programs that the kernel runs: the quotient `Y/Z` of the recurrence, for a whole block of levels
`a ≤ M ≤ b` at once and with several sites in one step, in integers scaled by `2^50`.
-/

namespace SharpHalfGap

/-- The scale `2^50`. -/
def cS : Nat := 1125899906842624
/-- Its square. -/
def cQ : Nat := 1267650600228229401496703205376

/-- Hand over an evaluated number. -/
@[reducible] def cF {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

/-- The number of sites in the step from `s` with `r` sites left. -/
def cL (s r c : Nat) : Nat := Nat.succ (Nat.pred (Nat.div (Nat.min s r) c))

/-- `W L ∑ 1/j` from above. -/
def uH (WL s e : Nat) : Nat := Nat.succ (Nat.div (Nat.mul WL (Nat.add s e)) (Nat.mul 2 (Nat.mul s e)))

/-- The resistance from above: `x = p - s`, `y = p - e`. -/
def uR (WL h x y : Nat) : Nat :=
  Nat.add h (Nat.succ (Nat.div (Nat.mul WL (Nat.add x y)) (Nat.mul 2 (Nat.mul x y))))

/-- `T/(1 - m T)`, scaled; the quotient is rounded down. -/
def cT (T x : Nat) : Nat := Nat.div (Nat.mul T cQ) (Nat.sub cQ x)

/-- The upper bound for `Y/Z` after `a` sites, zero if `Z` may vanish: `P2 = 2 (b + 1)`. -/
def upLoop (a P2 W c : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, i, T =>
    match Nat.blt i a with
    | false => T
    | true =>
      cF (cL (i + 1) (Nat.sub a i) c) fun L =>
      cF (Nat.mul W L) fun WL =>
      cF (Nat.add i L) fun e =>
      cF (uH WL (i + 1) e) fun h =>
      cF (Nat.add T (uR WL h (Nat.sub a i) (Nat.sub (a + 1) e))) fun T1 =>
      cF (Nat.mul (Nat.sub h (Nat.div (Nat.mul 2 WL) (Nat.add P2 (Nat.add (i + 1) e)))) T1) fun x =>
      match Nat.blt x cQ with
      | false => 0
      | true => cF (Nat.succ (cT T1 x)) fun T' => upLoop a P2 W c f e T'

/-- Whether `Z` vanishes before the end: `p2 = 2 (a + 1)`. -/
def dnLoop (a p2 P2 W c : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, i, T =>
    match Nat.blt i a with
    | false => false
    | true =>
      cF (cL (i + 1) (Nat.sub a i) c) fun L =>
      cF (Nat.mul W L) fun WL =>
      cF (Nat.add i L) fun e =>
      cF (Nat.add (i + 1) e) fun s2 =>
      cF (Nat.div (Nat.mul 2 WL) s2) fun h =>
      cF (Nat.add h (Nat.div (Nat.mul 2 WL) (Nat.sub P2 s2))) fun r =>
      cF (Nat.sub h (Nat.succ (Nat.div (Nat.mul WL (Nat.add p2 s2))
        (Nat.mul 2 (Nat.mul (Nat.add a (i + 2)) (Nat.add (a + 1) e)))))) fun m =>
      match Nat.beq L 1 with
      | true =>
        cF (Nat.add T r) fun T1 =>
        cF (Nat.mul m T1) fun x =>
        match Nat.blt x cQ with
        | false => true
        | true => cF (cT T1 x) fun T' => dnLoop a p2 P2 W c f e T'
      | false =>
        cF (Nat.mul m T) fun x =>
        match Nat.blt x cQ with
        | false => true
        | true => cF (Nat.add (cT T x) r) fun T' => dnLoop a p2 P2 W c f e T'

/-- The block `a ≤ M ≤ a + d` lies above `π`; `l` is a lower bound for `2^50 log a`. -/
def upBlock (a d c l : Nat) : Bool :=
  cF (Nat.succ (Nat.div (Nat.mul (Nat.mul 31415926535897932385 a) cQ)
    (Nat.mul (Nat.mul 2 (Nat.mul (a + 1) l)) 10000000000000000000))) fun W =>
  cF (upLoop a (Nat.mul 2 (Nat.add a (d + 1))) W c (a + 1) 0 0) fun T =>
  match T with
  | 0 => false
  | T + 1 => Nat.blt (Nat.mul (Nat.add (T + 1) (Nat.succ (Nat.div (Nat.mul (Nat.mul W d) (a + 1)) a)))
      (Nat.succ (Nat.div (Nat.mul (Nat.mul W d) (Nat.add a (d + 1)))
        (Nat.mul (a + 1) (Nat.add a (Nat.add a (d + 2))))))) cQ

/-- The block `b - d ≤ M ≤ b` lies below `π`; `u` is an upper bound for `2^50 log b`. -/
def dnBlock (b d c u : Nat) : Bool :=
  cF (Nat.div (Nat.mul (Nat.mul 31415926535897932384 b) cQ)
    (Nat.mul (Nat.mul 2 (Nat.mul (b + 1) u)) 10000000000000000000)) fun W =>
  cF (Nat.sub b d) fun a => dnLoop a (Nat.mul 2 (a + 1)) (Nat.mul 2 (b + 1)) W c (a + 1) 0 0

/-- A list of blocks `(d, c)` upwards from `(a, l)`, ending at `(a', l')`. -/
def upRun (a' l' : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], a, l => and (Nat.beq a a') (Nat.ble l' l)
  | (d, c) :: t, a, l =>
    match upBlock a d c l with
    | false => false
    | true =>
      cF (Nat.add a (d + 1)) fun a1 =>
      cF (Nat.add l (Nat.div (Nat.mul (Nat.mul 2 cS) (d + 1)) (Nat.add a a1))) fun l1 => upRun a' l' t a1 l1

/-- A list of blocks `(d, c)` downwards from `(b, u)`, ending at `(b', u')`. -/
def dnRun (b' u' : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], b, u => and (Nat.beq b b') (Nat.ble u u')
  | (d, c) :: t, b, u =>
    match dnBlock b d c u with
    | false => false
    | true =>
      cF (Nat.sub b (d + 1)) fun b1 =>
      cF (Nat.sub u (Nat.div (Nat.mul (Nat.mul 2 cS) (d + 1)) (Nat.add b b1))) fun u1 => dnRun b' u' t b1 u1

end SharpHalfGap
