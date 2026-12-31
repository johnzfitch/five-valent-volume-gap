/-
The slice `j₁ = 5/2`, small legs: the integer checker. A stage is the column diagonal `b - c = d` with the rows
`b - c = d - 2`; its weights are found column by column. All labels are doubled spins, all reduced squares are integers over
`16`. The code is for every common spin `S`. It uses the functions of `Nat` directly, which the kernel evaluates fast.
-/
import VolumeGap.EqualWeightsBoxCode

namespace VolumeGap

noncomputable section

/-- `16 (n² - L²) (L² - m²) / (L² - 1)`, rounded down, for `x = L²`. -/
def stT (n2 m2 x : ℕ) : ℕ :=
  Nat.div (Nat.mul (nat_lit 16) (Nat.mul (Nat.sub n2 x) (Nat.sub x m2))) (Nat.sub x (nat_lit 1))

/-- `(σ + S + 2) (σ - S)`. -/
def stG (S y : ℕ) : ℕ := Nat.mul (Nat.add (Nat.add y S) (nat_lit 2)) (Nat.sub y S)

/-- The condition under which the diagonal decreases with the difference of the second pair; `y = B + C + 2`. -/
def stC (S M C y : ℕ) : Bool :=
  or (Nat.ble C M) (Nat.ble (Nat.add (Nat.mul y (Nat.sub C (nat_lit 1))) (Nat.mul (Nat.succ S) (Nat.succ S)))
    (Nat.mul (Nat.sub y (nat_lit 1)) (Nat.sub y (nat_lit 1))))

/-- A positive weight `w`; `q`, `p` are the reduced squares of the links. The next bound goes to `k`. -/
def stPos (k : ℕ → ℕ → Bool) (q p w : ℕ) : Bool :=
  and (Nat.ble (nat_lit 1) w) (fN (Nat.div (Nat.mul w p) (Nat.add q w)) fun u => k u (nat_lit 0))
/-- A negative weight `-w`. -/
def stNeg (k : ℕ → ℕ → Bool) (q p w : ℕ) : Bool :=
  and (Nat.blt w q) (fN (Nat.succ (Nat.div (Nat.mul w p) (Nat.sub q w))) fun u => k (nat_lit 0) u)

/-- The weight is `(X - Y) / K2`. -/
def stSign (k : ℕ → ℕ → Bool) (ex : Bool) (S M C y K2 q a' c' g g' X Y : ℕ) : Bool :=
  cond (Nat.ble Y X)
    (and (or ex (stC S M C y)) (fN (Nat.div (Nat.sub X Y) K2) (stPos k (Nat.mul g (Nat.succ q)) (Nat.mul g' a'))))
    (and ex (fN (Nat.succ (Nat.div (Nat.sub Y X) K2)) (stNeg k (Nat.mul g c') (Nat.mul g' (Nat.succ a')))))

def stDiag (k : ℕ → ℕ → Bool) (ex : Bool) (S M K0 K1 K2 C u v y q a' c' a c g g0 g' : ℕ) : Bool :=
  fN (Nat.add (Nat.mul u K2) (Nat.mul K1 (Nat.add (Nat.mul g c') (Nat.mul g0 a)))) fun X =>
  fN (Nat.add (Nat.mul v K2) (Nat.add K0 (Nat.mul K1 (Nat.add (Nat.mul g (Nat.succ a')) (Nat.mul g0 (Nat.succ c))))))
    (stSign k ex S M C y K2 q a' c' g g' X)

def stVal (k : ℕ → ℕ → Bool) (ex : Bool) (S V2 m2 N0 N1 M M2 K0 K1 K2 C u v y x x' z z' : ℕ) : Bool :=
  fN (stT V2 m2 x') fun a' => fN (stT N0 M2 z') fun c' => fN (stT V2 m2 x) fun a =>
  fN (stT (cond (Nat.ble z' N0) N0 z') M2 z) fun c =>
  fN (stG S y) fun g => fN (stG S (Nat.sub y (nat_lit 2))) fun g0 => fN (stG S (Nat.add y (nat_lit 2)))
    (stDiag k ex S M K0 K1 K2 C u v y (stT N1 M2 z') a' c' a c g g0)

/-- One column. `N0`, `N1`, `V2`, `m2`, `M2` are squares; the bound from the left is `u - v`. -/
def stCol (k : ℕ → ℕ → Bool) (ex : Bool) (S V2 m2 N0 N1 M M2 K0 K1 K2 B C u v : ℕ) : Bool :=
  fN (Nat.mul B B) fun x => fN (Nat.mul (Nat.add B (nat_lit 2)) (Nat.add B (nat_lit 2))) fun x' =>
  fN (Nat.mul C C) fun z => fN (Nat.mul (Nat.add C (nat_lit 2)) (Nat.add C (nat_lit 2))) fun z' =>
  fN (Nat.add (Nat.add B C) (nat_lit 2)) fun y => stVal k ex S V2 m2 N0 N1 M M2 K0 K1 K2 C u v y x x' z z'

/-- The columns `(B, C), (B + 2, C + 2), …`, as many as the first argument says. -/
def stRun (ex : Bool) (S V2 m2 N0 N1 M M2 K0 K1 K2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ _ => true) fun _ ih B C u v =>
    fN (Nat.add B (nat_lit 2)) fun B' => fN (Nat.add C (nat_lit 2)) fun C' =>
      stCol (ih B' C') ex S V2 m2 N0 N1 M M2 K0 K1 K2 B C u v

/-- The stage with the first column `(B, C)` and `n` columns, for the coefficients `α = an / ad`, `β = bn / bd`;
`f = (S + 2 - d) (S + d)`, `g = (S - d) (S + 2 + d)`. -/
def stage1 (ex : Bool) (S V m N0 N1 M f g an ad bn bd B C n : ℕ) : Bool :=
  fN (Nat.mul (Nat.mul bn ad) g) fun K1 => fN (Nat.sub (Nat.mul (Nat.mul an bd) f) K1) fun K2 =>
  and (Nat.ble (nat_lit 1) K2) (fN (Nat.mul (nat_lit 21274) (Nat.mul ad bd)) fun K0 =>
    fN (Nat.mul V V) fun V2 => fN (Nat.mul m m) fun m2 => fN (Nat.mul N0 N0) fun N02 => fN (Nat.mul N1 N1) fun N12 =>
    fN (Nat.mul M M) fun M2 => fN (Nat.mul (stG S (Nat.add B C)) (stT V2 m2 (Nat.mul B B))) fun u =>
    stRun ex S V2 m2 N02 N12 M M2 K0 K1 K2 n B C u (nat_lit 0))

end

end VolumeGap
