/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.14, second claim (`j₁ = 3/2`, outer spins at most `20`): the integer
checker. It uses recursors and the arithmetic of `Nat`, so that the kernel evaluates it fast; `blkF` only forces the
evaluation of an argument.

At `j₁ = 3/2` the block of `T` is `(D₀ 0; N D₁)` with two chains `D₀`, `D₁` (Appendix E). For `τ = u/v` the bound
`q² ≥ λ` follows from `‖D₀ x‖² - τ ‖N x‖² ≥ (λ/64) ‖x‖²` and `τ/(1 + τ) ‖D₁ y‖² ≥ (λ/64) ‖y‖²`. By the coupling identity
both are tridiagonal, and only the squares of the links enter. The unit of the squares is `1/1024` for the links of `8T`,
and `52790 ≥ 1024 · 7.18²`.
-/
import VolumeGap.BoundedLegsCode

namespace VolumeGap

noncomputable section

/-- `(s - T²)(T² - d)`: with `s = (a + b + 2)²`, `d = (b - a)²` this is `16 P(T/2)`. -/
def thP (s d T : Nat) : Nat := Nat.mul (Nat.sub s (Nat.mul T T)) (Nat.sub (Nat.mul T T) d)

/-! The squared links, rounded down. The argument `B` is the doubled first label of a column. -/

/-- The links of zigzag `0` at the column `B`: to the row above and to the row below. -/
def thQ0 (s d B : Nat) : Nat := Nat.div (Nat.mul (Nat.mul 768 (thP s d (Nat.add B 3))) B) (Nat.add B 2)
def thP0 (s d B : Nat) : Nat := Nat.div (Nat.mul (Nat.mul 768 (thP s d B)) (Nat.add B 3)) (Nat.add B 1)
/-- The links of zigzag `1` at the column `B`: to the row above and to the row below. -/
def thQ1 (s d B : Nat) : Nat := Nat.div (Nat.mul (Nat.mul 768 (thP s d (Nat.sub B 1))) (Nat.add B 2)) B
def thP1 (s d B : Nat) : Nat := Nat.div (Nat.mul (Nat.mul 768 (thP s d B)) (Nat.sub B 3)) (Nat.sub B 1)
/-- The links between the zigzags at the column `B` of zigzag `0`. -/
def thNp (s d B : Nat) : Nat := Nat.div (Nat.mul (Nat.mul 1024 (thP s d (Nat.add B 1))) (Nat.mul (Nat.add B 3) (Nat.sub B 1)))
  (Nat.mul B (Nat.add B 2))
def thNm (s d B : Nat) : Nat := Nat.div (Nat.mul (Nat.mul 1024 (thP s d (Nat.add B 2))) (Nat.mul B (Nat.add B 4)))
  (Nat.mul (Nat.add B 1) (Nat.add B 3))

/-- The elimination along a chain with `m + 1` columns from the column `B` on. `g` is the coefficient that the rows before
`B` leave at `B`; `G - L` is the diagonal, `N` the link to the next row, `F` the link from there to the next column `nx B`. -/
def thRec (w : Nat) (L G N F nx : Nat → Nat) (m : Nat) : Nat → Nat → Bool :=
  Nat.rec (fun B g => Nat.ble (L B) (Nat.add (Nat.add g (G B)) (Nat.mul w (N B))))
    (fun _ ih B g => blkF (Nat.add g (G B)) fun h => blkF (L B) fun l => and (Nat.ble l h) <|
      blkF (Nat.sub h l) fun e => blkF (Nat.mul w (F B)) fun f =>
      blkF (Nat.div (Nat.mul e f) (Nat.add e (Nat.mul w (Nat.add (N B) 1)))) fun g' =>
      blkF (nx B) fun B' => ih B' g') m

/-- A chain with the columns `lo, lo + 2, …, hi`; the elimination goes up or down. -/
def thChain (w : Nat) (L G Q P : Nat → Nat) (lo hi : Nat) : Bool :=
  Bool.rec true (blkF (Nat.div (Nat.sub hi lo) 2) fun m =>
    or (thRec w L G Q (fun B => P (Nat.add B 2)) (fun B => Nat.add B 2) m lo (Nat.mul w (P lo)))
      (thRec w L G P (fun B => Q (Nat.sub B 2)) (fun B => Nat.sub B 2) m hi (Nat.mul w (Q hi)))) (Nat.ble lo hi)

/-- The test of the pairing `(a, b | c, d)`, `a ≤ b`, `c ≤ d`, with `τ = u/v`. -/
def thPair (u v a b c d : Nat) : Bool :=
  blkF (Nat.pow (Nat.add (Nat.add a b) 2) 2) fun s1 => blkF (Nat.pow (Nat.sub b a) 2) fun d1 =>
  blkF (Nat.pow (Nat.add (Nat.add c d) 2) 2) fun s2 => blkF (Nat.pow (Nat.sub d c) 2) fun d2 =>
  and
    (blkF (Nat.sub (Nat.mul 3 v) (Nat.mul 4 u)) fun w => blkF (Nat.mul (Nat.mul 3 v) 52790) fun l =>
      blkF (Nat.mul 4 u) fun k => blkF (Nat.mul 3 u) fun t =>
      blkF (Nat.max (Nat.max (Nat.sub b a) (Nat.sub (Nat.sub d c) 1)) (Nat.sub 2 (Nat.mod (Nat.add a b) 2))) fun lo =>
      blkF (Nat.min (Nat.add a b) (Nat.sub (Nat.add c d) 1)) fun hi =>
      thChain w (fun B => Nat.add l (Nat.mul t (Nat.add (Nat.add (thNp s2 d2 B) (thNm s1 d1 B)) 2)))
        (fun B => Nat.mul k (Nat.add (thQ0 s2 d2 B) (thP0 s1 d1 B))) (thQ0 s2 d2) (thP0 s1 d1) lo hi)
    (blkF (Nat.mul (Nat.add u v) 52790) fun l =>
      blkF (Nat.max (Nat.sub b a) (Nat.add (Nat.sub d c) 3)) fun lo =>
      blkF (Nat.min (Nat.add a b) (Nat.add (Nat.add c d) 3)) fun hi =>
      thChain u (fun _ => l) (fun _ => 0) (thQ1 s2 d2) (thP1 s1 d1) lo hi)

/-- The test of the legs `a ≤ b ≤ c ≤ d`. -/
def thTuple (a b c d : Nat) : Bool :=
  or (thPair 3 16 a b c d) (or (thPair 3 16 c d a b) (or (thPair 1 10 a b c d) (or (thPair 1 5 c d a b)
    (or (thPair 3 10 a b c d) (thPair 3 10 c d a b)))))

/-- All `d` from `c` to `40` with `a + b + c + d` odd; for `d > a + b + c + 3` the region is empty. -/
def thRow (a b c : Nat) : Bool :=
  blkF (Nat.add c (Nat.mod (Nat.add (Nat.add a b) 1) 2)) fun d0 =>
  blkF (Nat.min 40 (Nat.add (Nat.add a (Nat.add b c)) 3)) fun d1 =>
  blkAll (fun k => blkF (Nat.add d0 (Nat.mul 2 k)) fun d => thTuple a b c d) (Nat.div (Nat.sub (Nat.add d1 2) d0) 2)

/-- All `c` from `b` to `40`. -/
def thLeg (a b : Nat) : Bool := blkAll (fun k => blkF (Nat.add b k) fun c => thRow a b c) (Nat.sub 41 b)

/-- All `b` from `b0` on, `n` of them. -/
def thBlock (a b0 n : Nat) : Bool := blkAll (fun k => blkF (Nat.add b0 k) fun b => thLeg a b) n

end

end VolumeGap
