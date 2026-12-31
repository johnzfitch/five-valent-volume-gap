/-
The finite check behind Proposition 4.2 of "The Volume Gap at Five-Valent Vertices", on sign vectors
that are written as numbers below `1024`. All checks are run by the kernel. `VolumeGap.SignOrbits`
translates them into statements on `SignVec`.
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Range
import VolumeGap.SignOrbitsTables

namespace VolumeGap.SignCode

/-! ### The functions that the kernel evaluates -/

/-- The entry of `chiTable` at `(I, K, L)`. -/
def entry (I K L : ℕ) : ℕ := (chiTable >>> (5 * (25 * I + 5 * K + L))) &&& 31

/-- `χ_n(I, K, L) = 1`, for three different edges. -/
def pos (n I K L : ℕ) : Bool := n.testBit (entry I K L / 2) != (entry I K L % 2 == 1)

/-- `χ_n(I, K, L) + 1`. -/
def chiVal (n I K L : ℕ) : ℕ := if entry I K L == 20 then 1 else if pos n I K L then 2 else 0

/-- One Grassmann-Plücker relation for five different edges: the three terms have not all the same
sign. -/
def rel (n a b c d f : ℕ) : Bool :=
  let x := pos n a b c == pos n a d f
  let y := !(pos n a b d == pos n a c f)
  let z := pos n a b f == pos n a c d
  (x || (y || z)) && !(x && (y && z))

/-- The five relations that are neither trivial nor equal up to symmetry. -/
def ok (n : ℕ) : Bool :=
  rel n 0 1 2 3 4 && (rel n 1 0 2 3 4 && (rel n 2 0 1 3 4 && (rel n 3 0 1 2 4 && rel n 4 0 1 2 3)))

/-- The number with the ten given bits. -/
def bits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) : ℕ :=
  b0.toNat + 2 * (b1.toNat + 2 * (b2.toNat + 2 * (b3.toNat + 2 * (b4.toNat + 2 * (b5.toNat +
    2 * (b6.toNat + 2 * (b7.toNat + 2 * (b8.toNat + 2 * b9.toNat))))))))

/-- The image of the edge `i` under the relabelling with the code `p`. -/
def dig (p i : ℕ) : ℕ := p / 5 ^ i % 5

/-- `χ_n(I, K, L) = 1`, for any three edges. -/
def isOne (n I K L : ℕ) : Bool := chiVal n I K L == 2

/-- The relabelled sign vector. -/
def relabelCode (p n : ℕ) : ℕ :=
  bits (isOne n (dig p 0) (dig p 1) (dig p 2)) (isOne n (dig p 0) (dig p 1) (dig p 3))
    (isOne n (dig p 0) (dig p 1) (dig p 4)) (isOne n (dig p 0) (dig p 2) (dig p 3))
    (isOne n (dig p 0) (dig p 2) (dig p 4)) (isOne n (dig p 0) (dig p 3) (dig p 4))
    (isOne n (dig p 1) (dig p 2) (dig p 3)) (isOne n (dig p 1) (dig p 2) (dig p 4))
    (isOne n (dig p 1) (dig p 3) (dig p 4)) (isOne n (dig p 2) (dig p 3) (dig p 4))

/-- The reduced sign of a triple `I < K < L ≤ 3`, shifted by `4`. -/
def redOne (n I K L : ℕ) : ℕ :=
  chiVal n I K L + (2 - chiVal n I K 4) + chiVal n I L 4 + (2 - chiVal n K L 4)

/-- The four reduced signs as digits in base `9`. -/
def redCode (n : ℕ) : ℕ :=
  redOne n 0 1 2 + 9 * (redOne n 0 1 3 + 9 * (redOne n 0 2 3 + 9 * redOne n 1 2 3))

/-- The digit `k` of a reduced vector. -/
def redDig (c k : ℕ) : ℕ := c / 9 ^ k % 9

/-- A reduced sign is `±4`. -/
def hasFour (c : ℕ) : Bool :=
  (redDig c 0 == 0 || redDig c 0 == 8) || ((redDig c 1 == 0 || redDig c 1 == 8) ||
    ((redDig c 2 == 0 || redDig c 2 == 8) || (redDig c 3 == 0 || redDig c 3 == 8)))

/-- The integer vectors with the code `w`. -/
def vec (w i k : ℕ) : ℤ := ((w / 9 ^ (3 * i + k) % 9 : ℕ) : ℤ) - 4

/-- The determinant of three of the vectors. -/
def vdet (w I K L : ℕ) : ℤ :=
  vec w I 0 * vec w K 1 * vec w L 2 - vec w I 0 * vec w K 2 * vec w L 1 -
    vec w I 1 * vec w K 0 * vec w L 2 + vec w I 1 * vec w K 2 * vec w L 0 +
    vec w I 2 * vec w K 0 * vec w L 1 - vec w I 2 * vec w K 1 * vec w L 0

/-- The determinant is not zero and has the sign `b`. -/
def hasSign (x : ℤ) (b : Bool) : Bool := x != 0 && decide (0 < x) == b

/-- The vectors with the code `w` have the signs `n`. -/
def realises (w n : ℕ) : Bool :=
  hasSign (vdet w 0 1 2) (n.testBit 0) && (hasSign (vdet w 0 1 3) (n.testBit 1) &&
  (hasSign (vdet w 0 1 4) (n.testBit 2) && (hasSign (vdet w 0 2 3) (n.testBit 3) &&
  (hasSign (vdet w 0 2 4) (n.testBit 4) && (hasSign (vdet w 0 3 4) (n.testBit 5) &&
  (hasSign (vdet w 1 2 3) (n.testBit 6) && (hasSign (vdet w 1 2 4) (n.testBit 7) &&
  (hasSign (vdet w 1 3 4) (n.testBit 8) && hasSign (vdet w 2 3 4) (n.testBit 9)))))))))

/-- The code of the reduced vector `(α, β, β, 0)` for the four normal forms. -/
def normalCode : ℕ → ℕ
  | 0 => 4 + 9 * (4 + 9 * (4 + 9 * 4))
  | 1 => 6 + 9 * (4 + 9 * (4 + 9 * 4))
  | 2 => 6 + 9 * (6 + 9 * (6 + 9 * 4))
  | _ => 8 + 9 * (6 + 9 * (6 + 9 * 4))

/-! ### The checks -/

/-- The chirotopes are the numbers in `witnessTable`. -/
theorem ok_iff_mem : ∀ n < 1024, ok n = (witnessTable.map Prod.fst).contains n := by
  decide +kernel

theorem ok_count : ((List.range 1024).filter ok).length = 384 := by decide +kernel

theorem witness_realises : ∀ x ∈ witnessTable, realises x.2.1 x.1 = true := by decide +kernel

theorem witness_normal : ∀ x ∈ witnessTable, x.2.2.1 ∈ permTable ∧ x.2.2.2 < 4 ∧
    redCode (relabelCode x.2.2.1 x.1) = normalCode x.2.2.2 ∧
    (x.2.2.2 == 3) = hasFour (redCode x.1) := by decide +kernel

theorem perm_mem : ∀ a b c d f : Fin 5, a ≠ b → a ≠ c → a ≠ d → a ≠ f → b ≠ c → b ≠ d → b ≠ f →
    c ≠ d → c ≠ f → d ≠ f →
    (a + 5 * (b + 5 * (c + 5 * (d + 5 * f))) : ℕ) ∈ permTable := by decide +kernel

theorem perm_inj : ∀ p ∈ permTable, ∀ i j : Fin 5, dig p i = dig p j → i = j := by decide +kernel

theorem orbitMask_eq : ∀ i, orbitMask i =
    permTable.foldl (fun m p => m ||| 1 <<< relabelCode p (orbitRep i)) 0 := by decide +kernel

theorem ok_iff_orbit : ∀ n < 1024, ok n = true ↔ ∃ i, (orbitMask i).testBit n = true := by
  decide +kernel

theorem orbit_disjoint : ∀ i j, i ≠ j → orbitMask i &&& orbitMask j = 0 := by decide +kernel

theorem orbit_count : ∀ i, ((List.range 1024).filter (orbitMask i).testBit).length =
    (![24, 120, 120, 120] : Fin 4 → ℕ) i := by decide +kernel

theorem orbit_neg : ∀ i, ∀ n < 1024, (orbitMask i).testBit n = true →
    (orbitMask i).testBit (1023 - n) = true := by decide +kernel

theorem red_mem : ∀ i, ∀ n < 1024, (orbitMask i).testBit n = true →
    redCode n ∈ (redList i).map Prod.fst := by decide +kernel

theorem red_witness : ∀ i, ∀ x ∈ redList i, x.2 < 1024 ∧ (orbitMask i).testBit x.2 = true ∧
    redCode x.2 = x.1 := by decide +kernel

theorem red_nodup : ∀ i, ((redList i).map Prod.fst).Nodup := by decide +kernel

theorem red_count : ∀ i, ((redList i).map Prod.fst).length =
    (![1, 20, 30, 120] : Fin 4 → ℕ) i := by decide +kernel

theorem red_disjoint : ∀ i j, i ≠ j → ∀ x ∈ (redList i).map Prod.fst,
    x ∉ (redList j).map Prod.fst := by decide +kernel

theorem red_zero : ∀ x ∈ redList 0, x.1 = normalCode 0 := by decide +kernel

theorem red_four : ∀ i, ∀ x ∈ redList i, hasFour x.1 = (i == 3) := by decide +kernel

/-! ### Two general facts -/

theorem testBit_bits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool) :
    bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 < 1024 ∧
      (fun t : Fin 10 => (bits b0 b1 b2 b3 b4 b5 b6 b7 b8 b9).testBit t) =
        ![b0, b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
  revert b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  decide +kernel

theorem testBit_neg : ∀ n < 1024, ∀ t : Fin 10, (1023 - n).testBit t = !n.testBit t := by
  decide +kernel

theorem testBit_foldl (l : List ℕ) (f : ℕ → ℕ) (m n : ℕ) :
    (l.foldl (fun m p => m ||| 1 <<< f p) m).testBit n = true ↔
      m.testBit n = true ∨ ∃ p ∈ l, f p = n := by
  induction l generalizing m with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [or_assoc]

end VolumeGap.SignCode
