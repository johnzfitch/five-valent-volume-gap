/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: lists of blocks.
-/
import VolumeGap.SmallRangeCode

namespace VolumeGap.SmallRange

/-- All blocks of the list succeed. An entry is `(t, a0, n, u0, m)`. -/
inductive Ok (S e : Nat) : List (Nat × Nat × Nat × Nat × Nat) → Prop
  | nil : Ok S e []
  | cons {t a0 n u0 m : Nat} {L : List (Nat × Nat × Nat × Nat × Nat)} (h : block S e t a0 n u0 m = true) (hL : Ok S e L) :
      Ok S e ((t, a0, n, u0, m) :: L)

theorem Ok.append {S e : Nat} {L M : List (Nat × Nat × Nat × Nat × Nat)} (h : Ok S e L) (h' : Ok S e M) : Ok S e (L ++ M) := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

theorem Ok.mem {S e : Nat} {L : List (Nat × Nat × Nat × Nat × Nat)} (h : Ok S e L) {b : Nat × Nat × Nat × Nat × Nat} (hb : b ∈ L) :
    block S e b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2 = true := by
  induction h with
  | nil => exact absurd hb List.not_mem_nil
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · exact ih hb

/-- Every pair `a ≤ u` of the parity class `t` is in a block. -/
def cov (t : Nat) (L : List (Nat × Nat × Nat × Nat × Nat)) : Bool :=
  (List.range 37).all fun i => (List.range 37).all fun j =>
    Nat.blt j i || L.any fun b => Nat.beq b.1 t && Nat.ble b.2.1 (i + 2) && Nat.blt (i + 2) (b.2.1 + b.2.2.1) &&
      Nat.ble b.2.2.2.1 (j + 2) && Nat.blt (j + 2) (b.2.2.2.1 + b.2.2.2.2)

end VolumeGap.SmallRange
