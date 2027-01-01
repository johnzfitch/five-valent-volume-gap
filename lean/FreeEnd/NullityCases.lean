/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 5: the source nullity of every large grid is the number of the common
frequencies.
-/
import FreeEnd.NullityMat
import FreeEnd.NullityLists

namespace FreeEnd.Nullity

open HalfStrip

variable {S x y z w m dn : ℕ} {lam : ℤ}

/-- An order of four spins as a permutation. -/
theorem matNull_order (S : ℕ) (o : Fin 4 → ℕ) (f : Fin 4 → Fin 4) (hf : Function.Bijective f) :
    matNull S (o (f 0)) (o (f 1)) (o (f 2)) (o (f 3)) = matNull S (o 0) (o 1) (o 2) (o 3) := matNull_perm S o (Equiv.ofBijective f hf)

set_option maxHeartbeats 1000000 in
/-- Integral common spin, one residue, sorted pairs. -/
theorem core_even (h : Big S x y z w) (hS : S % 2 = 0) (h1 : x ≤ y) (h2 : z ≤ w) (p1 : x % 2 = y % 2) (p2 : y % 2 = z % 2) (p3 : z % 2 = w % 2)
    (hd : y - x ≤ w - z) :
    2 * (matNull S x y z w : ℤ) + S - 2 * (((x : ℤ) + y + z + w + 4 + S) / 4) + (y - x) + (w - z) =
      4 * (((y : ℤ) - x) / 2 - max 0 (min (((y : ℤ) - x) / 2) ((|(x : ℤ) + y - (z + w)| - (w - z) + (y - x)) / 4))) := by
  obtain ⟨t, D, b1, b2, b3, b4⟩ := h.ex
  have hpar := h.even
  have hk := abs_cases ((x : ℤ) + y - (z + w))
  have ho : (x ≤ y ∧ y ≤ z ∧ z ≤ w) ∨ (x ≤ z ∧ z ≤ y ∧ y ≤ w) ∨ (x ≤ z ∧ z ≤ w ∧ w ≤ y) ∨ (z ≤ x ∧ x ≤ y ∧ y ≤ w) ∨ (z ≤ x ∧ x ≤ w ∧ w ≤ y) ∨
      (z ≤ w ∧ w ≤ x ∧ x ≤ y) := by omega
  rcases ho with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
  · have e1 := matNull_order S ![x, y, z, w] ![1, 2, 0, 3] (by decide)
    have e2 : matNull S y z x w = matNull S x y z w := e1
    have e3 := matNull_sorted_even (a := x) (b := y) (c := z) (d := w) ⟨by omega, t, D, by omega⟩ hS a1 a2 a3 (by omega) (by omega) (by omega)
    rw [e2] at e3
    clear b1 b2 b3 b4 e1 e2
    rcases hk with ⟨hk, hk'⟩ | ⟨hk, hk'⟩ <;> rw [hk] <;> omega
  · have e1 := matNull_order S ![x, y, z, w] ![2, 1, 0, 3] (by decide)
    have e2 : matNull S z y x w = matNull S x y z w := e1
    have e3 := matNull_sorted_even (a := x) (b := z) (c := y) (d := w) ⟨by omega, t, D, by omega⟩ hS a1 a2 a3 (by omega) (by omega) (by omega)
    rw [e2] at e3
    clear b1 b2 b3 b4 e1 e2
    rcases hk with ⟨hk, hk'⟩ | ⟨hk, hk'⟩ <;> rw [hk] <;> omega
  · have e1 := matNull_order S ![x, y, z, w] ![2, 3, 0, 1] (by decide)
    have e2 : matNull S z w x y = matNull S x y z w := e1
    have e3 := matNull_sorted_even (a := x) (b := z) (c := w) (d := y) ⟨by omega, t, D, by omega⟩ hS a1 a2 a3 (by omega) (by omega) (by omega)
    rw [e2] at e3
    clear b1 b2 b3 b4 e1 e2
    rcases hk with ⟨hk, hk'⟩ | ⟨hk, hk'⟩ <;> rw [hk] <;> omega
  · have e1 := matNull_order S ![x, y, z, w] ![0, 1, 2, 3] (by decide)
    have e2 : matNull S x y z w = matNull S x y z w := e1
    have e3 := matNull_sorted_even (a := z) (b := x) (c := y) (d := w) ⟨by omega, t, D, by omega⟩ hS a1 a2 a3 (by omega) (by omega) (by omega)
    rw [e2] at e3
    clear b1 b2 b3 b4 e1 e2
    rcases hk with ⟨hk, hk'⟩ | ⟨hk, hk'⟩ <;> rw [hk] <;> omega
  · have e1 := matNull_order S ![x, y, z, w] ![0, 3, 2, 1] (by decide)
    have e2 : matNull S x w z y = matNull S x y z w := e1
    have e3 := matNull_sorted_even (a := z) (b := x) (c := w) (d := y) ⟨by omega, t, D, by omega⟩ hS a1 a2 a3 (by omega) (by omega) (by omega)
    rw [e2] at e3
    clear b1 b2 b3 b4 e1 e2
    rcases hk with ⟨hk, hk'⟩ | ⟨hk, hk'⟩ <;> rw [hk] <;> omega
  · have e1 := matNull_order S ![x, y, z, w] ![3, 0, 2, 1] (by decide)
    have e2 : matNull S w x z y = matNull S x y z w := e1
    have e3 := matNull_sorted_even (a := z) (b := w) (c := x) (d := y) ⟨by omega, t, D, by omega⟩ hS a1 a2 a3 (by omega) (by omega) (by omega)
    rw [e2] at e3
    clear b1 b2 b3 b4 e1 e2
    rcases hk with ⟨hk, hk'⟩ | ⟨hk, hk'⟩ <;> rw [hk] <;> omega

/-- Half-odd common spin, `z` in the residue class of the first pair. -/
theorem core_odd (h : Big S x y z w) (hS : S % 2 = 1) (h1 : x ≤ y) (p1 : x % 2 = y % 2) (p2 : y % 2 = z % 2) :
    (matNull S x y z w : ℤ) + ((S + (x + y - (z + w))) / 2 + 1) / 2 - (S + 1) / 2 + ((y : ℤ) - x) / 2 =
      2 * if (|(z : ℤ) - w| - (y - x) - (x + y - (z + w))) % 4 = 0 then
          max 0 (min (((y : ℤ) - x) / 2) (((x : ℤ) + y - (z + w) - |(z : ℤ) - w| + (y - x)) / 4))
        else max 0 (min (((y : ℤ) - x) / 2) (((x : ℤ) + y - (z + w) + |(z : ℤ) - w| + (y - x)) / 4)) := by
  obtain ⟨t, D, b1, b2, b3, b4⟩ := h.ex
  have hpar := h.even
  have hk := abs_cases ((z : ℤ) - w)
  have hv : (if (|(z : ℤ) - w| - (y - x) - (x + y - (z + w))) % 4 = 0 then
          max 0 (min (((y : ℤ) - x) / 2) (((x : ℤ) + y - (z + w) - |(z : ℤ) - w| + (y - x)) / 4))
        else max 0 (min (((y : ℤ) - x) / 2) (((x : ℤ) + y - (z + w) + |(z : ℤ) - w| + (y - x)) / 4))) =
      max 0 (min (((y : ℤ) - x) / 2) (((y : ℤ) - z) / 2)) := by
    clear b1 b2 b3 b4
    rcases hk with ⟨hk, hk'⟩ | ⟨hk, hk'⟩ <;> rw [hk] <;> split_ifs with hc <;> (congr 2; omega)
  rw [hv]
  clear hv hk
  have ho : (x ≤ y ∧ y ≤ z) ∨ (x ≤ z ∧ z ≤ y) ∨ (z ≤ x ∧ x ≤ y) := by omega
  rcases ho with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have e1 := matNull_order S ![x, y, z, w] ![1, 2, 0, 3] (by decide)
    have e2 : matNull S y z x w = matNull S x y z w := e1
    have e3 := matNull_sorted_odd (a := x) (b := y) (c := z) (e := w) ⟨by omega, t, D, by omega⟩ hS a1 a2 (by omega) (by omega)
    rw [e2] at e3
    clear b1 b2 b3 b4 e1 e2
    omega
  · have e1 := matNull_order S ![x, y, z, w] ![2, 1, 0, 3] (by decide)
    have e2 : matNull S z y x w = matNull S x y z w := e1
    have e3 := matNull_sorted_odd (a := x) (b := z) (c := y) (e := w) ⟨by omega, t, D, by omega⟩ hS a1 a2 (by omega) (by omega)
    rw [e2] at e3
    clear b1 b2 b3 b4 e1 e2
    omega
  · have e1 := matNull_order S ![x, y, z, w] ![0, 1, 2, 3] (by decide)
    have e2 : matNull S x y z w = matNull S x y z w := e1
    have e3 := matNull_sorted_odd (a := z) (b := x) (c := y) (e := w) ⟨by omega, t, D, by omega⟩ hS a1 a2 (by omega) (by omega)
    rw [e2] at e3
    clear b1 b2 b3 b4 e1 e2
    omega

set_option maxHeartbeats 1000000 in
/-- Integral common spin: the source nullity of a large grid. -/
theorem srcNull_common_even (h : Big S x y z w) (hp : HasPattern m dn lam x y z w) (hS : S % 2 = 0) (hmn : 2 * m ≤ dn) :
    srcNull S x y z w = {R | leftFree m dn R ∧ rightFree lam R}.ncard := by
  obtain ⟨q1, q2⟩ := pattern_abs hp
  have q3 := hp.2.2
  have hpar := h.even
  obtain ⟨c1, c2⟩ := common_even (m := m) (dn := dn) (lam := lam) (by omega) (by omega) hmn
  by_cases hr : x % 2 = z % 2
  · replace c1 := c1 (by omega)
    have e1 := srcNull_even h hp hS
    obtain ⟨t, D, b⟩ := h.ex
    have key : ∀ x' y' z' w' : ℕ, matNull S x' y' z' w' = matNull S x y z w → (y' : ℤ) - x' = 2 * m → (w' : ℤ) - z' = dn → (x' : ℤ) + y' = x + y →
        (z' : ℤ) + w' = z + w → Big S x' y' z' w' → x' % 2 = z' % 2 →
          srcNull S x y z w = {R | leftFree m dn R ∧ rightFree lam R}.ncard := fun x' y' z' w' r1 r2 r3 r4 r5 r6 r7 => by
      have e2 := core_even r6 hS (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [r1, r2, r3, r4, r5, q3, show (2 * (m : ℤ)) / 2 = m by omega, ← c1] at e2
      rw [show (x : ℤ) + y + z' + w' + 4 + S = x + y + z + w + 4 + S by omega] at e2
      omega
    rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2
    · exact key y x w z (by rw [matNull_swap, matNull_swap']) q1 q2 (by ring) (by ring) ⟨by omega, t, D, by omega⟩ (by omega)
    · exact key y x z w (by rw [matNull_swap]) q1 q2 (by ring) rfl ⟨by omega, t, D, by omega⟩ (by omega)
    · exact key x y w z (by rw [matNull_swap']) q1 q2 rfl (by ring) ⟨by omega, t, D, by omega⟩ (by omega)
    · exact key x y z w rfl q1 q2 rfl rfl h hr
  · rw [c2 (by omega)]
    exact gridKer_mixed (c := ⟨S, x, y, z, w⟩) (Nat.even_iff.2 hS) (Nat.even_iff.2 (by dsimp only; omega)) (Nat.even_iff.2 (by dsimp only; omega))
      (by dsimp only; omega)

set_option maxHeartbeats 1000000 in
/-- Half-odd common spin: the source nullity of a large grid. -/
theorem srcNull_common_odd (h : Big S x y z w) (hp : HasPattern m dn lam x y z w) (hS : S % 2 = 1) :
    srcNull S x y z w = {R | leftFree m dn R ∧ rightFree lam R}.ncard := by
  obtain ⟨q1, q2⟩ := pattern_abs hp
  have q3 := hp.2.2
  have hpar := h.even
  obtain ⟨c1, c2⟩ := common_odd (m := m) (dn := dn) (lam := lam) (by omega) (by omega)
  have e1 := srcNull_odd h hp hS
  obtain ⟨t, D, b⟩ := h.ex
  have key : ∀ x' y' z' w' : ℕ, matNull S x' y' z' w' = matNull S x y z w → (y' : ℤ) - x' = 2 * m → |(z' : ℤ) - w'| = dn → (x' : ℤ) + y' = x + y →
      (z' : ℤ) + w' = z + w → Big S x' y' z' w' → x' % 2 = z' % 2 →
        srcNull S x y z w = {R | leftFree m dn R ∧ rightFree lam R}.ncard := fun x' y' z' w' r1 r2 r3 r4 r5 r6 r7 => by
    have e2 := core_odd r6 hS (by omega) (by omega) (by omega)
    rw [r1, r2, r3, r4, r5, q3, show (2 * (m : ℤ)) / 2 = m by omega] at e2
    split_ifs at e2 with hc
    · have := c1 hc
      rw [← this] at e2
      omega
    · have := c2 hc
      rw [← this] at e2
      omega
  have q6 : x % 2 = y % 2 := by clear c1 c2 key e1 b; omega
  have q7 : x % 2 ≠ z % 2 → x % 2 = w % 2 := by clear c1 c2 key e1 b q1 q2 q3; omega
  have q4 := hp.2.1
  have q5 : |(w : ℤ) - z| = dn := by rw [abs_sub_comm]; exact q4
  by_cases hr : x % 2 = z % 2 <;> rcases q1 with q1 | q1
  · exact key y x z w (by rw [matNull_swap]) q1 q4 (by ring) rfl ⟨by omega, t, D, by omega⟩ (by omega)
  · exact key x y z w rfl q1 q4 rfl rfl h hr
  · exact key y x w z (by rw [matNull_swap, matNull_swap']) q1 q5 (by ring) (by ring) ⟨by omega, t, D, by omega⟩ (q6.symm.trans (q7 hr))
  · exact key x y w z (by rw [matNull_swap']) q1 q5 rfl (by ring) ⟨by omega, t, D, by omega⟩ (q7 hr)

end FreeEnd.Nullity
