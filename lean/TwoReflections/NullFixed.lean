/-
"Two Reflections at Fixed Common Spin", Section 5: the exact number of the zero singular values at a fixed common spin, for all pairings and for every
pattern with a large second smallest spin.
-/
import TwoReflections.NullOdd

namespace TwoReflections.Null

open Finset FreeEnd FreeEnd.Nullity HalfStrip VolumeGap UniformGap NullFree NullLists

variable {S x y z w m dn : ℕ} {lam : ℤ}

/-- Grids with one pattern and one nullity of the matrix have one source nullity. -/
theorem srcNull_congr {q x' y' z' w' : ℕ} (h : Far (2 * q + 1) x y z w) (h' : Far (2 * q + 1) x' y' z' w') (hp : HasPattern m dn lam x y z w)
    (hp' : HasPattern m dn lam x' y' z' w') (he : matNull (2 * q + 1) x' y' z' w' = matNull (2 * q + 1) x y z w) :
    srcNull (2 * q + 1) x' y' z' w' = srcNull (2 * q + 1) x y z w := by
  have hpar := h.even
  obtain ⟨q1, q2⟩ := pattern_abs hp
  have q3 := hp.2.2
  obtain ⟨n, rfl⟩ : ∃ n, dn = 2 * n + 1 := ⟨dn / 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, lam = 2 * k + 1 := ⟨lam / 2, by omega⟩
  have h1 := two_srcNull_odd h hp
  have h2 := two_srcNull_odd h' hp'
  rw [he] at h2
  omega

/-- Half-odd common spin: the source nullity of a grid with large outer spins. -/
theorem srcNull_odd {q : ℕ} (h : Far (2 * q + 1) x y z w) (hp : HasPattern m dn lam x y z w) :
    srcNull (2 * q + 1) x y z w = (common (2 * q + 1) m dn lam).ncard := by
  obtain ⟨p1, p2, p3⟩ := id hp
  have hpar := h.even
  obtain ⟨q1, -⟩ := pattern_abs hp
  have key : ∀ x' y' z' w' : ℕ, Far (2 * q + 1) x' y' z' w' → matNull (2 * q + 1) x' y' z' w' = matNull (2 * q + 1) x y z w →
      HasPattern m dn lam x' y' z' w' → x' ≤ y' → y' % 2 = z' % 2 → srcNull (2 * q + 1) x y z w = (common (2 * q + 1) m dn lam).ncard :=
    fun x' y' z' w' h1 h2 h3 h4 h5 => by
      obtain ⟨q1', -⟩ := pattern_abs h3
      rw [← srcNull_congr h h1 hp h3 h2]
      exact fixed_odd h1 h4 (by omega) h5 h3
  have p1' : |(y : ℤ) - x| = 2 * m := by rw [abs_sub_comm]; exact p1
  have p2' : |(w : ℤ) - z| = dn := by rw [abs_sub_comm]; exact p2
  have hz : y % 2 = z % 2 ∨ y % 2 = w % 2 := by omega
  have q6 : x % 2 = y % 2 := by omega
  rcases hz with hz | hz <;> rcases le_total x y with hx | hx
  · exact key x y z w h rfl hp hx hz
  · exact key y x z w (Far.perm (o := ![x, y, z, w]) h ![1, 0, 2, 3] (by decide)) (matNull_swap _ _ _ _ _) ⟨p1', p2, by omega⟩ hx (q6.trans hz)
  · exact key x y w z (Far.perm (o := ![x, y, z, w]) h ![0, 1, 3, 2] (by decide)) (matNull_swap' _ _ _ _ _) ⟨p1, p2', by omega⟩ hx hz
  · exact key y x w z (Far.perm (o := ![x, y, z, w]) h ![1, 0, 3, 2] (by decide)) (by rw [matNull_swap, matNull_swap']) ⟨p1', p2', by omega⟩ hx (q6.trans hz)

/-- In the end a pattern with a large second smallest spin is far. -/
theorem exists_far {S m dn : ℕ} {lam : ℤ} (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) :
    ∃ B₀ : ℕ, ∀ x y z w : ℕ, HasPattern m dn lam x y z w → B₀ ≤ secondSmallest x y z w → Far S x y z w := by
  refine ⟨9 * (2 * m + dn + lam.natAbs) + 2 * S + 5, fun x y z w hp hB => ?_⟩
  obtain ⟨h5, h6⟩ := pattern_abs hp
  have h7 := hp.2.2
  have hl : secondSmallest x y z w ∈ [x, y, z, w] := by
    have h9 := List.mergeSort_perm [x, y, z, w] (· ≤ ·)
    refine h9.mem_iff.1 ?_
    have h10 : 1 < ([x, y, z, w].mergeSort (· ≤ ·)).length := by rw [h9.length_eq]; simp
    unfold secondSmallest
    rw [List.getD_eq_getElem _ _ h10]
    exact List.getElem_mem h10
  generalize secondSmallest x y z w = B at hB hl
  have h8 : ∃ L : ℕ, (L : ℤ) = |lam| ∧ L = lam.natAbs := ⟨lam.natAbs, (Int.abs_eq_natAbs _).symm, rfl⟩
  obtain ⟨L, h9, h10⟩ := h8
  rw [← h10] at hB
  have h11 := abs_le.1 h9.symm.le
  set E := 2 * m + dn + L with hE
  have c1 : x ≤ y + 2 * m ∧ y ≤ x + 2 * m := by clear h6 h7 hB; omega
  have c2 : z ≤ w + dn ∧ w ≤ z + dn := by clear h5 h7 hB; omega
  have c3 : x + y ≤ z + w + L ∧ z + w ≤ x + y + L := by clear h5 h6 hB; omega
  have hev : (S + x + y + z + w) % 2 = 0 := by clear c1 c2 c3 hB h9 h11 h10; omega
  clear h5 h6 h7 h9 h10 h11 hp
  have hb : ∀ o ∈ [x, y, z, w], B ≤ o + E ∧ o ≤ B + E := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    clear hB hev
    rcases hl with rfl | rfl | rfl | rfl <;> rcases ho with rfl | rfl | rfl | rfl <;> omega
  have b1 := hb x (by simp)
  have b2 := hb y (by simp)
  have b3 := hb z (by simp)
  have b4 := hb w (by simp)
  clear hb hl c1 c2 c3
  refine ⟨hev, B - E, 2 * E, ⟨by omega, by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega, by omega⟩, by omega⟩

/-- The exact number of zero singular values at a fixed common spin: the common frequencies up to `S`. -/
theorem nullity_fixed {S m dn : ℕ} {lam : ℤ} (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ B₀ : ℕ, ∀ o₂ o₃ o₄ o₅ : ℕ, HasPattern m dn lam o₂ o₃ o₄ o₅ → B₀ ≤ secondSmallest o₂ o₃ o₄ o₅ →
      srcNull S o₂ o₃ o₄ o₅ = {R | R ≤ S ∧ leftFree m dn R ∧ rightFree lam R}.ncard := by
  obtain ⟨B₀, h⟩ := exists_far (S := S) (m := m) hn hpar
  refine ⟨B₀, fun x y z w hp hB => ?_⟩
  have h1 := h x y z w hp hB
  rcases Nat.mod_two_eq_zero_or_one S with h2 | h2
  · obtain ⟨q, rfl⟩ : ∃ q, S = 2 * q := ⟨S / 2, by omega⟩
    exact srcNull_even h1 hp (hmn (Nat.even_iff.2 (by omega)))
  · obtain ⟨q, rfl⟩ : ∃ q, S = 2 * q + 1 := ⟨S / 2, by omega⟩
    exact srcNull_odd h1 hp

end TwoReflections.Null
