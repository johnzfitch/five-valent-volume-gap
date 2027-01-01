/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 5: the nullity of the matrix `8T` on a large grid. It does not depend
on the pairing, and one pairing with a known source nullity gives its value; the count of the sites then gives the source nullity of every
pairing.
-/
import FreeEnd.NullityRank
import FreeEnd.NullityCount
import FreeEnd.NullityGrid

namespace FreeEnd.Nullity

open Finset HalfStrip VolumeGap Matrix UniformGap SquareRootGrowth.Diam

variable {S x y z w m dn : ℕ} {lam : ℤ}

/-- The nullity of the matrix of a grid. -/
noncomputable def matNull (S x y z w : ℕ) : ℕ := Module.finrank ℝ (LinearMap.ker (gridMatrix 2 2 S x y z w).mulVecLin)

/-- The source nullity of a grid. -/
noncomputable def srcNull (S x y z w : ℕ) : ℕ := Module.finrank ℝ (gridKer S x y z w)

/-- The nullity of the matrix does not depend on the order of the outer spins. -/
theorem matNull_perm (S : ℕ) (o : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    matNull S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3)) = matNull S (o 0) (o 1) (o 2) (o 3) := by
  unfold matNull
  rw [ker_eq_roots gridMatrix_isHermitian, ker_eq_roots gridMatrix_isHermitian, charpoly_perm_aux 2 S σ o]

theorem matNull_swap (S x y z w : ℕ) : matNull S y x z w = matNull S x y z w := matNull_perm S ![x, y, z, w] (Equiv.swap 0 1)

theorem matNull_swap' (S x y z w : ℕ) : matNull S x y w z = matNull S x y z w := matNull_perm S ![x, y, z, w] (Equiv.swap 2 3)

theorem matNull_mid (S x y z w : ℕ) : matNull S x z y w = matNull S x y z w := matNull_perm S ![x, y, z, w] (Equiv.swap 1 2)

theorem siteCol_card (S x y z w : ℕ) (b : Bool) : (univ.filter fun i => Op.siteCol S x y z w i = b).card =
    ((gridSite S x y z w).filter fun p => isSource S p = !b).card := by
  rw [card_filter, card_filter, ← sum_coe_sort (gridSite S x y z w)]
  refine sum_congr rfl fun i _ => ?_
  unfold Op.siteCol
  cases isSource S i <;> cases b <;> rfl

theorem srcNull_matNull (S x y z w : ℕ) : 2 * srcNull S x y z w + ((gridSite S x y z w).filter fun p => isSource S p = false).card =
    matNull S x y z w + ((gridSite S x y z w).filter fun p => isSource S p = true).card := by
  have h := two_srcKer (M := gridMatrix 2 2 S x y z w) (col := Op.siteCol S x y z w) gridMatrix_isHermitian Op.grid_colour
  rw [siteCol_card, siteCol_card] at h
  exact h

/-- A grid that is large against the differences of the outer spins. -/
structure Big (S x y z w : ℕ) : Prop where
  even : (S + x + y + z + w) % 2 = 0
  ex : ∃ t D : ℕ, (t ≤ x ∧ t ≤ y ∧ t ≤ z ∧ t ≤ w) ∧ (x ≤ t + D ∧ y ≤ t + D ∧ z ≤ t + D ∧ w ≤ t + D) ∧ 8 * D + 8 ≤ S ∧ 3 * S + 10 ≤ 2 * t

theorem Big.bounds (h : Big S x y z w) (hp : HasPattern m dn lam x y z w) : 2 * m + dn + |lam| + 4 ≤ S ∧ 3 * S + 10 ≤ x + y := by
  obtain ⟨t, D, h1, h2, h3, h4⟩ := h.ex
  obtain ⟨h5, h6⟩ := pattern_abs hp
  have h7 := hp.2.2
  have h8 : |lam| ≤ 2 * D := abs_le.2 ⟨by omega, by omega⟩
  omega

theorem srcNull_even (h : Big S x y z w) (hp : HasPattern m dn lam x y z w) (hS : S % 2 = 0) :
    4 * (srcNull S x y z w : ℤ) = 2 * matNull S x y z w + S - 2 * (((x : ℤ) + y + z + w + 4 + S) / 4) + 2 * m + dn := by
  obtain ⟨h1, h2⟩ := h.bounds hp
  have h3 := count_even hp h.even h1 h2 hS
  have h4 := srcNull_matNull S x y z w
  omega

theorem srcNull_odd (h : Big S x y z w) (hp : HasPattern m dn lam x y z w) (hS : S % 2 = 1) :
    2 * (srcNull S x y z w : ℤ) = matNull S x y z w + ((S + lam) / 2 + 1) / 2 - (S + 1) / 2 + m := by
  obtain ⟨h1, h2⟩ := h.bounds hp
  have h3 := count_odd hp h.even h1 h2 hS
  have h4 := srcNull_matNull S x y z w
  omega

/-- The pattern of four spins with `x ≤ y`, `x ≡ y`. -/
theorem pattern_le (h : (x + y) % 2 = 0) (h1 : x ≤ y) : HasPattern ((y - x) / 2) ((z : ℤ) - w).natAbs ((x : ℤ) + y - (z + w)) x y z w :=
  ⟨by rw [abs_of_nonpos (by omega)]; omega, by rw [Int.abs_eq_natAbs], rfl⟩

theorem pattern_le' (h : (x + y) % 2 = 0) (h1 : x ≤ y) (h2 : z ≤ w) : HasPattern ((y - x) / 2) (w - z) ((x : ℤ) + y - (z + w)) x y z w :=
  ⟨by rw [abs_of_nonpos (by omega)]; omega, by rw [abs_of_nonpos (by omega)]; omega, rfl⟩

/-- Equal spins in the first pair. -/
theorem srcNull_eq_zero (h : Big S x x z w) : srcNull S x x z w = 0 := by
  obtain ⟨t, D, h1, h2, h3, h4⟩ := h.ex
  have hp := pattern_le (x := x) (y := x) (z := z) (w := w) (by omega) le_rfl
  rw [Nat.sub_self, Nat.zero_div] at hp
  unfold srcNull gridKer
  rw [srcKer_eq_bot (S := S) ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, h.even, hp⟩, finrank_bot]

/-- The pairing of the free first row. -/
theorem srcNull_pairing (h : Big S x y z w) (h1 : z < x) (h2 : x < y) (h3 : z % 2 = x % 2) (h4 : x % 2 = y % 2)
    (h5 : S % 2 = 0 → y < w) : srcNull S x y z w = (y - x) / 2 := by
  obtain ⟨t, D, b1, b2, b3, b4⟩ := h.ex
  have hB : |(z : ℤ) - w| ≤ D := abs_le.2 ⟨by omega, by omega⟩
  have hpar := h.even
  have hc : Spins.Pairing ⟨S, x, y, z, w⟩ :=
    ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, h1, h2, h3, h4,
      fun ho => by have : S % 2 = 1 := Nat.odd_iff.1 ho; dsimp only; omega,
      fun he => by have : S % 2 = 0 := Nat.even_iff.1 he; exact ⟨by dsimp only; omega, h5 this⟩,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩
  obtain ⟨m, hm⟩ : ∃ m, y - x = 2 * m := ⟨(y - x) / 2, by omega⟩
  rw [show (y - x) / 2 = m by omega]
  exact gridKer_pairing (c := ⟨S, x, y, z, w⟩) hc (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hpar

/-- Integral common spin and one residue, `a ≤ b ≤ c ≤ d`. -/
theorem matNull_sorted_even {a b c d : ℕ} (h : Big S b c a d) (hS : S % 2 = 0) (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c ≤ d) (p1 : a % 2 = b % 2)
    (p2 : b % 2 = c % 2) (p3 : c % 2 = d % 2) :
    2 * (matNull S b c a d : ℤ) = (c : ℤ) - b - (d - a) - S + 2 * (((a : ℤ) + b + c + d + 4 + S) / 4) := by
  obtain ⟨t, D, b1, b2, b3, b4⟩ := h.ex
  have hpar := h.even
  rcases h2.eq_or_lt with rfl | h2
  · have e1 := srcNull_even h (pattern_le' (by omega) (by omega) (by omega)) hS
    rw [srcNull_eq_zero h] at e1
    clear b1 b2 b3 b4
    omega
  rcases h1.eq_or_lt with rfl | h1
  · have h' : Big S a a c d := ⟨by omega, t, D, by omega⟩
    have e1 := srcNull_even h' (pattern_le' (by omega) (by omega) (by omega)) hS
    rw [srcNull_eq_zero h'] at e1
    have e2 : matNull S a a c d = matNull S a c a d := matNull_perm S ![a, c, a, d] (Equiv.swap 1 2)
    clear b1 b2 b3 b4
    omega
  rcases h3.eq_or_lt with rfl | h3
  · have h' : Big S c c a b := ⟨by omega, t, D, by omega⟩
    have e1 := srcNull_even h' (pattern_le' (by omega) (by omega) (by omega)) hS
    rw [srcNull_eq_zero h'] at e1
    have e2 : matNull S c c a b = matNull S b c a c := matNull_perm S ![b, c, a, c] (Equiv.swap 0 3)
    clear b1 b2 b3 b4
    omega
  · have e1 := srcNull_even h (pattern_le' (by omega) (by omega) (by omega)) hS
    rw [srcNull_pairing h h1 h2 p1 p2 fun _ => h3] at e1
    clear b1 b2 b3 b4
    omega

/-- Half-odd common spin: `a ≤ b ≤ c` in one residue class and `e` in the other. -/
theorem matNull_sorted_odd {a b c e : ℕ} (h : Big S b c a e) (hS : S % 2 = 1) (h1 : a ≤ b) (h2 : b ≤ c) (p1 : a % 2 = b % 2)
    (p2 : b % 2 = c % 2) :
    (matNull S b c a e : ℤ) = ((c : ℤ) - b) / 2 + (S + 1) / 2 - (((S : ℤ) + b + c - a - e) / 2 + 1) / 2 := by
  obtain ⟨t, D, b1, b2, b3, b4⟩ := h.ex
  have hpar := h.even
  rcases h2.eq_or_lt with rfl | h2
  · have e1 := srcNull_odd h (pattern_le (by omega) (by omega)) hS
    rw [srcNull_eq_zero h] at e1
    clear b1 b2 b3 b4
    omega
  rcases h1.eq_or_lt with rfl | h1
  · have h' : Big S a a c e := ⟨by omega, t, D, by omega⟩
    have e1 := srcNull_odd h' (pattern_le (by omega) (by omega)) hS
    rw [srcNull_eq_zero h'] at e1
    have e2 : matNull S a a c e = matNull S a c a e := matNull_perm S ![a, c, a, e] (Equiv.swap 1 2)
    clear b1 b2 b3 b4
    omega
  · have e1 := srcNull_odd h (pattern_le (by omega) (by omega)) hS
    rw [srcNull_pairing h h1 h2 p1 p2 fun h => by omega] at e1
    clear b1 b2 b3 b4
    omega

end FreeEnd.Nullity
