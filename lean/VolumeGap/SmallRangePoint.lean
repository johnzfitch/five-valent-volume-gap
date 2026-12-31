/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the numbers of the sites, and the form of
the grid in these numbers.
-/
import VolumeGap.SmallRangeGram
import VolumeGap.SmallRangeSite

namespace VolumeGap.SmallRange

open Finset

/-- The coefficients of the form at the site `i`, `c`, `x = i + c`, `y = S + c - i`, for the pairs `u v`, `a z`. -/
noncomputable def c0 (S u v i c x : ℕ) : ℝ :=
  √(hR u v (x + 2)) * √(hR u v (x + 4)) * (√(fN S (i + 1)) * √(fN S (i + 2)) * (√(gN S (c + 1)) * √(gN S (c + 2))))
noncomputable def c1 (S u v a z i c x y : ℕ) : ℝ :=
  √(hR u v (x + 2)) * (√(hR a z (y + 2)) * (((fN S i : ℝ) + fN S (i + 1)) * (√(gN S (c + 1)) * √(gN S (c + 2)))))
noncomputable def c2 (S a z i c y : ℕ) : ℝ :=
  √(hR a z (y + 2)) * √(hR a z (y + 4)) * (√(fN S (i - 1)) * √(fN S i) * (√(gN S (c + 1)) * √(gN S (c + 2))))
noncomputable def c3 (S u v a z i c x y : ℕ) : ℝ :=
  √(hR u v (x + 2)) * (√(hR a z y) * (((gN S c : ℝ) + gN S (c + 1)) * (√(fN S (i + 1)) * √(fN S (i + 2)))))
noncomputable def c4 (S u v a z i c x y : ℕ) : ℝ :=
  hR u v x * (fN S i * gN S c) + hR u v (x + 2) * (fN S (i + 1) * gN S (c + 1)) +
    (hR a z y * (fN S (i + 1) * gN S c) + hR a z (y + 2) * (fN S i * gN S (c + 1)))

/-- The form of the grid at a site. -/
lemma gram_coef {S u v a z i c x y : ℕ} (hx : x = i + c) (hy : y + i = S + c) (hxr : inR u v x = true) (hyr : inR a z y = true)
    (hx0 : 1 ≤ x) (hy0 : 1 ≤ y) (f : ℤ × ℤ → ℝ) :
    4 * gramF (fun p => 2 * gridX S u v p) (fun p => 2 * gridD S a z p) f ((x : ℤ), (y : ℤ)) =
      c4 S u v a z i c x y * f (x, y) ^ 2 + 2 * f (x, y) * (c0 S u v i c x * f ((x : ℤ) + 4, y) +
        c1 S u v a z i c x y * f ((x : ℤ) + 2, (y : ℤ) + 2) + c2 S a z i c y * f (x, (y : ℤ) + 4) +
        c3 S u v a z i c x y * f ((x : ℤ) + 2, (y : ℤ) - 2)) := by
  rw [inR_iff] at hxr hyr
  have t0 : (i : ℤ).toNat = i := by omega
  have t1 : ((i : ℤ) + 1).toNat = i + 1 := by omega
  have t2 : ((i : ℤ) + 2).toNat = i + 2 := by omega
  have t3 : ((i : ℤ) + 1 + 1).toNat = i + 2 := by omega
  have t4 : ((i : ℤ) - 1 + 1).toNat = i := by omega
  have t5 : ((i : ℤ) - 2 + 1).toNat = i - 1 := by omega
  have u2 : ((x + 2 : ℕ) : ℤ) = (x : ℤ) + 2 := by push_cast; ring
  have u4 : ((x + 4 : ℕ) : ℤ) = (x : ℤ) + 4 := by push_cast; ring
  have v2 : ((y + 2 : ℕ) : ℤ) = (y : ℤ) + 2 := by push_cast; ring
  have v4 : ((y + 4 : ℕ) : ℤ) = (y : ℤ) + 4 := by push_cast; ring
  have X0 := gridX_val (S := S) (a := u) (b := v) (x := x) (c := c) (y := y) (j := i) (by omega) (by omega)
  have X1 := gridX_val (S := S) (a := u) (b := v) (x := x + 2) (c := c + 1) (y := y) (j := i + 1) (by omega) (by omega)
  have X2 := gridX_val (S := S) (a := u) (b := v) (x := x + 4) (c := c + 2) (y := y) (j := i + 2) (by omega) (by omega)
  have X3 := gridX_val (S := S) (a := u) (b := v) (x := x + 2) (c := c + 2) (y := y + 2) (j := i) (by omega) (by omega)
  have X4 := gridX_val (S := S) (a := u) (b := v) (x := x + 2) (c := c) (y := y - 2) (j := i + 2) (by omega) (by omega)
  have D0 := gridD_val (S := S) (a := a) (b := z) (y := y) (c := c) (x := x) (j := i) (by omega) (by omega)
  have D1 := gridD_val (S := S) (a := a) (b := z) (y := y + 2) (c := c + 1) (x := x) (j := i - 1) (by omega) (by omega)
  have D2 := gridD_val (S := S) (a := a) (b := z) (y := y + 4) (c := c + 2) (x := x) (j := i - 2) (by omega) (by omega)
  have D3 := gridD_val (S := S) (a := a) (b := z) (y := y + 2) (c := c + 2) (x := x + 2) (j := i) (by omega) (by omega)
  have D4 := gridD_val (S := S) (a := a) (b := z) (y := y) (c := c + 1) (x := x + 2) (j := i + 1) (by omega) (by omega)
  rw [t0] at X0 X3
  rw [t1] at X1 D0 D3
  rw [t2] at X2 X4
  rw [t3] at D4
  rw [t4] at D1
  rw [t5] at D2
  rw [u2] at X1 X3 X4
  rw [u4] at X2
  rw [v2] at D1 D3
  rw [v4] at D2
  unfold gramF
  dsimp only
  rw [X0, X1, X2, X3, X4, D0, D1, D2, D3, D4]
  have hh : ∀ a b x : ℕ, x ≤ a + b + 2 → a ≤ x + b → b ≤ x + a → 1 ≤ x → √(hR a b x) ^ 2 = hR a b x :=
    fun a b x h1 h2 h3 h0 => Real.sq_sqrt (hR_nonneg h1 h2 h3 h0)
  have hn : ∀ n : ℕ, √(n : ℝ) ^ 2 = n := fun n => Real.sq_sqrt (Nat.cast_nonneg n)
  have h1 := hh u v x (by omega) (by omega) (by omega) hx0
  have h2 := hh u v (x + 2) (by omega) (by omega) (by omega) (by omega)
  have h3 := hh a z y (by omega) (by omega) (by omega) hy0
  have h4 := hh a z (y + 2) (by omega) (by omega) (by omega) (by omega)
  have f0 := hn (fN S i)
  have f1 := hn (fN S (i + 1))
  have g0 := hn (gN S c)
  have g1 := hn (gN S (c + 1))
  unfold c0 c1 c2 c3 c4
  generalize √(hR u v x) = A0 at *
  generalize √(hR u v (x + 2)) = A1 at *
  generalize √(hR a z y) = B0 at *
  generalize √(hR a z (y + 2)) = B1 at *
  generalize √(fN S i : ℝ) = F0 at *
  generalize √(fN S (i + 1) : ℝ) = F1 at *
  generalize √(gN S c : ℝ) = G0 at *
  generalize √(gN S (c + 1) : ℝ) = G1 at *
  rw [← h1, ← h2, ← h3, ← h4, ← f0, ← f1, ← g0, ← g1]
  ring

end VolumeGap.SmallRange
