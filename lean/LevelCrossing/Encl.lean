/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 4: a successful run of the program encloses `g1` and `g2`.
-/
import LevelCrossing.Limit

namespace LevelCrossing.Loc

open Ser Ball PhaseRule.Connection ThreeSpin.Sh SquareRootGrowth.Cert Complex

variable {W : ℕ}

theorem le_one_of (hW : 0 < W) {x : ℂ} {b : B} (h : In W x b) (hb : Nat.ble (sz b) W = true) : ‖x‖ ≤ 1 := by
  have hW' : (0 : ℝ) < W := Nat.cast_pos.2 hW
  have h1 : (sz b : ℝ) ≤ W := by exact_mod_cast Nat.le_of_ble_eq_true hb
  have h2 := (h.sz hW'.le).trans h1
  exact le_of_mul_le_mul_left (by rwa [mul_one]) hW'

theorem near_ok {x : ℂ} {b : B} {r i : ℤ} {e : ℕ} (h : In W x b) (hb : near b r i e = true) : ‖(W : ℂ) * x - (r + i * I)‖ ≤ e := by
  have h0 : In W ((0 : ℂ)) zero := in_zero
  have h1 := norm_c_le (Ball.sub b ⟨r, i, 0⟩)
  have h2 : (Ball.sub b ⟨r, i, 0⟩).c = b.c - (r + i * I) := by simp only [B.c, Ball.sub, Ball.add, Ball.neg, iadd_eq, ineg_eq]; push_cast; ring
  have h3 : ((nrm (Ball.sub b ⟨r, i, 0⟩) + b.er : ℕ) : ℝ) ≤ e := by exact_mod_cast (Nat.le_of_ble_eq_true hb : _ ≤ e)
  rw [h2] at h1
  push_cast at h3
  have h4 : ‖(W : ℂ) * x - b.c‖ ≤ b.er := by simpa [In] using h
  calc _ = ‖((W : ℂ) * x - b.c) + (b.c - (r + i * I))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- **The program is correct.** -/
theorem quotE_ok (hW : 0 < W) {M N M' : ℕ} (hM : 14 ≤ M) {E ρ : ℂ} {e r : B} (hE : In W E e) (hr : In W ρ r) (hg : Good 0.15 E ρ) {k : B → B → Bool}
    (h : quotE W M N M' e r k = true) : Ok E ρ ∧ ∃ b1 b2, In W (g1 E ρ) b1 ∧ In W (g2 E ρ) b2 ∧ k b1 b2 = true := by
  unfold quotE at h
  simp only [fB_eq] at h
  have r2 : In W (ρ * ρ) (Ball.mul W r r) := hr.mul hW hr
  have hA : In W (pA E ρ) (add e (rd (add (nml 6 r) (Ball.sub (Ball.mul W r r) (nat W 1))) 16)) := by
    have := hE.add (In.dvn (x := (6 * ρ + ρ ^ 2 - 1) / 16) (n := 16) (by norm_num) (a := add (nml 6 r) (Ball.sub (Ball.mul W r r) (nat W 1)))
      (by convert (hr.nml 6).add (r2.sub (in_nat W 1)) using 1; push_cast; ring))
    exact this
  have hD : In W (pD ρ) (rd (add (nml 3 r) (Ball.mul W r r)) 4) := In.dvn (by norm_num) (by convert (hr.nml 3).add r2 using 1; rw [pD]; push_cast; ring)
  have hH : In W (pH ρ) (rd (Ball.mul W r r) 4) := In.dvn (by norm_num) (by convert r2 using 1; rw [pH]; push_cast; ring)
  unfold quot at h
  obtain ⟨h1, h⟩ := cond_split h
  obtain ⟨h1, h2⟩ := and_split h1
  obtain ⟨h2, h3⟩ := and_split h2
  have n1 := le_one_of hW hA h1
  have n2 := le_one_of hW hD h2
  have n3 := le_one_of hW hH h3
  obtain ⟨⟨c1, c2, c3⟩, R0, R1, hR0, hR1, h⟩ := corner_ok hW n1 n2 n3 hM hA hD hH h
  obtain ⟨⟨c4, c5, -, c6⟩, L, h, hL⟩ := infty_ok hW n1 n2 n3 hM hA hD hH h
  simp only [fB_eq] at h
  obtain ⟨c7, b1, hb1, h⟩ := dv_ok hW (hR1.sub hR0) hA h
  have hok : Ok E ρ := ⟨n1, n2, n3, c7, c1, c2, c3, c4, c5, c6, hg⟩
  obtain ⟨-, b2, hb2, h⟩ := dv_ok hW ((hL _ (hok.lim.2 N).2.1).sub hR0) hA h
  exact ⟨hok, b1, b2, hb1, hb2, h⟩

end LevelCrossing.Loc
