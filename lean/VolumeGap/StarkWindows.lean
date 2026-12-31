/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.7 (shifted Stark windows) and Corollary 6.8
(ladders), with Appendix B.
-/
import VolumeGap.HeronStark
import VolumeGap.OperatorGrid
import VolumeGap.StarkWindowsFull
import VolumeGap.StarkWindowsLadder

namespace VolumeGap

open Matrix Finset Module.End

/-! ### FROZEN statements -/

/-- **Theorem 6.7 (shifted Stark windows).** For a vector `x` supported on the window `[a, b]`,
`0 ≤ a ≤ b ≤ N - 2`, the rows `[a + 1, b + 1]` of `(H - 1) x` have norm at least `c_* ‖x‖`,
`c_*² = (15 - √97)/6`. -/
theorem stark_window {N : ℕ} {m : ℝ} (hm : 0 ≤ m) {a b : ℕ} (hab : a ≤ b) (hb : b + 2 ≤ N)
    {x : Fin N → ℝ} (hx : ∀ i : Fin N, ((i : ℕ) < a ∨ b < i) → x i = 0) :
    (15 - √97) / 6 * (x ⬝ᵥ x) ≤
      ∑ i : Fin N, if a + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ b + 1 then ((stark N m *ᵥ x) i - x i) ^ 2 else 0 :=
  stark_window_aux hm hab hb hx

/-- **Theorem 6.7**, the equality at `N = 3`, `m = 0`, for the window `[0, 1]`. -/
theorem stark_window_sharp : ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ x 2 = 0 ∧
    ∑ i : Fin 3, (if 1 ≤ (i : ℕ) then ((stark 3 0 *ᵥ x) i - x i) ^ 2 else 0) =
      (15 - √97) / 6 * (x ⬝ᵥ x) :=
  stark_window_sharp_aux

/-- **Corollary 6.8 (ladders)** for `j₁ ≥ 1`: if one of the outer spins is `1/2`, then `q ≥ 4√2` if
`j₁` is an integer and `q ≥ 6.215` if `j₁ ≥ 3/2` is a half-integer. (`j₁ = 1/2` is Theorem 6.10.) -/
theorem ladder_gap {S : ℕ} (hS : 2 ≤ S) {a : Fin 4 → ℕ} (ha : ∀ i, 1 ≤ a i) (h1 : ∃ i, a i = 1) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (if Even S then 4 * √2 else 6.215) := by
  obtain ⟨i, hi⟩ := h1
  by_cases hE : Even S
  · -- the spin `1/2` goes into the first pair, with another half-integral spin if there is one
    rw [ite_eq_left hE]
    obtain ⟨π, hπ0, hπ⟩ : ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧
        (((a (π 0) + a (π 1)) % 2 = 0 ∧ (a (π 2) + a (π 3)) % 2 = 0) ∨
          (a (π 0) + a (π 1) + a (π 2) + a (π 3)) % 2 = 1) := by
      have hsum : ∀ π : Equiv.Perm (Fin 4),
          a (π 0) + a (π 1) + a (π 2) + a (π 3) = a 0 + a 1 + a 2 + a 3 := fun π => by
        rw [← Fin.sum_univ_four, ← Fin.sum_univ_four (f := fun j => a (π j))]
        exact Equiv.sum_comp π a
      by_cases hp : (a 0 + a 1 + a 2 + a 3) % 2 = 1
      · exact ⟨Equiv.swap 0 i, Equiv.swap_apply_left _ _, Or.inr (by rw [hsum]; exact hp)⟩
      · obtain ⟨k, hki, hk⟩ : ∃ k, i ≠ k ∧ a k % 2 = 1 := by
          by_contra hcon
          push Not at hcon
          have h0 := hcon 0
          have h1 := hcon 1
          have h2 := hcon 2
          have h3 := hcon 3
          fin_cases i <;> simp at hi h0 h1 h2 h3 <;> omega
        have hex : ∀ i k : Fin 4, i ≠ k → ∃ π : Equiv.Perm (Fin 4), π 0 = i ∧ π 1 = k := by decide
        obtain ⟨π, h0, h1⟩ := hex i k hki
        have := hsum π
        refine ⟨π, h0, Or.inl ?_⟩
        rw [h0, h1] at this ⊢
        omega
    have hmin : min (a (π 0)) (a (π 1)) = 1 := by rw [hπ0, hi]; exact min_eq_left (ha _)
    have hg := (closed_region (even_closed hE hπ) (Or.inr (Or.inl hmin))).1
    exact fun μ hμ h0 => (ladder_const_even hS hE).trans
      (gap_of_starkGrid zero_le_one hg μ ((gridMatrix_perm 2 S a π μ).2 hμ) h0)
  · rw [ite_eq_right hE]
    set π : Equiv.Perm (Fin 4) := Equiv.swap 0 i with hπ
    have hmin : min (a (π 0)) (a (π 1)) = 1 := by
      rw [hπ, Equiv.swap_apply_left, hi]; exact min_eq_left (ha _)
    have hg := ladder_stark (S := S) (a₄ := a (π 2)) (a₅ := a (π 3)) (by omega) hmin
    exact fun μ hμ h0 => (ladder_const_odd hS hE).trans
      (gap_of_starkGrid (Real.sqrt_nonneg _) hg μ ((gridMatrix_perm 2 S a π μ).2 hμ) h0)

end VolumeGap
