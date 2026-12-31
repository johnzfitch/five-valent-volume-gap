/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): a preimage on
the sources with the weighted norm (7.4), from the inverse on the rectangle, the lift of the first row and
the free first row.
-/
import LowerDegrees.SpinTwo
import LowerDegrees.SpinGrid
import LowerDegrees.SpinInverse

namespace LowerDegrees

open Matrix Finset Module.End UniformGap ThreeSpin SharpSlope UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-- The first chain in the form of `spin_entries`. -/
theorem spin_first {b m : ℕ} (hm : 1 ≤ m) {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b m (nd b k)) :
    SpinEnd b ξ (fun k => ξ k 0) (rayW b m) (1 / c) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have lp : ∀ j, 1 ≤ j → j ≤ b → 0 < starkSq ((m : ℝ) + (b + 1 : ℕ)) m (m + j) := fun j h1 h2 =>
    starkSq_pos (by linarith) h1 (by omega)
  refine (spin_entries (η := ξ) (f := fun k => ξ k 0) (y := starkLink (b + 1) m)
    (s := starkS ((m : ℝ) + (b + 1 : ℕ)) m) (eig_orth hξ) (eig_col_orth hξ)
    (fun j h1 h2 => Real.sqrt_pos.2 (lp j h1 h2))
    (by unfold starkS; push_cast; rw [add_zero]; exact starkSq_self _ _)
    (fun j h1 h2 => (Real.sq_sqrt (lp j h1 h2).le).symm) (fun k i => stark_entry hξ k i)
    (evenW_rayW b m) (by positivity) fun k => ?_).1
  rw [rayW_cast, spin_nd, (h0 k).2]
  field_simp

/-- **A preimage on the sources.** -/
theorem spin_preimage {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 < K ∧ ∀ S a b d : ℕ, 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → (S % 2 = 0 ∨ a + b + (b + 2 * m) ≤ S + d) → (d - a) % 2 = S % 2 →
    ∀ ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, spinOn S m (d - a) ψ₀ →
    ∃ φ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, spinOn S m (d - a) φ ∧
      genZ (starkLink (a + 1) (((d - a : ℕ) : ℝ) / 2)) b m a φ =
        genZ (starkLink (a + 1) (((d - a : ℕ) : ℝ) / 2)) b m a ψ₀ ∧
      ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), φ i j ^ 2 / √√(spinW m (((d - a : ℕ) : ℝ) / 2) i j) ≤
        K / √(b + 1) * ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), √√(spinW m (((d - a : ℕ) : ℝ) / 2) i j) *
          genZ (starkLink (a + 1) (((d - a : ℕ) : ℝ) / 2)) b m a ψ₀ i j ^ 2 := by
  obtain ⟨K, hK, hW⟩ := spin_weights hm
  have hCs : 0 ≤ spinC m := by unfold spinC; positivity
  refine ⟨8 + 4 * (2 * K) * (1 + spinC m), by positivity, fun S a b d ha hab hpar hd hcase hp ψ₀ h₀ => ?_⟩
  obtain ⟨w₁, w₂⟩ := hW a b d ha hab hpar hd _ rfl
  set nq : ℚ := ((d : ℚ) - a) / 2 with hnq
  set n : ℝ := ((d - a : ℕ) : ℝ) / 2 with hn
  have nn : (nq : ℝ) = n := by rw [hnq, hn, Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : a + 2 ≤ b)
  have hdR : (b : ℝ) + 2 * m ≤ d := by exact_mod_cast hd
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have n2 : 2 * n = d - a := by rw [hn, Nat.cast_sub (by omega)]; ring
  have n1 : 2 ≤ n := by linarith
  have nq1 : (1 : ℚ) ≤ nq := by exact_mod_cast (by rw [nn]; linarith : (1 : ℝ) ≤ (nq : ℝ))
  obtain ⟨ξ, hξ, c, hc, hξ0⟩ := inv_ray_basis b m
  obtain ⟨χ, hχ, ⟨C, hC, f0⟩, C', hC', g0⟩ := fin_basis a (n := n) (by linarith)
  have hmod : a % 2 = b % 2 := by omega
  have D : SpinData a b m n ξ χ := ⟨hab, hmod, hm, by linarith, hξ, fun k => (hξ0 k).1, hχ, ⟨C, hC, f0⟩, by
    unfold spinDy; nlinarith⟩
  have hx := spin_first hm hξ hc hξ0
  obtain ⟨⟨C₁, e₁⟩, ⟨C₂, e₂⟩, -, -⟩ := spin_ends (a := a) (n := nq) nq1 (by rw [nn]; exact hχ) hC hC'
    (by rw [nn]; exact f0) (by rw [nn]; exact g0)
  have hc3 : spinCase S a b m (d - a) := by
    rcases hcase with h | h
    · exact Or.inl ⟨(b - a) / 2, (d - b - 2 * m) / 2, by omega, by omega⟩
    · exact Or.inr (by omega)
  -- the exterior parts of the first row
  set Lo : Set (Fin (a + 1)) := {j | spinOdd S m (d - a) 0 j ∧ (d - a) + 2 * (j : ℕ) + 2 * m < S} with hLo
  set Hi : Set (Fin (a + 1)) := {j | spinOdd S m (d - a) 0 j ∧ S + 2 * m < (d - a) + 2 * (j : ℕ)} with hHi
  obtain ⟨p, hp2⟩ : ∃ p : ℕ, ∀ j : ℕ, spinOdd S m (d - a) 0 j → j % 2 = p % 2 := by
    by_cases h : ∃ p, spinOdd S m (d - a) 0 p
    · obtain ⟨p, hp⟩ := h
      exact ⟨p, fun j hj => by unfold spinOdd at hp hj; omega⟩
    · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ h⟩
  obtain ⟨ψ, h1, h2', h3⟩ := D.inverse (S := {q | spinSrc S m (d - a) q.1 q.2})
    (V := spinRows hab ξ χ (Lo ∪ Hi)) (L := 2 * K) (by positivity) (fun v hv => by
      obtain ⟨e, t1, t2, t3⟩ := spin_lift hab hmod hχ hx e₁ e₂ w₁ w₂ (Lo := Lo) (Hi := Hi) (p := p)
        (fun j hj => hp2 j hj.1) (fun j hj => hp2 j hj.1) (fun j hj j' hj' => by
          have := hj.2; have := hj'.2; omega)
        (S := {q | spinSrc S m (d - a) q.1 q.2})
        (fun i j r hr h1 _ hs => by
          have h4 := hr.2
          have h5 : spinSrc S m (d - a) i j := hs
          unfold spinSrc spinIn at h5
          omega)
        (fun i j r hr h1 _ hs => by
          have h4 := hr.2
          have h5 : spinSrc S m (d - a) i j := hs
          unfold spinSrc spinIn at h5
          omega) hv
      refine ⟨e, t1, fun l => ?_, t3⟩
      rw [← t2 l]
      unfold invHat
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, transpose_apply, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring) ψ₀ (fun i j hs => h₀ i j hs)
  obtain ⟨φ, k1, k2, k3⟩ := spin_solution hn hc3 hp h₀ h1 fun j ho hs => h2' j (by
    refine Submodule.subset_span ⟨j, ?_, rfl⟩
    by_contra hcon
    refine hs ⟨?_, ho⟩
    have q1 : ¬((d - a) + 2 * (j : ℕ) + 2 * m < S) := fun h => hcon (Or.inl ⟨ho, h⟩)
    have q2 : ¬(S + 2 * m < (d - a) + 2 * (j : ℕ)) := fun h => hcon (Or.inr ⟨ho, h⟩)
    unfold spinIn
    omega)
  refine ⟨φ, k1, k2, le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) h3⟩
  exact div_le_div_of_nonneg_right (k3 i j) (Real.sqrt_nonneg _)

end LowerDegrees
