/-
"The Other Conserved Quantity" (`conserved.tex`), the normalisation (9): up to `O(1 / A)` the constant of `𝒬` does not depend on the order of the outer spins
(`shift_near`), and `𝒬` in the basis of Proposition 4.1 is the operator `act` of the files `Middle*.lean`.
-/
import ConservedQuantity.Order
import ConservedQuantity.MiddleFlat
import ConservedQuantity.ReadDefs

namespace ConservedQuantity

open Matrix Finset VolumeGap

/-- The constant of `𝒬`. -/
noncomputable def shiftQ (a : Fin 5 → ℕ) : ℝ :=
  -(8 / scaleA a ^ 2) * ((casR (a 1) + casR (a 2)) * (casR (a 3) + casR (a 4)) / 4) + (casR (a 0) + (((a 1 : ℝ) - a 2) / 2) ^ 2 + (((a 3 : ℝ) - a 4) / 2) ^ 2 - 1)

/-- The symmetric part of the constant. -/
noncomputable def shiftS (a : Fin 5 → ℕ) : ℝ :=
  -(scaleA a ^ 2 / 2) + casR (a 0) + (((a 1 : ℝ) / 2 + 1 / 2 - scaleA a / 2) ^ 2 + ((a 2 : ℝ) / 2 + 1 / 2 - scaleA a / 2) ^ 2 + ((a 3 : ℝ) / 2 + 1 / 2 - scaleA a / 2) ^ 2 +
    ((a 4 : ℝ) / 2 + 1 / 2 - scaleA a / 2) ^ 2)

theorem one_le_scaleA (a : Fin 5 → ℕ) : 1 ≤ scaleA a := by
  unfold scaleA
  have : (0 : ℝ) ≤ (a 1 : ℝ) + a 2 + a 3 + a 4 := by positivity
  linarith

/-- The two constants differ by `-(2 A s (P' - P) + (P - 2) (P' - 2)) / (8 A²)`. -/
theorem shift_eq {A c x y z w : ℝ} (hA : A ≠ 0) (h : x + y + z + w = 0) :
    -(8 / A ^ 2) * ((((A + x) ^ 2 - 1) / 4 + ((A + y) ^ 2 - 1) / 4) * (((A + z) ^ 2 - 1) / 4 + ((A + w) ^ 2 - 1) / 4) / 4) + (c + ((x - y) / 2) ^ 2 + ((z - w) / 2) ^ 2 - 1) -
      (-(A ^ 2 / 2) + c + ((x / 2) ^ 2 + (y / 2) ^ 2 + (z / 2) ^ 2 + (w / 2) ^ 2)) =
      -((2 * A * (x + y) * ((z ^ 2 + w ^ 2) - (x ^ 2 + y ^ 2)) + (x ^ 2 + y ^ 2 - 2) * (z ^ 2 + w ^ 2 - 2)) / (8 * A ^ 2)) := by
  obtain rfl : w = -(x + y + z) := by linarith
  field_simp
  ring

/-- The size of the difference. -/
theorem shift_size {A E x y z w : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E) (bx : |x| ≤ 2 * E) (bY : |y| ≤ 2 * E) (bz : |z| ≤ 2 * E) (bw : |w| ≤ 2 * E) :
    |2 * A * (x + y) * ((z ^ 2 + w ^ 2) - (x ^ 2 + y ^ 2)) + (x ^ 2 + y ^ 2 - 2) * (z ^ 2 + w ^ 2 - 2)| ≤ A * (64 * E ^ 3 + (8 * E ^ 2 + 2) ^ 2) := by
  have sq' : ∀ t : ℝ, |t| ≤ 2 * E → t ^ 2 ≤ 4 * E ^ 2 := fun t ht => by
    rw [← sq_abs]
    calc |t| ^ 2 ≤ (2 * E) ^ 2 := by gcongr
      _ = _ := by ring
  have sx := sq' x bx; have sy := sq' y bY; have sz := sq' z bz; have sw := sq' w bw
  have px := sq_nonneg x; have py := sq_nonneg y; have pz := sq_nonneg z; have pw := sq_nonneg w; have pE := sq_nonneg E
  have b1 : |x + y| ≤ 4 * E := (abs_add_le _ _).trans (by linarith)
  have b2 : |(z ^ 2 + w ^ 2) - (x ^ 2 + y ^ 2)| ≤ 8 * E ^ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have b3 : |x ^ 2 + y ^ 2 - 2| ≤ 8 * E ^ 2 + 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have b4 : |z ^ 2 + w ^ 2 - 2| ≤ 8 * E ^ 2 + 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have b5 : |(x + y) * ((z ^ 2 + w ^ 2) - (x ^ 2 + y ^ 2))| ≤ 32 * E ^ 3 := by
    rw [abs_mul]
    calc _ ≤ 4 * E * (8 * E ^ 2) := by gcongr
      _ = _ := by ring
  have b6 : |(x ^ 2 + y ^ 2 - 2) * (z ^ 2 + w ^ 2 - 2)| ≤ (8 * E ^ 2 + 2) ^ 2 := by rw [abs_mul, sq (8 * E ^ 2 + 2)]; gcongr
  refine (abs_add_le _ _).trans ?_
  rw [show 2 * A * (x + y) * ((z ^ 2 + w ^ 2) - (x ^ 2 + y ^ 2)) = 2 * A * ((x + y) * ((z ^ 2 + w ^ 2) - (x ^ 2 + y ^ 2))) by ring, abs_mul, abs_of_pos (by positivity : 0 < 2 * A)]
  have g1 := mul_le_mul_of_nonneg_left b5 (by positivity : 0 ≤ 2 * A)
  have g2 : (8 * E ^ 2 + 2) ^ 2 ≤ A * (8 * E ^ 2 + 2) ^ 2 := le_mul_of_one_le_left (by positivity) hA
  linarith

theorem shift_real {A E c x y z w : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ E) (h0 : x + y + z + w = 0) (h2 : |x - y| ≤ E) (h3 : |x - z| ≤ E) (h4 : |x - w| ≤ E) :
    |-(8 / A ^ 2) * ((((A + x) ^ 2 - 1) / 4 + ((A + y) ^ 2 - 1) / 4) * (((A + z) ^ 2 - 1) / 4 + ((A + w) ^ 2 - 1) / 4) / 4) + (c + ((x - y) / 2) ^ 2 + ((z - w) / 2) ^ 2 - 1) -
      (-(A ^ 2 / 2) + c + ((x / 2) ^ 2 + (y / 2) ^ 2 + (z / 2) ^ 2 + (w / 2) ^ 2))| ≤ (64 * E ^ 3 + (8 * E ^ 2 + 2) ^ 2) / A := by
  have hA0 : 0 < A := by linarith
  rw [abs_le] at h2 h3 h4
  have b := shift_size (x := x) (y := y) (z := z) (w := w) hA hE (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩)
  have hK : 0 ≤ 64 * E ^ 3 + (8 * E ^ 2 + 2) ^ 2 := by positivity
  rw [shift_eq hA0.ne' h0, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * A ^ 2), div_le_div_iff₀ (by positivity) hA0]
  have b' := mul_le_mul_of_nonneg_right b hA0.le
  have := mul_nonneg hK (sq_nonneg A)
  linarith

theorem shiftQ_eq (a : Fin 5 → ℕ) {A x y z w : ℝ} (hA : scaleA a = A) (e1 : (a 1 : ℝ) = A + x - 1) (e2 : (a 2 : ℝ) = A + y - 1) (e3 : (a 3 : ℝ) = A + z - 1)
    (e4 : (a 4 : ℝ) = A + w - 1) : shiftQ a = -(8 / A ^ 2) * ((((A + x) ^ 2 - 1) / 4 + ((A + y) ^ 2 - 1) / 4) * (((A + z) ^ 2 - 1) / 4 + ((A + w) ^ 2 - 1) / 4) / 4) +
      (casR (a 0) + ((x - y) / 2) ^ 2 + ((z - w) / 2) ^ 2 - 1) := by
  have c : ∀ n : ℕ, casR n = (((n : ℝ) + 1) ^ 2 - 1) / 4 := fun n => by unfold casR; ring
  unfold shiftQ
  rw [hA, c (a 1), c (a 2), c (a 3), c (a 4), e1, e2, e3, e4]
  ring

theorem shiftS_eq (a : Fin 5 → ℕ) {A x y z w : ℝ} (hA : scaleA a = A) (e1 : (a 1 : ℝ) = A + x - 1) (e2 : (a 2 : ℝ) = A + y - 1) (e3 : (a 3 : ℝ) = A + z - 1)
    (e4 : (a 4 : ℝ) = A + w - 1) : shiftS a = -(A ^ 2 / 2) + casR (a 0) + ((x / 2) ^ 2 + (y / 2) ^ 2 + (z / 2) ^ 2 + (w / 2) ^ 2) := by
  unfold shiftS
  rw [hA, e1, e2, e3, e4]
  ring

theorem shift_near (E : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : Fin 5 → ℕ, |(a 1 : ℝ) - a 2| ≤ E → |(a 1 : ℝ) - a 3| ≤ E → |(a 1 : ℝ) - a 4| ≤ E → |shiftQ a - shiftS a| ≤ C / scaleA a := by
  rcases lt_or_ge E 0 with hE | hE
  · exact ⟨0, le_rfl, fun a h => absurd ((abs_nonneg _).trans h) (not_le.2 hE)⟩
  refine ⟨64 * E ^ 3 + (8 * E ^ 2 + 2) ^ 2, by positivity, fun a h2 h3 h4 => ?_⟩
  have hsum : (a 1 : ℝ) + a 2 + a 3 + a 4 = 4 * (scaleA a - 1) := by unfold scaleA; ring
  have e : ∀ t A : ℝ, t = A + (t + 1 - A) - 1 := fun t A => by ring
  rw [shiftQ_eq a rfl (e _ _) (e _ _) (e _ _) (e _ _), shiftS_eq a rfl (e _ _) (e _ _) (e _ _) (e _ _)]
  refine shift_real (one_le_scaleA a) hE (by linarith) ?_ ?_ ?_
  · convert h2 using 2; ring
  · convert h3 using 2; ring
  · convert h4 using 2; ring

/-- The symmetric part does not depend on the order. -/
theorem shiftS_perm (a : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 4)) : shiftS (a ∘ extPerm σ) = shiftS a ∧ scaleA (a ∘ extPerm σ) = scaleA a := by
  have h : ∀ f : ℕ → ℝ, f ((a ∘ extPerm σ) 1) + f ((a ∘ extPerm σ) 2) + f ((a ∘ extPerm σ) 3) + f ((a ∘ extPerm σ) 4) = f (a 1) + f (a 2) + f (a 3) + f (a 4) := fun f => by
    have e1 : ∑ i : Fin 4, f ((a ∘ extPerm σ) i.succ) = ∑ i : Fin 4, f (a i.succ) := by
      simp only [Function.comp_apply, extPerm_succ]
      exact Equiv.sum_comp σ fun i => f (a i.succ)
    simp only [Fin.sum_univ_four] at e1
    exact e1
  have e0 : (a ∘ extPerm σ) 0 = a 0 := by rw [Function.comp_apply, extPerm_zero]
  have hA : scaleA (a ∘ extPerm σ) = scaleA a := by unfold scaleA; rw [h fun n => (n : ℝ)]
  refine ⟨?_, hA⟩
  unfold shiftS
  rw [hA, e0]
  exact congrArg _ (h fun n => ((n : ℝ) / 2 + 1 / 2 - scaleA a / 2) ^ 2)

theorem calQ_eq (a : Fin 5 → ℕ) : calQ a = ((8 / scaleA a ^ 2 : ℝ) : ℂ) • opQ a + ((shiftQ a : ℝ) : ℂ) • (1 : Op a) := by
  unfold calQ shiftQ; push_cast; module

end ConservedQuantity
