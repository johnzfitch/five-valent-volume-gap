/-
"The Other Conserved Quantity" (`conserved.tex`), Lemma "The quartic operator in the middle": the normalised operator `𝒬` on a function `φ(N) o(d)` is
`(N² φ'' + 2 N φ' + φ / 4) o + φ J_x² o` up to a small error (`act_near`).
-/
import ConservedQuantity.MiddleGrid

namespace ConservedQuantity.Middle

open VolumeGap Set

/-- Taylor's formula with a bound for the third derivative. -/
theorem taylor3 {φ φ₁ φ₂ φ₃ : ℝ → ℂ} {N B : ℝ} (h1 : ∀ x ∈ Icc (N - 1) (N + 1), HasDerivAt φ (φ₁ x) x) (h2 : ∀ x ∈ Icc (N - 1) (N + 1), HasDerivAt φ₁ (φ₂ x) x)
    (h3 : ∀ x ∈ Icc (N - 1) (N + 1), HasDerivAt φ₂ (φ₃ x) x) (hB : ∀ x ∈ Icc (N - 1) (N + 1), ‖φ₃ x‖ ≤ B) :
    ∀ x ∈ Icc (N - 1) (N + 1), ‖φ x - φ N - (x - N : ℝ) * φ₁ N - (x - N : ℝ) ^ 2 / 2 * φ₂ N‖ ≤ B := by
  have hN : N ∈ Icc (N - 1) (N + 1) := ⟨by linarith, by linarith⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB N hN)
  have hd : ∀ x ∈ Icc (N - 1) (N + 1), |x - N| ≤ 1 := fun x hx => by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have key : ∀ {f f' : ℝ → ℂ}, f N = 0 → (∀ x ∈ Icc (N - 1) (N + 1), HasDerivAt f (f' x) x) → (∀ x ∈ Icc (N - 1) (N + 1), ‖f' x‖ ≤ B) →
      ∀ x ∈ Icc (N - 1) (N + 1), ‖f x‖ ≤ B := fun {f f'} h0 hf hb x hx => by
    have := (convex_Icc (N - 1) (N + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun y hy => (hf y hy).hasDerivWithinAt) hb hN hx
    rw [h0, sub_zero, Real.norm_eq_abs] at this
    exact this.trans (mul_le_of_le_one_right hB0 (hd x hx))
  have hx1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((x - N : ℝ) : ℂ)) 1 x := fun x => by simpa using ((hasDerivAt_id x).sub_const N).ofReal_comp
  have hx2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((x - N : ℝ) : ℂ) ^ 2 / 2) ((x - N : ℝ) : ℂ) x := fun x => by
    refine (((hx1 x).fun_pow 2).div_const 2).congr_deriv ?_; push_cast; ring
  have s2 := key (f := fun x => φ₂ x - φ₂ N) (f' := φ₃) (sub_self _) (fun x hx => (h3 x hx).sub_const _) hB
  have s1 := key (f := fun x => φ₁ x - φ₁ N - (x - N : ℝ) * φ₂ N) (f' := fun x => φ₂ x - φ₂ N) (by simp)
    (fun x hx => (((h2 x hx).sub_const _).sub ((hx1 x).mul_const _)).congr_deriv (by ring)) s2
  exact key (f := fun x => φ x - φ N - (x - N : ℝ) * φ₁ N - (x - N : ℝ) ^ 2 / 2 * φ₂ N) (f' := fun x => φ₁ x - φ₁ N - (x - N : ℝ) * φ₂ N) (by simp)
    (fun x hx => ((((h1 x hx).sub_const _).sub ((hx1 x).mul_const _)).sub ((hx2 x).mul_const _)).congr_deriv (by ring)) s1

/-- `G(d) = C_J - d (d - 1)`. -/
noncomputable def gG (S : ℕ) (d : ℝ) : ℝ := casR S - d * (d - 1)

/-- The link of `J_x²` below the weight `D / 2`, times four. -/
noncomputable def jl (S : ℕ) (D : ℤ) : ℝ := √(gG S (D / 2) * gG S (D / 2 - 1))

/-- `J_x²` on functions of the doubled weight `D = 2d`. -/
noncomputable def jx2 (S : ℕ) (o : ℤ → ℂ) (D : ℤ) : ℂ :=
  ((casR S - (D / 2 : ℝ) ^ 2) / 2 : ℝ) * o D + 1 / 4 * (jl S D * o (D - 4)) + 1 / 4 * (jl S (D + 4) * o (D + 4))

theorem gG_eq (S : ℕ) (d : ℝ) : gG S d = (S / 2 + d) * (S / 2 - d + 1) := by unfold gG casR; ring

/-- The coefficients vanish when a neighbour is missing. -/
theorem jl_zero {S : ℕ} {D : ℤ} (h1 : -(S : ℤ) ≤ D) (h2 : D - 4 < -(S : ℤ)) (h3 : (D - S) % 2 = 0) : jl S D = 0 := by
  unfold jl
  rcases (by omega : D = -(S : ℤ) ∨ D = -(S : ℤ) + 2) with rfl | rfl
  · rw [show gG S (((-(S : ℤ) : ℤ) : ℝ) / 2) = 0 by rw [gG_eq]; push_cast; ring]; simp
  · rw [show gG S (((-(S : ℤ) + 2 : ℤ) : ℝ) / 2 - 1) = 0 by rw [gG_eq]; push_cast; ring]; simp

theorem jl_zero' {S : ℕ} {D : ℤ} (h1 : D ≤ S) (h2 : S < D + 4) (h3 : (D - S) % 2 = 0) : jl S (D + 4) = 0 := by
  unfold jl
  rcases (by omega : D = (S : ℤ) ∨ D = (S : ℤ) - 2) with rfl | rfl
  · rw [show gG S ((((S : ℤ) + 4 : ℤ) : ℝ) / 2 - 1) = 0 by rw [gG_eq]; push_cast; ring]; simp
  · rw [show gG S ((((S : ℤ) - 2 + 4 : ℤ) : ℝ) / 2) = 0 by rw [gG_eq]; push_cast; ring]; simp

/-- A bound for the coefficients. -/
theorem jl_le {S : ℕ} {D : ℤ} (h : |(D : ℝ) / 2| ≤ S / 2 + 2) : jl S D ≤ (S + 4) ^ 2 := by
  have h1 := abs_le.1 h
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  unfold jl
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have b : ∀ d : ℝ, |d| ≤ S / 2 + 3 → |gG S d| ≤ (S + 4) ^ 2 := fun d hd => by
    have := abs_le.1 hd
    rw [gG_eq, abs_mul]
    have a1 : |(S : ℝ) / 2 + d| ≤ S + 4 := by rw [abs_le]; constructor <;> linarith
    have a2 : |(S : ℝ) / 2 - d + 1| ≤ S + 4 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ ((S : ℝ) + 4) * (S + 4) := by gcongr
      _ = _ := by ring
  have b1 := b (D / 2) (by linarith)
  have b2 := b (D / 2 - 1) (by rw [abs_le]; constructor <;> linarith)
  calc _ ≤ |gG S (D / 2)| * |gG S (D / 2 - 1)| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (S + 4) ^ 2 * (S + 4) ^ 2 := by gcongr
    _ = _ := by ring

end ConservedQuantity.Middle
