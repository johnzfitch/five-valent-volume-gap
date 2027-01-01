/-
The forward half of "Completeness of Separation", the test: products of solutions for two different parameters are independent on a line.
-/
import Mathlib

namespace Separation.Line

open Set Filter Topology

/-- A pair of solutions of `u'' = (q + e) u` on an interval, with their derivatives. -/
structure Two (I : Set ℝ) (q : ℝ → ℂ) (e : ℂ) (u u' : Fin 2 → ℝ → ℂ) : Prop where
  d : ∀ a, ∀ s ∈ I, HasDerivAt (u a) (u' a s) s
  d' : ∀ a, ∀ s ∈ I, HasDerivAt (u' a) ((q s + e) * u a s) s
  wr : ∀ s ∈ I, u 0 s * u' 1 s - u' 0 s * u 1 s ≠ 0

/-- The bilinear sum. -/
noncomputable def bs (N : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℝ → ℂ) (s : ℝ) : ℂ := u 0 s * (N 0 0 * v 0 s + N 0 1 * v 1 s) + u 1 s * (N 1 0 * v 0 s + N 1 1 * v 1 s)

variable {I : Set ℝ} {q : ℝ → ℂ} {e₁ e₂ : ℂ} {u u' v v' : Fin 2 → ℝ → ℂ} {N : Matrix (Fin 2) (Fin 2) ℂ}

lemma bs_deriv {x y : Fin 2 → ℂ} {s : ℝ} (hu : ∀ a, HasDerivAt (u a) (x a) s) (hv : ∀ a, HasDerivAt (v a) (y a) s) :
    HasDerivAt (bs N u v) (bs N (fun a _ => x a) v s + bs N u (fun a _ => y a) s) s := by
  have h := ((hu 0).fun_mul (((hv 0).const_mul (N 0 0)).fun_add ((hv 1).const_mul (N 0 1)))).fun_add
    ((hu 1).fun_mul (((hv 0).const_mul (N 1 0)).fun_add ((hv 1).const_mul (N 1 1))))
  exact h.congr_deriv (by unfold bs; ring)

/-- The four sums at a point determine the matrix. -/
lemma zero_of_four (hu : Two I q e₁ u u') (hv : Two I q e₂ v v') {s : ℝ} (hs : s ∈ I) (h1 : bs N u v s = 0) (h2 : bs N u' v s = 0) (h3 : bs N u v' s = 0) (h4 : bs N u' v' s = 0) :
    N = 0 := by
  have W := hu.wr s hs
  have W' := hv.wr s hs
  unfold bs at h1 h2 h3 h4
  have k1 : ∀ x y : ℂ, u 0 s * x + u 1 s * y = 0 → u' 0 s * x + u' 1 s * y = 0 → x = 0 ∧ y = 0 := fun x y a b =>
    ⟨(mul_eq_zero.1 (show (u 0 s * u' 1 s - u' 0 s * u 1 s) * x = 0 by linear_combination u' 1 s * a - u 1 s * b)).resolve_left W,
      (mul_eq_zero.1 (show (u 0 s * u' 1 s - u' 0 s * u 1 s) * y = 0 by linear_combination -u' 0 s * a + u 0 s * b)).resolve_left W⟩
  have k2 : ∀ x y : ℂ, x * v 0 s + y * v 1 s = 0 → x * v' 0 s + y * v' 1 s = 0 → x = 0 ∧ y = 0 := fun x y a b =>
    ⟨(mul_eq_zero.1 (show (v 0 s * v' 1 s - v' 0 s * v 1 s) * x = 0 by linear_combination v' 1 s * a - v 1 s * b)).resolve_left W',
      (mul_eq_zero.1 (show (v 0 s * v' 1 s - v' 0 s * v 1 s) * y = 0 by linear_combination -v' 0 s * a + v 0 s * b)).resolve_left W'⟩
  obtain ⟨a1, a2⟩ := k1 _ _ h1 h2
  obtain ⟨b1, b2⟩ := k1 _ _ h3 h4
  obtain ⟨c1, c2⟩ := k2 _ _ a1 b1
  obtain ⟨c3, c4⟩ := k2 _ _ a2 b2
  ext i j
  fin_cases i <;> fin_cases j
  exacts [c1, c2, c3, c4]

/-- What a constant sum gives. -/
lemma const_sum (hI : IsOpen I) (hu : Two I q e₁ u u') (hv : Two I q e₂ v v') {κ : ℂ} (h : ∀ s ∈ I, bs N u v s = κ) :
    (∀ s ∈ I, bs N u v' s = -bs N u' v s) ∧ (∀ s ∈ I, bs N u' v' s = -(q s + (e₁ + e₂) / 2) * κ) ∧
      (∀ s ∈ I, HasDerivAt (bs N u' v') ((e₂ - e₁) * bs N u' v s) s) ∧ ∀ s ∈ I, HasDerivAt (bs N u' v) ((e₁ - e₂) / 2 * κ) s := by
  have hP : ∀ s ∈ I, HasDerivAt (bs N u v) (bs N u' v s + bs N u v' s) s := fun s hs =>
    (bs_deriv (x := fun a => u' a s) (y := fun a => v' a s) (fun a => hu.d a s hs) fun a => hv.d a s hs).congr_deriv (by unfold bs; rfl)
  -- algebra of the sums
  have r1 : ∀ (c : ℂ) (w : Fin 2 → ℝ → ℂ) s, bs N (fun a _ => c * u a s) w s = c * bs N u w s := fun c w s => by unfold bs; ring
  have r2 : ∀ (c : ℂ) (w : Fin 2 → ℝ → ℂ) s, bs N w (fun a _ => c * v a s) s = c * bs N w v s := fun c w s => by unfold bs; ring
  have h1 : ∀ s ∈ I, HasDerivAt (bs N u' v) ((q s + e₁) * bs N u v s + bs N u' v' s) s := fun s hs =>
    (bs_deriv (fun a => hu.d' a s hs) fun a => hv.d a s hs).congr_deriv (by unfold bs; ring)
  have h2 : ∀ s ∈ I, HasDerivAt (bs N u v') (bs N u' v' s + (q s + e₂) * bs N u v s) s := fun s hs =>
    (bs_deriv (fun a => hu.d a s hs) fun a => hv.d' a s hs).congr_deriv (by unfold bs; ring)
  have h3 : ∀ s ∈ I, HasDerivAt (bs N u' v') ((q s + e₁) * bs N u v' s + (q s + e₂) * bs N u' v s) s := fun s hs =>
    (bs_deriv (fun a => hu.d' a s hs) fun a => hv.d' a s hs).congr_deriv (by rw [r1, r2])
  have k1 : ∀ s ∈ I, bs N u' v s + bs N u v' s = 0 := fun s hs =>
    (hP s hs).unique ((hasDerivAt_const s κ).congr_of_eventuallyEq (by filter_upwards [hI.mem_nhds hs] with x hx using h x hx))
  have k2 : ∀ s ∈ I, bs N u' v' s = -(q s + (e₁ + e₂) / 2) * κ := fun s hs => by
    have := ((h1 s hs).fun_add (h2 s hs)).unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq (by filter_upwards [hI.mem_nhds hs] with x hx using k1 x hx))
    rw [h s hs] at this
    linear_combination this / 2
  refine ⟨fun s hs => by linear_combination k1 s hs, k2, fun s hs => (h3 s hs).congr_deriv ?_, fun s hs => (h1 s hs).congr_deriv ?_⟩
  · linear_combination (q s + e₁) * k1 s hs
  · rw [h s hs, k2 s hs]; ring

/-- **Independence on a line.** -/
theorem zero_of_line (hI : IsOpen I) (hu : Two I q e₁ u u') (hv : Two I q e₂ v v') (he : e₁ ≠ e₂) (hne : I.Nonempty) (h : ∀ s ∈ I, bs N u v s = 0) : N = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := const_sum hI hu hv h
  obtain ⟨s, hs⟩ := hne
  have k0 : ∀ s ∈ I, bs N u' v' s = 0 := fun s hs => by rw [h2 s hs, mul_zero]
  have k1 := (h3 s hs).unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq (by filter_upwards [hI.mem_nhds hs] with x hx using k0 x hx))
  have k2 := (mul_eq_zero.1 k1).resolve_left (sub_ne_zero.2 he.symm)
  exact zero_of_four hu hv hs (h s hs) k2 (by rw [h1 s hs, k2, neg_zero]) (k0 s hs)

/-- If a sum is a nonzero constant, the coefficient is quadratic. -/
theorem quadratic (hI : IsOpen I) (hc : IsPreconnected I) (hu : Two I q e₁ u u') (hv : Two I q e₂ v v') (hne : I.Nonempty) {κ : ℂ} (hκ : κ ≠ 0) (h : ∀ s ∈ I, bs N u v s = κ) :
    ∃ A B : ℂ, ∀ s ∈ I, q s = A + B * s + (e₁ - e₂) ^ 2 / 4 * (s : ℂ) ^ 2 := by
  obtain ⟨-, h2, h3, h4⟩ := const_sum hI hu hv h
  obtain ⟨s₀, hs₀⟩ := hne
  have cst : ∀ g : ℝ → ℂ, (∀ s ∈ I, HasDerivAt g 0 s) → ∀ s ∈ I, g s = g s₀ := fun g hg s hs =>
    hI.is_const_of_deriv_eq_zero hc (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hg x hx).deriv) hs hs₀
  have hx : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)) 1 s := fun s => Complex.ofRealCLM.hasDerivAt
  have c1 := cst (fun s => bs N u' v s - (e₁ - e₂) / 2 * κ * s) fun s hs => ((h4 s hs).fun_sub ((hx s).const_mul _)).congr_deriv (by ring)
  obtain ⟨β, hβ⟩ : ∃ β, β = bs N u' v s₀ - (e₁ - e₂) / 2 * κ * s₀ := ⟨_, rfl⟩
  rw [← hβ] at c1
  have c2 := cst (fun s => bs N u' v' s - (e₂ - e₁) * (β * s + (e₁ - e₂) / 4 * κ * (s : ℂ) ^ 2)) fun s hs =>
    ((h3 s hs).fun_sub ((((hx s).const_mul β).fun_add (((hx s).fun_pow 2).const_mul _)).const_mul _)).congr_deriv (by
      have := c1 s hs
      push_cast
      linear_combination (e₂ - e₁) * this)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = bs N u' v' s₀ - (e₂ - e₁) * (β * s₀ + (e₁ - e₂) / 4 * κ * (s₀ : ℂ) ^ 2) := ⟨_, rfl⟩
  rw [← hγ] at c2
  refine ⟨-γ / κ - (e₁ + e₂) / 2, -(e₂ - e₁) * β / κ, fun s hs => ?_⟩
  have a1 := c2 s hs
  rw [h2 s hs] at a1
  field_simp
  linear_combination (-8 : ℂ) * a1

end Separation.Line
