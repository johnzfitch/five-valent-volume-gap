/-
"Two Reflections at Fixed Common Spin", Lemma 4.1 (the high end, "the cap"): the definitions. The statement is in `Right.lean`.

Near the high end `y = i / a = 1 / cosh t` is a continuous variable and the operator is `B = -C ∂_t + U (k - h / cosh t) / sinh t` on functions of
`t > 0` with values in the sources `l`, `2 l + 1 ≤ S`; the outputs are `l`, `2 l ≤ S`. The mass is `tanh t dt` on both sides.
-/
import TwoReflections.LeftDefs

namespace TwoReflections.Right

open Complex Matrix Set

abbrev Src (S : ℕ) : Type := Fin ((S + 1) / 2)
abbrev Out (S : ℕ) : Type := Fin (S / 2 + 1)

/-- The bidiagonal matrix `C`: twice a component of the common spin. -/
noncomputable def capC (S : ℕ) : Matrix (Out S) (Src S) ℝ := fun j l =>
  if j.1 = l.1 then √((2 * l + 1) * (S - 2 * l)) else if j.1 = l.1 + 1 then -√((2 * l + 2) * (S - 2 * l - 1)) else 0

/-- The potential matrix `U (k - h / cosh t) / sinh t`, `U = |C|`, `h_l = 2 l + 1 - S / 2`, `k = lam / 2`. -/
noncomputable def capPot (S : ℕ) (lam : ℤ) (t : ℝ) : Matrix (Out S) (Src S) ℝ := fun j l =>
  |capC S j l| * ((lam / 2 - (2 * l + 1 - S / 2) / Real.cosh t) / Real.sinh t)

/-- `F` solves `B* B F = σ² F` on `(0, ∞)` with the output `G = B F`, and has finite energy at the cap `t = 0`. -/
structure IsCap (S : ℕ) (lam : ℤ) (σ : ℝ) (F : ℝ → Src S → ℂ) (G : ℝ → Out S → ℂ) : Prop where
  deriv : ∀ t > 0, ∃ F' : Src S → ℂ, HasDerivAt F F' t ∧ G t = -((capC S).map ofReal *ᵥ F') + (capPot S lam t).map ofReal *ᵥ F t
  flux : ∀ t > 0, HasDerivAt (fun t => (Real.tanh t : ℂ) • ((capC S).map ofReal)ᵀ *ᵥ G t)
    ((Real.tanh t : ℂ) • ((σ : ℂ) ^ 2 • F t - ((capPot S lam t).map ofReal)ᵀ *ᵥ G t)) t
  energy : MeasureTheory.IntegrableOn (fun t => Real.tanh t * (∑ l, ‖F t l‖ ^ 2 + ∑ j, ‖G t j‖ ^ 2)) (Ioc 0 1)

/-- The reflection coefficient `R_R = -W_J V_r / P_{-k}`, `P_{-k} = H_{-k-r} H_{-k+r}`. -/
noncomputable def reflRight (S : ℕ) (lam : ℤ) (R : ℕ) (p : ℝ) : ℂ := -Left.gammaWV (S / 2) (R / 2) p /
  (Left.gammaH (-(lam / 2) - R / 2) p * Left.gammaH (-(lam / 2) + R / 2) p)

end TwoReflections.Right
