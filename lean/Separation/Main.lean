/-
"Completeness of Separation" (`uniform_gap/growth/patterns`, `complete.tex`), Theorem 1.1, with the linear test of "One Equation for the Five-Spin Strip" (`phase.tex`,
Proposition 2.2).
-/
import PhaseRule.EquationDefs
import PhaseRule.MainDefs
import Separation.Indep
import Separation.Forward

namespace Separation

open HalfStrip PhaseRule FreeEnd Complex Filter Topology MeasureTheory

/-! ### FROZEN definitions: the linear test -/

/-- The coefficient of the singular solution at a corner with the index `d ≥ 0`: `x^(1/2 - d)` for `d > 0` and `x^(1/2) log x` for `d = 0`. -/
def SingularCoeff (d : ℝ) (f : ℝ → ℂ) (b : ℂ) : Prop :=
  Tendsto (fun x : ℝ => f x / (((if d = 0 then Real.log x else 1) * x ^ (1 / 2 - d) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 b)

/-- The coefficient `A₊` of the solution `e^(-v/2) v^(-(k+1)/2)`, `v = ρ e^w / 4`, `k = λ / 2`, which grows on the line `t = π`. The power is that of
`log v = x + πi + log (ρ / 4)`. -/
def UpperCoeff (lam ρ : ℝ) (f : ℂ → ℂ) (A : ℂ) : Prop :=
  Tendsto (fun x : ℝ => f (x + Real.pi * I) / exp (ρ * Real.exp x / 8 - (lam / 2 + 1) / 2 * (x + Real.pi * I + Real.log (ρ / 4)))) atTop (𝓝 A)

/-- `u* C u = 0`. -/
def IsNull (C : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℂ) : Prop := star u ⬝ᵥ C.mulVec u = 0

/-- The Hermitian matrix `C` satisfies the linear test for the pair `f` of solutions with the ordinary parameter `E`: the half-turn at zero and the translation by `2πi` preserve
`C` (up to the sign `(-1)^{2J}`), and the four columns of coefficients are null. -/
structure IsTest (m dn : ℕ) (lam : ℤ) (ρ : ℝ) (E : ℂ) (f : Fin 2 → ℂ → ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  sol : ∀ a, IsSol m (dn / 2) lam ρ E (f a)
  indep : ∀ u : Fin 2 → ℂ, (∀ w : ℂ, 0 < w.re → ∑ a, u a * f a w = 0) → u = 0
  herm : C.IsHermitian
  half : ∃ R : Matrix (Fin 2) (Fin 2) ℂ, R.conjTranspose * C * R = C ∧ ∀ t ∈ Set.Ioo 0 Real.pi, ∃ l : Fin 2 → ℂ,
    ∀ a, Tendsto (fun x : ℝ => f a (x - t * I)) (𝓝[>] 0) (𝓝 (l a)) ∧ Tendsto (fun x : ℝ => f a (x + t * I)) (𝓝[>] 0) (𝓝 (R.mulVec l a))
  turn : ∃ M : Matrix (Fin 2) (Fin 2) ℂ, M.conjTranspose * C * M = (-1 : ℂ) ^ dn • C ∧ ∀ w : ℂ, 0 < w.re → ∀ a, f a (w + 2 * Real.pi * I) = ∑ b, M a b * f b w
  zero : ∃ b, (∀ a, SingularCoeff m (fun x => f a x) (b a)) ∧ IsNull C b
  pi : ∃ b, (∀ a, SingularCoeff (dn / 2) (fun x => f a (x + Real.pi * I)) (b a)) ∧ IsNull C b
  grow : ∃ B, (∀ a, GrowsLike lam ρ (f a) (B a)) ∧ IsNull C B
  upper : ∃ A, (∀ a, UpperCoeff lam ρ (f a) (A a)) ∧ IsNull C A

/-- `K = f* C f`, a real function of `(s, t)` for Hermitian `C`. -/
noncomputable def product (f : Fin 2 → ℂ → ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ) (s t : ℝ) : ℝ :=
  (star (fun a => f a (s + t * I)) ⬝ᵥ C.mulVec fun a => f a (s + t * I)).re

/-- `(F, G)` is the pair of a matrix that satisfies the test: `F` is the negative odd part of `K` in `t`, and `G` the even part. -/
def IsProductPair (m dn : ℕ) (lam : ℤ) (ρ : ℝ) (E : ℂ) (q : H × H) : Prop :=
  ∃ f C, IsTest m dn lam ρ E f C ∧ q.1 =ᵐ[volume.restrict strip] (fun p => (product f C p.1 (-p.2) - product f C p.1 p.2) / 2) ∧
    q.2 =ᵐ[volume.restrict strip] fun p => (product f C p.1 (-p.2) + product f C p.1 p.2) / 2

/-- The singular space of `σ`: the pairs `(F, G)` with `ℒ F = σ G` and `ℒ* G = σ F`. -/
noncomputable def singularSpace (G : Submodule ℝ (H × H)) (σ : ℝ) : Submodule ℝ (H × H) :=
  G.comap (LinearMap.prodMap LinearMap.id (σ • LinearMap.id)) ⊓
    ⨅ p : G, LinearMap.ker ((innerₛₗ ℝ (p : H × H).2).comp (LinearMap.snd ℝ H H) - σ • (innerₛₗ ℝ (p : H × H).1).comp (LinearMap.fst ℝ H H))

/-! ### FROZEN statements -/

variable {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.1**, first part: for every `c > 0` the singular space of `σ > 0` is spanned by the pairs that the linear test gives for the ordinary parameters `E` with
`4 Im E = σ`. -/
theorem every_wave_separates (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    singularSpace (stripGraph m (dn / 2) lam c (Even dn)) σ = Submodule.span ℝ {q | ∃ E : ℂ, 4 * E.im = σ ∧ IsProductPair m dn lam (c ^ 2) E q} := by
  have _ := hmn
  refine (Forward.singularSpace_eq hpar hc hσ).trans (congrArg _ (Set.ext fun q => exists_congr fun E => and_congr_right fun _ => ?_))
  exact ⟨fun ⟨f, C, h, a, b⟩ => ⟨f, C, ⟨h.sol, h.indep, h.herm, h.half, h.turn, h.zero, h.pi, h.grow, h.upper⟩, a, b⟩,
    fun ⟨f, C, h, a, b⟩ => ⟨f, C, ⟨h.sol, h.indep, h.herm, h.half, h.turn, h.zero, h.pi, h.grow, h.upper⟩, a, b⟩⟩

/-- **Proposition 2.2** of `phase.tex`, last part: the pairs for different `E` are independent. -/
theorem products_independent (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) (s : Finset ℂ) (hs : ∀ E ∈ s, 4 * E.im = σ)
    (q : ℂ → H × H) (hq : ∀ E ∈ s, IsProductPair m dn lam (c ^ 2) E (q E)) (h0 : ∑ E ∈ s, q E = 0) : ∀ E ∈ s, q E = 0 := by
  have _ := hpar
  have _ := hmn
  have _ := hσ
  have _ := hs
  exact Indep.products_independent hc s q (fun E hE => by
    obtain ⟨f, C, h, a, b⟩ := hq E hE
    exact ⟨f, C, ⟨h.sol, h.indep, h.herm, h.half, h.turn, h.zero, h.pi, h.grow, h.upper⟩, a, b⟩) h0

end Separation
