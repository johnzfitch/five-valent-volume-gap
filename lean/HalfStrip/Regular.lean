/-
The regular part of the density of the test functions ("Four Outer Spins at Fixed Differences", `patterns.tex`, "Localising in the right order"):
pairs of the domain that vanish near both corners; and the reflection of the strip that exchanges the two corners.
-/
import HalfStrip.Local
import HalfStrip.RegularLocal
import HalfStrip.RegularFlip

namespace HalfStrip

open MeasureTheory Set

/-! ### FROZEN statements: away from the corners -/

/-- A pair of the domain that vanishes near both corners and has support in bounded `s` is a graph limit of test functions. -/
theorem regular_local {m n lam c : ℝ} {closed : Prop} {q : H × H} (hq : InDomain m n lam c closed q)
    (hr : ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q.1 p = 0) {s₀ : ℝ}
    (h0 : ∀ᵐ p ∂volume.restrict strip, s₀ ≤ p.1 → q.1 p = 0) : q ∈ stripGraph m n lam c closed := by
  exact Corner.regular_local_aux hq hr h0

/-- A pair of the domain that vanishes near both corners is the sum of one of this kind with support in bounded `s` and one with support in
`s ≥ s₁`. -/
theorem regular_split {m n lam c : ℝ} {closed : Prop} {q : H × H} (hq : InDomain m n lam c closed q)
    (hr : ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q.1 p = 0) {s₁ : ℝ} (hs : 0 < s₁) :
    ∃ q₁ q₂ : H × H, q = q₁ + q₂ ∧ InDomain m n lam c closed q₁ ∧ InDomain m n lam c closed q₂ ∧
      (∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q₁.1 p = 0) ∧
      (∃ s₀, ∀ᵐ p ∂volume.restrict strip, s₀ ≤ p.1 → q₁.1 p = 0) ∧ ∀ᵐ p ∂volume.restrict strip, p.1 < s₁ → q₂.1 p = 0 := by
  exact Corner.regular_split_aux hq hr hs

/-! ### FROZEN statement: the reflection `t ↦ π - t`

It sends `(F, G)` to `(F(s, π - t), -G(s, π - t))` and exchanges `m` with `n` and `λ` with `-λ`, if the wall `t = π` is closed. -/

/-- The reflection of the strip acts on pairs. -/
theorem exists_reflection : ∃ T : (H × H) ≃L[ℝ] (H × H),
    (∀ q, (T q).1 =ᵐ[volume.restrict strip] fun p => q.1 (p.1, Real.pi - p.2)) ∧
      (∀ q, (T q).2 =ᵐ[volume.restrict strip] fun p => -q.2 (p.1, Real.pi - p.2)) ∧ (∀ q, T (T q) = q) ∧
      ∀ m n lam c : ℝ, (∀ q, InDomain m n lam c True q → InDomain n m (-lam) c True (T q)) ∧
        ∀ q ∈ stripGraph m n lam c True, T q ∈ stripGraph n m (-lam) c True := by
  obtain ⟨R, hR, hRR⟩ := Corner.exists_flip_op
  have h1 : ∀ q : H × H, (R.prodCongr (R.trans (ContinuousLinearEquiv.neg ℝ)) q).1 =ᵐ[volume.restrict strip]
      fun p => q.1 (p.1, Real.pi - p.2) := fun q => hR q.1
  have h2 : ∀ q : H × H, (R.prodCongr (R.trans (ContinuousLinearEquiv.neg ℝ)) q).2 =ᵐ[volume.restrict strip]
      fun p => -q.2 (p.1, Real.pi - p.2) := fun q => by
    filter_upwards [Lp.coeFn_neg (R q.2), hR q.2] with p h3 h4
    exact h3.trans (congrArg Neg.neg h4)
  refine ⟨R.prodCongr (R.trans (ContinuousLinearEquiv.neg ℝ)), h1, h2, fun q => Prod.ext (hRR q.1) ?_, fun m n lam c =>
    ⟨fun q hq => Corner.InDomain.flip hq (h1 q) (h2 q), fun q hq => ?_⟩⟩
  · change -R (-R q.2) = q.2
    rw [map_neg, neg_neg, hRR]
  · exact Corner.flip_mem_stripGraph
      (T := (R.prodCongr (R.trans (ContinuousLinearEquiv.neg ℝ)) : (H × H) ≃L[ℝ] (H × H)).toContinuousLinearMap) h1 h2 hq

end HalfStrip
