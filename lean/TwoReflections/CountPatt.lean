/-
"Two Reflections at Fixed Common Spin": the outer spins with a pattern as a filter.
-/
import TwoReflections.CountList
import TwoReflections.Defs

namespace TwoReflections.Count

open Filter Topology Set HalfStrip

variable {S m dn : ℕ} {lam : ℤ}

/-- Four outer spins. -/
abbrev Quad : Type := ℕ × ℕ × ℕ × ℕ

/-- `M = 2B + 1`. -/
noncomputable def size (o : Quad) : ℝ := (secondSmallest o.1 o.2.1 o.2.2.1 o.2.2.2 : ℝ) + 1

/-- The outer spins with a pattern, with a large second smallest spin. -/
def patt (m dn : ℕ) (lam : ℤ) : Filter Quad :=
  comap (fun o : Quad => secondSmallest o.1 o.2.1 o.2.2.1 o.2.2.2) atTop ⊓ 𝓟 {o | HasPattern m dn lam o.1 o.2.1 o.2.2.1 o.2.2.2}

lemma eventually_patt {P : Quad → Prop} : (∀ᶠ o in patt m dn lam, P o) ↔ ∃ B₀ : ℕ, ∀ o₂ o₃ o₄ o₅ : ℕ, HasPattern m dn lam o₂ o₃ o₄ o₅ →
    B₀ ≤ secondSmallest o₂ o₃ o₄ o₅ → P (o₂, o₃, o₄, o₅) := by
  rw [patt, eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨B, h⟩
    exact ⟨B, fun x y z w hp hB => h _ hB (x, y, z, w) rfl hp⟩
  · rintro ⟨B, h⟩
    refine ⟨B, fun b hb o ho hp => h o.1 o.2.1 o.2.2.1 o.2.2.2 hp ?_⟩
    rw [ho]; exact hb

lemma size_pos (o : Quad) : 0 < size o := by unfold size; positivity

lemma tendsto_len : Tendsto (fun o => Real.log (size o)) (patt m dn lam) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1 : Tendsto (fun o : Quad => secondSmallest o.1 o.2.1 o.2.2.1 o.2.2.2) (patt m dn lam) atTop := tendsto_comap.mono_left inf_le_left
  exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp h1)

end TwoReflections.Count
