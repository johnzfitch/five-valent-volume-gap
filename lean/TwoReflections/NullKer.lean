/-
"Two Reflections at Fixed Common Spin", Section 5 (the exact nullity): on the pairing of the free first row the source nullity is the number of the
sources in the first row. At a fixed common spin this row can be shorter than `m`.
-/
import TwoReflections.NullFree
import FreeEnd.NullityGrid

namespace TwoReflections.NullKer

open Finset VolumeGap UniformGap NullFree FreeEnd.Nullity

/-- The sources of the first row. -/
def firstRow (c : Spins) (m : ℕ) : Finset (ℤ × ℤ) := c.src.filter fun p => p.1 = 2 * m

theorem gridKer_free {c : Spins} (hc : Free c) {m : ℕ} (hm : (c.a₃ : ℤ) - c.a₂ = 2 * m) :
    Module.finrank ℝ (gridKer c.S c.a₂ c.a₃ c.a₄ c.a₅) = (firstRow c m).card := by
  classical
  have hm' : c.m = m := by
    have h1 : (c.a₃ : ℝ) - c.a₂ = 2 * m := by exact_mod_cast hm
    unfold Spins.m
    rw [abs_sub_comm, h1, abs_of_nonneg (by positivity)]; ring
  have hel : ∀ p : ℤ × ℤ, el p = c.m ↔ p.1 = 2 * m := fun p => by
    rw [hm', el, div_eq_iff two_ne_zero, mul_comm]; exact_mod_cast Iff.rfl
  let f : gridKer c.S c.a₂ c.a₃ c.a₄ c.a₅ →ₗ[ℝ] (firstRow c m → ℝ) :=
    { toFun := fun x i => toArr c x i
      map_add' := fun x y => by funext i; simp
      map_smul' := fun r x => by funext i; simp }
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨h1, h2⟩ := mem_gridKer.1 x.2
      exact Subtype.ext (toArr_injective (free_row_unique hc h1 h2 fun p hp he => congrFun hx ⟨p, mem_filter.2 ⟨hp, (hel p).1 he⟩⟩))
    · intro g
      obtain ⟨ψ, h1, h2, h3⟩ := free_row_exists hc fun p => if h : p ∈ firstRow c m then g ⟨p, h⟩ else 0
      let x : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ := fun p => ψ p / √(c.Dsq p)
      have hx : toArr c x = ψ := funext fun p => by
        by_cases hp : p ∈ c.sites
        · rw [toArr_coe x ⟨p, hp⟩]; exact mul_div_cancel₀ _ (sqrt_pos ⟨p, hp⟩).ne'
        · rw [toArr_off x hp, h1 p fun h => hp (c.row_mem_src.1 h).1]
      refine ⟨⟨x, mem_gridKer.2 (by rw [hx]; exact ⟨h1, h2⟩)⟩, funext fun i => ?_⟩
      change toArr c x i = _
      have hi := mem_filter.1 i.2
      rw [hx, h3 _ hi.1 ((hel _).2 hi.2), dite_eq_left i.2]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end TwoReflections.NullKer
