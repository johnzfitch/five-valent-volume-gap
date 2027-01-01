/-
Checks of the definitions in `HalfStrip/Defs.lean`: the test spaces contain nonzero functions, and at `m = 0`, `n = 1/2`, `λ = 1` the
expression is the one of `SquareRootGrowth`.
-/
import HalfStrip.Defs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace HalfStrip

open MeasureTheory Set
open scoped ContDiff

/-- The expression of the half-step family is the case `m = 0`, `n = 1/2`, `λ = 1`. -/
theorem stripL_eq_stripOp (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    stripL 0 (1 / 2) 1 c F p = SquareRootGrowth.stripOp c F p := by
  unfold stripL potential SquareRootGrowth.stripOp
  ring

/-- The space `𝒞` contains a function that is one at a point of the strip, for both kinds of common spin. -/
theorem exists_core (closed : Prop) : ∃ F, IsCore closed F ∧ F (2, 1) = 1 := by
  let f : ContDiffBump ((2 : ℝ), (1 : ℝ)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hz : ∀ p : ℝ × ℝ, (1 / 2 : ℝ) ≤ dist p (2, 1) → f p = 0 := fun p hp => f.zero_of_le_dist hp
  have h1 : ∀ p : ℝ × ℝ, |p.1 - 2| ≤ dist p (2, 1) := fun p => by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have h2 : ∀ p : ℝ × ℝ, |p.2 - 1| ≤ dist p (2, 1) := fun p => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have hs : ∀ p : ℝ × ℝ, p.1 ≤ 1 ∨ 3 ≤ p.1 ∨ p.2 ≤ 0 ∨ 3 ≤ p.2 → f p = 0 := fun p hp => by
    refine hz p ?_
    rcases hp with h | h | h | h
    · exact le_trans (by rw [le_abs]; right; linarith) (h1 p)
    · exact le_trans (by rw [le_abs]; left; linarith) (h1 p)
    · exact le_trans (by rw [le_abs]; right; linarith) (h2 p)
    · exact le_trans (by rw [le_abs]; left; linarith) (h2 p)
  have hpi := Real.pi_gt_three
  refine ⟨f, ⟨f.contDiff, ⟨3, fun p _ hp => hs p (.inr (.inl hp))⟩, ⟨1, one_pos, fun p _ hp => hs p (.inl ?_)⟩,
    fun t _ => hs _ (.inl (by norm_num)), fun s _ => hs _ (.inr (.inr (.inl le_rfl))),
    fun _ s _ => hs _ (.inr (.inr (.inr hpi.le)))⟩, f.one_of_mem_closedBall (by simp [f])⟩
  have h3 : ∀ q : ℝ, dist p (0, q) < 1 → p.1 ≤ 1 := fun q hq => by
    have : |p.1 - 0| ≤ dist p (0, q) := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have := (abs_lt.1 (this.trans_lt hq)).2
    linarith
  exact hp.elim (h3 _) (h3 _)

/-- A function of `𝒞` is in the larger test space of the half-step family. -/
theorem IsCore.wide {closed : Prop} {F : ℝ × ℝ → ℝ} (h : IsCore closed F) : IsWideCore F :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end HalfStrip
