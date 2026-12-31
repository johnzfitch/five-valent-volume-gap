/-
"The Cost of Lower Degrees in the Five-Spin Problem", Theorem 1.3 (simultaneous extension), for the three
vertical weights, from the profiles of Sections 2 and 6.
-/
import LowerDegrees.SimExtension
import LowerDegrees.VerticalWeight
import LowerDegrees.FirstProfile
import LowerDegrees.EndsMain

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope Polynomial

/-- The conclusion of Theorem 1.3 for one vertical weight and the constant `K`. -/
def SimExtends (m a b : ℕ) (ν : ℤ → ℚ) (K : ℝ) : Prop :=
    ∃ g : ℕ → ℝ[X] →ₗ[ℝ] ℝ[X], ∀ f : ℝ[X], f.degree ≤ a →
      (∀ y ∈ nodes a, f.eval (y : ℝ) =
        ∑ i ∈ range (a + 1), orthoOP (nodes b) (rayW b m) i y * (g i f).eval (y : ℝ)) ∧
      (∑ i ∈ range (a + 1), omega m i * ∑ y ∈ nodes a, (ν y : ℝ) * (g i f).eval (y : ℝ) ^ 2 ≤
        K * (b + 1) * ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * f.eval (y : ℝ) ^ 2) ∧
      (∀ r i : ℕ, f.degree ≤ r → (i ≤ r → (g i f).degree ≤ (r - i : ℕ)) ∧ (r < i → g i f = 0)) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → f.comp (-X) = C ε * f → ∀ i, (g i f).comp (-X) = C ((-1) ^ i * ε) * g i f

theorem SimExtends.mono {m a b : ℕ} {ν : ℤ → ℚ} {K K' : ℝ} (hab : a < b) (hν : ∀ y ∈ nodes a, 0 < ν y)
    (hK : K ≤ K') (h : SimExtends m a b ν K) : SimExtends m a b ν K' := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun f hf => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hg f hf
  refine ⟨h1, h2.trans ?_, h3⟩
  have p : 0 ≤ ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * f.eval (y : ℝ) ^ 2 := by
    refine sum_nonneg fun y hy => mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
    · exact Rat.cast_nonneg.2 (show 0 < rayW b m y from
        prod_pos fun j hj => quad_pos hab.le (mem_Icc.1 hj).1 hy).le
    · exact Rat.cast_nonneg.2 (hν y hy).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) p

/-- `rayZ d` is positive and even on the smaller grid. -/
theorem simZ_even {a d : ℕ} (hd : a ≤ d) (hpar : (d - a) % 2 = 0) : EvenW (nodes a) (rayZ d) := by
  have h := evenW_restWeight (a := d) (b := d) le_rfl 0 0
  have e : ∀ y, restWeight d 0 d 0 y = rayZ d y := restWeight_self
  have sub := nodes_subset hd (by omega : a % 2 = d % 2)
  exact ⟨(evenW_rayW a 0).neg_mem, fun y hy => by rw [← e, ← e, h.even y (sub hy)],
    fun y hy => by rw [← e]; exact h.pos y (sub hy)⟩

/-- **Theorem 1.3 for the three weights** `z`, `z₋`, `z₊`. -/
theorem simultaneous_extension_cases' {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, ∀ a b d : ℕ, 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → (d - a) % 2 = 0 →
    SimExtends m a b (rayZ a) K ∧ SimExtends m a b (rayW a ((d - a) / 2)) K ∧
      SimExtends m a b (fun y => rayZ d y * rayZ a y) K := by
  obtain ⟨K₀, c₀, ε₀, hc₀, hε₀, h₀⟩ := profile_binomial' hm
  obtain ⟨K₁, c₁, ε₁, hc₁, hε₁, h₁⟩ := profile_ends' hm
  obtain ⟨T₀, t₀⟩ := extension_of_profile' hm (K := K₀) hc₀ hε₀
  obtain ⟨T₁, t₁⟩ := extension_of_profile' hm (K := K₁) hc₁ hε₁
  refine ⟨max T₀ T₁, fun a b d ha hab hpar hd hdpar => ?_⟩
  obtain ⟨p₁, p₂⟩ := h₁ a b d ha hab hpar hd hdpar
  have z := simZ_even (a := a) le_rfl (by simp)
  have zd := simZ_even (a := a) (d := d) (by omega) hdpar
  have w := evenW_rayW a ((d - a) / 2)
  have zz : EvenW (nodes a) (fun y => rayZ d y * rayZ a y) :=
    ⟨z.neg_mem, fun y hy => by simp only [z.even y hy, zd.even y hy],
      fun y hy => mul_pos (zd.pos y hy) (z.pos y hy)⟩
  exact ⟨SimExtends.mono hab z.pos (le_max_left _ _) (t₀ a b _ _ ha hab hpar z.pos z.even (h₀ a b ha hab hpar)),
    SimExtends.mono hab w.pos (le_max_right _ _) (t₁ a b _ _ ha hab hpar w.pos w.even p₁),
    SimExtends.mono hab zz.pos (le_max_right _ _) (t₁ a b _ _ ha hab hpar zz.pos zz.even p₂)⟩

/-- **Theorem 1.3 (simultaneous extension).** One bounded linear map respects every degree cutoff and the
parity. `g i` is the paper's `g_i`; the identity on the nodes is an identity of polynomials, since both
sides have degree at most `2A`. -/
theorem simultaneous_extension' {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, ∀ a b d : ℕ, 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → (d - a) % 2 = 0 → ∀ ν : ℤ → ℚ, VerticalWeight a d ν →
    ∃ g : ℕ → ℝ[X] →ₗ[ℝ] ℝ[X], ∀ f : ℝ[X], f.degree ≤ a →
      (∀ y ∈ nodes a, f.eval (y : ℝ) =
        ∑ i ∈ range (a + 1), orthoOP (nodes b) (rayW b m) i y * (g i f).eval (y : ℝ)) ∧
      (∑ i ∈ range (a + 1), omega m i * ∑ y ∈ nodes a, (ν y : ℝ) * (g i f).eval (y : ℝ) ^ 2 ≤
        K * (b + 1) * ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * f.eval (y : ℝ) ^ 2) ∧
      (∀ r i : ℕ, f.degree ≤ r → (i ≤ r → (g i f).degree ≤ (r - i : ℕ)) ∧ (r < i → g i f = 0)) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → f.comp (-X) = C ε * f → ∀ i, (g i f).comp (-X) = C ((-1) ^ i * ε) * g i f := by
  obtain ⟨K, h⟩ := simultaneous_extension_cases' hm
  refine ⟨K, fun a b d h1 h2 h3 h4 h5 ν hν => ?_⟩
  obtain ⟨p, q, r⟩ := h a b d h1 h2 h3 h4 h5
  cases hν
  exacts [p, q, r]

end LowerDegrees
