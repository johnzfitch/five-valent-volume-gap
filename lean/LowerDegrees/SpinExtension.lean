/-
"The Cost of Lower Degrees in the Five-Spin Problem", Theorem 1.3 (simultaneous extension) as in the paper:
the labels `A`, `B`, `C` agree modulo one, and `2D` is any integer with `D ≥ C`.
-/
import LowerDegrees.SpinWeight

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope Polynomial

/-- `D_t(y) = Γ(t + 1 + y) Γ(t + 1 - y)` in doubled labels: `t` stands for `t/2` and `y` for `y/2`. -/
noncomputable def gammaPair (t : ℕ) (y : ℤ) : ℝ :=
  Real.Gamma ((t : ℝ) / 2 + 1 + (y : ℝ) / 2) * Real.Gamma ((t : ℝ) / 2 + 1 - (y : ℝ) / 2)

/-- The three vertical weights: `z`, `z₋ = D_D / D_A` and `z₊ = 1 / (D_D D_A)`, with `a = 2A`, `d = 2D`. -/
inductive VerticalWeightAll (a d : ℕ) : (ℤ → ℝ) → Prop
  | binomial : VerticalWeightAll a d fun y => (rayZ a y : ℝ)
  | lower : VerticalWeightAll a d fun y => gammaPair d y / gammaPair a y
  | upper : VerticalWeightAll a d fun y => 1 / (gammaPair d y * gammaPair a y)

theorem gammaPair_pos {t : ℕ} {l : ℕ} {a : ℕ} (hl : l ≤ a) (ht : a ≤ t) :
    0 < gammaPair t (2 * (l : ℤ) - a) := by
  have h1 : (l : ℝ) ≤ a := by exact_mod_cast hl
  have h2 : (a : ℝ) ≤ t := by exact_mod_cast ht
  have h3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  unfold gammaPair
  push_cast
  exact mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))

theorem gammaPair_small {a l : ℕ} (hl : l ≤ a) : gammaPair a (2 * (l : ℤ) - a) = starkDq (a + 1) l := by
  unfold gammaPair starkDq
  rw [Nat.add_sub_cancel, ← Real.Gamma_nat_eq_factorial, ← Real.Gamma_nat_eq_factorial, Nat.cast_sub hl]
  push_cast
  congr 2 <;> ring

theorem gammaPair_large {a d l : ℕ} {n : ℚ} (hn : n = ((d : ℚ) - a) / 2) :
    gammaPair d (2 * (l : ℤ) - a) = starkDt (a + 1) n l := by
  unfold gammaPair starkDt
  rw [hn]
  push_cast
  congr 2 <;> ring

/-- The conclusion for a rational weight gives it for each positive real multiple. -/
theorem SimExtends.scale {m a b : ℕ} {ν : ℤ → ℚ} {μ : ℤ → ℝ} {K c : ℝ} (hc : 0 < c)
    (h : ∀ y ∈ nodes a, (ν y : ℝ) = c * μ y) (H : SimExtends m a b ν K) :
    ∃ g : ℕ → ℝ[X] →ₗ[ℝ] ℝ[X], ∀ f : ℝ[X], f.degree ≤ a →
      (∀ y ∈ nodes a, f.eval (y : ℝ) =
        ∑ i ∈ range (a + 1), orthoOP (nodes b) (rayW b m) i y * (g i f).eval (y : ℝ)) ∧
      (∑ i ∈ range (a + 1), omega m i * ∑ y ∈ nodes a, μ y * (g i f).eval (y : ℝ) ^ 2 ≤
        K * (b + 1) * ∑ y ∈ nodes a, (rayW b m y * μ y : ℝ) * f.eval (y : ℝ) ^ 2) ∧
      (∀ r i : ℕ, f.degree ≤ r → (i ≤ r → (g i f).degree ≤ (r - i : ℕ)) ∧ (r < i → g i f = 0)) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → f.comp (-X) = C ε * f → ∀ i, (g i f).comp (-X) = C ((-1) ^ i * ε) * g i f := by
  obtain ⟨g, hg⟩ := H
  refine ⟨g, fun f hf => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hg f hf
  refine ⟨h1, le_of_mul_le_mul_left ?_ hc, h3⟩
  have e1 : ∀ i, ∑ y ∈ nodes a, (ν y : ℝ) * (g i f).eval (y : ℝ) ^ 2 =
      c * ∑ y ∈ nodes a, μ y * (g i f).eval (y : ℝ) ^ 2 := fun i => by
    rw [mul_sum]
    exact sum_congr rfl fun y hy => by rw [h y hy]; ring
  have e2 : ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * f.eval (y : ℝ) ^ 2 =
      c * ∑ y ∈ nodes a, (rayW b m y * μ y : ℝ) * f.eval (y : ℝ) ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun y hy => by rw [h y hy]; ring
  simp_rw [e1] at h2
  rw [e2] at h2
  calc _ = ∑ i ∈ range (a + 1), omega m i * (c * ∑ y ∈ nodes a, μ y * (g i f).eval (y : ℝ) ^ 2) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- **Theorem 1.3 (simultaneous extension)**, for every `d ≥ b + 2m`. One bounded linear map respects every
degree cutoff and the parity, for each of the weights `z`, `z₋`, `z₊`. -/
theorem simultaneous_extension_all {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, ∀ a b d : ℕ, 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → ∀ ν : ℤ → ℝ, VerticalWeightAll a d ν →
    ∃ g : ℕ → ℝ[X] →ₗ[ℝ] ℝ[X], ∀ f : ℝ[X], f.degree ≤ a →
      (∀ y ∈ nodes a, f.eval (y : ℝ) =
        ∑ i ∈ range (a + 1), orthoOP (nodes b) (rayW b m) i y * (g i f).eval (y : ℝ)) ∧
      (∑ i ∈ range (a + 1), omega m i * ∑ y ∈ nodes a, ν y * (g i f).eval (y : ℝ) ^ 2 ≤
        K * (b + 1) * ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * f.eval (y : ℝ) ^ 2) ∧
      (∀ r i : ℕ, f.degree ≤ r → (i ≤ r → (g i f).degree ≤ (r - i : ℕ)) ∧ (r < i → g i f = 0)) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → f.comp (-X) = C ε * f → ∀ i, (g i f).comp (-X) = C ((-1) ^ i * ε) * g i f := by
  obtain ⟨K₀, h₀⟩ := simultaneous_extension_cases' hm
  obtain ⟨K₁, -, h₁⟩ := spin_weights hm
  refine ⟨max K₀ K₁, fun a b d ha hab hpar hd ν hν => ?_⟩
  have had : a ≤ d := by omega
  set n : ℚ := ((d : ℚ) - a) / 2 with hn
  have n0 : 0 ≤ n := by
    have : (a : ℚ) ≤ d := by exact_mod_cast had
    rw [hn]; linarith
  have n0' : (0 : ℝ) ≤ n := by exact_mod_cast n0
  have G := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < n + 1)
  obtain ⟨p, q⟩ := h₁ a b d ha hab hpar hd n hn
  have node : ∀ y ∈ nodes a, ∃ l : ℕ, l ≤ a ∧ y = 2 * (l : ℤ) - a := fun y hy => by
    simp only [nodes, mem_filter, mem_Icc] at hy
    exact ⟨((y + a) / 2).toNat, by omega, by omega⟩
  cases hν with
  | binomial =>
    exact ((h₀ a b (b + 2 * m) ha hab hpar le_rfl (by omega)).1.mono hab (simZ_even le_rfl (by simp)).pos
      (le_max_left _ _)).scale one_pos fun y _ => (one_mul _).symm
  | lower =>
    refine (p.mono hab (spinNm_even a n0).pos (le_max_right _ _)).scale
      (c := 1 / Real.Gamma ((n : ℝ) + 1) ^ 2) (by positivity) fun y hy => ?_
    obtain ⟨l, hl, rfl⟩ := node y hy
    rw [gammaPair_small hl, gammaPair_large hn, spinNm_val n0 hl]
  | upper =>
    refine (q.mono hab (spinNp_even a n0).pos (le_max_right _ _)).scale
      (c := Real.Gamma ((n : ℝ) + 1) ^ 2) (by positivity) fun y hy => ?_
    obtain ⟨l, hl, rfl⟩ := node y hy
    rw [gammaPair_small hl, gammaPair_large hn, spinNp_val n0 hl, mul_comm (starkDq _ _)]

end LowerDegrees
