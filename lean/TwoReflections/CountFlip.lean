/-
"Two Reflections at Fixed Common Spin": the wave at a negative level is the wave at the positive level with alternating signs on the diagonals.
-/
import TwoReflections.CountWave

namespace TwoReflections.Count

open Finset HalfStrip PhaseRule VolumeGap

variable {S m dn x y z w : ℕ} {lam : ℤ}

/-- A link joins neighbouring diagonals. -/
lemma entry_flip (hS : 0 < S) (s t : gridSite S x y z w) :
    (-1 : ℂ) ^ Mode.dia S t * (gridMatrix 2 2 S x y z w s t : ℂ) = -((-1) ^ Mode.dia S s * (gridMatrix 2 2 S x y z w s t : ℂ)) := by
  have a1 := (Mode.site_facts hS s.2).1
  have a2 := (Mode.site_facts hS t.2).1
  by_cases h0 : gridMatrix 2 2 S x y z w s t = 0
  · rw [h0]; simp
  · have h : Mode.dia S t = Mode.dia S s + 1 ∨ Mode.dia S s = Mode.dia S t + 1 := by
      by_contra hc
      refine h0 ?_
      unfold gridMatrix gridEntry linkKernel
      split_ifs <;> first | rfl | (exfalso; omega)
    rcases h with h | h <;> rw [h, pow_succ] <;> ring

/-- An eigenvector at `-μ` is an eigenvector at `μ` with alternating signs. -/
lemma flip_eigen (hS : 0 < S) {u : gridSite S x y z w → ℂ} {μ : ℂ} (hu : ∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = -μ * u s) (s : gridSite S x y z w) :
    ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * ((-1) ^ Mode.dia S s' * u s') = μ * ((-1) ^ Mode.dia S s * u s) := by
  have h : ∀ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * ((-1) ^ Mode.dia S s' * u s') = -(-1) ^ Mode.dia S s * ((gridMatrix 2 2 S x y z w s s' : ℂ) * u s') := fun s' => by
    linear_combination u s' * entry_flip hS s s'
  rw [sum_congr rfl fun s' _ => h s', ← mul_sum, hu]; ring

/-- **The explicit wave at the two signs.** The unit vectors at the levels `i` and `-i`, with one phase equation and one normalisation. -/
theorem fixed_wave_signs (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ e : ℕ → {q // IsFixedRecord S q}, Function.Bijective e ∧ ∀ i, ∃ C : ℝ, ∃ B₀ : ℕ, ∀ x y z w : ℕ, HasPattern m dn lam x y z w →
      B₀ ≤ secondSmallest x y z w → ∀ M : ℝ, M = secondSmallest x y z w + 1 → ∃ p ∈ Set.Ioo (0 : ℝ) 1,
        p * Real.log M - 2 * gammaPhase (S / 2) p + phase (triple m dn lam) ((e i).1.1 / 2) p = Real.pi * ((e i).1.2 + 1 - delta m dn lam (e i).1.1 / 2) ∧
        predictedLevel S m dn lam M i = (e i).1.1 * p ∧
          ∀ k : ℕ, ∀ u : gridSite S x y z w → ℂ,
            (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = (-1) ^ k * level (gridMatrix 2 2 S x y z w) i * u s) → ∑ s, ‖u s‖ ^ 2 = 1 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
              ∑ s, ‖u s - ζ * ((-1) ^ (k * Mode.dia S s) * (((√(2 * Mode.kappa S (e i).1.1 * Real.log M))⁻¹ : ℝ) * Mode.flat S (e i).1.1 lam p M s))‖ ^ 2 ≤ C / Real.log M := by
  obtain ⟨e, he, h⟩ := fixed_wave_explicit (m := m) (lam := lam) hS hn hpar hmn
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨C, B₀, h⟩ := h i
  refine ⟨C, B₀, fun x y z w hp hs M hM => ?_⟩
  obtain ⟨p, hp0, h1, h2, h3⟩ := h x y z w hp hs M hM
  refine ⟨p, hp0, h1, h2, fun k u hu hu1 => ?_⟩
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨ζ, z1, z2⟩ := h3 u (fun s => by rw [hu s, hk.neg_one_pow, one_mul]) hu1
    refine ⟨ζ, z1, le_of_eq_of_le (sum_congr rfl fun s _ => ?_) z2⟩
    rw [pow_mul, hk.neg_one_pow, one_pow, one_mul]
  · have sg : ∀ n : ℕ, ‖(-1 : ℂ) ^ n‖ = 1 := fun n => by rw [norm_pow, norm_neg, norm_one, one_pow]
    have sq : ∀ n : ℕ, (-1 : ℂ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
    obtain ⟨ζ, z1, z2⟩ := h3 (fun s => (-1) ^ Mode.dia S s * u s) (flip_eigen hS fun s => by rw [hu s, hk.neg_one_pow]; ring)
      ((sum_congr rfl fun s _ => by rw [norm_mul, sg, one_mul]).trans hu1)
    refine ⟨ζ, z1, le_of_eq_of_le (sum_congr rfl fun s _ => ?_) z2⟩
    congr 1
    rw [pow_mul, hk.neg_one_pow, ← one_mul ‖u s - _‖, ← sg (Mode.dia S s), ← norm_mul]
    congr 1
    generalize ((√(2 * Mode.kappa S (e i).1.1 * Real.log M))⁻¹ : ℝ) * Mode.flat S (e i).1.1 lam p M s = v
    linear_combination (-(ζ * v)) * sq (Mode.dia S s)

end TwoReflections.Count
