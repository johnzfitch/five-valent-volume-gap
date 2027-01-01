/-
"Four Outer Spins at Fixed Differences", Section 2: for each pattern of the right parity there are sequences of spins with `a → ∞` and
`c_a → c`. We take `a = N²` and `J = ⌊c N⌋ + 1/2` or `⌊c N⌋ + 1`; the theorem
`exists_grids` is in `HalfStrip/Sampling.lean`.
-/
import HalfStrip.DomainDefs

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology

namespace Sampling

lemma family_aux (m dn : ℕ) (lam : ℤ) (hpar : (lam - dn) % 2 = 0) (f q r : ℕ) (h1 : m + lam.natAbs + dn + 5 ≤ q)
    (h2 : 2 * (r : ℤ) = 2 * (q : ℤ) - 2 - lam - dn) (h3 : 1 ≤ r) :
    IsFamily m dn lam (2 * f + 2 - dn % 2) (q + m - 1) (q - m - 1) (r + dn) r := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [abs_of_nonneg] <;> omega
  · rw [abs_of_nonneg] <;> omega
  · omega

lemma pairSum_aux {m q : ℕ} (h : m + 1 ≤ q) : pairSum (q + m - 1) (q - m - 1) = q := by
  have h' : (((q + m - 1 : ℕ) : ℝ) + (q - m - 1 : ℕ)) + 2 = 2 * (q : ℝ) := by
    exact_mod_cast (show (q + m - 1) + (q - m - 1) + 2 = 2 * q by omega)
  unfold pairSum; linarith

lemma ratio_aux {m n f d : ℕ} (h : m + 1 ≤ n ^ 2) :
    ratio (2 * f + 2 - d % 2) (n ^ 2 + m - 1) (n ^ 2 - m - 1) = (f : ℝ) / n + (3 - (d % 2 : ℕ)) / 2 / n := by
  unfold ratio
  rw [pairSum_aux h, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n), Nat.cast_sub (by omega)]
  push_cast; ring

end Sampling

end HalfStrip
