/-
"Two Reflections at Fixed Common Spin", Lemma 4.1 (the high end, "the cap"): the statement, for the proof plan of
`REFLECTIONS.md`. The definitions are in `RightDefs.lean`, the proof is in the files `Right*.lean` (plan: `CAP.md`).

Near the high end `y = i / a = 1 / cosh t` is a continuous variable and the operator is `B = -C ∂_t + U (k - h / cosh t) / sinh t` on functions of
`t > 0` with values in the sources `l`, `2 l + 1 ≤ S`; the outputs are `l`, `2 l ≤ S`. The mass is `tanh t dt` on both sides.
-/
import TwoReflections.RightBoth

namespace TwoReflections.Right

open Complex Matrix Set

/-- **The high end, solved** (Lemma 4.1): a solution of finite energy with the frequency `σ = R p` whose incoming wave has the amplitude one. The bounds are
uniform in `0 < p ≤ 1`. -/
theorem right_solution {S R : ℕ} {lam : ℤ} (hpar : (lam - S) % 2 = 0) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) :
    ∃ e : Src S → ℝ, e ≠ 0 ∧ (capC S)ᵀ *ᵥ (capC S *ᵥ e) = (R : ℝ) ^ 2 • e ∧ ∃ K : ℝ, ∀ p ∈ Ioc (0 : ℝ) 1, ∃ F G, IsCap S lam (R * p) F G ∧
      ∀ t > 0, (∀ l, ‖F t l‖ ≤ K) ∧ ∀ l, ‖F t l - e l * (((1 / Real.cosh t : ℝ) : ℂ) ^ (p * I) +
        reflRight S lam R p * ((1 / Real.cosh t : ℝ) : ℂ) ^ (-(p * I)))‖ ≤ K * Real.exp (-t / 2) := by
  obtain ⟨e, _, he, hR2, -, K, hK⟩ := right_solution_both hpar hR0 hRS hR
  refine ⟨e, he, hR2, K, fun p hp => ?_⟩
  obtain ⟨F, G, h1, h2⟩ := hK p hp
  exact ⟨F, G, h1, fun t ht => ⟨(h2 t ht).1, (h2 t ht).2.2.1⟩⟩

end TwoReflections.Right
