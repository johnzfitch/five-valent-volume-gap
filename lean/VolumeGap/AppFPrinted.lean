/-
"The Volume Gap at Five-Valent Vertices", Appendix F, in the corrected text of 31 December 2026: the last sentence of
Lemma F.3, and the formula for `𝖶` that Lemma F.6 now prints.
-/
import VolumeGap.AppF

namespace VolumeGap

open Finset

variable {a₂ a₃ a₄ a₅ : ℕ}

/-- **Lemma F.3, last sentence**: the condition `m₁ + 2 ≤ n₂` holds whenever `W₋` has a site. -/
theorem F3_wide_condition (h : EvenSum a₂ a₃ a₄ a₅) (hne : ¬NoChain 4 a₂ a₃ a₄ a₅ (-2) (-4)) :
    natM a₂ a₃ + 2 ≤ natN a₄ a₅ := by
  rw [noChain_iff h] at hne
  omega

/-- The formula for `𝖶` in Lemma F.6, with `b₀ = max(m₁, m₂ - 2)`:
`∑_{c = b₀ + 1}^{n₂ - 2} Λ⁺_c (g(c) / c) ∑_{b = b₀}^{c - 1} (b + 1) / (g(b + 1) p_b²)`. -/
noncomputable def printedW (n₁ m₁ n₂ m₂ : ℕ) : ℝ :=
  ∑ c ∈ Icc (max m₁ (m₂ - 2) + 1) (n₂ - 2), max (lamC n₁ m₁ n₂ m₂ c) 0 * (telG n₁ n₂ c / c) *
    ∑ b ∈ Icc (max m₁ (m₂ - 2)) (c - 1), ((b : ℝ) + 1) / (telG n₁ n₂ (b + 1) * wallP n₁ m₁ b)

/-- The printed `𝖶` is the one of `F6_coupling`, for all chains of type RC. -/
theorem bigW_eq_printedW {n₁ m₁ n₂ m₂ : ℕ} (hm : m₁ = 0 ∨ m₁ + 2 ≤ m₂) (hn : n₂ ≤ n₁ + 1) :
    bigW n₁ m₁ n₂ m₂ = printedW n₁ m₁ n₂ m₂ := by
  have h1 : wallCols n₁ m₁ n₂ m₂ = Icc (max m₁ (m₂ - 2) + 1) (n₂ - 2) := by
    ext c; simp only [wallCols, mem_Ico, mem_Icc]; omega
  unfold bigW printedW
  rw [h1]
  refine sum_congr rfl fun c hc => ?_
  have h2 : Ico (max m₁ (m₂ - 2)) c = Icc (max m₁ (m₂ - 2)) (c - 1) := by
    have := (mem_Icc.1 hc).1
    ext b; simp only [mem_Ico, mem_Icc]; omega
  rw [h2, mul_assoc]

/-- **Lemma F.6, case C3**, with the printed `𝖶`. -/
theorem F6_coupling_printed (h : EvenSum a₂ a₃ a₄ a₅) (hc : CaseC3 a₂ a₃ a₄ a₅) :
    couplingSup (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0) (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) ≤
      3 / 2 + printedW (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅) := by
  obtain ⟨hRC, -, hC⟩ := (F6_coupling h).2.2 hc
  have hne : ¬NoChain 4 a₂ a₃ a₄ a₅ (-2) (-4) := fun hn => by
    obtain ⟨⟨p, hp, -⟩, -⟩ := hRC
    simp_all [NoChain]
  obtain ⟨hm, hn⟩ := (F3_types h hne).1.1 hRC
  rwa [bigW_eq_printedW hm hn] at hC

end VolumeGap
