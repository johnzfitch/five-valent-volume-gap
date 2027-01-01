/-
"Which Angular Modes Reach the Far End?" (`uniform_gap/growth/strip/modes.tex`): Theorem 1.1 and the iterated limit for the finite levels.
-/
import FreeEnd.Main
import HalfStrip.Main
import AngularModes.MainList

namespace AngularModes

open HalfStrip VolumeGap FreeEnd Filter Topology

/-! ### FROZEN definitions -/

/-- The set `E_k`: `n < k`, or `n ≥ |k|` with `n - k` even. -/
def modeSet (k : ℤ) (n : ℕ) : Prop := (n : ℤ) < k ∨ (|k| ≤ (n : ℤ) ∧ ((n : ℤ) - k) % 2 = 0)

open Classical in
/-- `(2n + 1) π (j + 1/2)` for `n ∈ E_k` and `(2n + 1) π (j + 1)` otherwise. -/
noncomputable def modeValue (k : ℤ) (q : ℕ × ℕ) : ℝ := (2 * q.1 + 1) * Real.pi * (q.2 + if modeSet k q.1 then 1 / 2 else 1)

/-- The number `i` in increasing order with multiplicity among the values; the index starts at `0`. -/
noncomputable def modeLevel (k : ℤ) (i : ℕ) : ℝ := sInf {x | (i : ℕ∞) < {q | modeValue k q ≤ x}.encard}

theorem modeValue_eq (k : ℤ) (q : ℕ × ℕ) : modeValue k q = Real.pi / 2 * MainList.num k q.1 q.2 := by
  rw [modeValue, MainList.num]
  by_cases h : modeSet k q.1
  · rw [ite_eq_left h, ite_eq_left (show (q.1 : ℤ) < k ∨ (|k| ≤ (q.1 : ℤ) ∧ ((q.1 : ℤ) - k) % 2 = 0) from h)]; push_cast; ring
  · rw [ite_eq_right h, ite_eq_right (show ¬((q.1 : ℤ) < k ∨ (|k| ≤ (q.1 : ℤ) ∧ ((q.1 : ℤ) - k) % 2 = 0)) from h)]; push_cast; ring

theorem modeLevel_eq (k : ℤ) (i : ℕ) : modeLevel k i = MainList.numLevel k i := by
  simp only [modeLevel, MainList.numLevel, modeValue_eq]

/-! ### FROZEN statements -/

/-- **Theorem 1.1**: `L σ_i(c, λ)`, `λ = 2k + 1`, tends to the number `i` of the list. -/
theorem low_spectrum (k : ℤ) (i : ℕ) :
    Tendsto (fun c => len c * familySigma ((2 * k + 1 : ℤ) : ℝ) c i) (𝓝[>] 0) (𝓝 (modeLevel k i)) := by
  rw [modeLevel_eq, ← MainList.endLevel_eq]
  exact MainList.tendsto_family k i

/-- The first limit is `π / 2` for `λ > 0` and `π` for `λ < 0`. -/
theorem modeLevel_zero (k : ℤ) : modeLevel k 0 = if 0 < 2 * k + 1 then Real.pi / 2 else Real.pi := by
  rw [modeLevel_eq, MainList.numLevel_zero]

/-- The first four limits for `λ = 1`, `-1` and `3`. -/
theorem first_four :
    (modeLevel 0 0 = 1 / 2 * Real.pi ∧ modeLevel 0 1 = 3 / 2 * Real.pi ∧ modeLevel 0 2 = 5 / 2 * Real.pi ∧ modeLevel 0 3 = 5 / 2 * Real.pi) ∧
    (modeLevel (-1) 0 = Real.pi ∧ modeLevel (-1) 1 = 3 / 2 * Real.pi ∧ modeLevel (-1) 2 = 2 * Real.pi ∧ modeLevel (-1) 3 = 3 * Real.pi) ∧
    modeLevel 1 0 = 1 / 2 * Real.pi ∧ modeLevel 1 1 = 3 / 2 * Real.pi ∧ modeLevel 1 2 = 3 / 2 * Real.pi ∧ modeLevel 1 3 = 5 / 2 * Real.pi := by
  simp only [modeLevel_eq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [MainList.numLevel_eq (y := 1) {(0, 0)} ∅ (by decide) (by decide) (by decide) (by decide)]; push_cast; ring
  · rw [MainList.numLevel_eq (y := 3) {(0, 0), (0, 1)} {(0, 0)} (by decide) (by decide) (by decide) (by decide)]; push_cast; ring
  · rw [MainList.numLevel_eq (y := 5) {(0, 0), (0, 1), (0, 2), (2, 0)} {(0, 0), (0, 1)} (by decide) (by decide) (by decide) (by decide)]
    push_cast; ring
  · rw [MainList.numLevel_eq (y := 5) {(0, 0), (0, 1), (0, 2), (2, 0)} {(0, 0), (0, 1)} (by decide) (by decide) (by decide) (by decide)]
    push_cast; ring
  · rw [MainList.numLevel_eq (y := 2) {(0, 0)} ∅ (by decide) (by decide) (by decide) (by decide)]; push_cast; ring
  · rw [MainList.numLevel_eq (y := 3) {(0, 0), (1, 0)} {(0, 0)} (by decide) (by decide) (by decide) (by decide)]; push_cast; ring
  · rw [MainList.numLevel_eq (y := 4) {(0, 0), (1, 0), (0, 1)} {(0, 0), (1, 0)} (by decide) (by decide) (by decide) (by decide)]; push_cast; ring
  · rw [MainList.numLevel_eq (y := 6) {(0, 0), (1, 0), (0, 1), (0, 2)} {(0, 0), (1, 0), (0, 1)} (by decide) (by decide) (by decide) (by decide)]
    push_cast; ring
  · rw [MainList.numLevel_eq (y := 1) {(0, 0)} ∅ (by decide) (by decide) (by decide) (by decide)]; push_cast; ring
  · rw [MainList.numLevel_eq (y := 3) {(0, 0), (0, 1), (1, 0)} {(0, 0)} (by decide) (by decide) (by decide) (by decide)]; push_cast; ring
  · rw [MainList.numLevel_eq (y := 3) {(0, 0), (0, 1), (1, 0)} {(0, 0)} (by decide) (by decide) (by decide) (by decide)]; push_cast; ring
  · rw [MainList.numLevel_eq (y := 5) {(0, 0), (0, 1), (1, 0), (0, 2)} {(0, 0), (0, 1), (1, 0)} (by decide) (by decide) (by decide) (by decide)]
    push_cast; ring

/-- The iterated limit for the finite levels: `log (1 / c²) · lim q₁ / a` tends to `π` for `λ > 0` and to `2π` for `λ < 0`. -/
theorem iterated_limit {lam : ℤ} (hl : Odd lam) {ε : ℝ} (hε : 0 < ε) : ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∃ δ > (0 : ℝ), ∃ a₀ : ℝ,
    ∀ S o₂ o₃ o₄ o₅ : ℕ, IsHalfStep lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → |ratio S o₂ o₃ - c| ≤ δ →
      |len c * (level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) 0 / pairSum o₂ o₃) - if 0 < lam then Real.pi else 2 * Real.pi| ≤ ε := by
  obtain ⟨k, rfl⟩ := hl
  have h1 := low_spectrum k 0
  rw [modeLevel_zero] at h1
  obtain ⟨c₀, hc₀, h2⟩ := MainList.exists_Ioo ((h1.eventually (Metric.closedBall_mem_nhds _ (by positivity : 0 < ε / 4))).and
    (MainList.tendsto_len.eventually_gt_atTop 0))
  refine ⟨c₀, hc₀, fun c hc => ?_⟩
  obtain ⟨h3, h4⟩ := h2 c hc
  obtain ⟨δ, hδ, a₀, h5⟩ := family_levels_limit (lam := 2 * k + 1) ⟨k, rfl⟩ hc.1 0 (ε := ε / (4 * len c)) (by positivity)
  refine ⟨δ, hδ, a₀, fun S o₂ o₃ o₄ o₅ hf ha hr => ?_⟩
  have h6 := (h5 S o₂ o₃ o₄ o₅ hf ha hr).1
  rw [dist_eq_norm, Real.norm_eq_abs] at h3
  set q := level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) 0
  set s := familySigma ((2 * k + 1 : ℤ) : ℝ) c 0
  have h7 : |2 * len c * (q / (2 * pairSum o₂ o₃) - s)| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * len c)]
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have h8 : len c * (q / pairSum o₂ o₃) - (if 0 < 2 * k + 1 then Real.pi else 2 * Real.pi) =
      2 * len c * (q / (2 * pairSum o₂ o₃) - s) + 2 * (len c * s - if 0 < 2 * k + 1 then Real.pi / 2 else Real.pi) := by
    have : pairSum o₂ o₃ ≠ 0 := by unfold pairSum; positivity
    split_ifs <;> field_simp <;> ring
  rw [h8]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul 2, abs_two]
  linarith

end AngularModes
