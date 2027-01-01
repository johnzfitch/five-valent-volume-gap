/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`) for global polynomials: the partition with one interval.
-/
import HalfStrip.TrialsConv

namespace HalfStrip.Trial

open MeasureTheory Set Corner Filter Topology

/-- The partition with the breakpoints `0` and `1`. -/
theorem part_one : Part 1 fun i => (i : ℝ) := ⟨Nat.cast_zero, Nat.cast_one, fun i _ => by push_cast; linarith⟩

/-- The trial functions with global polynomials. -/
def IsPoly (D : ℕ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∃ P : ℕ → Polynomial ℝ, (∀ n, (P n).natDegree ≤ D ∧ (P n).eval 1 = 0) ∧ ∀ p, F p =
    Real.exp (-p.1) ^ 3 * (1 + Real.exp (-p.1) ^ 2 - 2 * Real.exp (-p.1) * Real.cos p.2) ^ 2 *
      ∑ n ∈ Finset.range (D + 1), (P n).eval (Real.exp (-p.1)) * Real.sin ((n + 1 / 2) * p.2)

/-- On the strip they are the trial functions of the partition with one interval. -/
theorem testGraph_poly (lam c : ℝ) (D : ℕ) : testGraph 0 (1 / 2) lam c (IsPoly D) = testGraph 0 (1 / 2) lam c (IsTr 1 (fun i => (i : ℝ)) D) := by
  refine Subset.antisymm ?_ ?_
  · rintro q ⟨F, ⟨P, hP, hF⟩, h1, h2⟩
    exact ⟨F, ⟨fun n y => (P n).eval y, fun n => ⟨fun _ _ => ⟨P n, (hP n).1, fun _ _ => rfl⟩, (hP n).2⟩, hF⟩, h1, h2⟩
  · rintro q ⟨F, ⟨P, hP, hF⟩, h1, h2⟩
    choose p hp1 hp2 using fun n => (hP n).1 0 one_pos
    have hI : Icc (((0 : ℕ) : ℝ)) (((0 + 1 : ℕ) : ℝ)) = Icc 0 1 := by norm_num
    rw [hI] at hp2
    have e : ∀ r ∈ strip, F r = tr D (fun n y => (p n).eval y) r := fun r hr => by
      rw [hF]
      unfold tr
      congr 1
      exact Finset.sum_congr rfl fun n _ => by rw [hp2 n _ (exp_mem (le_of_lt hr.1))]
    refine ⟨_, ⟨p, fun n => ⟨hp1 n, ?_⟩, fun _ => rfl⟩, ?_, ?_⟩
    · rw [← hp2 n 1 (right_mem_Icc.2 zero_le_one)]; exact (hP n).2
    · filter_upwards [h1, ae_restrict_mem measurableSet_strip] with r h3 hr
      rw [h3]; exact e r hr
    · filter_upwards [h2, ae_restrict_mem measurableSet_strip] with r h3 hr
      have h4 : F =ᶠ[𝓝 r] tr D (fun n y => (p n).eval y) := by
        filter_upwards [Op.isOpen_strip.mem_nhds hr] with s hs using e s hs
      rw [h3, stripL_mixed, mixed_congr h4, h4.eq_of_nhds]
      rfl

/-- Min-max over the trial functions with global polynomials. -/
theorem sInf_poly (lam : ℤ) (c : ℝ) (D k : ℕ) :
    sInf {y | 0 ≤ y ∧ ∃ W : Submodule ℝ (H × H), (∀ q ∈ W, q ∈ testGraph 0 (1 / 2) lam c (IsPoly D)) ∧ Module.finrank ℝ W = k + 1 ∧
      ∀ q ∈ W, ‖q.2‖ ≤ y * ‖q.1‖} = minMaxValue (trSub part_one lam c D) k := by
  rw [testGraph_poly]
  rfl

theorem poly_rational {lam : ℤ} {c : ℝ} (hc : ∃ q : ℚ, c ^ 2 = q) (P Q : ℕ → Polynomial ℚ) (D : ℕ) :
    (∃ q : ℚ, ∫ p in strip, tr D (fun n y => ((P n).map (algebraMap ℚ ℝ)).eval y) p * tr D (fun n y => ((Q n).map (algebraMap ℚ ℝ)).eval y) p =
        q * (Real.pi / 2)) ∧
      ∃ q : ℚ, ∫ p in strip, stripL 0 (1 / 2) lam c (tr D fun n y => ((P n).map (algebraMap ℚ ℝ)).eval y) p *
        stripL 0 (1 / 2) lam c (tr D fun n y => ((Q n).map (algebraMap ℚ ℝ)).eval y) p = q * (Real.pi / 2) :=
  tr_rational hc part_one (fun i _ => ⟨i, by simp⟩) (fun n _ _ => ⟨P n, fun _ _ => rfl⟩) (fun n _ _ => ⟨Q n, fun _ _ => rfl⟩) D

end HalfStrip.Trial
