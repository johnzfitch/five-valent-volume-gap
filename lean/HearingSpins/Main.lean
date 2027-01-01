/-
"Hearing the Four Outer Spins" (`uniform_gap/growth/patterns/phase/inverse.tex`): Theorem 1.1 (one level determines the spins) and Theorem 5.1
(the first exponentially small term).
-/
import HearingSpins.Phases
import PhaseRule.Main
import HearingSpins.ExpMain

namespace HearingSpins

open HalfStrip FixedDifferences FreeEnd PhaseRule Set Filter Topology

/-! ### FROZEN definitions -/

/-- The bracket of Theorem 5.1: `Im 1/(κ² - 1) - 2r / (L + φ_r'(p)) · Im κ/(κ² - 1)²`, `κ = r + ip`, `r = R / 2`. -/
noncomputable def bracket (m dn : ℕ) (lam : ℤ) (L : ℝ) (R : ℕ) (p : ℝ) : ℝ :=
  (1 / (((R : ℂ) / 2 + p * Complex.I) ^ 2 - 1)).im -
    R / (L + phaseDeriv (triple m dn lam) (R / 2) p) * (((R : ℂ) / 2 + p * Complex.I) / (((R : ℂ) / 2 + p * Complex.I) ^ 2 - 1) ^ 2).im

/-! ### FROZEN statements -/

/-- **Theorem 5.1**: the level of a record `q i = (R, j)` is `y + ρ τ [⋯] + O(ρ² L^N)`, with the approximate level `y = R p` of the phase rule. The
numbering of the records is that of `PhaseRule.labelled`. -/
theorem first_exponential_term {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ q : ℕ → ℕ × ℕ, Function.Injective q ∧ range q = {x | IsRecord dn x} ∧ (∀ i, beta m dn lam (q i) = endLevel m dn lam i) ∧
      ∀ i, ∃ (N : ℕ) (C c₀ : ℝ), 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀, ∃ p ∈ Ioo (0 : ℝ) 1, IsApprox m dn lam (len c) (q i) ((q i).1 * p) ∧
        |sigma m (dn / 2) lam (Even dn) c i - ((q i).1 * p + c ^ 2 * (tau8 m dn lam / 8) * bracket m dn lam (len c) (q i).1 p)| ≤
          C * c ^ 4 * len c ^ N := by
  obtain ⟨e, he⟩ := SixCoefficients.MainShape.exists_numbering hpar hmn
  refine ⟨fun i => e i, Subtype.val_injective.comp he.bij.1, ?_, fun i => (Rule.endLevel_eq he.bij he.mono i).symm, fun i => ?_⟩
  · ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => (he.bij.2 ⟨x, hx⟩).imp fun i hi => congrArg Subtype.val hi⟩
  · exact ExpMain.all_second m dn lam e hpar hmn he i

/-- **Theorem 5.1**: the bracket is negative at the approximate levels of a record, for all large `L`. -/
theorem bracket_neg {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) {q : ℕ × ℕ} (hq : IsRecord dn q) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ p ∈ Ioo (0 : ℝ) 1, IsApprox m dn lam L q (q.1 * p) → bracket m dn lam L q.1 p < 0 := by
  have _ := hpar
  obtain ⟨a, ha, h⟩ := MainBracket.bracket_le (m := m) (lam := lam) hq
  obtain ⟨L₀, h1⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  refine ⟨L₀, fun L hL p hp hy => ((h1 L hL).1 p hp hy).trans_lt ?_⟩
  have := div_pos ha (h1 L hL).2
  linarith

/-- **Theorem 1.1**: two levels of two patterns are strictly ordered for all small `c`, unless the patterns and the indices agree. -/
theorem strictly_ordered (o o' : Fin 4 → ℕ) (i i' : ℕ) (h : ¬(SameShape o o' ∧ i = i')) : ∃ c₀ > (0 : ℝ),
    (∀ c ∈ Ioo 0 c₀, spinSigma o c i < spinSigma o' c i') ∨ ∀ c ∈ Ioo 0 c₀, spinSigma o' c i' < spinSigma o c i := by
  rcases MainOrder.ordered ExpMain.all_second o o' i i' h with h1 | h1
  · obtain ⟨c₀, h0, h2⟩ := MainOrder.exists_c₀ h1
    exact ⟨c₀, h0, .inl h2⟩
  · obtain ⟨c₀, h0, h2⟩ := MainOrder.exists_c₀ h1
    exact ⟨c₀, h0, .inr h2⟩

/-- **Theorem 1.1**: equality along a sequence `c → 0` determines the pattern and the index. -/
theorem one_level_determines {o o' : Fin 4 → ℕ} {i i' : ℕ} (h : ∃ᶠ c in 𝓝[>] (0 : ℝ), spinSigma o c i = spinSigma o' c i') :
    SameShape o o' ∧ i = i' := by
  by_contra h1
  rcases MainOrder.ordered ExpMain.all_second o o' i i' h1 with h2 | h2
  · exact h (h2.mono fun c h3 => h3.ne)
  · exact h (h2.mono fun c h3 => h3.ne')

/-- Among two different reflected patterns with integral common spin the one with the larger upper gap has the smaller levels, at every index. -/
theorem upper_gap_wins {x l h b : ℕ} (hJ : ¬HalfOdd ![x, x + l, x + l + h, x + l + h + b]) (hlb : l < b) (i : ℕ) : ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioo 0 c₀,
    spinSigma ![x, x + l, x + l + h, x + l + h + b] c i < spinSigma ![x, x + b, x + b + h, x + b + h + l] c i := by
  obtain ⟨m, dn, lam, π, hπ, hmn⟩ := RulesFirst.exists_pattern' ![x, x + l, x + l + h, x + l + h + b]
  have hr : ReflectedShape ![x, x + l, x + l + h, x + l + h + b] ![x, x + b, x + b + h, x + b + h + l] := by
    refine ⟨2 * x + l + h + b, Fin.revPerm, fun r => ?_⟩
    fin_cases r <;> simp [Fin.rev] <;> ring
  obtain ⟨τ, hτ⟩ := SixCoefficients.MainShape.pattern_reflected hr π hπ
  have hdn : Even dn := Nat.not_odd_iff_even.1 (mt (SixCoefficients.MainShape.halfOdd_iff π hπ).2 hJ)
  refine MainOrder.exists_c₀ (MainOrder.refl_lt ExpMain.all_second hπ hτ (hmn hdn) hdn i ?_)
  rw [tau_sorted π hπ]
  have h1 : (l : ℤ) < b := by exact_mod_cast hlb
  have h2 : (0 : ℤ) < b - l := by linarith
  have h3 : (0 : ℤ) < l + b := by linarith [Int.natCast_nonneg l]
  positivity

end HearingSpins
