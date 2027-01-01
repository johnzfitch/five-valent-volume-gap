/-
The first level for half-odd common spin with the error `O(L⁻³)`. This is Corollary 1.2 of "One Phase for the Low Levels"
(`uniform_gap/one_phase/one_phase.tex`). `second_term` has the error `o(L⁻²)`. At the end stands the harmonic cost in Corollary 11.3 of that paper.
-/
import ThreeHarmonic.Main

namespace ThreeHarmonic

open HalfStrip VolumeGap FreeEnd FixedDifferences Filter Topology

/-- A length `a / f = L + s + O(L⁻²)` gives `f = a / L - a s / L² + O(L⁻³)`. -/
theorem cubic_of_length {f : ℝ → ℝ} {a s C : ℝ} (ha : 0 < a) (hf : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < f c)
    (h : ∀ᶠ c in 𝓝[>] (0 : ℝ), |a / f c - (len c + s)| ≤ C / len c ^ 2) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), |f c - (a / len c - a * s / len c ^ 2)| ≤ 2 * a * (|C| + s ^ 2 + |s| * |C|) / len c ^ 3 := by
  filter_upwards [hf, h, PhaseRule.Rule.len_atTop.eventually_ge_atTop (1 + 2 * |s| + 2 * |C|)] with c h1 h2 h3
  set L := len c with hL
  have hs := abs_nonneg s
  have hC := abs_nonneg C
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
  set X := a / f c with hX
  set e := X - (L + s) with he
  have h4 : |e| * L ^ 2 ≤ |C| := by
    have h5 : |e| * L ^ 2 ≤ C := (le_div_iff₀ (by positivity)).1 h2
    exact h5.trans (le_abs_self C)
  have h5 : |e| ≤ |C| := by nlinarith [abs_nonneg e]
  have h6 : |e| * L ≤ |C| := by nlinarith [abs_nonneg e, mul_nonneg (abs_nonneg e) hL0.le]
  have h7 : L / 2 ≤ X := by
    have h8 := neg_abs_le e
    have h9 := neg_abs_le s
    linarith
  have hX0 : 0 < X := by linarith
  have hfX : f c = a / X := by rw [hX]; field_simp
  have key : f c - (a / L - a * s / L ^ 2) = a * (-(e * L) + s ^ 2 + s * e) / (X * L ^ 2) := by
    rw [hfX, eq_div_iff (by positivity)]
    have h8 : X = L + s + e := by rw [he]; ring
    field_simp
    rw [h8]; ring
  have hnum : |-(e * L) + s ^ 2 + s * e| ≤ |C| + s ^ 2 + |s| * |C| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_neg, abs_mul, abs_of_pos hL0]; exact h6
    · rw [abs_of_nonneg (sq_nonneg s)]
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left h5 hs
  rw [key, abs_div, abs_mul, abs_of_pos ha, abs_of_pos (by positivity : 0 < X * L ^ 2), div_le_div_iff₀ (by positivity) (by positivity)]
  have h8 : L ^ 3 ≤ 2 * (X * L ^ 2) := by nlinarith [sq_nonneg L]
  have h9 : 0 ≤ |C| + s ^ 2 + |s| * |C| := by positivity
  calc a * |-(e * L) + s ^ 2 + s * e| * L ^ 3 ≤ a * (|C| + s ^ 2 + |s| * |C|) * (2 * (X * L ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnum ha.le) h8 (by positivity) (by positivity)
    _ = 2 * a * (|C| + s ^ 2 + |s| * |C|) * (X * L ^ 2) := by ring

/-- **Corollary 1.2** of "One Phase for the Low Levels": `σ₁(c) = β₁ / L + (β₁ / L²) (5 log 2 - 4 + γ + ∑ H_{d_i}) + O(L⁻³)` for every pattern with
half-odd common spin, where `β₁ = π / 2` if an odd number of the three shifts are nonnegative and `β₁ = π` otherwise. -/
theorem second_term_cubic {p : Fin 3 → ℕ} {p₀ : ℕ} (hp : IsOdd p p₀) : ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀,
    |spinSigma (quad p p₀) c 0 - (lead p p₀ / len c +
      lead p p₀ / len c ^ 2 * (5 * Real.log 2 - 4 + Real.eulerMascheroniConstant + cost p p₀))| ≤ C / len c ^ 3 := by
  have hlen := hasLength hp
  obtain ⟨m, dn, lam, hpat, hodd⟩ : ∃ (m dn : ℕ) (lam : ℤ),
      HasPattern m dn lam (quad p p₀ 0) (quad p p₀ 1) (quad p p₀ 2) (quad p p₀ 3) ∧ Odd dn :=
    ⟨_, _, _, RulesFirst.hasPattern_of (c := p 2) (d := p₀) (hp.1 1).symm, by
      have h1 := hp.1 2
      have h2 := hp.2
      rw [Nat.odd_iff]; omega⟩
  have hpar : (lam - dn) % 2 = 0 := by
    obtain ⟨h1, h2, h3⟩ := hpat
    rcases abs_choice ((quad p p₀ 0 : ℤ) - quad p p₀ 1) with h4 | h4 <;> rcases abs_choice ((quad p p₀ 2 : ℤ) - quad p p₀ 3) with h5 | h5 <;> omega
  have hmn : Even dn → 2 * m ≤ dn := fun h => absurd h (Nat.not_even_iff_odd.2 hodd)
  have hsig : ∀ c : ℝ, 0 < c → spinSigma (quad p p₀) c 0 = sigma m (dn / 2) lam (Even dn) c 0 := fun c hc =>
    spinSigma_eq (Equiv.refl _) hpat hc 0
  obtain ⟨q, -, -, hq, h1⟩ := PhaseRule.effective_length hpar hmn
  obtain ⟨C, c₀, hc₀, h2⟩ := h1 0
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Set.Ioo 0 c₀ := Ioo_mem_nhdsGT hc₀
  -- the leading term
  have hlead : PhaseRule.beta m dn lam (q 0) = lead p p₀ := by
    rw [hq 0]
    refine tendsto_nhds_unique (FreeEnd.low_levels hpar hmn 0) (hlen.limit.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [hsig c hc]
  -- the shift of the length
  have hshift : PhaseRule.slope m dn lam (q 0).1 = PhaseRule.IntegralSorted.base - cost p p₀ := by
    refine tendsto_nhds_unique (f := fun c => lead p p₀ / spinSigma (quad p p₀) c 0 - len c) ?_ hlen.2
    have h3 : Tendsto (fun c => C / len c ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp PhaseRule.Rule.len_atTop)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
    filter_upwards [hev] with c hc
    have h4 := h2 c hc
    rw [hlead, ← hsig c hc.1] at h4
    rw [Real.dist_eq]
    convert h4 using 2
    ring
  have h3 : ∀ᶠ c in 𝓝[>] (0 : ℝ), |lead p p₀ / spinSigma (quad p p₀) c 0 - (len c + (PhaseRule.IntegralSorted.base - cost p p₀))| ≤ C / len c ^ 2 := by
    filter_upwards [hev] with c hc
    have h4 := h2 c hc
    rwa [hlead, ← hsig c hc.1, hshift] at h4
  obtain ⟨c₁, hc₁, h5⟩ := PhaseRule.Rule.exists_Ioo (cubic_of_length hlen.1 hlen.pos h3)
  refine ⟨2 * lead p p₀ * (|C| + (PhaseRule.IntegralSorted.base - cost p p₀) ^ 2 + |PhaseRule.IntegralSorted.base - cost p p₀| * |C|), c₁, hc₁,
    fun c hc => ?_⟩
  have h6 : lead p p₀ / len c + lead p p₀ / len c ^ 2 * (5 * Real.log 2 - 4 + Real.eulerMascheroniConstant + cost p p₀) =
      lead p p₀ / len c - lead p p₀ * (PhaseRule.IntegralSorted.base - cost p p₀) / len c ^ 2 := by
    rw [PhaseRule.IntegralSorted.base]; ring
  rw [h6]
  exact h5 c hc

/-- **Corollary 11.3** of "One Phase for the Low Levels", last sentence: the harmonic cost of the pattern `(B - 1/2, B, B + D - 1/2, B + D - 1/2)`,
`D = d / 2`, is `H_{2D - 1}`, and its leading number is `π / 2`. -/
theorem fixed_diameter_cost {d : ℕ} (hd : 1 ≤ d) : ∃ (p : Fin 3 → ℕ) (p₀ : ℕ), IsOdd p p₀ ∧ SameShape (quad p p₀) ![0, 1, d, d] ∧
    lead p p₀ = Real.pi / 2 ∧ cost p p₀ = harmonic (d - 1) := by
  rcases Nat.even_or_odd d with h | h
  · obtain ⟨k, hk⟩ := h
    have s0 : shift ![0, d, d] 1 0 = (d - 1 : ℕ) := by simp [shift, Fin.sum_univ_three]; omega
    have s1 : shift ![0, d, d] 1 1 = -1 := by simp [shift, Fin.sum_univ_three]; omega
    have s2 : shift ![0, d, d] 1 2 = -1 := by simp [shift, Fin.sum_univ_three]; omega
    refine ⟨![0, d, d], 1, ⟨fun i => ?_, by simp⟩, ⟨0, ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩, fun r => ?_⟩, ?_, ?_⟩
    · fin_cases i <;> simp <;> omega
    · fin_cases r <;> simp [quad]
    · have h1 : signs ![0, d, d] 1 = 1 := by
        rw [signs, Finset.card_eq_one]
        refine ⟨0, ?_⟩
        ext i; fin_cases i <;> simp [s0, s1, s2]
      rw [lead, h1, ite_eq_left odd_one]
    · rw [cost, Fin.sum_univ_three, s0, s1, s2]
      simp [cell]
  · obtain ⟨k, hk⟩ := h
    have s0 : shift ![1, d, d] 0 0 = (d - 1 : ℕ) := by simp [shift, Fin.sum_univ_three]; omega
    have s1 : shift ![1, d, d] 0 1 = 0 := by simp [shift, Fin.sum_univ_three]; omega
    have s2 : shift ![1, d, d] 0 2 = 0 := by simp [shift, Fin.sum_univ_three]; omega
    refine ⟨![1, d, d], 0, ⟨fun i => ?_, by simp⟩, ⟨0, ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩, fun r => ?_⟩, ?_, ?_⟩
    · fin_cases i <;> simp <;> omega
    · fin_cases r <;> simp [quad]
    · have h1 : signs ![1, d, d] 0 = 3 := by
        rw [signs, Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
        intro i _; fin_cases i <;> simp [s0, s1, s2]
      rw [lead, h1, ite_eq_left (by decide)]
    · rw [cost, Fin.sum_univ_three, s0, s1, s2]
      simp [cell]

end ThreeHarmonic
