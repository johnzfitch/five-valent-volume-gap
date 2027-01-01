/-
"Six Coefficients of One Level" (`uniform_gap/growth/patterns/waves/six.tex`): Theorems 1.1 and 1.2, from the phase rule.
-/
import SixCoefficients.Corrections
import HearingSpins.Phases
import PhaseRule.Main
import SixCoefficients.MainShape

namespace SixCoefficients

open HalfStrip FixedDifferences FreeEnd PhaseRule HearingSpins Set Filter Topology

open MainLevel MainShape Asymptotics

/-- The step from the expansion in the level to the expansion in `1 / L`. -/
private theorem close_two {m dn : ℕ} {lam : ℤ} {q : ℕ × ℕ} {s : ℝ → ℝ} (hpar : (lam - dn) % 2 = 0) (hq : IsRecord dn q) (hs : Close m dn lam q s) :
    (fun c => beta m dn lam q / s c - (len c - firstCorr m dn lam q.1 + secondCorr m dn lam q.1 * beta m dn lam q ^ 2 /
      (len c - firstCorr m dn lam q.1) ^ 2)) =O[𝓝[>] 0] fun c => (len c)⁻¹ ^ 4 := by
  set β := beta m dn lam q
  set C := firstCorr m dn lam q.1
  set b := secondCorr m dn lam q.1
  have hsl := hs.le_inv_len
  have hp : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < s c := (hs.zero hq).eventually self_mem_nhdsWithin
  have hM : Tendsto (fun c => len c - C) (𝓝[>] 0) atTop := tendsto_atTop_add_const_right _ _ Rule.len_atTop
  have h1 : (fun c => β / s c - (len c - C) - b * s c ^ 2) =O[𝓝[>] 0] fun c => (len c)⁻¹ ^ 4 := by
    refine ((hs.expansion hpar hq 2).trans (hsl.pow 4)).congr_left fun c => ?_
    rw [Finset.sum_range_succ, Finset.sum_range_one, coeffD_zero hpar hq.1 hq.2]
    simp only [secondCorr, C, β, b]
    ring
  have h2 : (fun c => β / s c - (len c - C)) =O[𝓝[>] 0] fun c => (len c)⁻¹ ^ 2 := by
    refine ((hs.expansion hpar hq 1).trans (hsl.pow 2)).congr_left fun c => ?_
    rw [Finset.sum_range_one, coeffD_zero hpar hq.1 hq.2]
    simp only [C, β]
    ring
  have h3 : (fun c => (len c - C)⁻¹) =O[𝓝[>] 0] fun c => (len c)⁻¹ := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [Rule.len_atTop.eventually_ge_atTop (2 * |C| + 1)] with c hc
    have := le_abs_self C
    have := abs_nonneg C
    rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), inv_eq_one_div, inv_eq_one_div,
      ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h4 : (fun c => s c - β / (len c - C)) =O[𝓝[>] 0] fun c => (len c)⁻¹ ^ 4 := by
    refine ((hsl.mul h3).mul h2).neg_left.congr' ?_ (Eventually.of_forall fun c => by ring)
    filter_upwards [hp, hM.eventually_gt_atTop 0] with c h5 h6
    field_simp
    ring
  have h5 : (fun c => s c + β / (len c - C)) =O[𝓝[>] 0] fun _ => (1 : ℝ) := by
    refine (((hs.zero hq).mono_right nhdsWithin_le_nhds).add ((tendsto_const_nhds (x := β)).div_atTop hM)).isBigO_one ℝ
  have h6 := ((h4.mul h5).const_mul_left b)
  refine (h1.add (h6.congr_right fun c => mul_one _)).congr_left fun c => ?_
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-! ### FROZEN statements -/

/-- **Theorem 1.1**: `a / σ = L - C_r + b_r a² / (L - C_r)² + O(L⁻⁴)`, `a = β`, for the record of each level. -/
theorem two_corrections {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ q : ℕ → ℕ × ℕ, Function.Injective q ∧ range q = {x | IsRecord dn x} ∧ (∀ i, beta m dn lam (q i) = endLevel m dn lam i) ∧
      ∀ i, ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀,
        |beta m dn lam (q i) / sigma m (dn / 2) lam (Even dn) c i - (len c - firstCorr m dn lam (q i).1 +
          secondCorr m dn lam (q i).1 * beta m dn lam (q i) ^ 2 / (len c - firstCorr m dn lam (q i).1) ^ 2)| ≤ C / len c ^ 4 := by
  obtain ⟨e, he⟩ := MainShape.exists_numbering hpar hmn
  refine ⟨fun i => e i, Subtype.val_injective.comp he.bij.1, ?_, fun i => (Rule.endLevel_eq he.bij he.mono i).symm, fun i => ?_⟩
  · ext x
    exact ⟨fun ⟨i, hi⟩ => hi ▸ (e i).2, fun hx => (he.bij.2 ⟨x, hx⟩).imp fun i hi => congrArg Subtype.val hi⟩
  · obtain ⟨C, hC⟩ := (close_two hpar (e i).2 (he.close i)).bound
    obtain ⟨c₀, h0, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hC.and (Rule.len_atTop.eventually_gt_atTop 0))
    refine ⟨C, c₀, h0, fun c hc => ?_⟩
    obtain ⟨h2, h3⟩ := h1 hc
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h2
    refine h2.trans_eq ?_
    rw [inv_pow, div_eq_mul_inv]

/-- The expansion (5) of one level: `a / σ - L = ∑_{h < 6} d_h σ^(2h) + O(σ^12)`, with `a > 0`. -/
def HasExpansion (o : Fin 4 → ℕ) (i : ℕ) (a : ℝ) (d : Fin 6 → ℝ) : Prop :=
  0 < a ∧ (fun c => a / spinSigma o c i - len c - ∑ h : Fin 6, d h * spinSigma o c i ^ (2 * (h : ℕ))) =O[𝓝[>] 0] fun c => spinSigma o c i ^ 12

/-- Each level has such an expansion. -/
theorem expansion_exists (o : Fin 4 → ℕ) (i : ℕ) : ∃ a d, HasExpansion o i a d := by
  obtain ⟨m, dn, lam, π, h, hmn⟩ := RulesFirst.exists_pattern' o
  have hpar := parity_of_pattern h
  obtain ⟨e, he⟩ := MainShape.exists_numbering hpar hmn
  refine ⟨beta m dn lam (e i), fun j => coeffD m dn lam (e i : ℕ × ℕ).1 j, Rule.beta_pos (e i).2, ?_⟩
  refine ((he.spin π h i).expansion hpar (e i).2 6).congr_left fun c => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => coeffD m dn lam (e i : ℕ × ℕ).1 j * spinSigma o c i ^ (2 * j))]

/-- An expansion gives the record and the coefficients of the phase. -/
private theorem read {o : Fin 4 → ℕ} {i : ℕ} {a : ℝ} {d : Fin 6 → ℝ} (h : HasExpansion o i a d) {m dn : ℕ} {lam : ℤ}
    {e : ℕ → {q // IsRecord dn q}} (he : Numbering m dn lam e) (π : Equiv.Perm (Fin 4)) (hπ : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3))) :
    a = beta m dn lam (e i) ∧ ∀ j : Fin 6, d j = coeffD m dn lam (e i : ℕ × ℕ).1 j := by
  have h1 := (he.spin π hπ i).coeffs (a := a) (d := fun j => if hj : j < 6 then d ⟨j, hj⟩ else 0) (N := 6) (parity_of_pattern hπ) (e i).2 (by norm_num)
    (h.2.congr_left fun c => by
      rw [← Fin.sum_univ_eq_sum_range (fun j => (if hj : j < 6 then d ⟨j, hj⟩ else 0) * spinSigma o c i ^ (2 * j))]
      simp)
  refine ⟨h1.1, fun j => ?_⟩
  have h2 := h1.2 j j.2
  simpa using h2

/-- **Theorem 1.2**: the leading number and the six coefficients determine the index and the spins up to order, shift and reflection, and for
half-odd common spin also the reflection. -/
theorem six_coefficients {o o' : Fin 4 → ℕ} {i i' : ℕ} {a : ℝ} {d : Fin 6 → ℝ} (h : HasExpansion o i a d) (h' : HasExpansion o' i' a d) :
    i = i' ∧ (HalfOdd o ↔ HalfOdd o') ∧ (SameShape o o' ∨ ReflectedShape o o') ∧ (HalfOdd o → SameShape o o') := by
  obtain ⟨m, dn, lam, π, hπ, hmn⟩ := RulesFirst.exists_pattern' o
  obtain ⟨m', dn', lam', π', hπ', hmn'⟩ := RulesFirst.exists_pattern' o'
  have hpar := parity_of_pattern hπ
  have hpar' := parity_of_pattern hπ'
  obtain ⟨e, he⟩ := MainShape.exists_numbering hpar hmn
  obtain ⟨e', he'⟩ := MainShape.exists_numbering hpar' hmn'
  obtain ⟨h1, h2⟩ := read h he π hπ
  obtain ⟨h1', h2'⟩ := read h' he' π' hπ'
  have hR := (e i).2
  have hR' := (e' i').2
  have hRR := frequency_of_secondCorr hpar hR.1 hR.2 hpar' hR'.1 hR'.2 ((h2 1).symm.trans (h2' 1))
  have hd : diffs m dn lam = diffs m' dn' lam' := diffs_of_coeffs hR.1 fun j hj => by
    have h3 := (h2 ⟨j, hj⟩).symm.trans (h2' ⟨j, hj⟩)
    rwa [← hRR] at h3
  have hdn : dn % 2 = dn' % 2 := by rw [← hR.2, ← hR'.2, hRR]
  have hodd : HalfOdd o ↔ HalfOdd o' := by rw [halfOdd_iff π hπ, halfOdd_iff π' hπ', Nat.odd_iff, Nat.odd_iff, hdn]
  have same : SameShape o o' → i = i' := fun hs => by
    obtain ⟨τ, hτ⟩ := pattern_same hs π hπ
    obtain ⟨h3, h4⟩ := read h' he τ hτ
    have h5 := frequency_of_secondCorr hpar hR.1 hR.2 hpar (e i').2.1 (e i').2.2 ((h2 1).symm.trans (h4 1))
    exact he.bij.1 (Subtype.ext (index_eq hR.1 h5 (h1.symm.trans h3)).1)
  have refl : ReflectedShape o o' → i = i' ∧ ¬HalfOdd o := fun hs => by
    obtain ⟨τ, hτ⟩ := pattern_reflected hs π hπ
    obtain ⟨e₂, he₂⟩ := MainShape.exists_numbering (parity_of_pattern hτ) hmn
    obtain ⟨h3, h4⟩ := read h' he₂ τ hτ
    have h5 := frequency_of_secondCorr hpar hR.1 hR.2 (parity_of_pattern hτ) (e₂ i').2.1 (e₂ i').2.2 ((h2 1).symm.trans (h4 1))
    obtain ⟨h6, h7⟩ := index_eq hR.1 h5 (h1.symm.trans h3)
    have hev : ¬HalfOdd o := fun ho => by
      have h8 := Nat.odd_iff.1 ((halfOdd_iff π hπ).1 ho)
      rw [← h5] at h7
      exact delta_neg_odd (m := m) (dn := dn) (lam := lam) (by omega) (hR.2.trans h8) h7.symm
    refine ⟨?_, hev⟩
    have hee : Even dn := Nat.not_odd_iff_even.1 (mt (halfOdd_iff π hπ).2 hev)
    have h9 := numbering_unique he he₂ fun L q hq => approx_neg hpar hee L hq
    subst h9
    exact he.bij.1 (Subtype.ext h6)
  have hshape := shape_cases π π' hπ hπ' hd
  exact ⟨hshape.elim same fun hs => (refl hs).1, hodd, hshape, fun ho => hshape.resolve_right fun hs => (refl hs).2 ho⟩

end SixCoefficients
