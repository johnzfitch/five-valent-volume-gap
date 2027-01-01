/-
"The Spectrum on the Half-Strip" (`uniform_gap/growth/strip/strip.tex`): the half-step family `m = 0`, `n = 1/2` with an odd shift `λ`.
-/
import HalfStrip.Family
import HalfStrip.Number
import HalfStrip.TrialsPoly

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology

/-! ### FROZEN definitions -/

/-- `σ_{k+1}(c, λ) = inf max ‖ℒ F‖ / ‖F‖` over the `(k+1)`-dimensional spaces of test functions, as in Section 1. -/
noncomputable def familySigma (lam c : ℝ) (k : ℕ) : ℝ :=
  sInf {x | 0 ≤ x ∧ ∃ W : Submodule ℝ (H × H), (∀ q ∈ W, q ∈ testGraph 0 (1 / 2) lam c IsWideCore) ∧ Module.finrank ℝ W = k + 1 ∧
    ∀ q ∈ W, ‖q.2‖ ≤ x * ‖q.1‖}

/-- The trial functions of (12) with global polynomials, `F = x³ H² ∑_{n ≤ D} P_n(x) sin((n + 1/2) t)` with `x = e^(-s)`,
`H = 1 + x² - 2x cos t`, `deg P_n ≤ D` and `P_n(1) = 0`. -/
def IsPolyTrial (D : ℕ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∃ P : ℕ → Polynomial ℝ, (∀ n, (P n).natDegree ≤ D ∧ (P n).eval 1 = 0) ∧ ∀ p, F p =
    Real.exp (-p.1) ^ 3 * (1 + Real.exp (-p.1) ^ 2 - 2 * Real.exp (-p.1) * Real.cos p.2) ^ 2 *
      ∑ n ∈ Finset.range (D + 1), (P n).eval (Real.exp (-p.1)) * Real.sin ((n + 1 / 2) * p.2)

/-- Min-max over the trial functions of (12). -/
noncomputable def polySigma (lam c : ℝ) (D k : ℕ) : ℝ :=
  sInf {x | 0 ≤ x ∧ ∃ W : Submodule ℝ (H × H), (∀ q ∈ W, q ∈ testGraph 0 (1 / 2) lam c (IsPolyTrial D)) ∧ Module.finrank ℝ W = k + 1 ∧
    ∀ q ∈ W, ‖q.2‖ ≤ x * ‖q.1‖}

/-- The spins (1) of the family: the outer pairs `(j, j)` and `(j - (λ+1)/4, j - (λ-1)/4)`, doubled; all positive, with an integral sum. -/
def IsHalfStep (lam : ℤ) (S o₂ o₃ o₄ o₅ : ℕ) : Prop :=
  IsFamily 0 1 lam S o₂ o₃ o₄ o₅ ∧ o₂ = o₃ ∧ o₅ = o₄ + 1

/-! ### Comparison with the numbers of the general theorem -/

theorem familySigma_eq {lam : ℤ} (hl : Odd lam) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    familySigma lam c k = sigma (0 : ℕ) ((1 : ℕ) / 2) lam (Even 1) c k := by
  rw [← minMax_family hl hc k, ← sInf_testGraph wide_zero wide_add wide_smul wide_smooth]
  rfl

theorem family_ratio_pos {S o₂ o₃ : ℕ} : 0 < ratio S o₂ o₃ := by unfold ratio pairSum; positivity

open SquareRootGrowth in
/-- A trial function of the earlier paper bounds `σ₁(c, 1)` from above. -/
theorem trial_bound {F : ℝ × ℝ → ℝ} (hF : IsTrial F) : 2 * familySigma 1 (√2) 0 ≤ 2 * stripNorm (stripOp (√2) F) / stripNorm F := by
  have hc : 0 < √2 := by positivity
  obtain ⟨h1, ⟨s₀, h2⟩, h3, h4, s, t, hs, ht, htp, hne⟩ := hF
  obtain ⟨q, hq, e1, e2⟩ := inDomain_of_contDiff h1 ⟨s₀, fun p hp h => h2 p.1 p.2 h hp.2.1 hp.2.2⟩ (fun t ht => h3 t ht.1 ht.2) h4 1 (√2)
  have hop : stripL 0 (1 / 2) 1 (√2) F = stripOp (√2) F := by
    funext p
    unfold stripL stripOp potential
    ring
  have hnorm : ∀ (u : H) (f : ℝ × ℝ → ℝ), u =ᵐ[volume.restrict strip] f → ‖u‖ = stripNorm f := fun u f huf => by
    have e : ‖u‖ ^ 2 = ∫ p in strip, f p ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [huf] with p hp
      rw [hp]; simp [pow_two]
    rw [stripNorm, ← Real.sqrt_sq (norm_nonneg u), e]
    rfl
  have hq0 : q.1 ≠ 0 := fun h0 => by
    have h5 : F =ᵐ[volume.restrict strip] fun _ => 0 := e1.symm.trans (by rw [h0]; exact Lp.coeFn_zero ℝ 2 _)
    have h6 : EqOn F (fun _ => 0) strip := Measure.eqOn_open_of_ae_eq h5 Op.isOpen_strip h1.continuous.continuousOn continuousOn_const
    exact hne (h6 ⟨hs, ht, htp⟩)
  have h7 := minMaxValue_zero_le (half_density hc hq)
  have h8 := familySigma_eq (lam := 1) odd_one hc 0
  have hpar := family_par (lam := 1) odd_one
  have h9 := (minMaxValue_eq (stripGraph_isClosed _ _ _ _ _) (fun g hg => stripGraph_closable _ _ _ _ _ hg)
    (stripGraph_compactDomain (m := 0) hpar hc) (sigma_isSingularList (m := 0) hpar hc)).2.1 0
  rw [stripGraph_ker hpar hc, zero_add, ← h8] at h9
  have hg : stripGraph (0 : ℕ) ((1 : ℕ) / 2) ((1 : ℤ) : ℝ) (√2) (Even 1) = stripGraph 0 (1 / 2) 1 (√2) False := by
    rw [family_cast, not_even_one', Nat.cast_zero, Int.cast_one]
  rw [hg] at h9
  rw [h9, hnorm q.1 F e1, hnorm q.2 _ e2, hop] at h7
  have h10 : 0 < stripNorm F := by rw [← hnorm q.1 F e1]; exact norm_pos_iff.2 hq0
  rw [Int.cast_one] at h7
  rw [le_div_iff₀ h10]
  linarith

/-! ### FROZEN statements -/

/-- **Theorem 1.1**, the operator: closable, bounded below in norm, with a compact graph domain, and the numbers `σ_k` are its positive
singular values. The two spaces of test functions have the same closure. -/
theorem family_operator {lam : ℤ} (hl : Odd lam) {c : ℝ} (hc : 0 < c) :
    (∀ g, ((0 : H), g) ∈ familyGraph lam c → g = 0) ∧ (∃ κ > 0, ∀ p ∈ familyGraph lam c, κ * ‖p.1‖ ≤ ‖p.2‖) ∧
      CompactDomain (familyGraph lam c) ∧ IsSingularList (familyGraph lam c) (familySigma lam c) ∧
      familyGraph lam c = stripGraph 0 (1 / 2) lam c False := by
  refine ⟨fun g hg => family_closable hc hg, family_below hl hc, ?_, ?_, familyGraph_eq hc⟩
  · rw [familyGraph_eq' hc]
    exact stripGraph_compactDomain (family_par hl) hc
  · rw [familyGraph_eq' hc, show familySigma lam c = _ from funext (familySigma_eq hl hc)]
    exact sigma_isSingularList (m := 0) (family_par hl) hc

/-- **Theorem 1.1**, `σ_k(c, λ)` is continuous in `c`. -/
theorem familySigma_continuous {lam : ℤ} (hl : Odd lam) (k : ℕ) : ContinuousOn (fun c => familySigma lam c k) (Ioi 0) := by
  exact (sigma_continuousOn (m := 0) (family_par hl) k).congr fun c hc => familySigma_eq hl hc k

/-- **Theorem 1.1**, the limits (4), uniformly for `c_a` in a compact positive interval. -/
theorem family_levels_uniform {lam : ℤ} (hl : Odd lam) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsHalfStep lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → ratio S o₂ o₃ ∈ Icc c₀ c₁ →
      |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) k / (2 * pairSum o₂ o₃) - familySigma lam (ratio S o₂ o₃) k| ≤ ε ∧
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) k / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) -
          2 * √2 / ratio S o₂ o₃ * familySigma lam (ratio S o₂ o₃) k| ≤ ε := by
  obtain ⟨a₀, h⟩ := levels_uniform_both (m := 0) (c₁ := c₁) (family_par hl) h0 k hε
  refine ⟨a₀, fun S o₂ o₃ o₄ o₅ hf ha hr => ?_⟩
  rw [familySigma_eq hl family_ratio_pos]
  exact h S o₂ o₃ o₄ o₅ hf.1 ha hr

/-- **Theorem 1.1**, the limits (4) for `c_a → c`. -/
theorem family_levels_limit {lam : ℤ} (hl : Odd lam) {c : ℝ} (hc : 0 < c) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsHalfStep lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → |ratio S o₂ o₃ - c| ≤ δ →
      |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) k / (2 * pairSum o₂ o₃) - familySigma lam c k| ≤ ε ∧
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) k / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) -
          2 * √2 / c * familySigma lam c k| ≤ ε := by
  obtain ⟨δ, hδ, a₀, h⟩ := levels_near_both (m := 0) (family_par hl) hc k hε
  refine ⟨δ, hδ, a₀, fun S o₂ o₃ o₄ o₅ hf ha hr => ?_⟩
  rw [familySigma_eq hl hc]
  exact h S o₂ o₃ o₄ o₅ hf.1 ha hr

/-- The number (5): `2 σ₁(√2, 1) < 3.09`. With `family_levels_limit` it is the limit of `q₁ / (J √j)` for `J ~ 2√j`. -/
theorem family_number : 2 * familySigma 1 (√2) 0 < 309 / 100 := by
  obtain ⟨F, hF, h⟩ := exists_trial_309
  exact (trial_bound hF).trans_lt h

/-- **Theorem 8.1** (convergence in operator norm): `R(c) = (ℒ* ℒ)⁻¹` exists and is compact, positive, injective and norm continuous in `c`, and
`R_a = P_a (A_a* A_a)⁻¹ P_a*` is close to `R(c_a)` in norm, uniformly for `c_a` in compact subintervals of `(0, ∞)`. -/
theorem family_norm_convergence {lam : ℤ} (hl : Odd lam) :
    ∃ R : ℝ → H →L[ℝ] H, (∀ c, 0 < c → IsGramInverse (familyGraph lam c) (R c) ∧ IsCompactOperator (R c) ∧
        (∀ h, 0 ≤ inner ℝ (R c h) h) ∧ Function.Injective (R c)) ∧ ContinuousOn R (Ioi 0) ∧
      ∀ c₀ c₁ : ℝ, 0 < c₀ → ∀ ε > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsHalfStep lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
        ratio S o₂ o₃ ∈ Icc c₀ c₁ →
          ∃ Ra : H →L[ℝ] H, IsGramInverse (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) Ra ∧ ‖Ra - R (ratio S o₂ o₃)‖ ≤ ε := by
  have hlim : ∀ c, 0 < c → ∀ S o, Grids 0 1 lam c S o → Tendsto (fun k => gridInverse (S k) (o k)) atTop (𝓝 (familyInverse lam c)) :=
    fun c hc S o h => gridInverse_tendsto hl hc h
  refine ⟨familyInverse lam, fun c hc => ?_, map_continuousOn (family_par hl) hlim, fun c₀ c₁ h0 ε hε => ?_⟩
  · have hR := familyInverse_spec hl hc
    obtain ⟨κ, hκ, hb⟩ := family_below hl hc
    have hb' : ∀ p ∈ familyGraph lam c, ‖p.1‖ ≤ κ⁻¹ * ‖p.2‖ := fun p hp => by
      rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]; exact hb p hp
    obtain ⟨R, hR1, hR2⟩ := exists_family_inverse hl hc
    refine ⟨hR, by rwa [hR.unique hb' hR1] at hR2, gramInverse_nonneg hR, ?_⟩
    rw [injective_iff_map_eq_zero]
    intro h h0
    refine family_dense lam c fun p hp => ?_
    obtain ⟨g, hg, h1⟩ := hR h
    rw [h0] at hg
    rw [← h1 p hp, family_closable hc hg, inner_zero_right]
  · obtain ⟨κ, hκ, a₁, h1⟩ := finite_below 1 lam (c₁ := c₁) h0
    obtain ⟨a₂, h2⟩ := map_uniform (c₁ := c₁) (family_par hl) hlim h0 hε
    refine ⟨max a₁ a₂, fun S o₂ o₃ o₄ o₅ hf ha hr => ⟨gridInverse S ![o₂, o₃, o₄, o₅], ?_, ?_⟩⟩
    · exact gridInverse_spec (o := ![o₂, o₃, o₄, o₅]) hκ (h1 S _ hf.1 ((le_max_left _ _).trans ha) hr)
    · rw [← dist_eq_norm]
      exact h2 S o₂ o₃ o₄ o₅ hf.1 ((le_max_right _ _).trans ha) hr

/-- **Proposition 9.1** (convergent upper bounds): the min-max values over (12) decrease in `D` to `σ_k(c, λ)`, uniformly on compact
`c`-intervals. The space (12) has the dimension `(D + 1) D`, so it is large enough as soon as `k + 1 ≤ (D + 1) D`. -/
theorem polySigma_converges {lam : ℤ} (hl : Odd lam) (k : ℕ) :
    (∀ c > 0, ∀ D D' : ℕ, k + 1 ≤ (D + 1) * D → D ≤ D' →
      familySigma lam c k ≤ polySigma lam c D' k ∧ polySigma lam c D' k ≤ polySigma lam c D k) ∧
    ∀ c₀ c₁ : ℝ, 0 < c₀ → ∀ ε > 0, ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ c ∈ Icc c₀ c₁, polySigma lam c D k ≤ familySigma lam c k + ε := by
  have h1 : ∀ c, familySigma lam c k = minMaxValue (Submodule.span ℝ (testGraph 0 (1 / 2) lam c IsWideCore)) k := fun c =>
    sInf_testGraph wide_zero wide_add wide_smul wide_smooth k
  have h2 : ∀ c D, polySigma lam c D k = minMaxValue (Trial.trSub Trial.part_one lam c D) k := fun c D => Trial.sInf_poly lam c D k
  have h3 := Trial.converges Trial.part_one hl k
  simp only [one_mul] at h3
  simp only [h1, h2]
  exact h3

/-- **Proposition 9.1**, the Gram matrices: for rational `c²` and trial functions (12) with rational coefficients, the inner products of the
functions and of their images are rational multiples of `π / 2`. -/
theorem polyTrial_rational {lam : ℤ} {c : ℝ} (hc : ∃ q : ℚ, c ^ 2 = q) {D : ℕ} (P Q : ℕ → Polynomial ℚ)
    (hP : ∀ n, (P n).natDegree ≤ D ∧ (P n).eval 1 = 0) (hQ : ∀ n, (Q n).natDegree ≤ D ∧ (Q n).eval 1 = 0) {F G : ℝ × ℝ → ℝ}
    (hF : ∀ p, F p = Real.exp (-p.1) ^ 3 * (1 + Real.exp (-p.1) ^ 2 - 2 * Real.exp (-p.1) * Real.cos p.2) ^ 2 *
      ∑ n ∈ Finset.range (D + 1), ((P n).map (algebraMap ℚ ℝ)).eval (Real.exp (-p.1)) * Real.sin ((n + 1 / 2) * p.2))
    (hG : ∀ p, G p = Real.exp (-p.1) ^ 3 * (1 + Real.exp (-p.1) ^ 2 - 2 * Real.exp (-p.1) * Real.cos p.2) ^ 2 *
      ∑ n ∈ Finset.range (D + 1), ((Q n).map (algebraMap ℚ ℝ)).eval (Real.exp (-p.1)) * Real.sin ((n + 1 / 2) * p.2)) :
    (∃ q : ℚ, ∫ p in strip, F p * G p = q * (Real.pi / 2)) ∧
      ∃ q : ℚ, ∫ p in strip, stripL 0 (1 / 2) lam c F p * stripL 0 (1 / 2) lam c G p = q * (Real.pi / 2) := by
  obtain rfl : F = Trial.tr D fun n y => ((P n).map (algebraMap ℚ ℝ)).eval y := funext hF
  obtain rfl : G = Trial.tr D fun n y => ((Q n).map (algebraMap ℚ ℝ)).eval y := funext hG
  exact Trial.poly_rational hc P Q D

end HalfStrip
