/-
From sequences of grids to uniform statements: Theorems 1.1 and 6.1 of "Four Outer Spins at Fixed Differences" (`patterns.tex`).
-/
import HalfStrip.Levels

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology

variable {m dn : ℕ} {lam : ℤ} {c : ℝ}

/-- A family has the parity of its pattern. -/
theorem IsFamily.parity {S o₂ o₃ o₄ o₅ : ℕ} (h : IsFamily m dn lam S o₂ o₃ o₄ o₅) : (lam - dn) % 2 = 0 := by
  obtain ⟨-, -, h1, h2, h3⟩ := h
  rcases abs_choice ((o₂ : ℤ) - o₃) with h4 | h4 <;> rcases abs_choice ((o₄ : ℤ) - o₅) with h5 | h5 <;> omega

/-- A property that holds eventually along each sequence of grids holds for all grids with `a` large and `c_a` near `c`. -/
theorem uniform_of_grids {P : ℕ → (Fin 4 → ℕ) → Prop}
    (hP : ∀ (S : ℕ → ℕ) (o : ℕ → Fin 4 → ℕ), Grids m dn lam c S o → ∃ k, P (S k) (o k)) :
    ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → |ratio S o₂ o₃ - c| ≤ δ →
      P S ![o₂, o₃, o₄, o₅] := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ k : ℕ, ∃ (S : ℕ) (o : Fin 4 → ℕ), IsFamily m dn lam S (o 0) (o 1) (o 2) (o 3) ∧ (k : ℝ) ≤ pairSum (o 0) (o 1) ∧
      |ratio S (o 0) (o 1) - c| ≤ 1 / ((k : ℝ) + 1) ∧ ¬ P S o := fun k => by
    obtain ⟨S, o₂, o₃, o₄, o₅, h2, h3, h4, h5⟩ := hcon (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat k
    exact ⟨S, ![o₂, o₃, o₄, o₅], h2, h3, h4, h5⟩
  choose S o h2 h3 h4 h5 using h1
  obtain ⟨k, hk⟩ := hP S o ⟨h2, tendsto_atTop_mono h3 tendsto_natCast_atTop_atTop, by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) h4 tendsto_one_div_add_atTop_nhds_zero_nat⟩
  exact h5 k hk

/-- The first of the two limits, for `c_a → c`. -/
theorem levels_near (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → |ratio S o₂ o₃ - c| ≤ δ →
      |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) - sigma m (dn / 2) lam (Even dn) c i| ≤ ε :=
  uniform_of_grids (P := fun S o => |level (spinMatrix S o) i / (2 * pairSum (o 0) (o 1)) - sigma m (dn / 2) lam (Even dn) c i| ≤ ε)
    fun _ _ h => (((h.limits hpar hc).2 i).eventually (Metric.closedBall_mem_nhds _ hε)).exists

/-- `σ_i` is continuous in `c`. -/
theorem sigma_continuousOn (hpar : (lam - dn) % 2 = 0) (i : ℕ) :
    ContinuousOn (fun c => sigma m (dn / 2) lam (Even dn) c i) (Ioi 0) := by
  refine fun c hc => ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun ε hε => ?_)
  have hc : 0 < c := hc
  obtain ⟨δ, hδ, a₀, h1⟩ := levels_near (m := m) hpar hc i (show 0 < ε / 3 by linarith)
  filter_upwards [Metric.ball_mem_nhds c (half_pos hδ), lt_mem_nhds hc] with x hx hx0
  obtain ⟨S, o, h⟩ := exists_grids m dn lam hpar hx0
  have h2 := ((h.limits hpar hx0).2 i).eventually (Metric.closedBall_mem_nhds _ (show 0 < ε / 3 by linarith))
  have h3 := h.ratio.eventually (Metric.closedBall_mem_nhds _ (half_pos hδ))
  obtain ⟨k, h4, h5, h6⟩ := (h2.and (h3.and (h.large.eventually_ge_atTop a₀))).exists
  rw [Real.dist_eq] at h4 h5
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have h7 := h1 _ _ _ _ _ (h.family k) h6 (by
    have := abs_sub_le (HalfStrip.ratio (S k) (o k 0) (o k 1)) x c
    linarith)
  rw [Real.dist_eq]
  have h8 := abs_sub_le (sigma m (dn / 2) lam (Even dn) x i) (level (spinMatrix (S k) (o k)) i / (2 * pairSum (o k 0) (o k 1)))
    (sigma m (dn / 2) lam (Even dn) c i)
  rw [abs_sub_comm (sigma m (dn / 2) lam (Even dn) x i) (level _ i / _)] at h8
  exact h8.trans_lt ((add_le_add h4 h7).trans_lt (by linarith))

/-- The first of the two limits, uniformly on compact intervals. -/
theorem levels_uniform_first (hpar : (lam - dn) % 2 = 0) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → ratio S o₂ o₃ ∈ Icc c₀ c₁ →
      |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) - sigma m (dn / 2) lam (Even dn) (ratio S o₂ o₃) i| ≤ ε := by
  have hloc : ∀ x ∈ Icc c₀ c₁, ∃ U ∈ 𝓝 x, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
      ratio S o₂ o₃ ∈ U →
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) - sigma m (dn / 2) lam (Even dn) (ratio S o₂ o₃) i| ≤ ε := by
    intro x hx
    have hx0 : 0 < x := h0.trans_le hx.1
    obtain ⟨δ, hδ, a₀, h1⟩ := levels_near (m := m) hpar hx0 i (half_pos hε)
    have h2 := ((sigma_continuousOn (m := m) hpar i).continuousAt (Ioi_mem_nhds hx0)).eventually (Metric.closedBall_mem_nhds _ (half_pos hε))
    refine ⟨_, Filter.inter_mem (Metric.closedBall_mem_nhds x hδ) h2, a₀, fun S o₂ o₃ o₄ o₅ hf ha hr => ?_⟩
    have h3 := h1 S o₂ o₃ o₄ o₅ hf ha (by simpa [Real.dist_eq] using hr.1)
    have h4 : |sigma m (dn / 2) lam (Even dn) (ratio S o₂ o₃) i - sigma m (dn / 2) lam (Even dn) x i| ≤ ε / 2 := by
      simpa [Real.dist_eq] using hr.2
    rw [abs_sub_comm] at h4
    exact (abs_sub_le _ _ _).trans ((add_le_add h3 h4).trans_eq (add_halves ε))
  choose! U hU a h1 using hloc
  obtain ⟨T, hT, hcov⟩ := isCompact_Icc.elim_nhds_subcover U hU
  obtain ⟨A, hA⟩ := (T.image a).bddAbove
  refine ⟨A, fun S o₂ o₃ o₄ o₅ hf ha hr => ?_⟩
  obtain ⟨x, hx, hxU⟩ := mem_iUnion₂.1 (hcov hr)
  exact h1 x (hT x hx) S o₂ o₃ o₄ o₅ hf ((hA (by simpa using ⟨x, hx, rfl⟩)).trans ha) hxU

/-- A product of two approximations. -/
theorem mul_near {x y x₀ y₀ A B η ε : ℝ} (hx : |x - x₀| ≤ η) (hy : |y - y₀| ≤ η) (hA : |x₀| ≤ A) (hB : |y₀| ≤ B) (h1 : η ≤ 1)
    (h2 : η * (A + B + 1) ≤ ε) : |x * y - y₀ * x₀| ≤ ε := by
  have h0 : 0 ≤ η := (abs_nonneg _).trans hx
  have h3 : |x| ≤ A + 1 := by
    have := abs_add_le (x - x₀) x₀
    rw [sub_add_cancel] at this
    linarith
  calc |x * y - y₀ * x₀| = |x * (y - y₀) + y₀ * (x - x₀)| := by ring_nf
    _ ≤ |x| * |y - y₀| + |y₀| * |x - x₀| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ (A + 1) * η + B * η := add_le_add (mul_le_mul h3 hy (abs_nonneg _) ((abs_nonneg _).trans h3))
        (mul_le_mul hB hx (abs_nonneg _) ((abs_nonneg _).trans hB))
    _ = η * (A + B + 1) := by ring
    _ ≤ ε := h2

/-- Both limits, uniformly on compact intervals. -/
theorem levels_uniform_both (hpar : (lam - dn) % 2 = 0) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → ratio S o₂ o₃ ∈ Icc c₀ c₁ →
      |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) - sigma m (dn / 2) lam (Even dn) (ratio S o₂ o₃) i| ≤ ε ∧
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) -
          2 * √2 / ratio S o₂ o₃ * sigma m (dn / 2) lam (Even dn) (ratio S o₂ o₃) i| ≤ ε := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((sigma_continuousOn (m := m) hpar i).mono fun x (hx : x ∈ Icc c₀ c₁) => h0.trans_le hx.1)
  have hA0 : 0 ≤ |A| := abs_nonneg A
  have hB0 : 0 ≤ 2 * √2 / c₀ := by positivity
  set B := 2 * √2 / c₀ with hB
  set η := min (min 1 ε) (ε / (|A| + B + 1)) with hη
  have hη0 : 0 < η := lt_min (lt_min one_pos hε) (by positivity)
  obtain ⟨a₁, h1⟩ := levels_uniform_first (m := m) (c₁ := c₁) hpar h0 i hη0
  obtain ⟨a₂, h2⟩ := scale_limit m dn lam (c₁ := c₁) h0 hη0
  refine ⟨max a₁ a₂, fun S o₂ o₃ o₄ o₅ hf ha hr => ?_⟩
  have h3 := h1 S o₂ o₃ o₄ o₅ hf ((le_max_left _ _).trans ha) hr
  have h4 := h2 S o₂ o₃ o₄ o₅ hf ((le_max_right _ _).trans ha) hr
  refine ⟨h3.trans ((min_le_left _ _).trans (min_le_right _ _)), ?_⟩
  have hp : (2 * pairSum o₂ o₃ : ℝ) ≠ 0 := by unfold pairSum; positivity
  have h5 := mul_near h3 h4 ((hA _ hr).trans (le_abs_self A)) (B := B) (by
    have hr0 : 0 < ratio S o₂ o₃ := h0.trans_le hr.1
    rw [abs_of_pos (by positivity), hB]
    exact div_le_div_of_nonneg_left (by positivity) h0 hr.1) ((min_le_left _ _).trans (min_le_left _ _))
    ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (div_mul_cancel₀ ε (by positivity)))
  rwa [div_mul_div_cancel₀ hp] at h5

/-- Both limits for `c_a → c`. -/
theorem levels_near_both (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → |ratio S o₂ o₃ - c| ≤ δ →
      |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) - sigma m (dn / 2) lam (Even dn) c i| ≤ ε ∧
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) -
          2 * √2 / c * sigma m (dn / 2) lam (Even dn) c i| ≤ ε := by
  obtain ⟨a₀, h1⟩ := levels_uniform_both (m := m) (c₀ := c / 2) (c₁ := 2 * c) hpar (half_pos hc) i (half_pos hε)
  have hcont := (sigma_continuousOn (m := m) hpar i).continuousAt (Ioi_mem_nhds hc)
  have hcont' : ContinuousAt (fun x => 2 * √2 / x * sigma m (dn / 2) lam (Even dn) x i) c :=
    (continuousAt_const.div continuousAt_id hc.ne').mul hcont
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (((hcont.eventually (Metric.closedBall_mem_nhds _ (half_pos hε))).and
    (hcont'.eventually (Metric.closedBall_mem_nhds _ (half_pos hε)))).and (Icc_mem_nhds (half_lt_self hc) (lt_two_mul_self hc)))
  refine ⟨δ / 2, half_pos hδ, a₀, fun S o₂ o₃ o₄ o₅ hf ha hr => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := h2 (ratio S o₂ o₃) (by rw [Metric.mem_ball, Real.dist_eq]; linarith)
  simp only [Real.dist_eq] at h3 h4
  obtain ⟨h6, h7⟩ := h1 S o₂ o₃ o₄ o₅ hf ha h5
  exact ⟨(abs_sub_le _ _ _).trans ((add_le_add h6 h3).trans_eq (add_halves ε)),
    (abs_sub_le _ _ _).trans ((add_le_add h7 h4).trans_eq (add_halves ε))⟩

end HalfStrip
