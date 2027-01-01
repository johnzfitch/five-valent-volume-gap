/-
Uniform convergence on compact `c`-intervals from convergence along sequences of grids, for functions of the grid with values in a metric
space.
-/
import HalfStrip.Uniform

namespace HalfStrip

open Set Filter Topology

variable {m dn : ℕ} {lam : ℤ} {X : Type*} [PseudoMetricSpace X] {f : ℕ → (Fin 4 → ℕ) → X} {g : ℝ → X}

theorem map_near (h : ∀ c, 0 < c → ∀ S o, Grids m dn lam c S o → Tendsto (fun k => f (S k) (o k)) atTop (𝓝 (g c))) {c : ℝ} (hc : 0 < c)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
      |ratio S o₂ o₃ - c| ≤ δ → dist (f S ![o₂, o₃, o₄, o₅]) (g c) ≤ ε :=
  uniform_of_grids (P := fun S o => dist (f S o) (g c) ≤ ε)
    fun S o ho => ((h c hc S o ho).eventually (Metric.closedBall_mem_nhds _ hε)).exists

/-- The limit is continuous in `c`. -/
theorem map_continuousOn (hpar : (lam - dn) % 2 = 0)
    (h : ∀ c, 0 < c → ∀ S o, Grids m dn lam c S o → Tendsto (fun k => f (S k) (o k)) atTop (𝓝 (g c))) : ContinuousOn g (Ioi 0) := by
  refine fun c hc => ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun ε hε => ?_)
  have hc : 0 < c := hc
  obtain ⟨δ, hδ, a₀, h1⟩ := map_near h hc (show 0 < ε / 3 by linarith)
  filter_upwards [Metric.ball_mem_nhds c (half_pos hδ), lt_mem_nhds hc] with x hx hx0
  obtain ⟨S, o, ho⟩ := exists_grids m dn lam hpar hx0
  have h2 := (h x hx0 S o ho).eventually (Metric.closedBall_mem_nhds _ (show 0 < ε / 3 by linarith))
  have h3 := ho.ratio.eventually (Metric.closedBall_mem_nhds _ (half_pos hδ))
  obtain ⟨k, h4, h5, h6⟩ := (h2.and (h3.and (ho.large.eventually_ge_atTop a₀))).exists
  rw [Real.dist_eq] at h5
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have h7 := h1 _ _ _ _ _ (ho.family k) h6 (by
    have := abs_sub_le (HalfStrip.ratio (S k) (o k 0) (o k 1)) x c
    linarith)
  have e : ![o k 0, o k 1, o k 2, o k 3] = o k := by funext i; fin_cases i <;> rfl
  rw [e] at h7
  have h8 := dist_triangle_left (g x) (g c) (f (S k) (o k))
  exact h8.trans_lt ((add_le_add h4 h7).trans_lt (by linarith))

/-- The convergence is uniform on compact intervals. -/
theorem map_uniform (hpar : (lam - dn) % 2 = 0)
    (h : ∀ c, 0 < c → ∀ S o, Grids m dn lam c S o → Tendsto (fun k => f (S k) (o k)) atTop (𝓝 (g c))) {c₀ c₁ : ℝ} (h0 : 0 < c₀)
    {ε : ℝ} (hε : 0 < ε) : ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
      ratio S o₂ o₃ ∈ Icc c₀ c₁ → dist (f S ![o₂, o₃, o₄, o₅]) (g (ratio S o₂ o₃)) ≤ ε := by
  have hloc : ∀ x ∈ Icc c₀ c₁, ∃ U ∈ 𝓝 x, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
      ratio S o₂ o₃ ∈ U → dist (f S ![o₂, o₃, o₄, o₅]) (g (ratio S o₂ o₃)) ≤ ε := by
    intro x hx
    have hx0 : 0 < x := h0.trans_le hx.1
    obtain ⟨δ, hδ, a₀, h1⟩ := map_near h hx0 (half_pos hε)
    have h2 := ((map_continuousOn hpar h).continuousAt (Ioi_mem_nhds hx0)).eventually (Metric.closedBall_mem_nhds _ (half_pos hε))
    refine ⟨_, Filter.inter_mem (Metric.closedBall_mem_nhds x hδ) h2, a₀, fun S o₂ o₃ o₄ o₅ hf ha hr => ?_⟩
    have h3 := h1 S o₂ o₃ o₄ o₅ hf ha (by simpa [Real.dist_eq] using hr.1)
    have h4 : dist (g (ratio S o₂ o₃)) (g x) ≤ ε / 2 := hr.2
    exact (dist_triangle_right _ _ _).trans ((add_le_add h3 h4).trans_eq (add_halves ε))
  choose! U hU a h1 using hloc
  obtain ⟨T, hT, hcov⟩ := isCompact_Icc.elim_nhds_subcover U hU
  obtain ⟨A, hA⟩ := (T.image a).bddAbove
  refine ⟨A, fun S o₂ o₃ o₄ o₅ hf ha hr => ?_⟩
  obtain ⟨x, hx, hxU⟩ := mem_iUnion₂.1 (hcov hr)
  exact h1 x (hT x hx) S o₂ o₃ o₄ o₅ hf ((hA (by simpa using ⟨x, hx, rfl⟩)).trans ha) hxU

end HalfStrip
