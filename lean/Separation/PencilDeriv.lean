/-
Analytic perturbation theory: the derivative of a value of the pencil is the value of the derivative of the form on a vector of the kernel.
-/
import Separation.PencilFin

namespace Separation.Pencil

open Filter Topology Set ContinuousLinearMap Module

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

lemma clm_lim {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → E →L[ℝ] F} {f₀ : E →L[ℝ] F} {x : ℕ → E} {x₀ : E}
    (hf : Tendsto f atTop (𝓝 f₀)) (hx : Tendsto x atTop (𝓝 x₀)) : Tendsto (fun k => f k (x k)) atTop (𝓝 (f₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto (f₀, x₀)).comp (hf.prodMk_nhds hx)

/-- **The derivative of a branch**: `e' ⟪A x, x⟫ = ⟪(B' - θ₀ A') x, x⟫` for some `x ≠ 0` in the kernel. -/
theorem deriv_branch {A B : ℝ → G →L[ℝ] G} (hA : AnalyticAt ℝ A 0) (hB : AnalyticAt ℝ B 0) {θ₀ : ℝ} (h : Isolated (A 0) (B 0) θ₀) {e : ℝ → ℝ} {e' : ℝ} (he : HasDerivAt e e' 0) (h0 : e 0 = θ₀)
    (hk : ∀ᶠ t in 𝓝 0, finrank ℝ (ker (A t) (B t) (e t)) ≠ 0) :
    ∃ x ∈ ker (A 0) (B 0) θ₀, x ≠ 0 ∧ e' * inner ℝ (A 0 x) x = inner ℝ (deriv B 0 x) x - θ₀ * inner ℝ (deriv A 0 x) x := by
  obtain ⟨J, Θ, Ja, Θa, J0, Θ0, hJ, ε, hε, hs⟩ := split hA hB h
  have := h.fin
  have : ProperSpace (ker (A 0) (B 0) θ₀) := FiniteDimensional.proper_real _
  -- unit vectors for small `t`
  have ex : ∀ᶠ t in 𝓝 0, ∃ v : ker (A 0) (B 0) θ₀, ‖v‖ = 1 ∧ B t (J t v) = e t • A t (J t v) := by
    have c := Metric.continuousAt_iff'.1 he.continuousAt ε hε
    filter_upwards [hJ, hs, hk, c] with t t1 t2 t3 t4
    rw [Real.dist_eq, h0] at t4
    have h1 := t2 _ t4
    by_cases hb : eig (Θ t) (e t) = ⊥
    · rw [hb, finrank_bot] at h1
      exact (t3 h1).elim
    · obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      have hn : 0 < ‖v‖ := norm_pos_iff.2 hne
      have hv' : Θ t v = e t • v := sub_eq_zero.1 hv
      refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], ?_⟩
      simp only [t1, map_smul, hv']; rw [smul_comm]
  let s : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have s0 : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have sne : ∀ k, s k ≠ 0 := fun k => by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (s0.eventually ex)
  choose v v1 v2 using fun k => hN (N + k) (Nat.le_add_right _ _)
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (isCompact_sphere (0 : ker (A 0) (B 0) θ₀) 1).tendsto_subseq (x := v) fun k => by simp [v1 k]
  let r : ℕ → ℝ := fun k => s (N + φ k)
  have r0 : Tendsto r atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨s0.comp (tendsto_atTop_mono (fun k => Nat.le_add_left _ _) hφ.tendsto_atTop), Eventually.of_forall fun k => sne _⟩
  have r1 := r0.mono_right nhdsWithin_le_nhds
  have hxn : ‖x‖ = 1 := by simpa using hx
  refine ⟨x, x.2, fun h => by rw [Submodule.coe_eq_zero.1 h, norm_zero] at hxn; exact zero_ne_one hxn, ?_⟩
  -- the difference quotient of `B - e A`
  have dD : HasDerivAt (fun t => B t - e t • A t) (deriv B 0 - (θ₀ • deriv A 0 + e' • A 0)) 0 := by
    have := hB.differentiableAt.hasDerivAt.sub (he.smul hA.differentiableAt.hasDerivAt)
    rw [h0] at this; exact this
  have q := (dD.tendsto_slope).comp r0
  have w : Tendsto (fun k => J (r k) (v (φ k))) atTop (𝓝 (x : G)) := by
    have := clm_lim (Ja.continuousAt.tendsto.comp r1) hlim
    rw [J0] at this; exact this
  have lim := Filter.Tendsto.inner (𝕜 := ℝ) (clm_lim q w) (tendsto_const_nhds (x := (x : G)))
  have zero : ∀ k, inner ℝ ((slope (fun t => B t - e t • A t) 0 ∘ r) k (J (r k) (v (φ k)))) (x : G) = 0 := fun k => by
    have a1 : (B (r k) - e (r k) • A (r k)) (J (r k) (v (φ k))) = 0 := sub_eq_zero.2 (v2 (φ k))
    have a2 : inner ℝ ((B 0 - e 0 • A 0) (J (r k) (v (φ k)))) (x : G) = 0 := by
      have a3 : B 0 (x : G) = θ₀ • A 0 x := mem_ker.1 x.2
      rw [h0, sub_apply, smul_apply, inner_sub_left, h.symmB, a3, inner_smul_right, inner_smul_left, h.symmA]
      simp
    rw [Function.comp_apply, slope_def_module, smul_apply, sub_apply, a1, zero_sub, inner_smul_left, inner_neg_left, a2, neg_zero, mul_zero]
  have := tendsto_nhds_unique lim (tendsto_const_nhds.congr fun k => (zero k).symm)
  rw [sub_apply, add_apply, smul_apply, smul_apply, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left] at this
  simp only [conj_trivial] at this
  linarith

end Separation.Pencil
