/-
"Which Wave at Zero?" (`masses.tex`), Sections 2 and 3: the real part of a holomorphic function of the energy divided by the energy. If the real part vanishes at
zero energy, all derivatives in the energy near a real point are bounded by the supremum of the function on a small disc, uniformly in the function.
-/
import Mathlib

namespace ZeroWaves.Cauchy

open Complex Metric Set Filter Topology
open scoped ComplexConjugate

theorem deriv_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) : HasDerivAt (fun s => (f s).re) f'.re x :=
  reCLM.hasFDerivAt.comp_hasDerivAt x h

theorem deriv_ofReal {f : ℝ → ℝ} {f' : ℂ} {x : ℝ} (h : HasDerivAt (fun s => (f s : ℂ)) f' x) : HasDerivAt f f'.re x := by
  have := deriv_re h
  simpa only [ofReal_re] using this

/-- `Re h(σ) / σ`, with the derivative at `σ = 0`. -/
noncomputable def Lo (h : ℂ → ℂ) (σ : ℝ) : ℝ := dslope (fun s : ℝ => (h s).re) 0 σ

theorem Lo_of_ne (h : ℂ → ℂ) {σ : ℝ} (hσ : σ ≠ 0) (h0 : (h 0).re = 0) : Lo h σ = (h σ).re / σ := by
  rw [Lo, dslope_of_ne _ hσ, slope_def_field]; simp [h0]

theorem Lo_zero (h : ℂ → ℂ) : Lo h 0 = deriv (fun s : ℝ => (h s).re) 0 := dslope_same _ _

/-- The holomorphic continuation of the real part. -/
noncomputable def rc (h : ℂ → ℂ) (ζ : ℂ) : ℂ := (h ζ + conj (h (conj ζ))) / 2

theorem rc_real (h : ℂ → ℂ) (σ : ℝ) : rc h σ = (h σ).re := by
  rw [rc, conj_ofReal, add_conj]; push_cast; ring

theorem conj_mem {σ₀ δ : ℝ} {ζ : ℂ} (hζ : ζ ∈ ball (σ₀ : ℂ) δ) : conj ζ ∈ ball (σ₀ : ℂ) δ := by
  rw [mem_ball, dist_eq] at hζ ⊢
  rwa [← RCLike.norm_conj, map_sub, conj_conj, conj_ofReal]

theorem rc_diff {h : ℂ → ℂ} {σ₀ δ : ℝ} (hd : DifferentiableOn ℂ h (ball σ₀ δ)) : DifferentiableOn ℂ (rc h) (ball σ₀ δ) := fun ζ hζ => by
  have h1 := (hd _ hζ).differentiableAt (isOpen_ball.mem_nhds hζ)
  have h2 := (hd _ (conj_mem hζ)).differentiableAt (isOpen_ball.mem_nhds (conj_mem hζ))
  have h3 : DifferentiableAt ℂ (fun ζ => conj (h (conj ζ))) ζ := by
    have := h2.conj_conj
    rwa [conj_conj] at this
  exact ((h1.add h3).div_const 2).differentiableWithinAt

theorem rc_bound {h : ℂ → ℂ} {σ₀ δ B : ℝ} (hb : ∀ ζ ∈ ball (σ₀ : ℂ) δ, ‖h ζ‖ ≤ B) : ∀ ζ ∈ ball (σ₀ : ℂ) δ, ‖rc h ζ‖ ≤ B := fun ζ hζ => by
  rw [rc, norm_div]
  have h1 := hb _ hζ
  have h2 := hb _ (conj_mem hζ)
  have h3 := norm_add_le (h ζ) (conj (h (conj ζ)))
  rw [RCLike.norm_conj] at h3
  simp only [RCLike.norm_ofNat]
  linarith

/-- A holomorphic continuation of `Lo h`, with its bound. -/
theorem exists_cont (σ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₁ > 0, ∃ c, 0 ≤ c ∧ ∀ (h : ℂ → ℂ) (B : ℝ), DifferentiableOn ℂ h (ball (σ₀ : ℂ) δ) →
    (∀ ζ ∈ ball (σ₀ : ℂ) δ, ‖h ζ‖ ≤ B) → (h 0).re = 0 → ∃ k : ℂ → ℂ, DifferentiableOn ℂ k (ball (σ₀ : ℂ) δ₁) ∧ (∀ ζ ∈ ball (σ₀ : ℂ) δ₁, ‖k ζ‖ ≤ c * B) ∧
      ∀ σ : ℝ, (σ : ℂ) ∈ ball (σ₀ : ℂ) δ₁ → k σ = Lo h σ := by
  by_cases h0 : σ₀ = 0
  · subst h0
    refine ⟨δ, hδ, δ⁻¹, by positivity, fun h B hd hb hz => ⟨dslope (rc h) 0, ?_, fun ζ hζ => ?_, fun σ hσ => ?_⟩⟩
    · rw [ofReal_zero] at *
      exact (differentiableOn_dslope (ball_mem_nhds _ hδ)).2 (by simpa using rc_diff (σ₀ := 0) (by simpa using hd))
    · have hr0 : rc h 0 = 0 := by have := rc_real h 0; rw [ofReal_zero] at this; rw [this, hz, ofReal_zero]
      rw [ofReal_zero] at hζ
      have hm : MapsTo (rc h) (ball 0 δ) (closedBall (rc h 0) B) := fun ζ hζ => by
        rw [hr0, mem_closedBall_zero_iff]
        exact rc_bound (σ₀ := 0) (by simpa using hb) ζ (by simpa using hζ)
      have := norm_dslope_le_div_of_mapsTo_ball (by simpa using rc_diff (σ₀ := 0) (by simpa using hd)) hm hζ
      rwa [div_eq_inv_mul] at this
    · by_cases h1 : σ = 0
      · subst h1
        rw [Lo_zero, ofReal_zero, dslope_same]
        have h2 : HasDerivAt (rc h) (deriv (rc h) 0) ((0 : ℝ) : ℂ) := by
          have := (rc_diff (σ₀ := 0) hd).differentiableAt (ball_mem_nhds _ hδ)
          rw [ofReal_zero] at this ⊢
          exact this.hasDerivAt
        have h3 : HasDerivAt (fun s : ℝ => ((h s).re : ℂ)) (deriv (rc h) 0) 0 := by
          have := h2.comp_ofReal
          simpa only [rc_real] using this
        have h4 : HasDerivAt (fun s : ℝ => (h s).re) (deriv (rc h) 0).re 0 := deriv_ofReal h3
        have h5 : HasDerivAt (fun s : ℝ => ((h s).re : ℂ)) (((deriv (rc h) 0).re : ℝ) : ℂ) 0 := h4.ofReal_comp
        rw [h4.deriv]
        exact h3.unique h5
      · rw [Lo_of_ne h h1 hz, dslope_of_ne _ (by exact_mod_cast h1), slope_def_field, rc_real]
        have := rc_real h 0
        rw [ofReal_zero, hz] at this
        rw [this]; push_cast; ring
  · have h1 : 0 < |σ₀| := abs_pos.2 h0
    have hs : ball (σ₀ : ℂ) (min δ (|σ₀| / 2)) ⊆ ball (σ₀ : ℂ) δ := ball_subset_ball (min_le_left _ _)
    have hn : ∀ ζ ∈ ball (σ₀ : ℂ) (min δ (|σ₀| / 2)), |σ₀| / 2 ≤ ‖ζ‖ := fun ζ hζ => by
      have h2 := (mem_ball.1 hζ).trans_le (min_le_right _ _)
      rw [dist_comm, dist_eq] at h2
      have h3 := norm_sub_norm_le (σ₀ : ℂ) ζ
      rw [norm_real, Real.norm_eq_abs] at h3
      linarith
    refine ⟨min δ (|σ₀| / 2), by positivity, 2 / |σ₀|, by positivity, fun h B hd hb hz => ⟨fun ζ => rc h ζ / ζ, ?_, fun ζ hζ => ?_, fun σ hσ => ?_⟩⟩
    · exact ((rc_diff hd).mono hs).fun_div differentiableOn_id fun ζ hζ h2 => by
        have := hn ζ hζ
        have h2 : ζ = 0 := h2
        rw [h2, norm_zero] at this; linarith
    · rw [norm_div]
      have h2 := rc_bound hb ζ (hs hζ)
      have h3 := hn ζ hζ
      have hB : 0 ≤ B := (norm_nonneg _).trans h2
      calc _ ≤ B / (|σ₀| / 2) := by gcongr
        _ = _ := by field_simp
    · have h2 := hn σ hσ
      have h3 : σ ≠ 0 := fun h => by rw [h, ofReal_zero, norm_zero] at h2; linarith
      show rc h σ / σ = _
      rw [rc_real, Lo_of_ne h h3 hz]; push_cast; rfl

/-- The derivatives along the real line. -/
theorem iter_real {k : ℂ → ℂ} {f : ℝ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hk : DifferentiableOn ℂ k U) (h : ∀ σ : ℝ, (σ : ℂ) ∈ U → k σ = f σ) (N : ℕ) :
    ∀ σ : ℝ, (σ : ℂ) ∈ U → iteratedDeriv N k σ = iteratedDeriv N f σ := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    intro σ hσ
    have h1 : DifferentiableAt ℂ (iteratedDeriv N k) σ := by
      rw [iteratedDeriv_eq_iterate]
      have : AnalyticAt ℂ k σ := hk.analyticOnNhd hU _ hσ
      exact (this.iterated_deriv N).differentiableAt
    have h2 := h1.hasDerivAt.comp_ofReal
    have h3 : (fun s : ℝ => iteratedDeriv N k s) =ᶠ[𝓝 σ] fun s : ℝ => ((iteratedDeriv N f s : ℝ) : ℂ) := by
      filter_upwards [(hU.preimage continuous_ofReal).mem_nhds hσ] with s hs using ih s hs
    have h4 := h2.congr_of_eventuallyEq h3.symm
    have h5 : HasDerivAt (iteratedDeriv N f) (deriv (iteratedDeriv N k) σ).re σ := deriv_ofReal h4
    rw [iteratedDeriv_succ, iteratedDeriv_succ, h5.deriv]
    exact h4.unique h5.ofReal_comp

/-- **All derivatives in the energy are bounded by the supremum.** -/
theorem bounds (σ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > 0, ∃ c : ℕ → ℝ, (∀ N, 0 ≤ c N) ∧ ∀ (h : ℂ → ℂ) (B : ℝ), DifferentiableOn ℂ h (ball (σ₀ : ℂ) δ) →
    (∀ ζ ∈ ball (σ₀ : ℂ) δ, ‖h ζ‖ ≤ B) → (h 0).re = 0 → ∀ σ ∈ ball σ₀ ρ, AnalyticAt ℝ (Lo h) σ ∧ ∀ N, |iteratedDeriv N (Lo h) σ| ≤ c N * B := by
  obtain ⟨δ₁, h1, c, hc, h2⟩ := exists_cont σ₀ hδ
  refine ⟨δ₁ / 2, by positivity, fun N => N.factorial * c / (δ₁ / 4) ^ N, fun N => by positivity, fun h B hd hb hz σ hσ => ?_⟩
  obtain ⟨k, k1, k2, k3⟩ := h2 h B hd hb hz
  have hσ' : dist (σ : ℂ) σ₀ < δ₁ / 2 := by rw [dist_eq, ← ofReal_sub, norm_real]; exact hσ
  have hs : closedBall (σ : ℂ) (δ₁ / 4) ⊆ ball (σ₀ : ℂ) δ₁ := fun ζ hζ => by
    have := dist_triangle ζ σ σ₀
    rw [mem_closedBall] at hζ
    rw [mem_ball]; linarith
  have hm : (σ : ℂ) ∈ ball (σ₀ : ℂ) δ₁ := hs (mem_closedBall_self (by positivity))
  refine ⟨?_, fun N => ?_⟩
  · have h4 : AnalyticAt ℝ (fun s : ℝ => (k s).re) σ :=
      (reCLM.analyticAt _).comp ((k1.analyticOnNhd isOpen_ball _ hm).restrictScalars.comp (ofRealCLM.analyticAt σ))
    refine h4.congr ?_
    filter_upwards [(isOpen_ball.preimage continuous_ofReal).mem_nhds hm] with s hs
    rw [k3 s hs, ofReal_re]
  · have h5 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le N (by positivity : 0 < δ₁ / 4)
      ((k1.mono hs).diffContOnCl_ball subset_rfl) fun z hz => k2 z (hs (sphere_subset_closedBall hz))
    rw [iter_real isOpen_ball k1 k3 N σ hm, norm_real, Real.norm_eq_abs] at h5
    exact h5.trans (le_of_eq (by ring))

theorem Lo_add {h g : ℂ → ℂ} {σ : ℝ} (hh : σ = 0 → DifferentiableAt ℝ (fun s : ℝ => (h s).re) 0) (hg : σ = 0 → DifferentiableAt ℝ (fun s : ℝ => (g s).re) 0)
    (a b : ℝ) : Lo (fun ζ => a * h ζ + b * g ζ) σ = a * Lo h σ + b * Lo g σ := by
  have e : (fun s : ℝ => (a * h s + b * g s).re) = fun s : ℝ => a * (h s).re + b * (g s).re := by
    funext s; rw [add_re, re_ofReal_mul, re_ofReal_mul]
  by_cases h1 : σ = 0
  · subst h1
    rw [Lo_zero, Lo_zero, Lo_zero, e]
    exact (((hh rfl).hasDerivAt.const_mul a).add ((hg rfl).hasDerivAt.const_mul b)).deriv
  · simp only [Lo, dslope_of_ne _ h1, slope_def_field, add_re, re_ofReal_mul]
    ring

/-- The class of functions of the energy. -/
structure Cl (σ₀ δ : ℝ) (h : ℂ → ℂ) (B : ℝ) : Prop where
  diff : DifferentiableOn ℂ h (ball (σ₀ : ℂ) δ)
  bd : ∀ ζ ∈ ball (σ₀ : ℂ) δ, ‖h ζ‖ ≤ B
  re : (h 0).re = 0

theorem Cl.re_diff {σ₀ δ B : ℝ} {h : ℂ → ℂ} (H : Cl σ₀ δ h B) (h0 : (0 : ℝ) ∈ ball σ₀ δ) : DifferentiableAt ℝ (fun s : ℝ => (h s).re) 0 := by
  have h1 : ((0 : ℝ) : ℂ) ∈ ball (σ₀ : ℂ) δ := by rw [mem_ball, dist_eq, ← ofReal_sub, norm_real]; exact h0
  exact (deriv_re ((H.diff _ h1).differentiableAt (isOpen_ball.mem_nhds h1)).hasDerivAt.comp_ofReal).differentiableAt

theorem Cl.comb {σ₀ δ B B' : ℝ} {h g : ℂ → ℂ} (H : Cl σ₀ δ h B) (G : Cl σ₀ δ g B') (a b : ℝ) :
    Cl σ₀ δ (fun ζ => a * h ζ + b * g ζ) (|a| * B + |b| * B') where
  diff := (H.diff.const_mul _).add (G.diff.const_mul _)
  bd ζ hζ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    · exact H.bd ζ hζ
    · exact G.bd ζ hζ
  re := by rw [add_re, re_ofReal_mul, re_ofReal_mul, H.re, G.re]; ring

/-- **The estimate and the derivative in another variable.** -/
theorem master (σ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > 0, ∃ c : ℕ → ℝ, (∀ N, 0 ≤ c N) ∧
    (∀ (h : ℂ → ℂ) (B : ℝ), Cl σ₀ δ h B → ∀ σ ∈ ball σ₀ ρ, AnalyticAt ℝ (Lo h) σ ∧ ∀ N, |iteratedDeriv N (Lo h) σ| ≤ c N * B) ∧
    (∀ (h g : ℂ → ℂ) (B B' a b : ℝ), Cl σ₀ δ h B → Cl σ₀ δ g B' → ∀ σ ∈ ball σ₀ ρ, ∀ N,
      iteratedDeriv N (Lo fun ζ => a * h ζ + b * g ζ) σ = a * iteratedDeriv N (Lo h) σ + b * iteratedDeriv N (Lo g) σ) ∧
    ∀ (h h' : ℝ → ℂ → ℂ) (t M s₀ : ℝ), 0 < s₀ → (∀ s, |s| < s₀ → Cl σ₀ δ (h (t + s)) M) → Cl σ₀ δ (h' t) M →
      (∀ s, |s| < s₀ → ∀ ζ ∈ ball (σ₀ : ℂ) δ, ‖h (t + s) ζ - h t ζ - s * h' t ζ‖ ≤ M * s ^ 2) → ∀ σ ∈ ball σ₀ ρ, ∀ N,
        HasDerivAt (fun t => iteratedDeriv N (Lo (h t)) σ) (iteratedDeriv N (Lo (h' t)) σ) t := by
  obtain ⟨ρ, hρ, c, hc, h1⟩ := bounds σ₀ hδ
  have b1 : ∀ (h : ℂ → ℂ) (B : ℝ), Cl σ₀ δ h B → ∀ σ ∈ ball σ₀ (min ρ δ), AnalyticAt ℝ (Lo h) σ ∧ ∀ N, |iteratedDeriv N (Lo h) σ| ≤ c N * B :=
    fun h B H σ hσ => h1 h B H.diff H.bd H.re σ (ball_subset_ball (min_le_left _ _) hσ)
  have b2 : ∀ (h g : ℂ → ℂ) (B B' a b : ℝ), Cl σ₀ δ h B → Cl σ₀ δ g B' → ∀ σ ∈ ball σ₀ (min ρ δ), ∀ N,
      iteratedDeriv N (Lo fun ζ => a * h ζ + b * g ζ) σ = a * iteratedDeriv N (Lo h) σ + b * iteratedDeriv N (Lo g) σ := by
    intro h g B B' a b H G σ hσ N
    have e : (Lo fun ζ => a * h ζ + b * g ζ) =ᶠ[𝓝 σ] ((fun σ => a * Lo h σ) + fun σ => b * Lo g σ) := by
      filter_upwards [isOpen_ball.mem_nhds hσ] with s hs
      have hs := ball_subset_ball (min_le_right _ _) hs
      exact Lo_add (fun h0 => H.re_diff (h0 ▸ hs)) (fun h0 => G.re_diff (h0 ▸ hs)) a b
    have c1 : ContDiffAt ℝ N (Lo h) σ := (b1 h B H σ hσ).1.contDiffAt
    have c2 : ContDiffAt ℝ N (Lo g) σ := (b1 g B' G σ hσ).1.contDiffAt
    rw [e.iteratedDeriv_eq, iteratedDeriv_add (contDiffAt_const.mul c1) (contDiffAt_const.mul c2), iteratedDeriv_const_mul _ c1, iteratedDeriv_const_mul _ c2]
  refine ⟨min ρ δ, by positivity, c, hc, b1, b2, fun h h' t M s₀ hs₀ H H' hq σ hσ N => ?_⟩
  have H0 : Cl σ₀ δ (h t) M := by simpa using H 0 (by simpa using hs₀)
  have key : ∀ s, |s| < s₀ → |iteratedDeriv N (Lo (h (t + s))) σ - iteratedDeriv N (Lo (h t)) σ - s * iteratedDeriv N (Lo (h' t)) σ| ≤ c N * (M * s ^ 2) := fun s hs => by
    have k1 := (H s hs).comb H0 1 (-1)
    have k2 := k1.comb H' 1 (-s)
    have k3 : Cl σ₀ δ (fun ζ => ((1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * h (t + s) ζ + ((-1 : ℝ) : ℂ) * h t ζ) + ((-s : ℝ) : ℂ) * h' t ζ) (M * s ^ 2) :=
      ⟨k2.diff, fun ζ hζ => by
        have := hq s hs ζ hζ
        rwa [show ((1 : ℝ) : ℂ) * (((1 : ℝ) : ℂ) * h (t + s) ζ + ((-1 : ℝ) : ℂ) * h t ζ) + ((-s : ℝ) : ℂ) * h' t ζ = h (t + s) ζ - h t ζ - s * h' t ζ by push_cast; ring], k2.re⟩
    have k4 := (b1 _ _ k3 σ hσ).2 N
    rw [b2 _ _ _ _ 1 (-s) k1 H' σ hσ N, b2 _ _ _ _ 1 (-1) (H s hs) H0 σ hσ N] at k4
    refine le_trans (le_of_eq (congrArg _ ?_)) k4
    ring
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun s : ℝ => s ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (c N * M) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hs₀] with s hs
    have := key s (by simpa using hs)
    rw [Real.norm_eq_abs, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s), mul_assoc]
    exact this
  · simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num)

end ZeroWaves.Cauchy
