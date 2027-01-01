/-
The analytic family, abstract part 4: from the values `θ = 1 / (1 + σ²)` of the pencil back to the singular values `σ`.
-/
import Separation.FamLocal

namespace Separation.Fam

open ContinuousLinearMap Module Pencil HalfStrip Separation.Copy Filter Topology Set

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
variable {Γ : ℝ → Submodule ℝ (H × H)} {t₀ : ℝ} {X Y : G →L[ℝ] H} {a b w : ℝ → H →L[ℝ] H}

/-- The value of the pencil for `σ`. -/
noncomputable def th (σ : ℝ) : ℝ := 1 / (1 + σ ^ 2)

/-- The singular value for `θ`. -/
noncomputable def si (θ : ℝ) : ℝ := √(1 / θ - 1)

lemma th_pos (σ : ℝ) : 0 < th σ := by unfold th; positivity

lemma th_lt {σ : ℝ} (h : 0 < σ) : th σ < 1 := by unfold th; rw [div_lt_one (by positivity)]; nlinarith

lemma si_th {σ : ℝ} (h : 0 < σ) : si (th σ) = σ := by
  unfold si th; rw [one_div_one_div, add_sub_cancel_left, Real.sqrt_sq h.le]

lemma si_iff {θ σ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hσ : 0 < σ) : si θ = σ ↔ θ = th σ := by
  constructor
  · rintro rfl
    unfold th si
    rw [Real.sq_sqrt (by rw [sub_nonneg, le_div_iff₀ h0]; linarith)]; field_simp; ring
  · rintro rfl; exact si_th hσ

lemma si_an {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : AnalyticAt ℝ si θ := by
  have h2 : 0 < 1 / θ - 1 := by rw [sub_pos, lt_div_iff₀ h0]; linarith
  have h3 : AnalyticAt ℝ (fun x : ℝ => 1 / x - 1) θ := (analyticAt_const.div analyticAt_id h0.ne').sub analyticAt_const
  have h4 : AnalyticAt ℝ (fun x : ℝ => Real.exp (1 / 2 * Real.log (1 / x - 1))) θ := (analyticAt_const.mul (h3.log h2)).rexp
  refine h4.congr ?_
  filter_upwards [h3.continuousAt.eventually_const_lt h2] with x hx
  unfold si
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]; ring_nf

lemma loc_of {N : ℝ → ℝ → ℕ} {t σ : ℝ} (n : ℕ) (hn : N t σ = n) (h : ∃ e : Fin n → ℝ → ℝ, (∀ i, AnalyticAt ℝ (e i) t ∧ e i t = σ) ∧ ∃ ε > 0, ∀ᶠ s in 𝓝 t, ∀ τ, |τ - σ| < ε → N s τ = (Finset.univ.filter fun i => e i s = τ).card) :
    Global.Loc N t σ := by
  subst hn; exact h

/-- **The local branches** of the singular values. -/
theorem Disp.loc (h : Disp Γ t₀ X Y a b w) {σ₀ : ℝ} (h0 : 0 < σ₀) : Global.Loc (fun t σ => finrank ℝ (singularSpace (Γ t) σ)) t₀ σ₀ := by
  classical
  have hb := branch h.anA h.anB h.symA h.symB (h.iso (th_pos σ₀).ne')
  have hn : finrank ℝ (singularSpace (Γ t₀) σ₀) = finrank ℝ (ker (aa X Y (a 0) (b 0) (w 0)) (bb X (a 0)) (th σ₀)) := by
    have := h.fin.self_of_nhds σ₀ h0
    rwa [add_zero] at this
  refine loc_of _ hn ?_
  obtain ⟨e, he, ε, hε, h1⟩ := hb
  have tr : Tendsto (fun t => t - t₀) (𝓝 t₀) (𝓝 0) := by
    have : ContinuousAt (fun t : ℝ => t - t₀) t₀ := by fun_prop
    simpa [ContinuousAt] using this
  have si0 : ∀ i, AnalyticAt ℝ (fun t => si (e i (t - t₀))) t₀ := fun i => by
    have a1 : AnalyticAt ℝ (fun t : ℝ => t - t₀) t₀ := analyticAt_id.sub analyticAt_const
    have a2 : AnalyticAt ℝ (fun t => e i (t - t₀)) t₀ := AnalyticAt.comp (g := e i) (f := fun t => t - t₀) (by rw [sub_self]; exact (he i).1) a1
    refine AnalyticAt.comp (g := si) (f := fun t => e i (t - t₀)) ?_ a2
    simp only [sub_self, (he i).2]
    exact si_an (th_pos _) (th_lt h0)
  refine ⟨fun i t => si (e i (t - t₀)), fun i => ⟨si0 i, by show si (e i (t₀ - t₀)) = σ₀; rw [sub_self, (he i).2, si_th h0]⟩, ?_⟩
  have ct : ContinuousAt th σ₀ := by
    unfold th; exact continuousAt_const.div (by fun_prop) (by positivity)
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 ct ε hε
  refine ⟨min δ σ₀, lt_min hδ h0, ?_⟩
  have h3 : ∀ᶠ η in 𝓝 0, ∀ i, 0 < e i η ∧ e i η < 1 := eventually_all.2 fun i =>
    ((he i).1.continuousAt.eventually_const_lt (by rw [(he i).2]; exact th_pos _)).and ((he i).1.continuousAt.eventually_lt_const (by rw [(he i).2]; exact th_lt h0))
  filter_upwards [tr.eventually h1, tr.eventually h3, tr.eventually h.fin] with t b1 b2 b3 σ hσ
  have hp : 0 < σ := by have := (abs_lt.1 (hσ.trans_le (min_le_right _ _))).1; linarith
  have c1 := b3 σ hp
  rw [add_sub_cancel] at c1
  rw [c1]
  refine (b1 (th σ) (h2 (hσ.trans_le (min_le_left _ _)))).trans (congrArg _ (Finset.filter_congr fun i _ => ?_))
  exact (si_iff (b2 i).1 (b2 i).2 hp).symm

/-- **The speed** of a branch. -/
theorem Disp.speed (h : Disp Γ t₀ X Y a b w) {a₁ b₁ w₁ κ : ℝ} (ha : ‖deriv a 0‖ ≤ a₁) (hb : ‖deriv b 0‖ ≤ b₁) (hw : ‖deriv w 0‖ ≤ w₁) (hκ : 0 < κ) {g : ℝ → ℝ}
    (hg : Global.Is (fun t σ => finrank ℝ (singularSpace (Γ t) σ)) g t₀) (h1 : κ ≤ g t₀) : |deriv g t₀| ≤ (3 * a₁ + 2 * b₁ + 2 * w₁) * (1 + 1 / κ ^ 2) * g t₀ := by
  obtain ⟨g1, g2, g3⟩ := hg
  set M := 3 * a₁ + 2 * b₁ + 2 * w₁ with hM
  have hM0 : 0 ≤ M := by have := (norm_nonneg _).trans ha; have := (norm_nonneg _).trans hb; have := (norm_nonneg _).trans hw; positivity
  have d1 : HasDerivAt (fun η => g (t₀ + η)) (deriv g t₀) 0 := by
    have := g1.differentiableAt.hasDerivAt
    exact HasDerivAt.comp_const_add t₀ 0 (by rwa [add_zero])
  have d2 : HasDerivAt (fun η => th (g (t₀ + η))) (-(2 * g t₀ * deriv g t₀) * th (g t₀) ^ 2) 0 := by
    unfold th
    refine ((hasDerivAt_const 0 (1 : ℝ)).div ((d1.pow 2).const_add 1) (by simp only [Pi.pow_apply]; positivity)).congr_deriv ?_
    simp only [add_zero, Pi.pow_apply]; push_cast; field_simp; ring
  have tr : Tendsto (fun η => t₀ + η) (𝓝 0) (𝓝 t₀) := by
    have : ContinuousAt (fun η : ℝ => t₀ + η) 0 := by fun_prop
    simpa [ContinuousAt] using this
  have k := h.bound (th_pos (g t₀)) d2 (by simp only [add_zero]) ha hb hw (by
    filter_upwards [tr.eventually g3, tr.eventually (g1.continuousAt.eventually_const_lt g2), h.fin] with η c1 c2 c3
    have := c3 _ c2
    exact fun hz => c1 (this.trans hz))
  rw [abs_mul, abs_neg, abs_mul, abs_of_pos (show 0 < 2 * g t₀ by positivity), abs_of_pos (show 0 < th (g t₀) ^ 2 by have := th_pos (g t₀); positivity)] at k
  have t0 := th_pos (g t₀)
  have k2 : 2 * g t₀ * |deriv g t₀| * th (g t₀) ≤ M := le_of_mul_le_mul_right (by rw [← hM] at k; nlinarith) t0
  have k3 : 2 * g t₀ * |deriv g t₀| ≤ M * (1 + g t₀ ^ 2) := by
    unfold th at k2; rw [mul_one_div, div_le_iff₀ (by positivity)] at k2; exact k2
  have k4 : 1 ≤ 1 / κ ^ 2 * g t₀ ^ 2 := by rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; gcongr
  have k5 : 2 * g t₀ * |deriv g t₀| ≤ g t₀ * (M * (1 + 1 / κ ^ 2) * g t₀) := by nlinarith [mul_le_mul_of_nonneg_left k4 hM0]
  have k6 : 0 ≤ g t₀ * |deriv g t₀| := by positivity
  exact le_of_mul_le_mul_left (by linarith) g2

end Separation.Fam
