/-
Tools for `connection`: solutions of `f'' = q f + h` on the right half-plane and a Grönwall bound for the data along a segment.
-/
import PhaseRule.EquationDefs
import PhaseRule.Ode

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- The right half-plane. -/
def RH : Set ℂ := {w | 0 < w.re}

theorem isOpen_RH : IsOpen RH := isOpen_lt continuous_const continuous_re

theorem convex_RH : Convex ℝ RH := convex_halfSpace_re_gt 0

/-- `f'' = q f + h` on the right half-plane. -/
def FSol (q h f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f RH ∧ ∀ w ∈ RH, deriv (deriv f) w = q w * f w + h w

/-- `f'' = q f` on the right half-plane. -/
def Sol (q f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f RH ∧ ∀ w ∈ RH, deriv (deriv f) w = q w * f w

theorem isSol_iff {m n lam ρ : ℝ} {E : ℂ} {f : ℂ → ℂ} : IsSol m n lam ρ E f ↔ Sol (fun w => coeff m n lam ρ w + E) f := Iff.rfl

theorem Sol.fsol {q f : ℂ → ℂ} (h : Sol q f) : FSol q 0 f := ⟨h.1, fun w hw => by simp [h.2 w hw]⟩

theorem hd1 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) {w : ℂ} (hw : w ∈ RH) : HasDerivAt f (deriv f w) w :=
  (hf.differentiableAt (isOpen_RH.mem_nhds hw)).hasDerivAt

theorem hd2 {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) {w : ℂ} (hw : w ∈ RH) : HasDerivAt (deriv f) (deriv (deriv f) w) w :=
  hd1 (hf.deriv isOpen_RH) hw

/-- Two derivatives of a linear combination. -/
theorem deriv_comb {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (hg : DifferentiableOn ℂ g RH) (a b : ℂ) {w : ℂ} (hw : w ∈ RH) :
    deriv (fun w => a * f w + b * g w) w = a * deriv f w + b * deriv g w :=
  (((hd1 hf hw).const_mul a).fun_add ((hd1 hg hw).const_mul b)).deriv

theorem deriv2_comb {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (hg : DifferentiableOn ℂ g RH) (a b : ℂ) {w : ℂ} (hw : w ∈ RH) :
    deriv (deriv fun w => a * f w + b * g w) w = a * deriv (deriv f) w + b * deriv (deriv g) w := by
  have h : deriv (fun w => a * f w + b * g w) =ᶠ[𝓝 w] fun w => a * deriv f w + b * deriv g w :=
    eventuallyEq_of_mem (isOpen_RH.mem_nhds hw) fun z hz => deriv_comb hf hg a b hz
  rw [h.deriv_eq, (((hd2 hf hw).const_mul a).fun_add ((hd2 hg hw).const_mul b)).deriv]

theorem diff_comb {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (hg : DifferentiableOn ℂ g RH) (a b : ℂ) :
    DifferentiableOn ℂ (fun w => a * f w + b * g w) RH := (hf.const_mul a).fun_add (hg.const_mul b)

theorem Sol.comb {q f g : ℂ → ℂ} (hf : Sol q f) (hg : Sol q g) (a b : ℂ) : Sol q fun w => a * f w + b * g w :=
  ⟨diff_comb hf.1 hg.1 a b, fun w hw => by rw [deriv2_comb hf.1 hg.1 a b hw, hf.2 w hw, hg.2 w hw]; ring⟩

theorem Sol.smul {q f : ℂ → ℂ} (hf : Sol q f) (a : ℂ) : Sol q fun w => a * f w := by
  simpa using hf.comb hf a 0

theorem deriv_smul (f : ℂ → ℂ) (a w : ℂ) : deriv (fun w => a * f w) w = a * deriv f w := deriv_const_mul_field a

theorem Sol.unique {q f g : ℂ → ℂ} (hq : DifferentiableOn ℂ q RH) (hf : Sol q f) (hg : Sol q g) {w : ℂ} (hw : w ∈ RH) (h0 : f w = g w)
    (h1 : deriv f w = deriv g w) : EqOn f g RH :=
  ode_unique isOpen_RH convex_RH.isPreconnected hq hf.1 hg.1 hf.2 hg.2 hw h0 h1

theorem deriv_eqOn {f g : ℂ → ℂ} (h : EqOn f g RH) : EqOn (deriv f) (deriv g) RH := fun _ hw =>
  (h.eventuallyEq_of_mem (isOpen_RH.mem_nhds hw)).deriv_eq

theorem exists_sol {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q RH) {w : ℂ} (hw : w ∈ RH) (a b : ℂ) : ∃ f, Sol q f ∧ f w = a ∧ deriv f w = b := by
  obtain ⟨f, h1, h2, h3, h4⟩ := ode_exists isOpen_RH convex_RH hq hw a b
  exact ⟨f, ⟨h1, h2⟩, h3, h4⟩

/-- Translation to the right. -/
theorem trans_mem {a w : ℂ} (ha : 0 ≤ a.re) (hw : w ∈ RH) : w + a ∈ RH := by
  have : 0 < w.re := hw
  show 0 < (w + a).re
  rw [add_re]; linarith

theorem Sol.translate {q f : ℂ → ℂ} (hf : Sol q f) {a : ℂ} (ha : 0 ≤ a.re) : Sol (fun w => q (w + a)) fun w => f (w + a) := by
  refine ⟨fun w hw => ((hd1 hf.1 (trans_mem ha hw)).comp_add_const w a).differentiableAt.differentiableWithinAt, fun w hw => ?_⟩
  have h : deriv (fun w => f (w + a)) = fun w => deriv f (w + a) := by ext z; exact deriv_comp_add_const f a z
  rw [h, deriv_comp_add_const, hf.2 _ (trans_mem ha hw)]

/-- The Grönwall bound for `y' = d g`, `g' = d (Q y + H)` on `[0, 1]`. -/
theorem gron {y g Q H : ℝ → ℂ} {d : ℂ} {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (d * g t) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (d * (Q t * y t + H t)) t) (hQ : ∀ t ∈ Icc (0 : ℝ) 1, ‖Q t‖ ≤ M)
    (hH : ∀ t ∈ Icc (0 : ℝ) 1, ‖H t‖ ≤ ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(y t, g t)‖ ≤ (‖(y 0, g 0)‖ + ‖d‖ * ε) * Real.exp (‖d‖ * (1 + M)) := by
  set K := ‖d‖ * (1 + M) with hK
  have hK0 : 0 ≤ K := by positivity
  have hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => (y t, g t)) (d * g t, d * (Q t * y t + H t)) t := fun t ht => (hy t ht).prodMk (hg t ht)
  have hb : ∀ t ∈ Ico (0 : ℝ) 1, ‖(d * g t, d * (Q t * y t + H t))‖ ≤ K * ‖(y t, g t)‖ + ‖d‖ * ε := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have h1 : ‖y t‖ ≤ ‖(y t, g t)‖ := norm_fst_le (y t, g t)
    have h2 : ‖g t‖ ≤ ‖(y t, g t)‖ := norm_snd_le (y t, g t)
    set N := ‖(y t, g t)‖
    have hN : 0 ≤ N := norm_nonneg _
    have hd := norm_nonneg d
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [norm_mul]
      calc ‖d‖ * ‖g t‖ ≤ ‖d‖ * N := by gcongr
        _ ≤ K * N + ‖d‖ * ε := by
          have : 0 ≤ ‖d‖ * M * N + ‖d‖ * ε := by positivity
          rw [hK]; nlinarith
    · rw [norm_mul]
      calc ‖d‖ * ‖Q t * y t + H t‖ ≤ ‖d‖ * (M * N + ε) := by
            gcongr
            refine (norm_add_le _ _).trans (add_le_add ?_ (hH t ht'))
            rw [norm_mul]
            exact mul_le_mul (hQ t ht') h1 (norm_nonneg _) hM
        _ ≤ K * N + ‖d‖ * ε := by
          have : 0 ≤ ‖d‖ * N := by positivity
          rw [hK]; nlinarith
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (fun t ht => (hF t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hF t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) le_rfl hb t ht
  refine h.trans ?_
  rw [sub_zero]
  have hde : 0 ≤ ‖d‖ * ε := by positivity
  refine (gronwallBound_mono (norm_nonneg _) hde hK0 ht.2).trans ?_
  by_cases hK' : K = 0
  · rw [hK', gronwallBound_K0]; simp
  · have hKp : 0 < K := lt_of_le_of_ne hK0 (Ne.symm hK')
    rw [gronwallBound_of_K_ne_0 hK']
    have h1 : (Real.exp (K * 1) - 1) / K ≤ Real.exp K := by
      rw [div_le_iff₀ hKp, mul_one]
      have h3 := Real.add_one_le_exp (-K)
      have h4 : Real.exp (-K) * Real.exp K = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos K]
    have h2 : ‖d‖ * ε / K * (Real.exp (K * 1) - 1) = ‖d‖ * ε * ((Real.exp (K * 1) - 1) / K) := by ring
    simp only [h2]
    rw [mul_one, add_mul] at *
    gcongr

/-- The size of the data `(f, f')` at a point. -/
noncomputable def dat (f : ℂ → ℂ) (w : ℂ) : ℝ := ‖(f w, deriv f w)‖

theorem dat_nonneg (f : ℂ → ℂ) (w : ℂ) : 0 ≤ dat f w := norm_nonneg _

theorem norm_le_dat (f : ℂ → ℂ) (w : ℂ) : ‖f w‖ ≤ dat f w := norm_fst_le (f w, deriv f w)

theorem norm_deriv_le_dat (f : ℂ → ℂ) (w : ℂ) : ‖deriv f w‖ ≤ dat f w := norm_snd_le (f w, deriv f w)

theorem dat_le {f : ℂ → ℂ} {w : ℂ} {r : ℝ} (h1 : ‖f w‖ ≤ r) (h2 : ‖deriv f w‖ ≤ r) : dat f w ≤ r := max_le h1 h2

theorem comp_line {f : ℂ → ℂ} {f' w₀ d : ℂ} {t : ℝ} (h : HasDerivAt f f' (w₀ + t • d)) :
    HasDerivAt (fun t : ℝ => f (w₀ + t • d)) (d * f') t := by
  have hγ : HasDerivAt (fun t : ℝ => w₀ + t • d) d t := by simpa using ((hasDerivAt_id t).smul_const d).const_add w₀
  exact h.scomp t hγ

/-- The Grönwall bound along a segment in the right half-plane. -/
theorem gron_path {q h f : ℂ → ℂ} (hf : FSol q h f) {w₀ w₁ : ℂ} (h0 : w₀ ∈ RH) (h1 : w₁ ∈ RH) {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hq : ∀ w ∈ segment ℝ w₀ w₁, ‖q w‖ ≤ M) (hh : ∀ w ∈ segment ℝ w₀ w₁, ‖h w‖ ≤ ε) {w : ℂ} (hw : w ∈ segment ℝ w₀ w₁) :
    dat f w ≤ (dat f w₀ + ‖w₁ - w₀‖ * ε) * Real.exp (‖w₁ - w₀‖ * (1 + M)) := by
  rw [segment_eq_image'] at hw hq hh
  obtain ⟨t, ht, rfl⟩ := hw
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, w₀ + t • (w₁ - w₀) ∈ RH := fun t ht =>
    convex_RH.segment_subset h0 h1 (by rw [segment_eq_image']; exact ⟨t, ht, rfl⟩)
  have := gron (y := fun t : ℝ => f (w₀ + t • (w₁ - w₀))) (g := fun t : ℝ => deriv f (w₀ + t • (w₁ - w₀)))
    (Q := fun t : ℝ => q (w₀ + t • (w₁ - w₀))) (H := fun t : ℝ => h (w₀ + t • (w₁ - w₀))) (d := w₁ - w₀) hM hε
    (fun t ht => comp_line (hd1 hf.1 (hmem t ht)))
    (fun t ht => by
      have := comp_line (hd2 hf.1 (hmem t ht))
      rwa [hf.2 _ (hmem t ht)] at this) (fun t ht => hq _ ⟨t, ht, rfl⟩) (fun t ht => hh _ ⟨t, ht, rfl⟩) ht
  simpa [dat] using this

/-- The difference of two solutions of different equations. -/
theorem FSol.sub {q q' f g : ℂ → ℂ} (hf : Sol q f) (hg : Sol q' g) : FSol q (fun w => (q w - q' w) * g w) fun w => f w - g w := by
  have h : (fun w => f w - g w) = fun w => 1 * f w + (-1) * g w := by ext w; ring
  rw [h]
  refine ⟨diff_comb hf.1 hg.1 1 (-1), fun w hw => ?_⟩
  rw [deriv2_comb hf.1 hg.1 1 (-1) hw, hf.2 w hw, hg.2 w hw]; ring

theorem deriv_sub' {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (hg : DifferentiableOn ℂ g RH) {w : ℂ} (hw : w ∈ RH) :
    deriv (fun w => f w - g w) w = deriv f w - deriv g w := ((hd1 hf hw).fun_sub (hd1 hg hw)).deriv

/-- The constant in the bounds along a segment of length `ℓ`. -/
noncomputable def gc (l M : ℝ) : ℝ := (1 + l) * Real.exp (l * (1 + M))

theorem gc_pos {l M : ℝ} (hl : 0 ≤ l) : 0 < gc l M := by unfold gc; positivity

theorem one_le_gc {l M : ℝ} (hl : 0 ≤ l) (hM : 0 ≤ M) : 1 ≤ gc l M := by
  unfold gc
  have : 1 ≤ Real.exp (l * (1 + M)) := Real.one_le_exp (by positivity)
  nlinarith

/-- A solution stays bounded along a segment. -/
theorem sol_bound {q f : ℂ → ℂ} (hf : Sol q f) {w₀ w₁ : ℂ} (h0 : w₀ ∈ RH) (h1 : w₁ ∈ RH) {M : ℝ} (hM : 0 ≤ M)
    (hq : ∀ w ∈ segment ℝ w₀ w₁, ‖q w‖ ≤ M) {w : ℂ} (hw : w ∈ segment ℝ w₀ w₁) : dat f w ≤ gc ‖w₁ - w₀‖ M * dat f w₀ := by
  have h := gron_path hf.fsol h0 h1 hM le_rfl hq (fun w _ => by simp) hw
  refine h.trans ?_
  have := dat_nonneg f w₀
  unfold gc
  have hE := Real.exp_pos (‖w₁ - w₀‖ * (1 + M))
  have hl := norm_nonneg (w₁ - w₀)
  have : 0 ≤ ‖w₁ - w₀‖ * Real.exp (‖w₁ - w₀‖ * (1 + M)) * dat f w₀ := by positivity
  nlinarith

/-- The difference of two solutions along a segment. -/
theorem sol_diff {q q' f g : ℂ → ℂ} (hf : Sol q f) (hg : Sol q' g) {w₀ w₁ : ℂ} (h0 : w₀ ∈ RH) (h1 : w₁ ∈ RH) {M δ : ℝ} (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hq : ∀ w ∈ segment ℝ w₀ w₁, ‖q w‖ ≤ M) (hq' : ∀ w ∈ segment ℝ w₀ w₁, ‖q' w‖ ≤ M)
    (hd : ∀ w ∈ segment ℝ w₀ w₁, ‖q w - q' w‖ ≤ δ) {w : ℂ} (hw : w ∈ segment ℝ w₀ w₁) :
    dat (fun w => f w - g w) w ≤ gc ‖w₁ - w₀‖ M ^ 2 * (dat (fun w => f w - g w) w₀ + δ * dat g w₀) := by
  set l := ‖w₁ - w₀‖ with hl
  have hl0 : 0 ≤ l := norm_nonneg _
  have hG := one_le_gc hl0 hM
  have hA := dat_nonneg g w₀
  have h := gron_path (FSol.sub hf hg) h0 h1 hM (ε := δ * (gc l M * dat g w₀)) (by positivity) hq (fun w hw => by
    rw [norm_mul]
    exact mul_le_mul (hd w hw) ((norm_le_dat g w).trans (sol_bound hg h0 h1 hM hq' hw)) (norm_nonneg _) hδ) hw
  refine h.trans ?_
  rw [← hl]
  set D := dat (fun w => f w - g w) w₀
  have hD : 0 ≤ D := dat_nonneg _ _
  have hE := Real.exp_pos (l * (1 + M))
  have e1 : (D + l * (δ * (gc l M * dat g w₀))) * Real.exp (l * (1 + M)) ≤ gc l M * D + gc l M * (δ * (gc l M * dat g w₀)) := by
    have a1 : 0 ≤ l * Real.exp (l * (1 + M)) * D := by positivity
    have a2 : 0 ≤ Real.exp (l * (1 + M)) * (δ * (gc l M * dat g w₀)) := by positivity
    calc _ = Real.exp (l * (1 + M)) * D + l * Real.exp (l * (1 + M)) * (δ * (gc l M * dat g w₀)) := by ring
      _ ≤ (1 + l) * Real.exp (l * (1 + M)) * D + (1 + l) * Real.exp (l * (1 + M)) * (δ * (gc l M * dat g w₀)) := by nlinarith
      _ = _ := by unfold gc; ring
  refine e1.trans ?_
  have : gc l M * D ≤ gc l M ^ 2 * D := by
    refine mul_le_mul_of_nonneg_right ?_ hD
    nlinarith
  nlinarith

end PhaseRule.Connection
