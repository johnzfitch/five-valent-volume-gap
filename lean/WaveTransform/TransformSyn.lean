/-
The transform, part 20: the synthesis for one frequency, as an isometry `V : L²(ℝ, dσ / (π R)) → L² ⊕ L²`.
-/
import WaveTransform.TransformIso
import WaveTransform.TransformNice
import WaveTransform.TransformClose

namespace WaveTransform.Syn

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves WaveTransform.Wave WaveTransform.Ker WaveTransform.Nice WaveTransform.Iso WaveTransform.Mover

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ} {R L : ℕ} {c c' : ℝ → ℝ} {B : ℝ}

/-- `1 / (π R)`. -/
noncomputable def wt (R : ℕ) : ℝ := 1 / (Real.pi * R)

theorem wt_pos (hR : E.Freq R) : 0 < wt R := by
  have : (0 : ℝ) < R := Nat.cast_pos.2 hR.1
  unfold wt; positivity

theorem u_cont (hU : IsWaveFamily E U θ) (hR : E.Freq R) (p : ℝ × ℝ) : Continuous (fun σ => u1 E U R σ p) ∧ Continuous fun σ => u2 E U R σ p := by
  by_cases hp : p ∈ cyl E.rad
  · simp only [u1, u2, indicator_of_mem hp]
    exact ⟨continuousOn_univ.1 (hU.analytic R hR p (in_box hp)).1.continuousOn, continuousOn_univ.1 (hU.analytic R hR p (in_box hp)).2.continuousOn⟩
  · simp only [u1, u2, indicator_of_notMem hp]; exact ⟨continuous_const, continuous_const⟩

theorem co_int_mul {f : ℝ → ℝ} (hf : Continuous f) (h : Co c B) : Integrable fun σ => f σ * c σ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hf.continuousOn
  refine ((Iso.Co.int h).norm.const_mul M).mono' (hf.measurable.mul h.meas).aestronglyMeasurable (.of_forall fun σ => ?_)
  rw [norm_mul]
  by_cases hσ : |σ| ≤ B
  · exact mul_le_mul_of_nonneg_right (hM σ (abs_le.1 hσ)) (norm_nonneg _)
  · simp [h.zero σ (not_le.1 hσ)]

/-- The synthesis of one frequency, as functions. -/
noncomputable def s1 (E : End) (U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (R : ℕ) (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ σ, u1 E U R σ p * c σ ∂ms (wt R)
noncomputable def s2 (E : End) (U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (R : ℕ) (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ σ, u2 E U R σ p * c σ ∂ms (wt R)

theorem s_eq (hR : E.Freq R) {d : ℝ → ℝ} (e : d =ᵐ[ms (wt R)] c) : s1 E U R d = (fun p => wt R * sup (u1 E U R) c p) ∧ s2 E U R d = fun p => wt R * sup (u2 E U R) c p := by
  constructor
  · funext p; rw [s1, sup, ← ms_int (wt_pos hR)]; exact integral_congr_ae (e.mono fun σ h => by simp only [h])
  · funext p; rw [s2, sup, ← ms_int (wt_pos hR)]; exact integral_congr_ae (e.mono fun σ h => by simp only [h])

theorem s_memLp (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (d : nice (wt R)) :
    MemLp (s1 E U R d) 2 (volume.restrict (cyl E.rad)) ∧ MemLp (s2 E U R d) 2 (volume.restrict (cyl E.rad)) := by
  obtain ⟨B, c, h, e⟩ := d.2
  obtain ⟨a, b, -⟩ := norm_sup hE hU hR h
  rw [(s_eq hR e).1, (s_eq hR e).2]
  exact ⟨a.const_mul _, b.const_mul _⟩

theorem nice_int (hU : IsWaveFamily E U θ) (hR : E.Freq R) (d : nice (wt R)) (p : ℝ × ℝ) :
    Integrable (fun σ => u1 E U R σ p * (d : Lp ℝ 2 (ms (wt R))) σ) (ms (wt R)) ∧ Integrable (fun σ => u2 E U R σ p * (d : Lp ℝ 2 (ms (wt R))) σ) (ms (wt R)) := by
  obtain ⟨B, c, h, e⟩ := d.2
  exact ⟨(ms_integrable (co_int_mul (u_cont hU hR p).1 h)).congr (e.mono fun σ h => by simp only [h]), (ms_integrable (co_int_mul (u_cont hU hR p).2 h)).congr (e.mono fun σ h => by simp only [h])⟩

/-- The synthesis on nice coefficients. -/
noncomputable def V0 (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) : nice (wt R) →ₗ[ℝ] P2 E where
  toFun d := WithLp.toLp 2 ((s_memLp hE hU hR d).1.toLp _, (s_memLp hE hU hR d).2.toLp _)
  map_add' d d' := by
    have e := Lp.coeFn_add (d : Lp ℝ 2 (ms (wt R))) d'
    have h1 : s1 E U R ((d + d' : nice (wt R)) : Lp ℝ 2 (ms (wt R))) = s1 E U R d + s1 E U R d' := funext fun p => by
      simp only [s1, Pi.add_apply]
      rw [← integral_add (nice_int hU hR d p).1 (nice_int hU hR d' p).1]
      exact integral_congr_ae (e.mono fun σ h => by simp only [Submodule.coe_add, h, Pi.add_apply, mul_add])
    have h2 : s2 E U R ((d + d' : nice (wt R)) : Lp ℝ 2 (ms (wt R))) = s2 E U R d + s2 E U R d' := funext fun p => by
      simp only [s2, Pi.add_apply]
      rw [← integral_add (nice_int hU hR d p).2 (nice_int hU hR d' p).2]
      exact integral_congr_ae (e.mono fun σ h => by simp only [Submodule.coe_add, h, Pi.add_apply, mul_add])
    rw [← WithLp.toLp_add, Prod.mk_add_mk, ← MemLp.toLp_add, ← MemLp.toLp_add]
    simp only [h1, h2]
  map_smul' r d := by
    have e := Lp.coeFn_smul r (d : Lp ℝ 2 (ms (wt R)))
    have h1 : s1 E U R ((r • d : nice (wt R)) : Lp ℝ 2 (ms (wt R))) = r • s1 E U R d := funext fun p => by
      simp only [s1, Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      exact integral_congr_ae (e.mono fun σ h => by simp only [Submodule.coe_smul, h, Pi.smul_apply, smul_eq_mul]; ring)
    have h2 : s2 E U R ((r • d : nice (wt R)) : Lp ℝ 2 (ms (wt R))) = r • s2 E U R d := funext fun p => by
      simp only [s2, Pi.smul_apply, smul_eq_mul]
      rw [← integral_const_mul]
      exact integral_congr_ae (e.mono fun σ h => by simp only [Submodule.coe_smul, h, Pi.smul_apply, smul_eq_mul]; ring)
    rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul]
    simp only [h1, h2]

theorem V0_ae (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (d : nice (wt R)) :
    (V0 hE hU hR d).fst =ᵐ[volume.restrict (cyl E.rad)] s1 E U R d ∧ (V0 hE hU hR d).snd =ᵐ[volume.restrict (cyl E.rad)] s2 E U R d :=
  ⟨(s_memLp hE hU hR d).1.coeFn_toLp, (s_memLp hE hU hR d).2.coeFn_toLp⟩

theorem inner_lp {I : Set ℝ} (f g : Cyl I) : inner ℝ f g = ∫ p in cyl I, f p * g p := by
  rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun σ => by simp [mul_comm])

theorem V0_inner (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (hL : E.Freq L) (d : nice (wt R)) (d' : nice (wt L))
    (h : Co c B) (e : d =ᵐ[ms (wt R)] c) (h' : Co c' B) (e' : d' =ᵐ[ms (wt L)] c') :
    inner ℝ (V0 hE hU hR d) (V0 hE hU hL d') = wt R * wt L * ∫ p in cyl E.rad, dn E U R L c c' p := by
  obtain ⟨a1, a2⟩ := V0_ae hE hU hR d
  obtain ⟨b1, b2⟩ := V0_ae hE hU hL d'
  rw [(s_eq hR e).1] at a1
  rw [(s_eq hR e).2] at a2
  rw [(s_eq hL e').1] at b1
  rw [(s_eq hL e').2] at b2
  have i1 : Integrable (fun p => (V0 hE hU hR d).fst p * (V0 hE hU hL d').fst p) (volume.restrict (cyl E.rad)) := (Lp.memLp _).integrable_mul (Lp.memLp _)
  have i2 : Integrable (fun p => (V0 hE hU hR d).snd p * (V0 hE hU hL d').snd p) (volume.restrict (cyl E.rad)) := (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [Omega.inner_pair, inner_lp, inner_lp, ← integral_add i1 i2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [a1, a2, b1, b2] with p h1 h2 h3 h4
  simp only [h1, h2, h3, h4, dn]; ring

theorem V0_norm (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (d : nice (wt R)) : ‖V0 hE hU hR d‖ = ‖(d : Lp ℝ 2 (ms (wt R)))‖ := by
  obtain ⟨B, c, h, e⟩ := d.2
  have h1 := V0_inner hE hU hR hR d d h e h e
  have hp := wt_pos hR
  rw [(norm_sup hE hU hR h).2.2, real_inner_self_eq_norm_sq] at h1
  have h2 := inner_ms hp (d : Lp ℝ 2 (ms (wt R))) d
  rw [real_inner_self_eq_norm_sq, integral_congr_ae (g := fun σ => c σ ^ 2) (((ms_ae hp).1 e).mono fun σ h => by simp only [h, sq])] at h2
  have h3 : wt R * (Real.pi * R) = 1 := by
    have : (0 : ℝ) < R := Nat.cast_pos.2 hR.1
    unfold wt; field_simp
  rw [← abs_norm (V0 hE hU hR d), ← abs_norm (d : Lp ℝ 2 (ms (wt R))), ← sq_eq_sq_iff_abs_eq_abs, h1, h2]
  linear_combination (wt R * ∫ σ, c σ ^ 2) * h3

/-- **The synthesis for one frequency.** -/
theorem exists_V (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) : ∃ V : Lp ℝ 2 (ms (wt R)) →ₗᵢ[ℝ] P2 E, ∀ d : nice (wt R), V d = V0 hE hU hR d := by
  have hd := nice_dense (wt_pos hR)
  have hb : ∀ d : nice (wt R), ‖V0 hE hU hR d‖ ≤ 1 * ‖(nice (wt R)).subtype d‖ := fun d => by rw [V0_norm, one_mul]; rfl
  have he : ∀ d : nice (wt R), (V0 hE hU hR).extendOfNorm (nice (wt R)).subtype d = V0 hE hU hR d := fun d => LinearMap.extendOfNorm_eq hd ⟨1, hb⟩ d
  refine ⟨⟨((V0 hE hU hR).extendOfNorm (nice (wt R)).subtype).toLinearMap, fun x => ?_⟩, he⟩
  refine hd.induction_on (p := fun x => ‖(V0 hE hU hR).extendOfNorm (nice (wt R)).subtype x‖ = ‖x‖) x (isClosed_eq (by fun_prop) (by fun_prop)) fun d => ?_
  exact (congrArg norm (he d)).trans (V0_norm hE hU hR d)

noncomputable def V (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) : Lp ℝ 2 (ms (wt R)) →ₗᵢ[ℝ] P2 E := (exists_V hE hU hR).choose

theorem V_nice (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (d : nice (wt R)) : V hE hU hR d = V0 hE hU hR d := (exists_V hE hU hR).choose_spec d

theorem V_orth (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (hL : E.Freq L) (hne : R ≠ L) (x : Lp ℝ 2 (ms (wt R))) (y : Lp ℝ 2 (ms (wt L))) :
    inner ℝ (V hE hU hR x) (V hE hU hL y) = 0 := by
  refine (nice_dense (wt_pos hR)).induction_on (p := fun x => inner ℝ (V hE hU hR x) (V hE hU hL y) = 0) x
    (isClosed_eq ((V hE hU hR).continuous.inner continuous_const) continuous_const) fun d => ?_
  refine (nice_dense (wt_pos hL)).induction_on (p := fun y => inner ℝ (V hE hU hR d) (V hE hU hL y) = 0) y
    (isClosed_eq (continuous_const.inner (V hE hU hL).continuous) continuous_const) fun d' => ?_
  obtain ⟨B, c, h, e⟩ := d.2
  obtain ⟨B', c', h', e'⟩ := d'.2
  change inner ℝ (V hE hU hR d) (V hE hU hL d') = 0
  have g := h.mono (le_max_left B B')
  have g' := h'.mono (le_max_right B B')
  rw [V_nice, V_nice, V0_inner hE hU hR hL d d' g e g' e', orth_sup hE hU hR hL hne g g', mul_zero]

end WaveTransform.Syn
