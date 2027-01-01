/-
The transform, part 23: the synthesis `W` for all frequencies, the transform `T = W*`, and what does not use completeness: `T T* = 1`, the formula for `T*`, the formula for `T` on bands,
and `T Ω = σ T`.
-/
import WaveTransform.TransformEig

namespace WaveTransform.Op

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves WaveTransform.Wave WaveTransform.Ker WaveTransform.Nice WaveTransform.Iso WaveTransform.Mover WaveTransform.Syn

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ} {R : ℕ} {c : ℝ → ℝ} {B : ℝ}

/-- The spectral space. -/
abbrev Sp (E : End) : Type := lp (fun R : {R : ℕ // E.Freq R} => Lp ℝ 2 (ms (wt R))) 2

theorem fam (hE : E.Adm) (hU : IsWaveFamily E U θ) : OrthogonalFamily ℝ (fun R : {R : ℕ // E.Freq R} => Lp ℝ 2 (ms (wt R))) fun R => V hE hU R.2 := fun R L h x y =>
  V_orth hE hU R.2 L.2 (fun e => h (Subtype.ext e)) x y

noncomputable def W (hE : E.Adm) (hU : IsWaveFamily E U θ) : Sp E →ₗᵢ[ℝ] P2 E := (fam hE hU).linearIsometry

noncomputable def T (hE : E.Adm) (hU : IsWaveFamily E U θ) : P2 E →L[ℝ] Sp E := ContinuousLinearMap.adjoint (W hE hU).toContinuousLinearMap

theorem T_adj (hE : E.Adm) (hU : IsWaveFamily E U θ) : ContinuousLinearMap.adjoint (T hE hU) = (W hE hU).toContinuousLinearMap := ContinuousLinearMap.adjoint_adjoint _

theorem inner_T (hE : E.Adm) (hU : IsWaveFamily E U θ) (h : P2 E) (c : Sp E) : inner ℝ (T hE hU h) c = inner ℝ h (W hE hU c) := ContinuousLinearMap.adjoint_inner_left _ _ _

theorem T_W (hE : E.Adm) (hU : IsWaveFamily E U θ) (c : Sp E) : T hE hU (W hE hU c) = c := by
  refine ext_inner_right ℝ fun d => ?_
  rw [inner_T, (W hE hU).inner_map_map]

theorem T_iso (hE : E.Adm) (hU : IsWaveFamily E U θ) : T hE hU ∘L ContinuousLinearMap.adjoint (T hE hU) = ContinuousLinearMap.id ℝ (Sp E) := by
  rw [T_adj]; ext1 c; exact T_W hE hU c

theorem inner_TR (hE : E.Adm) (hU : IsWaveFamily E U θ) (h : P2 E) (hR : E.Freq R) (x : Lp ℝ 2 (ms (wt R))) :
    inner ℝ (T hE hU h ⟨R, hR⟩) x = inner ℝ h (V hE hU hR x) := by
  have h1 := lp.inner_single_right (𝕜 := ℝ) (G := fun R : {R : ℕ // E.Freq R} => Lp ℝ 2 (ms (wt R))) ⟨R, hR⟩ x (T hE hU h)
  have h2 : W hE hU (lp.single 2 (⟨R, hR⟩ : {R : ℕ // E.Freq R}) x) = V hE hU hR x := (fam hE hU).linearIsometry_apply_single (i := (⟨R, hR⟩ : {R : ℕ // E.Freq R})) x
  rw [← h1, ← h2]
  exact inner_T hE hU h _

theorem T_zero_iff (hE : E.Adm) (hU : IsWaveFamily E U θ) (h : P2 E) : T hE hU h = 0 ↔ ∀ R, ∀ hR : E.Freq R, ∀ d : nice (wt R), inner ℝ h (V0 hE hU hR d) = 0 := by
  constructor
  · intro h0 R hR d
    rw [← V_nice, ← inner_TR, h0]; exact inner_zero_left _
  · intro h0
    refine lp.ext (funext fun R => ?_)
    exact eq_zero_of_nice (wt_pos R.2) fun c hc => by rw [inner_TR hE hU h R.2 c]; exact (congrArg (inner ℝ h) (V_nice hE hU R.2 ⟨c, hc⟩)).trans (h0 R R.2 ⟨c, hc⟩)

theorem W_sum (hE : E.Adm) (hU : IsWaveFamily E U θ) (c : Sp E) (s : Finset {R : ℕ // E.Freq R}) (h : ∀ R ∉ s, c R = 0) : W hE hU c = ∑ R ∈ s, V hE hU R.2 (c R) := by
  refine ((fam hE hU).hasSum_linearIsometry c).unique (hasSum_sum_of_ne_finset_zero fun R hR => ?_)
  rw [h R hR, map_zero]

/-- The formula for `T*`. -/
theorem adj_formula (hE : E.Adm) (hU : IsWaveFamily E U θ) (c : Sp E) (s : Finset {R : ℕ // E.Freq R}) (S : ℝ) (h : ∀ R ∉ s, c R = 0)
    (hS : ∀ R, ∀ᵐ σ, |c R σ| ≤ S ∧ (S < |σ| → c R σ = 0)) :
    ((ContinuousLinearMap.adjoint (T hE hU) c).fst =ᵐ[volume.restrict (cyl E.rad)] fun p => ∑ R ∈ s, ∫ σ, (U R σ).1 p * c R σ ∂ms (wt R)) ∧
      (ContinuousLinearMap.adjoint (T hE hU) c).snd =ᵐ[volume.restrict (cyl E.rad)] fun p => ∑ R ∈ s, ∫ σ, (U R σ).2 p * c R σ ∂ms (wt R) := by
  have hS0 : ∀ R : {R : ℕ // E.Freq R}, 0 ≤ S := fun R => by
    obtain ⟨σ, h1, -⟩ := (hS R).exists
    exact (abs_nonneg _).trans h1
  -- the coefficients are nice
  have hn : ∀ R : {R : ℕ // E.Freq R}, c R ∈ nice (wt R) := fun R => by
    have m := Lp.stronglyMeasurable (c R)
    set A : Set ℝ := {σ | |σ| ≤ S ∧ |c R σ| ≤ S} with hA
    have mA : MeasurableSet A := (measurableSet_le measurable_id.abs measurable_const).inter (measurableSet_le m.measurable.abs measurable_const)
    refine ⟨S, A.indicator (c R), ⟨m.measurable.indicator mA, fun x => ?_, fun x hx => indicator_of_notMem (fun h => absurd h.1 (not_le.2 hx)) _⟩, ?_⟩
    · by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]; exact hx.2
      · rw [indicator_of_notMem hx, abs_zero]; exact hS0 R
    · refine (ms_aeeq (wt_pos R.2)).2 ((hS R).mono fun σ hσ => ?_)
      by_cases hx : σ ∈ A
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact hσ.2 (not_le.1 fun h' => hx ⟨h', hσ.1⟩)
  have mem := ae_restrict_mem (μ := volume) (CutW.meas E)
  have e : ContinuousLinearMap.adjoint (T hE hU) c = ∑ R ∈ s, V0 hE hU R.2 ⟨c R, hn R⟩ := by
    rw [T_adj]
    exact (W_sum hE hU c s h).trans (Finset.sum_congr rfl fun R _ => V_nice hE hU R.2 ⟨c R, hn R⟩)
  have v := fun R : {R : ℕ // E.Freq R} => V0_ae hE hU R.2 ⟨c R, hn R⟩
  rw [e]
  constructor
  · have e1 : (∑ R ∈ s, V0 hE hU R.2 ⟨c R, hn R⟩ : P2 E).fst = ∑ R ∈ s, (V0 hE hU R.2 ⟨c R, hn R⟩).fst := map_sum (WithLp.fstL 2 ℝ (Cyl E.rad) (Cyl E.rad)) _ _
    rw [e1]
    filter_upwards [Lp.coeFn_finsetSum s fun R => (V0 hE hU R.2 ⟨c R, hn R⟩).fst, ae_all_iff.2 fun R => (v R).1, mem] with p h1 h2 h3
    rw [h1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [h2 R, s1]
    simp only [u1, indicator_of_mem h3]
  · have e1 : (∑ R ∈ s, V0 hE hU R.2 ⟨c R, hn R⟩ : P2 E).snd = ∑ R ∈ s, (V0 hE hU R.2 ⟨c R, hn R⟩).snd := map_sum (WithLp.sndL 2 ℝ (Cyl E.rad) (Cyl E.rad)) _ _
    rw [e1]
    filter_upwards [Lp.coeFn_finsetSum s fun R => (V0 hE hU R.2 ⟨c R, hn R⟩).snd, ae_all_iff.2 fun R => (v R).2, mem] with p h1 h2 h3
    rw [h1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [h2 R, s2]
    simp only [u2, indicator_of_mem h3]

/-- The coefficients of `h` as integrals. -/
noncomputable def co (E : End) (U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (h : P2 E) (R : ℕ) (σ : ℝ) : ℝ := ∫ p in cyl E.rad, (h.fst p * (U R σ).1 p + h.snd p * (U R σ).2 p)

theorem lp_ac (hR : E.Freq R) (z : Lp ℝ 2 (ms (wt R))) : AEStronglyMeasurable z volume :=
  (Lp.aestronglyMeasurable z).mono_ac (fun s hs => by simpa [ms, not_le.2 (wt_pos hR)] using hs)

theorem lp_mul (hR : E.Freq R) (z : Lp ℝ 2 (ms (wt R))) (h : Co c B) : Integrable fun σ => z σ * c σ := by
  have h1 : Integrable (fun σ => z σ * c σ) (ms (wt R)) := (Lp.memLp z).integrable_mul (co_memLp h)
  exact (integrable_smul_measure (ENNReal.ofReal_pos.2 (wt_pos hR)).ne' ENNReal.ofReal_ne_top).1 h1

/-- The pairing of a function on a band with a superposition. -/
theorem band_pair (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) {h : P2 E} {Y : ℝ}
    (h0 : ∀ᵐ p ∂volume.restrict (cyl E.rad), Y ≤ p.1 → h.fst p = 0 ∧ h.snd p = 0) (hc : Co c B) (d : nice (wt R)) (e : d =ᵐ[ms (wt R)] c) :
    Integrable (fun σ => co E U h R σ * c σ) ∧ inner ℝ h (V0 hE hU hR d) = wt R * ∫ σ, co E U h R σ * c σ := by
  obtain ⟨C, k1, k2⟩ := kr hE hU hR B Y
  have a0 : ∀ᵐ p ∂volume.restrict (cyl E.rad), Y ≤ p.1 → h.fst p = 0 := h0.mono fun p hp hY => (hp hY).1
  have b0 : ∀ᵐ p ∂volume.restrict (cyl E.rad), Y ≤ p.1 → h.snd p = 0 := h0.mono fun p hp hY => (hp hY).2
  obtain ⟨a1, a2⟩ := Eig.pair_band k1 hc (Lp.memLp h.fst) a0
  obtain ⟨b1, b2⟩ := Eig.pair_band k2 hc (Lp.memLp h.snd) b0
  obtain ⟨v1, v2⟩ := V0_ae hE hU hR d
  rw [(s_eq hR e).1] at v1
  rw [(s_eq hR e).2] at v2
  have mem := ae_restrict_mem (μ := volume) (CutW.meas E)
  have ec : ∀ σ, co E U h R σ * c σ = (∫ p in cyl E.rad, h.fst p * u1 E U R σ p) * c σ + (∫ p in cyl E.rad, h.snd p * u2 E U R σ p) * c σ := fun σ => by
    by_cases hσ : |σ| ≤ B
    · rw [← add_mul, co]
      congr 1
      have i : ∀ (A : ℝ → ℝ × ℝ → ℝ) (z : Cyl E.rad), Kr (mu E Y) B C A → (∀ᵐ p ∂volume.restrict (cyl E.rad), Y ≤ p.1 → z p = 0) → Integrable (fun p => z p * A σ p) (volume.restrict (cyl E.rad)) := fun A z k hz => by
        have hz' : Integrable (fun p => z p * A σ p) (mu E Y) := by
          refine mul_int ?_ (k.meas.comp measurable_prodMk_left).aestronglyMeasurable ?_ (k.int σ (abs_le.1 hσ))
          · rw [← mu_eq]; exact (Lp.aestronglyMeasurable z).restrict
          · rw [← mu_eq]; exact (Lp.memLp z).integrable_sq.restrict
        rw [← mu_eq] at hz'
        refine IntegrableOn.integrable_of_ae_notMem_eq_zero hz' ?_
        filter_upwards [hz, mem] with p h1 h2 h3
        rw [h1 (not_lt.1 fun h' => h3 ⟨⟨h2.1, h'⟩, h2.2⟩), zero_mul]
      rw [← integral_add (i _ _ k1 a0) (i _ _ k2 b0)]
      refine integral_congr_ae (mem.mono fun p hp => ?_)
      simp only [u1, u2, indicator_of_mem hp]
    · rw [hc.zero σ (not_le.1 hσ)]; ring
  simp only [ec]
  refine ⟨a1.add b1, ?_⟩
  have conv : ∀ (y z : Cyl E.rad) (g : ℝ × ℝ → ℝ), (z =ᵐ[volume.restrict (cyl E.rad)] fun p => wt R * g p) → inner ℝ y z = wt R * ∫ p in cyl E.rad, y p * g p := fun y z g hz => by
    rw [inner_lp, ← integral_const_mul]
    exact integral_congr_ae (hz.mono fun p hp => by simp only [hp]; ring)
  rw [Omega.inner_pair, conv _ _ _ v1, conv _ _ _ v2, a2, b2, integral_add a1 b1]; ring

/-- **The formula for `T` on bands.** -/
theorem band (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) {h : P2 E} {Y : ℝ}
    (h0 : ∀ᵐ p ∂volume.restrict (cyl E.rad), Y ≤ p.1 → h.fst p = 0 ∧ h.snd p = 0) : T hE hU h ⟨R, hR⟩ =ᵐ[volume] co E U h R := by
  have mc : AEStronglyMeasurable (co E U h R) volume := by
    have e : co E U h R = fun σ => ∫ p in cyl E.rad, (h.fst p * u1 E U R σ p + h.snd p * u2 E U R σ p) := funext fun σ =>
      setIntegral_congr_fun (CutW.meas E) fun p hp => by simp only [u1, u2, indicator_of_mem hp]
    rw [e]
    have m1 : AEStronglyMeasurable (fun q : ℝ × ℝ × ℝ => h.fst q.2) (volume.prod (volume.restrict (cyl E.rad))) := (Lp.aestronglyMeasurable h.fst).comp_snd
    have m2 : AEStronglyMeasurable (fun q : ℝ × ℝ × ℝ => h.snd q.2) (volume.prod (volume.restrict (cyl E.rad))) := (Lp.aestronglyMeasurable h.snd).comp_snd
    have m3 : AEStronglyMeasurable (fun q : ℝ × ℝ × ℝ => h.fst q.2 * u1 E U R q.1 q.2 + h.snd q.2 * u2 E U R q.1 q.2) (volume.prod (volume.restrict (cyl E.rad))) :=
      (m1.mul (meas hU hR).1.aestronglyMeasurable).add (m2.mul (meas hU hR).2.aestronglyMeasurable)
    exact m3.integral_prod_right'
  have := detect ((lp_ac hR _).sub mc) fun B c hc => by
    obtain ⟨d, hd⟩ : ∃ d : nice (wt R), d =ᵐ[ms (wt R)] c := ⟨⟨_, toLp_mem hc⟩, (co_memLp hc).coeFn_toLp⟩
    obtain ⟨i, e⟩ := band_pair hE hU hR h0 hc d hd
    have h1 := inner_TR hE hU h hR (d : Lp ℝ 2 (ms (wt R)))
    rw [V_nice, e, inner_ms (wt_pos hR)] at h1
    have h2 := mul_left_cancel₀ (wt_pos hR).ne' h1
    rw [integral_congr_ae (g := fun σ => T hE hU h ⟨R, hR⟩ σ * c σ) (((ms_ae (wt_pos hR)).1 hd).mono fun σ h => by simp only [h])] at h2
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub (lp_mul hR _ hc) i, h2, sub_self]
  filter_upwards [this] with σ hσ
  exact sub_eq_zero.1 hσ

/-- **`T Ω = σ T`.** -/
theorem inter (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) {h k : P2 E} (hk : Omega.Om E.graph h k) : T hE hU k ⟨R, hR⟩ =ᵐ[volume] fun σ => σ * T hE hU h ⟨R, hR⟩ σ := by
  have m : AEStronglyMeasurable (fun σ => σ * T hE hU h ⟨R, hR⟩ σ) volume := aestronglyMeasurable_id.mul (lp_ac hR _)
  have := detect ((lp_ac hR (T hE hU k ⟨R, hR⟩)).sub m) fun B c hc => by
    obtain ⟨d, hd⟩ : ∃ d : nice (wt R), d =ᵐ[ms (wt R)] c := ⟨⟨_, toLp_mem hc⟩, (co_memLp hc).coeFn_toLp⟩
    obtain ⟨d', hd'⟩ : ∃ d : nice (wt R), d =ᵐ[ms (wt R)] fun σ => σ * c σ := ⟨⟨_, toLp_mem (Eig.co_mul hc)⟩, (co_memLp (Eig.co_mul hc)).coeFn_toLp⟩
    have h1 := hk.symm (Eig.eig hE hU hR d d' hc hd hd')
    rw [← V_nice, ← V_nice, ← inner_TR, ← inner_TR, inner_ms (wt_pos hR), inner_ms (wt_pos hR)] at h1
    have h2 := mul_left_cancel₀ (wt_pos hR).ne' h1
    have q1 : ∫ σ, T hE hU k ⟨R, hR⟩ σ * d.1 σ = ∫ σ, T hE hU k ⟨R, hR⟩ σ * c σ := integral_congr_ae (((ms_ae (wt_pos hR)).1 hd).mono fun σ h => congrArg (T hE hU k ⟨R, hR⟩ σ * ·) h)
    have q2 : ∫ σ, T hE hU h ⟨R, hR⟩ σ * d'.1 σ = ∫ σ, T hE hU h ⟨R, hR⟩ σ * (σ * c σ) := integral_congr_ae (((ms_ae (wt_pos hR)).1 hd').mono fun σ h' => congrArg (T hE hU h ⟨R, hR⟩ σ * ·) h')
    rw [q1, q2] at h2
    have e : ∀ σ, ((T hE hU k ⟨R, hR⟩ : ℝ → ℝ) - fun σ => σ * T hE hU h ⟨R, hR⟩ σ) σ * c σ = T hE hU k ⟨R, hR⟩ σ * c σ - T hE hU h ⟨R, hR⟩ σ * (σ * c σ) := fun σ => by
      rw [Pi.sub_apply]; ring
    simp only [e]
    rw [integral_sub (lp_mul hR _ hc) (lp_mul hR _ (Eig.co_mul hc)), h2, sub_self]
  filter_upwards [this] with σ hσ
  exact sub_eq_zero.1 hσ

end WaveTransform.Op
