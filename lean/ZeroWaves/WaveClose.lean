/-
"Which Wave at Zero?" (`masses.tex`), Section 3: the cut waves are continuous in the energy, in `L²`; the graph conditions at every energy.
-/
import ZeroWaves.WavePair

namespace ZeroWaves.Close

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Ser ZeroWaves.LeftC ZeroWaves.CutW ZeroWaves.Band ZeroWaves.Pair
open scoped ContDiff

variable {E : End} {R : ℕ} {θ : ℝ → ℝ}

theorem lim_unique {I : Set ℝ} {f : ℕ → Cyl I} {x : Cyl I} {Φ : ℕ → ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ} (h : Tendsto f atTop (𝓝 x)) (hf : ∀ n, f n =ᵐ[volume.restrict (cyl I)] Φ n)
    (hp : ∀ᵐ p ∂volume.restrict (cyl I), Tendsto (fun n => Φ n p) atTop (𝓝 (Ψ p))) : x =ᵐ[volume.restrict (cyl I)] Ψ := by
  obtain ⟨ns, h1, h2⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [h2, hp, ae_all_iff.2 hf] with p a1 a2 a3
  refine tendsto_nhds_unique a1 ((a2.comp h1.tendsto_atTop).congr fun n => ?_)
  rw [Function.comp_apply, a3]

/-- Uniform convergence with supports in a set of finite measure. -/
theorem norm_band {I : Set ℝ} {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hf : volume A ≠ ⊤) {x : Cyl I} {ε : ℝ}
    (h : ∀ᵐ p ∂volume.restrict (cyl I), |(x : ℝ × ℝ → ℝ) p| ≤ A.indicator (fun _ => ε) p) :
    ‖x‖ ≤ |ε| * ‖indicatorConstLp 2 (μ := volume.restrict (cyl I)) hA (ne_top_of_le_ne_top hf (Measure.restrict_apply_le _ _)) (1 : ℝ)‖ := by
  rw [← Real.norm_eq_abs, ← norm_smul]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [h, Lp.coeFn_smul ε (indicatorConstLp 2 (μ := volume.restrict (cyl I)) hA (ne_top_of_le_ne_top hf (Measure.restrict_apply_le _ _)) (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := volume.restrict (cyl I)) (hs := hA) (hμs := ne_top_of_le_ne_top hf (Measure.restrict_apply_le _ _)) (c := (1 : ℝ))] with p a1 a2 a3
  rw [a2, Pi.smul_apply, a3, Real.norm_eq_abs]
  refine a1.trans ?_
  by_cases hp : p ∈ A
  · rw [indicator_of_mem hp, indicator_of_mem hp]; simp [le_abs_self]
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]; simp

theorem band_meas (a b : ℝ) : MeasurableSet (Icc a b ×ˢ Ioo 0 Real.pi) ∧ volume (Icc a b ×ˢ Ioo 0 Real.pi) ≠ ⊤ := by
  refine ⟨measurableSet_Icc.prod measurableSet_Ioo, ?_⟩
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (by simp)

theorem _root_.ZeroWaves.LeftC.Cut.dbdd {χ : ℝ → ℝ} {a b : ℝ} (h : Cut χ a b) : ∃ M, 0 ≤ M ∧ (∀ y, |deriv χ y| ≤ M) ∧ ∀ y, y ∉ Icc a b → deriv χ y = 0 := by
  have h0 : ∀ y, y ∉ Icc a b → deriv χ y = 0 := fun y hy => by
    rcases le_total y a with h1 | h1
    · exact h.d_one h1
    · exact h.d_zero (le_of_not_ge fun h2 => hy ⟨h1, h2⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn h.cont'.continuousOn
  refine ⟨|M|, abs_nonneg M, fun y => ?_, h0⟩
  by_cases hy : y ∈ Icc a b
  · exact (hM y hy).trans (le_abs_self M)
  · rw [h0 y hy, abs_zero]; exact abs_nonneg M

theorem graph_closed (E : End) : IsClosed (E.graph : Set (Cyl E.rad × Cyl E.rad)) := by
  cases E with
  | left m dn => exact Submodule.isClosed_topologicalClosure (R := ℝ) (M := Cyl (Ioi 0) × Cyl (Ioi 0)) _
  | right lam => exact Submodule.isClosed_topologicalClosure (R := ℝ) (M := Cyl univ × Cyl univ) _

/-- The boundary density of the constructed waves. -/
theorem bdry_eq (Q : Good E R θ) {p : ℝ × ℝ} (hp : p.1 ∈ E.rad) (σ τ : ℝ) :
    bdry (Fs (pa E) R θ l0 σ) (Gs (pa E) R θ l0 σ) (Fs (pa E) R θ l0 τ) (Gs (pa E) R θ l0 τ) p =
      (Gs (pa E) R θ (H.Dt l0) σ p * Gs (pa E) R θ l0 τ p - Gs (pa E) R θ (H.Dt l0) τ p * Gs (pa E) R θ l0 σ p) -
        (Fs (pa E) R θ l0 σ p * Fs (pa E) R θ (H.Dt l0) τ p - Fs (pa E) R θ l0 τ p * Fs (pa E) R θ (H.Dt l0) σ p) := by
  rw [bdry, dt_F Q .base hp, dt_F Q .base hp, dt_G Q .base hp, dt_G Q .base hp]; ring

/-- **Continuity in the energy**, at every energy `s`. -/
theorem seq (P : Good.Ph E R θ) (hF : E.Freq R) {χ : ℝ → ℝ} {a b : ℝ} (h : Cut χ a b) (ha : a ∈ E.rad) (s : ℝ) :
    ∃ f u p r, Cutd E s χ (Fs (pa E) R θ l0 s) (Gs (pa E) R θ l0 s) f u p r ∧ ∃ (t : ℕ → ℝ) (fn un : ℕ → Cyl E.rad),
      (∀ n, t n ≠ s ∧ ∃ pn rn, Cutd E (t n) χ (Fs (pa E) R θ l0 (t n)) (Gs (pa E) R θ l0 (t n)) (fn n) (un n) pn rn) ∧
      Tendsto t atTop (𝓝 s) ∧ Tendsto fn atTop (𝓝 f) ∧ Tendsto un atTop (𝓝 u) := by
  classical
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Cyl E.rad) := inferInstanceAs (SecondCountableTopology (Lp ℝ 2 (volume.restrict (cyl E.rad))))
  have Q := P.good
  set S := |s| + 1 with hS
  have hS0 : 0 < S := by positivity
  have hs : s ∈ Ioo (-S) S := ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  obtain ⟨hA, hAf⟩ := band_meas a b
  set A := Icc a b ×ˢ Ioo 0 Real.pi with hAd
  have hAs : A ⊆ cyl E.rad := band_sub ha
  obtain ⟨C₁, b1, b2⟩ := bd Q .base ha b S
  obtain ⟨C₂, b3, b4⟩ := bd Q (.t .base) ha b S
  set C := max C₁ C₂
  have b1 := b1.mono (le_max_left C₁ C₂)
  have b2 := b2.mono (le_max_left C₁ C₂)
  have b3 := b3.mono (le_max_right C₁ C₂)
  have b4 := b4.mono (le_max_right C₁ C₂)
  obtain ⟨M, hM0, hM, hM1⟩ := h.dbdd
  obtain ⟨X, hX⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn h.smooth.continuous.continuousOn
  let w : ℝ × ℝ → ℝ := fun x => 2 * χ x.1 * deriv χ x.1
  have hwc : Continuous w := ((h.smooth.continuous.comp continuous_fst).const_mul 2).mul (h.cont'.comp continuous_fst)
  have hW : ∀ p ∈ A, |w p| ≤ 2 * |X| * M := fun p hp => by
    simp only [w, abs_mul, abs_two]
    have := (hX p.1 hp.1).trans (le_abs_self X)
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul (mul_le_mul_of_nonneg_left this (by norm_num)) (hM _) (abs_nonneg _) (by positivity)
  have hW0 : 0 ≤ 2 * |X| * M := by positivity
  have q1 := b4.quot b2 hA hAf hS0 hwc.aestronglyMeasurable hW hW0
  have q2 := b1.quot b3 hA hAf hS0 hwc.aestronglyMeasurable hW hW0
  set K := 2 * |X| * M * (C ^ 2 * (4 + 4 * S)) * volume.real A with hK
  have hK0 : 0 ≤ K := by positivity
  let T : Set ℝ := ({0, s} : Set ℝ)ᶜ
  have hTc : ({0, s} : Set ℝ).Finite := by simp
  choose! f u p r hc using fun σ (hσ : σ ∈ T) => exists_cutd (cut_ne P hF (σ := σ) (fun h0 => hσ (by simp [h0]))) h ha
  let I1 : ℝ → ℝ → ℝ := fun σ τ => ∫ x in A, w x * (Gs (pa E) R θ (H.Dt l0) σ x * Gs (pa E) R θ l0 τ x - Gs (pa E) R θ (H.Dt l0) τ x * Gs (pa E) R θ l0 σ x)
  let I2 : ℝ → ℝ → ℝ := fun σ τ => ∫ x in A, w x * (Fs (pa E) R θ l0 σ x * Fs (pa E) R θ (H.Dt l0) τ x - Fs (pa E) R θ l0 τ x * Fs (pa E) R θ (H.Dt l0) σ x)
  have hG : ∀ σ ∈ T, ∀ τ ∈ T, σ ≠ τ → inner ℝ (f σ) (f τ) + inner ℝ (u σ) (u τ) = I1 σ τ / (σ - τ) - I2 σ τ / (σ - τ) := fun σ hσ τ hτ hne => by
    have hne' := sub_ne_zero.2 hne
    -- only the diagonal of the box is excluded
    have e1 := (hc σ hσ).pair (hc τ hτ)
    rw [← sub_div, eq_div_iff hne', mul_comm, e1]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (meas E) hAs fun x hx => by
      rw [hM1 x.1 fun h1 => hx.2 ⟨h1, hx.1.2⟩]; ring]
    have hσ' : σ ∈ Icc (-(|σ| + |τ| + 1)) (|σ| + |τ| + 1) := ⟨by linarith [neg_abs_le σ, abs_nonneg τ], by linarith [le_abs_self σ, abs_nonneg τ]⟩
    have hτ' : τ ∈ Icc (-(|σ| + |τ| + 1)) (|σ| + |τ| + 1) := ⟨by linarith [neg_abs_le τ, abs_nonneg σ], by linarith [le_abs_self τ, abs_nonneg σ]⟩
    obtain ⟨D₁, d1, d2⟩ := bd Q .base ha b (|σ| + |τ| + 1)
    obtain ⟨D₂, d3, d4⟩ := bd Q (.t .base) ha b (|σ| + |τ| + 1)
    have d1 := d1.mono (le_max_left D₁ D₂)
    have d2 := d2.mono (le_max_left D₁ D₂)
    have d3 := d3.mono (le_max_right D₁ D₂)
    have d4 := d4.mono (le_max_right D₁ D₂)
    have wm : AEStronglyMeasurable w (volume.restrict A) := hwc.aestronglyMeasurable
    have i1 := (d4.integrable d2 hA hAf wm hW hσ' hτ').sub (d4.integrable d2 hA hAf wm hW hτ' hσ')
    have i2 := (d1.integrable d3 hA hAf wm hW hσ' hτ').sub (d1.integrable d3 hA hAf wm hW hτ' hσ')
    have j1 : IntegrableOn (fun x => w x * (Gs (pa E) R θ (H.Dt l0) σ x * Gs (pa E) R θ l0 τ x - Gs (pa E) R θ (H.Dt l0) τ x * Gs (pa E) R θ l0 σ x)) A :=
      i1.congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    have j2 : IntegrableOn (fun x => w x * (Fs (pa E) R θ l0 σ x * Fs (pa E) R θ (H.Dt l0) τ x - Fs (pa E) R θ l0 τ x * Fs (pa E) R θ (H.Dt l0) σ x)) A :=
      i2.congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    refine (setIntegral_congr_fun hA fun x hx => ?_).trans (integral_sub j1 j2)
    simp only [w]
    rw [bdry_eq Q (hAs hx).1]; ring
  obtain ⟨t, x, y, t1, t2, t3, t4, -⟩ := Gram.exists_limit (K := K + K) (S := S) (hTc.isClosed.isOpen_compl) (hTc.countable.dense_compl ℝ) (add_nonneg hK0 hK0) hG
    (D₀ := fun s => (∫ x in A, w x * (G1 E R θ (H.Dt l0) s x * Gs (pa E) R θ l0 s x - Gs (pa E) R θ (H.Dt l0) s x * G1 E R θ l0 s x)) -
      ∫ x in A, w x * (F1 E R θ l0 s x * Fs (pa E) R θ (H.Dt l0) s x - Fs (pa E) R θ l0 s x * F1 E R θ (H.Dt l0) s x)) (fun s hs σ hσ τ hτ hne => by
        have a1 := q1 s hs σ hσ τ hτ hne
        have a2 := q2 s hs σ hσ τ hτ hne
        rw [sub_sub_sub_comm, add_mul]
        exact (abs_sub _ _).trans (add_le_add a1 a2)) hs
  have hsI := Ioo_subset_Icc_self hs
  have tI : ∀ᶠ n in atTop, t n ∈ Icc (-S) S := (t2.eventually (isOpen_Ioo.mem_nhds hs)).mono fun n hn => Ioo_subset_Icc_self hn
  -- pointwise limits
  have mem := ae_restrict_mem (μ := volume) (meas E)
  have an := fun (p : ℝ × ℝ) (hp : p ∈ cyl E.rad) => Est.analytic Q .base hp.1 p.2 s
  have hx : x =ᵐ[volume.restrict (cyl E.rad)] fun p => χ p.1 * Fs (pa E) R θ l0 s p := lim_unique t3 (fun n => (hc _ (t1 n)).hf)
    (mem.mono fun p hp => ((an p hp).1.continuousAt.tendsto.comp t2).const_mul _)
  have hy : y =ᵐ[volume.restrict (cyl E.rad)] fun p => χ p.1 * Gs (pa E) R θ l0 s p := lim_unique t4 (fun n => (hc _ (t1 n)).hu)
    (mem.mono fun p hp => ((an p hp).2.continuousAt.tendsto.comp t2).const_mul _)
  -- the terms on the band
  have band : ∀ {Φ Φ' : ℝ → ℝ × ℝ → ℝ} {v : ℝ → Cyl E.rad}, Bd S A Φ Φ' C → (∀ σ ∈ T, v σ =ᵐ[volume.restrict (cyl E.rad)] fun p => 2 * deriv χ p.1 * -Φ σ p) →
      ∃ z : Cyl E.rad, z =ᵐ[volume.restrict (cyl E.rad)] (fun p => 2 * deriv χ p.1 * -Φ s p) ∧ Tendsto (fun n => v (t n)) atTop (𝓝 z) := by
    intro Φ Φ' v hΦ hv
    have hdc : Continuous fun p : ℝ × ℝ => 2 * deriv χ p.1 := (h.cont'.comp continuous_fst).const_mul 2
    have L : MemLp (A.indicator fun p : ℝ × ℝ => 2 * deriv χ p.1 * -Φ s p) 2 (volume.restrict (cyl E.rad)) := by
      refine (memLp_indicator_iff_restrict hA.nullMeasurableSet).2 ?_
      rw [Measure.restrict_restrict hA, inter_eq_left.2 hAs]
      have : IsFiniteMeasure (volume.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hAf.lt_top⟩
      refine MemLp.of_bound (hdc.aestronglyMeasurable.mul (hΦ.meas s).neg) (2 * M * C) ((ae_restrict_iff' hA).2 (Eventually.of_forall fun p hp => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_neg]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hM _) (by norm_num)) (hΦ.bd p hp s hsI).1 (abs_nonneg _) (by positivity)
    have hz : L.toLp _ =ᵐ[volume.restrict (cyl E.rad)] fun p => 2 * deriv χ p.1 * -Φ s p := by
      filter_upwards [L.coeFn_toLp, mem] with p a1 a2
      rw [a1]
      by_cases hp : p ∈ A
      · rw [indicator_of_mem hp]
      · rw [indicator_of_notMem hp, hM1 p.1 fun h1 => hp ⟨h1, a2.2⟩]; ring
    refine ⟨L.toLp _, hz, ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set N := ‖indicatorConstLp 2 (μ := volume.restrict (cyl E.rad)) hA (ne_top_of_le_ne_top hAf (Measure.restrict_apply_le _ _)) (1 : ℝ)‖
    have lim : Tendsto (fun n => |2 * M * (C * (1 + 2 * S) * |t n - s|)| * N) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => |t n - s|) atTop (𝓝 0) := by simpa using (t2.sub_const s).abs
      have := (((h1.const_mul (C * (1 + 2 * S))).const_mul (2 * M)).abs).mul_const N
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ lim
    filter_upwards [tI] with n hn
    refine norm_band hA hAf ?_
    filter_upwards [Lp.coeFn_sub (v (t n)) (L.toLp _), hv _ (t1 n), hz, mem] with p a1 a2 a3 a4
    rw [a1, Pi.sub_apply, a2, a3]
    by_cases hp : p ∈ A
    · rw [indicator_of_mem hp, show 2 * deriv χ p.1 * -Φ (t n) p - 2 * deriv χ p.1 * -Φ s p = -(2 * deriv χ p.1 * (Φ (t n) p - Φ s p)) by ring, abs_neg, abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hM _) (by norm_num)) (hΦ.lip hp hn hsI) (abs_nonneg _) (by positivity)
    · rw [indicator_of_notMem hp, hM1 p.1 fun h1 => hp ⟨h1, a4.2⟩]; simp
  obtain ⟨p₀, hp0, hp1⟩ := band b4 (v := p) fun σ hσ => by
    filter_upwards [(hc σ hσ).hp, mem] with x a1 a2
    rw [a1, dt_F Q .base a2.1]
  obtain ⟨r₀, hr0, hr1⟩ := band b3 (v := r) fun σ hσ => by
    filter_upwards [(hc σ hσ).hr, mem] with x a1 a2
    rw [a1, dt_G Q .base a2.1]
  have hcl := graph_closed E
  refine ⟨x, y, p₀, r₀, ⟨hx, hy, ?_, ?_, ?_, fun q hq => ?_⟩, t, fun n => f (t n), fun n => u (t n), fun n => ⟨fun h0 => t1 n (by simp [h0]), p (t n), r (t n), hc _ (t1 n)⟩, t2, t3, t4⟩
  · filter_upwards [hp0, mem] with p a1 a2
    rw [a1, dt_F Q .base a2.1]
  · filter_upwards [hr0, mem] with p a1 a2
    rw [a1, dt_G Q .base a2.1]
  · exact hcl.mem_of_tendsto (t3.prodMk_nhds ((t2.smul t4).add hp1)) (Eventually.of_forall fun n => (hc _ (t1 n)).graph)
  · exact tendsto_nhds_unique ((tendsto_const_nhds.inner t4).congr fun n => (hc _ (t1 n)).adj q hq) (tendsto_const_nhds.inner ((t2.smul t3).add hr1))

/-- **The graph conditions at every energy.** -/
theorem cut_all (P : Good.Ph E R θ) (hF : E.Freq R) (σ : ℝ) : CutP E σ (Fs (pa E) R θ l0 σ) (Gs (pa E) R θ l0 σ) :=
  Cutd.cutP fun _ _ _ hχ ha => by obtain ⟨f, u, p, r, h, -⟩ := seq P hF hχ ha σ; exact ⟨f, u, p, r, h⟩

/-- The constructed waves are solutions. -/
theorem solution (P : Good.Ph E R θ) (hF : E.Freq R) (σ : ℝ) : IsPairSolution E σ (Fs (pa E) R θ l0 σ, Gs (pa E) R θ l0 σ) where
  smooth := ⟨(Fs_smooth P.good .base σ).mono (prod_mono le_rfl (subset_univ _)), (Gs_smooth P.good .base σ).mono (prod_mono le_rfl (subset_univ _))⟩
  equation := fun p hp => equation P.good hp.1 p.2 σ
  cutoff := cut_all P hF σ

end ZeroWaves.Close
