/-
Theorem 8.1, part 15: the statement for an end from two facts: the qualitative statement for each `Y`, and the estimate of the distance of `J h - β κ G₀` from the zero modes. The left end.
-/
import WaveTransform.RemainLeft
import ZeroWaves.WaveZero

namespace WaveTransform.REnd

open Set Filter Topology MeasureTheory PrescribedMean ZeroWaves ZeroWaves.Ser ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.OvC RKer RLim RProf RPot RSrc RMass
open scoped ContDiff

variable {E : End}

/-- The qualitative statement. -/
def Qual (E : End) : Prop := ∀ Y ∈ E.rad, means E.graph (Ioi Y) = univ ∧ ∃ B : X →L[ℝ] X, B.IsPositive ∧ IsCompactOperator B ∧ ‖B‖ < 1 ∧
  ∀ (h : X) (L : Cyl E.rad), L =ᵐ[volume.restrict (cyl E.rad)] (Ioi Y).indicator (fun y => h (y - Y) / √Real.pi) ∘ Prod.fst → inner ℝ h (B h) = Metric.infDist L (zeroModes E.graph : Set (Cyl E.rad)) ^ 2

/-- The estimate of the distance. -/
def Edge (E : End) (d : ℕ) (A : ℝ) (G : ℝ × ℝ → ℝ) : Prop := ∀ s D : ℝ, s ^ 2 = 1 → Asy d G s → 0 ≤ D → ∃ C Y₀, 0 ≤ C ∧ ∀ {h : X} {η : ℝ → ℝ} {c e : ℝ}, Prof h η c e → ∀ Y ≥ Y₀, ∀ J w ρ : Cyl E.rad,
  J =ᵐ[volume.restrict (cyl E.rad)] (fun p => η (p.1 - Y) / √Real.pi) → w =ᵐ[volume.restrict (cyl E.rad)] (fun p => kap d Y h p.1 * G p) →
  (∀ x ∈ E.graph, inner ℝ x.2 (J - (bet A s d * Real.exp (-(d * Y))) • w) = inner ℝ x.1 ρ) →
  (∀ᵐ p ∂volume.restrict (cyl E.rad), |ρ p| ≤ D * Real.exp (-((d + 3 / 4) * p.1)) * |η (p.1 - Y)|) →
  Metric.infDist (J - (bet A s d * Real.exp (-(d * Y))) • w) (zeroModes E.graph : Set (Cyl E.rad)) ≤ C * Real.exp (-((d + 1 / 4) * Y)) * ‖h‖

theorem assemble (hE : E.Adm) {d : ℕ} {A : ℝ} (L : Lead E d A) (hQ : Qual E)
    (hed : ∀ θ : ℕ → ℝ → ℝ, (∀ R, E.Freq R → Good.Ph E R (θ R)) → IsWaveFamily E (fun R σ => (Fs (pa E) R (θ R) l0 σ, Gs (pa E) R (θ R) l0 σ)) θ → Edge E d A (Gs (pa E) (2 * d) (θ (2 * d)) l0 0)) :
    ∃ B K : ℝ → X →L[ℝ] X,
      (∀ Y ∈ E.rad, (B Y).IsPositive ∧ IsCompactOperator (B Y) ∧ ‖B Y‖ < 1 ∧ means E.graph (Ioi Y) = univ ∧
        ∀ (h : X) (L : Cyl E.rad), L =ᵐ[volume.restrict (cyl E.rad)] (Ioi Y).indicator (fun y => h (y - Y) / √Real.pi) ∘ Prod.fst →
          inner ℝ h (B Y h) = Metric.infDist L (zeroModes E.graph : Set (Cyl E.rad)) ^ 2) ∧
        (∀ Y (h : X), K Y h =ᵐ[volume.restrict (Ioi 0)] fun x => ∫ x' in Ioi 0, Real.exp (-(d * (x + x'))) * (Y + min x x' - E.deficit d) * h x') ∧
        Tendsto (fun Y => ‖Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • K Y‖) atTop (𝓝 0) ∧
        Tendsto (fun Y => Real.exp (2 * d * Y) * ‖B Y‖ * (16 * d ^ 3 / A ^ 2) - (Y + 1 / (4 * d) - E.deficit d)) atTop (𝓝 0) := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast L.pos
  obtain ⟨θ, hP, hU⟩ := Exist.family hE
  set G := Gs (pa E) (2 * d) (θ (2 * d)) l0 0 with hG
  let B : ℝ → X →L[ℝ] X := fun Y => if h : Y ∈ E.rad then (hQ Y h).2.choose else 0
  have hB : ∀ Y (h : Y ∈ E.rad), B Y = (hQ Y h).2.choose := fun Y h => dite_eq_left h
  have hBs : ∀ Y (h : Y ∈ E.rad), _ := fun Y h => (hQ Y h).2.choose_spec
  refine ⟨B, KY hd (E.deficit d), fun Y hY => ?_, fun Y h => KY_ae hd _ Y h, ?_⟩
  · rw [hB Y hY]; obtain ⟨h1, h2, h3, h4⟩ := hBs Y hY; exact ⟨h1, h2, h3, (hQ Y hY).1, h4⟩
  -- the wave at zero energy
  have F0 : ∀ p ∈ cyl E.rad, Fs (pa E) (2 * d) (θ (2 * d)) l0 0 p = 0 := fun p hp => ((hP _ L.freq).pure hp.1 p.2).2 L.closed
  have mc : ∀ Y, MeasurableSet (cyl (E.rad ∩ Iio Y)) := fun Y => ((rad_meas E).inter measurableSet_Iio).prod measurableSet_Ioo
  have sub : ∀ Y, cyl (E.rad ∩ Iio Y) ⊆ cyl E.rad := fun Y => prod_mono inter_subset_left Subset.rfl
  have aG : AEStronglyMeasurable G (volume.restrict (cyl E.rad)) :=
    (((hU.solution _ L.freq 0).smooth.2.continuousOn).mono (prod_mono Subset.rfl Ioo_subset_Icc_self)).aestronglyMeasurable (CutW.meas E)
  have iG : ∀ Y, IntegrableOn (fun p => G p ^ 2) (cyl (E.rad ∩ Iio Y)) := fun Y => by
    refine IntegrableOn.congr_fun ((Overlap.overlaps hE hU L.freq L.freq 0 0).1 Y) (fun p hp => ?_) (mc Y)
    simp only; rw [F0 p (sub Y hp)]; ring
  have mG : Tendsto (fun Y => Y - ∫ p in cyl (E.rad ∩ Iio Y), G p ^ 2) atTop (𝓝 (E.deficit d)) := by
    have h1 := Zero.mass hE hU L.freq
    rw [show ((2 * d : ℕ) : ℝ) / 2 = d by push_cast; ring] at h1
    refine h1.congr fun Y => ?_
    congr 1; refine setIntegral_congr_fun (mc Y) fun p hp => ?_
    simp only; rw [F0 p (sub Y hp)]; ring
  obtain ⟨g, hg, Y₁, hm⟩ := RMass.mass (rad_meas E) aG iG mG hd
  obtain ⟨s, D, hs, hD, has, hsrc⟩ := source hE L hP hU
  obtain ⟨C₀, Y₂, hC₀, he⟩ := hed θ hP hU s D hs has hD
  obtain ⟨C₁, hC₁, ho⟩ := ROrth.orth hE L hP hU
  have := Defect.zeroModes_proj E.graph
  refine finish (Z := zeroModes E.graph) hd (Y₀ := max 1 (max Y₁ Y₂)) L.ne (bet_sq hs d) hC₀ hC₁ hg B (fun Y hY => ?_) fun Y hY h hh => ?_
  · have hr : Y ∈ E.rad := rad_pos (by linarith [(le_max_left _ _).trans hY])
    rw [hB Y hr]; exact (hBs Y hr).1.isSymmetric
  · obtain ⟨η, c, e, P⟩ := hh
    have hY1 : 1 ≤ Y := (le_max_left _ _).trans hY
    have hr : Y ∈ E.rad := rad_pos (by linarith)
    obtain ⟨J, w, ρ, h1, h2, h3, h4⟩ := hsrc P Y hY1
    refine ⟨J, w, ?_, hm Y ((le_max_left _ _).trans ((le_max_right _ _).trans hY)) h w h2, he P Y ((le_max_right _ _).trans ((le_max_right _ _).trans hY)) J w ρ h1 h2 h3 h4, fun z hz => ?_⟩
    · rw [hB Y hr]
      refine (hBs Y hr).2.2.2 h J (h1.trans ?_)
      have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict (cyl E.rad)) (volume.restrict E.rad) := by rw [Defect.cyl_prod]; exact Measure.quasiMeasurePreserving_fst
      have q2 : ∀ᵐ y ∂volume.restrict E.rad, y ∈ Ioi Y → h (y - Y) = η (y - Y) := by
        have q3 : QuasiMeasurePreserving (fun y : ℝ => y - Y) volume volume := (measurePreserving_sub_right volume Y).quasiMeasurePreserving
        have q4 := q3.ae ((ae_restrict_iff' measurableSet_Ioi).1 P.ae)
        refine ae_restrict_of_ae ?_
        filter_upwards [q4] with y hy hy' using hy (mem_Ioi.2 (sub_pos.2 hy'))
      filter_upwards [q1.ae q2] with p hp
      change _ = (Ioi Y).indicator _ p.1
      by_cases hp' : p.1 ∈ Ioi Y
      · rw [indicator_of_mem hp', hp hp']
      · rw [indicator_of_notMem hp', P.zero _ fun h => hp' (by have := P.pos.trans h.1; exact sub_pos.1 this), zero_div]
    · have := ho P Y hY1 w h2 z hz
      refine this.trans ?_
      have h5 : Real.exp (-(Y / 2)) ≤ Real.exp (-(Y / 4)) := Real.exp_le_exp.2 (by linarith)
      gcongr

/-- The weighted integral of a shifted profile. -/
theorem prof_int {a : ℝ} (ha : 0 < a) {h : X} {η : ℝ → ℝ} {c e : ℝ} (P : Prof h η c e) (Y : ℝ) :
    Integrable (fun y => Real.exp (-(a * y)) * |η (y - Y)|) ∧ ∫ y, Real.exp (-(a * y)) * |η (y - Y)| ≤ Real.exp (-(a * Y)) * (‖ev ha‖ * ‖h‖) := by
  have e0 : (fun y => Real.exp (-(a * y)) * |η (y - Y)|) = fun y => (fun x => Real.exp (-(a * Y)) * (Real.exp (-(a * x)) * |η x|)) (y - Y) := by
    funext y; simp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have i0 : Integrable fun x => Real.exp (-(a * x)) * |η x| := by
    refine Continuous.integrable_of_hasCompactSupport (by have := P.smooth.continuous; fun_prop) (HasCompactSupport.intro (isCompact_Icc (a := c) (b := e)) fun x hx => ?_)
    rw [P.zero x fun h => hx (Ioo_subset_Icc_self h)]; simp
  refine ⟨by rw [e0]; exact (i0.const_mul _).comp_sub_right Y, ?_⟩
  rw [e0, integral_sub_right_eq_self (fun x => Real.exp (-(a * Y)) * (Real.exp (-(a * x)) * |η x|)) Y, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h1 := (le_abs_self _).trans (cs (exp_memLp ha) (Lp.memLp h).norm)
  have hn : ‖(Lp.memLp h).norm.toLp _‖ = ‖h‖ := by rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable h), Lp.norm_def]
  rw [hn] at h1
  refine le_trans (le_of_eq ?_) h1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun x hx => by rw [P.zero x fun h => hx (P.pos.trans h.1)]; simp]
  refine integral_congr_ae ?_
  filter_upwards [P.ae] with x hx
  rw [hx, Real.norm_eq_abs]

theorem qual_left {m dn : ℕ} (he : Even dn) (hmn : 2 * m ≤ dn) : Qual (.left m dn) := fun Y hY =>
  RAbs.shifted (I := Ioi 0) (G := leftGraph m dn) (Ioi_subset_Ioi (le_of_lt hY)) (by intro i; exact Defect.left_compact he hmn _ _) (RLeft.inj he hmn hY)

theorem edge_left {m dn : ℕ} (he : Even dn) (hmn : 2 * m ≤ dn) (d : ℕ) (A : ℝ) (G : ℝ × ℝ → ℝ) : Edge (.left m dn) d A G := by
  intro b D _ _ hD
  obtain ⟨C, hC, hc⟩ := RLeft.edge_le he hmn
  have ha : (0 : ℝ) < d + 1 / 4 := by positivity
  refine ⟨C * (2 * D * Real.pi * ‖ev ha‖), 0, by positivity, fun {h η c e} P Y hY J w ρ _ _ h3 h4 => ?_⟩
  obtain ⟨i1, i2⟩ := prof_int ha P Y
  have hs : ∀ᵐ p ∂volume.restrict (cyl (Ioi 0)), √(1 + p.1) * |ρ p| ≤ (2 * D) * (Real.exp (-((d + 1 / 4) * p.1)) * |η (p.1 - Y)| * 1) := by
    filter_upwards [h4, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo : MeasurableSet (cyl (Ioi 0)))] with p hp hp0
    have h0 : 0 < p.1 := hp0.1
    have h1 : √(1 + p.1) ≤ 2 * Real.exp (1 / 2 * p.1) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have := Real.add_one_le_exp p.1
      have e1 : Real.exp (1 / 2 * p.1) ^ 2 = Real.exp p.1 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, e1]; linarith [Real.exp_pos p.1]
    have h2 : Real.exp (1 / 2 * p.1) * Real.exp (-((d + 3 / 4) * p.1)) = Real.exp (-((d + 1 / 4) * p.1)) := by rw [← Real.exp_add]; congr 1; ring
    refine (mul_le_mul h1 hp (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    rw [← h2]; ring
  have i3 : Integrable (fun p : ℝ × ℝ => (2 * D) * (Real.exp (-((d + 1 / 4) * p.1)) * |η (p.1 - Y)| * 1)) (volume.restrict (cyl (Ioi 0))) := by
    rw [Defect.cyl_prod]
    exact ((i1.mono_measure Measure.restrict_le_self).mul_prod (integrable_const 1)).const_mul _
  have i4 : Integrable (fun p => √(1 + p.1) * |ρ p|) (volume.restrict (cyl (Ioi 0))) := by
    refine i3.mono' ((by fun_prop : Measurable fun p : ℝ × ℝ => √(1 + p.1)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable ρ).norm) ?_
    filter_upwards [hs] with p hp
    rwa [Real.norm_of_nonneg (by positivity)]
  refine (hc _ ρ h3 i4).trans ?_
  rw [show C * (2 * D * Real.pi * ‖ev ha‖) * Real.exp (-((d + 1 / 4) * Y)) * ‖h‖ = C * (2 * D * (Real.exp (-((d + 1 / 4) * Y)) * (‖ev ha‖ * ‖h‖) * Real.pi)) by ring]
  refine mul_le_mul_of_nonneg_left ((integral_mono_ae i4 i3 hs).trans ?_) hC
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Defect.cyl_prod, integral_prod_mul (fun y => Real.exp (-((d + 1 / 4) * y)) * |η (y - Y)|) fun _ => (1 : ℝ)]
  have : ∫ _ in Ioo 0 Real.pi, (1 : ℝ) = Real.pi := by simp [Real.pi_pos.le]
  rw [this]
  exact mul_le_mul_of_nonneg_right ((setIntegral_le_integral i1 (ae_of_all _ fun y => by simp only [Pi.zero_apply]; positivity)).trans i2) Real.pi_pos.le

end WaveTransform.REnd
