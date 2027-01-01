/-
The left end, part 16: subsequences of pairs, and the dominated convergence of the products with the potential and of their means over `t`.
-/
import PrescribedMean.LeftNorm
import PrescribedMean.LeftFred
import HalfStrip.CompactAbs

namespace PrescribedMean.LeftSeq

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom LeftNorm

variable {m dn : ℕ}

theorem norm_le_eg {F G : ℝ × ℝ → ℝ} (h : MemLp G 2 (volume.restrict strip)) : ‖h.toLp G‖ ^ 2 ≤ eg F G := by
  rw [norm_toLp_sq, eg]; exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

/-- Bounded sequences of pairs have convergent subsequences. -/
theorem seqc (hd : Even dn ∨ dn = 1) {F G : ℕ → ℝ × ℝ → ℝ} (h : ∀ k, Sol m dn (F k) (G k)) {M : ℝ} (hM : ∀ k, eg (F k) (G k) ≤ M) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (g : H) (P : ℝ × ℝ → ℝ), Sol m dn P g ∧ (∀ p ∈ closedStrip, Tendsto (fun k => F (ψ k) p) atTop (𝓝 (P p))) ∧
      ∀ z : H, Tendsto (fun k => inner ℝ ((h (ψ k)).1.img.toLp _) z) atTop (𝓝 (inner ℝ g z)) := by
  obtain ⟨ψ, hψ, g, hg⟩ := weak_sub (f := fun k => (h k).1.img.toLp _) (A := √M) fun k => Real.le_sqrt_of_sq_le ((norm_le_eg (h k).1.img).trans (hM k))
  obtain ⟨θ, hθ, P, hP, hl⟩ := limit hd (fun k => h (ψ k)) (fun k => hM (ψ k)) hg
  exact ⟨ψ ∘ θ, hψ.comp hθ, g, P, hP, hl, fun z => (hg z).comp hθ.tendsto_atTop⟩

/-- The pointwise bounds. -/
theorem ptw (m dn : ℕ) (hd : Even dn ∨ dn = 1) : ∃ K, 0 ≤ K ∧ ∀ F G M, Sol m dn F G → eg F G ≤ M →
    (∀ p ∈ strip, |V m (dn / 2) p * F p| ≤ K * √M * (af (3 / 8) p.1 * bf (7 / 8) p.2)) ∧
    ∀ p ∈ closedStrip, |F p| ≤ K * √M * √(1 + p.1) := by
  obtain ⟨C, hC, hap⟩ := apri_sol m dn hd
  obtain ⟨K, hK, hmaj⟩ := maj m dn hd
  refine ⟨K * √C + √C * √Real.pi, by positivity, fun F G M h hM => ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
  · have h1 := Est.mono (hap _ _ h (max p.1 2) (le_max_right _ _)) (mul_le_mul_of_nonneg_left hM hC)
    have h2 := hmaj _ _ _ (by linarith [le_max_right p.1 2]) h1 (3 / 8) le_rfl (by norm_num) p hp (le_max_left _ _)
    rw [show (5 / 4 - 3 / 8 : ℝ) = 7 / 8 by norm_num, Real.sqrt_mul hC] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (af_pos _ _).le (bf_pos hp.2).le))
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _)
  · have h1 := Est.mono (hap _ _ h (max p.1 2) (le_max_right _ _)) (mul_le_mul_of_nonneg_left hM hC)
    have hs : 0 ≤ p.1 := hp.1
    have h5 := h1.hol p.1 ⟨hs, le_max_left _ _⟩ p.2 hp.2 0 ⟨le_rfl, Real.pi_pos.le⟩
    rw [h1.z p.1 ⟨hs, le_max_left _ _⟩, sub_zero, sub_zero, abs_of_nonneg hp.2.1] at h5
    have h6 : |F p| ≤ √((1 + p.1) * (C * M) * Real.pi) :=
      Real.abs_le_sqrt (h5.trans (mul_le_mul_of_nonneg_left hp.2.2 (mul_nonneg (by linarith) h1.nn)))
    rw [Real.sqrt_mul (mul_nonneg (by linarith) h1.nn), Real.sqrt_mul (by linarith), Real.sqrt_mul hC] at h6
    refine h6.trans ?_
    have h7 : 0 ≤ K * √C * √M * √(1 + p.1) := by positivity
    linarith

/-- Dominated convergence in `L²`. -/
theorem l2_dct {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : ℕ → α → ℝ} {f₀ b : α → ℝ} (hf : ∀ k, MemLp (f k) 2 μ) (hb : MemLp b 2 μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, |f k x| ≤ b x) (hl : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (f₀ x))) :
    ∃ h₀ : MemLp f₀ 2 μ, Tendsto (fun k => (hf k).toLp _) atTop (𝓝 (h₀.toLp _)) := by
  have hle' := ae_all_iff.2 hle
  have h1 : ∀ᵐ x ∂μ, |f₀ x| ≤ b x := by
    filter_upwards [hle', hl] with x a1 a2 using le_of_tendsto' a2.abs a1
  have h₀ : MemLp f₀ 2 μ := hb.mono (aestronglyMeasurable_of_tendsto_ae _ (fun k => (hf k).aestronglyMeasurable) hl)
    (h1.mono fun x hx => by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hx.trans (le_abs_self _))
  refine ⟨h₀, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 : ∀ k, ‖(hf k).toLp _ - h₀.toLp _‖ ^ 2 = ∫ x, (f k x - f₀ x) ^ 2 ∂μ := fun k => by
    rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (((hf k).sub h₀).coeFn_toLp.mono fun p hp => ?_)
    simp only [hp]; simp [pow_two]
  have h3 : Tendsto (fun k => ∫ x, (f k x - f₀ x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun k x => (f k x - f₀ x) ^ 2) (f := fun _ => 0) (fun x => 4 * b x ^ 2)
      (fun k => ((hf k).aestronglyMeasurable.sub h₀.aestronglyMeasurable).pow 2) (hb.integrable_sq.const_mul 4) (fun k => ?_) ?_
    · simpa using this
    · filter_upwards [hle k, h1] with x a1 a2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have := (abs_sub _ _).trans (add_le_add a1 a2)
      calc _ ≤ (b x + b x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = _ := by ring
    · filter_upwards [hl] with x a1
      have := (a1.sub_const (f₀ x)).pow 2
      simpa using this
  have h4 := h3.sqrt
  rw [Real.sqrt_zero] at h4
  exact h4.congr fun k => by rw [← h2, Real.sqrt_sq (norm_nonneg _)]

/-- The integral over `t`. -/
noncomputable def mn (u : ℝ × ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in Ioo 0 Real.pi, u (s, t)

/-- The constant of the means. -/
noncomputable def cB : ℝ := ∫ t in Ioo 0 Real.pi, bf (7 / 8) t

theorem mn_bound {u : ℝ × ℝ → ℝ} {c : ℝ} (hb : ∀ᵐ p ∂volume.restrict strip, |u p| ≤ c * (af (3 / 8) p.1 * bf (7 / 8) p.2)) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), |mn u s| ≤ c * cB * af (3 / 8) s := by
  filter_upwards [LeftMean.ae_slices hb] with s hs
  have h1 := norm_integral_le_of_norm_le ((bf_int (θ := 7 / 8) (by norm_num)).const_mul (c * af (3 / 8) s))
    (hs.mono fun t ht => by rw [Real.norm_eq_abs, mul_assoc]; exact ht)
  rw [integral_const_mul, Real.norm_eq_abs] at h1
  calc _ ≤ _ := h1
    _ = _ := by rw [cB]; ring

theorem mn_memLp {u : ℝ × ℝ → ℝ} (hu : AEStronglyMeasurable u (volume.restrict strip)) {c : ℝ}
    (hb : ∀ᵐ p ∂volume.restrict strip, |u p| ≤ c * (af (3 / 8) p.1 * bf (7 / 8) p.2)) : MemLp (mn u) 2 (volume.restrict (Ioi 0)) := by
  refine ((af_sq (θ := 3 / 8) (by norm_num)).const_mul (c * cB)).mono ?_ ((mn_bound hb).mono fun s hs => ?_)
  · rw [LeftMean.strip_prod] at hu; exact hu.integral_prod_right'
  · rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hs.trans (le_abs_self _)

theorem mn_dct {u : ℕ → ℝ × ℝ → ℝ} {u₀ : ℝ × ℝ → ℝ} (hu : ∀ k, AEStronglyMeasurable (u k) (volume.restrict strip)) {c : ℝ}
    (hb : ∀ k, ∀ᵐ p ∂volume.restrict strip, |u k p| ≤ c * (af (3 / 8) p.1 * bf (7 / 8) p.2))
    (hl : ∀ᵐ p ∂volume.restrict strip, Tendsto (fun k => u k p) atTop (𝓝 (u₀ p))) :
    ∃ h₀ : MemLp (mn u₀) 2 (volume.restrict (Ioi 0)), Tendsto (fun k => (mn_memLp (hu k) (hb k)).toLp _) atTop (𝓝 (h₀.toLp _)) := by
  refine l2_dct _ ((af_sq (θ := 3 / 8) (by norm_num)).const_mul (c * cB)) (fun k => mn_bound (hb k)) ?_
  have hm : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ k, AEStronglyMeasurable (fun t => u k (s, t)) (volume.restrict (Ioo 0 Real.pi)) :=
    ae_all_iff.2 fun k => by have := hu k; rw [LeftMean.strip_prod] at this; exact this.prodMk_left
  filter_upwards [LeftMean.ae_slices hl, LeftMean.ae_slices (ae_all_iff.2 hb), hm] with s a1 a2 a3
  exact tendsto_integral_of_dominated_convergence (fun t => c * af (3 / 8) s * bf (7 / 8) t) a3 ((bf_int (θ := 7 / 8) (by norm_num)).const_mul _)
    (fun k => a2.mono fun t ht => by rw [Real.norm_eq_abs, mul_assoc]; exact ht k) a1

/-- For a closed wall the mean of the image is the mean of `V F`. -/
theorem mn_img (he : Even dn) {F G : ℝ × ℝ → ℝ} (h : Sol m dn F G) :
    ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), mn G s = mn (fun p => V m (dn / 2) p * F p) s := by
  set k := mix m (dn / 2) F G with hk
  have h0 : ∀ s, 0 ≤ s → ∫ x in (0 : ℝ)..s, mn k x = 0 := fun s hs => by
    have h1 := h.1.eq s Real.pi hs pi_mem
    rw [h.1.zp he s hs, dprim, box] at h1
    have h2 := h.1.int s Real.pi hs pi_mem
    simp only at h1
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact h2)] at h1
    rw [intervalIntegral.integral_of_le hs]
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_) h1.symm
    exact (integral_Ioc_eq_integral_Ioo (μ := volume) (f := fun y => k (x, y)) (x := 0) (y := Real.pi)).symm
  have hloc : ∀ S, 0 ≤ S → IntegrableOn (mn k) (Ioc 0 S) := fun S hS => by
    have h2 : IntegrableOn k (box S Real.pi) := h.1.int S Real.pi hS pi_mem
    rw [box, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
    refine h2.integral_prod_left.congr (.of_forall fun x => ?_)
    exact integral_Ioc_eq_integral_Ioo
  have h3 : ∀ N : ℕ, ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) N), mn k s = 0 := fun N => by
    have hi : IntegrableOn (fun p : ℝ × ℝ => mn k p.1) (box N 1) := by
      rw [box, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (hloc N (Nat.cast_nonneg N)).comp_fst _
    have h4 := ae_eq_zero_of_dprim (Nat.cast_nonneg N) zero_le_one hi fun s hs t ht => by
      have h5 : ∀ x ∈ Ioc (0 : ℝ) s, ∫ y in Ioc (0 : ℝ) t, mn k x = t * mn k x := fun x _ => by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.1, smul_eq_mul]
      rw [dprim, box, Measure.volume_eq_prod, setIntegral_prod _ (by
        rw [← Measure.volume_eq_prod]; exact hi.mono_set (box_mono hs.2 ht.2)), setIntegral_congr_fun measurableSet_Ioc h5, integral_const_mul,
        ← intervalIntegral.integral_of_le hs.1, h0 s hs.1, mul_zero]
    rw [box, Measure.volume_eq_prod, ← Measure.prod_restrict] at h4
    filter_upwards [Measure.ae_ae_of_ae_prod h4] with s hs
    have : (ae (volume.restrict (Ioc (0 : ℝ) 1))).NeBot := ae_neBot.2 fun h0 => by
      have := congrArg (fun μ : Measure ℝ => μ univ) h0
      simp at this
    obtain ⟨t, ht⟩ := hs.exists
    exact ht
  have h4 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), mn k s = 0 := by
    rw [← iUnion_Ioc_eq_Ioi_self_iff (f := fun N : ℕ => (N : ℝ)) |>.2 fun x _ => exists_nat_ge x, ae_restrict_iUnion_iff]; exact h3
  obtain ⟨K, hK, hp⟩ := ptw m dn (Or.inl he)
  have h5 := (hp F G _ h le_rfl).1
  have h6 : IntegrableOn (fun p => V m (dn / 2) p * F p) strip := by
    refine Integrable.mono' ((prod_int (af_int (θ := 3 / 8) (by norm_num)) (bf_int (θ := 7 / 8) (by norm_num))).const_mul (K * √(eg F G)))
      ((measurable_potential _ _ _ _).aestronglyMeasurable.mul (cont_aesm h.1.cont)) ((ae_restrict_mem measurableSet_strip).mono fun p hp => h5 p hp)
  have h7 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), IntegrableOn (fun t => V m (dn / 2) (s, t) * F (s, t)) (Ioo 0 Real.pi) := by
    rw [IntegrableOn, LeftMean.strip_prod] at h6; exact h6.prod_right_ae
  have h8 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), IntegrableOn (fun t => G (s, t)) (Ioo 0 Real.pi) := by
    have := h.1.img; rw [LeftMean.strip_prod] at this
    have h9 := this.integrable_sq.prod_right_ae
    filter_upwards [h9, this.aestronglyMeasurable.prodMk_left] with s a1 a2
    exact ((memLp_two_iff_integrable_sq a2).2 a1).integrable one_le_two
  filter_upwards [h4, h7, h8] with s a1 a2 a3
  have h9 : mn k s = 1 / 2 * (mn G s - mn (fun p => V m (dn / 2) p * F p) s) := by
    rw [mn, mn, mn, ← integral_sub a3 a2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [hk, mix]; ring
  rw [a1] at h9; linarith

end PrescribedMean.LeftSeq
