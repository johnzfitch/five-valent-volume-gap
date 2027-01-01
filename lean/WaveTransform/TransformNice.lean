/-
The transform, part 19: bounded coefficients with bounded support are dense in `L²(ℝ, dσ / (π R))`, and they detect zero.
-/
import WaveTransform.TransformKer
import WaveTransform.DefectMain
import ZeroWaves.WaveDefs

namespace WaveTransform.Nice

open MeasureTheory Set Filter Topology WaveTransform.Ker

/-- The measure `a dσ`. -/
noncomputable def ms (a : ℝ) : Measure ℝ := ENNReal.ofReal a • volume

variable {a : ℝ}

theorem ms_int (ha : 0 < a) (f : ℝ → ℝ) : ∫ σ, f σ ∂ms a = a * ∫ σ, f σ := by
  rw [ms, integral_smul_measure, ENNReal.toReal_ofReal ha.le, smul_eq_mul]

theorem ms_integrable {f : ℝ → ℝ} (h : Integrable f) : Integrable f (ms a) := h.smul_measure ENNReal.ofReal_ne_top

theorem ms_ae (ha : 0 < a) {P : ℝ → Prop} : (∀ᵐ σ ∂ms a, P σ) ↔ ∀ᵐ σ, P σ := Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.2 ha).ne'

theorem ms_aeeq (ha : 0 < a) {f g : ℝ → ℝ} : f =ᵐ[ms a] g ↔ f =ᵐ[volume] g := ms_ae ha

/-- Coefficients detect zero. -/
theorem detect {z : ℝ → ℝ} (hz : AEStronglyMeasurable z volume) (h : ∀ B c, Co c B → ∫ σ, z σ * c σ = 0) : z =ᵐ[volume] 0 := by
  obtain ⟨w, hw, e⟩ := hz
  have mw := hw.measurable
  have key : ∀ n : ℕ, ∀ᵐ σ : ℝ, |σ| ≤ (n : ℝ) → |w σ| ≤ (n : ℝ) → w σ = 0 := fun n => by
    set A : Set ℝ := {σ | |σ| ≤ n ∧ |w σ| ≤ n} with hA
    have mA : MeasurableSet A := (measurableSet_le measurable_id.abs measurable_const).inter (measurableSet_le mw.abs measurable_const)
    have co : Co (A.indicator w) n := by
      refine ⟨mw.indicator mA, fun x => ?_, fun x hx => indicator_of_notMem (fun h => absurd h.1 (not_le.2 hx)) _⟩
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]; exact hx.2
      · rw [indicator_of_notMem hx, abs_zero]; positivity
    have h0 := h n _ co
    have e2 : ∫ σ, z σ * A.indicator w σ = ∫ σ, A.indicator w σ ^ 2 := by
      refine integral_congr_ae (e.mono fun σ hσ => ?_)
      simp only [hσ]
      by_cases hx : σ ∈ A
      · rw [indicator_of_mem hx, sq]
      · rw [indicator_of_notMem hx]; ring
    rw [e2] at h0
    have i2 : Integrable fun σ => A.indicator w σ ^ 2 := by
      have h1 : IntegrableOn (fun σ => A.indicator w σ ^ 2) (Icc (-(n : ℝ)) n) := co.memLp.integrable_sq
      refine h1.integrable_of_forall_notMem_eq_zero fun σ hσ => ?_
      rw [co.zero σ (not_le.1 fun h' => hσ (abs_le.1 h'))]; ring
    have h3 := (integral_eq_zero_iff_of_nonneg (fun σ => sq_nonneg _) i2).1 h0
    filter_upwards [h3] with σ hσ a b
    have hA' : σ ∈ A := ⟨a, b⟩
    have : A.indicator w σ = w σ := indicator_of_mem hA' _
    simpa [this] using hσ
  filter_upwards [e, ae_all_iff.2 key] with σ h1 h2
  obtain ⟨n, hn⟩ := exists_nat_ge (max |σ| |w σ|)
  rw [h1, h2 n ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)]; rfl

/-- The nice elements. -/
def nice (a : ℝ) : Submodule ℝ (Lp ℝ 2 (ms a)) where
  carrier := {c | ∃ B c', Co c' B ∧ c =ᵐ[ms a] c'}
  add_mem' := by
    rintro c d ⟨B, c', h, e⟩ ⟨D, d', k, f⟩
    refine ⟨B + D, fun x => c' x + d' x, ⟨h.meas.add k.meas, fun x => (abs_add_le _ _).trans (add_le_add (h.le x) (k.le x)), fun x hx => ?_⟩, ?_⟩
    · rw [h.zero x (by linarith [k.nonneg]), k.zero x (by linarith [h.nonneg]), add_zero]
    · filter_upwards [Lp.coeFn_add c d, e, f] with x h1 h2 h3 using by rw [h1, Pi.add_apply, h2, h3]
  zero_mem' := ⟨0, fun _ => 0, ⟨measurable_const, by simp, by simp⟩, Lp.coeFn_zero _ _ _⟩
  smul_mem' := by
    rintro r c ⟨B, c', h, e⟩
    refine ⟨(|r| + 1) * B, fun x => r * c' x, ⟨h.meas.const_mul r, fun x => ?_, fun x hx => ?_⟩, ?_⟩
    · rw [abs_mul]; exact mul_le_mul (by linarith) (h.le x) (abs_nonneg _) (by positivity)
    · rw [h.zero x (by nlinarith [abs_nonneg r, h.nonneg]), mul_zero]
    · filter_upwards [Lp.coeFn_smul r c, e] with x h1 h2 using by rw [h1, Pi.smul_apply, h2, smul_eq_mul]

theorem co_memLp {c : ℝ → ℝ} {B : ℝ} (h : Co c B) : MemLp c 2 (ms a) := by
  refine (memLp_two_iff_integrable_sq h.meas.aestronglyMeasurable).2 (ms_integrable ?_)
  have h1 : IntegrableOn (fun σ => c σ ^ 2) (Icc (-B) B) := h.memLp.integrable_sq
  refine h1.integrable_of_forall_notMem_eq_zero fun σ hσ => ?_
  rw [h.zero σ (not_le.1 fun h' => hσ (abs_le.1 h'))]; ring

theorem toLp_mem {c : ℝ → ℝ} {B : ℝ} (h : Co c B) : (co_memLp (a := a) h).toLp c ∈ nice a := ⟨B, c, h, MemLp.coeFn_toLp _⟩

theorem inner_ms (ha : 0 < a) (f g : Lp ℝ 2 (ms a)) : inner ℝ f g = a * ∫ σ, f σ * g σ := by
  rw [L2.inner_def, ← ms_int ha]
  exact integral_congr_ae (.of_forall fun σ => by simp [mul_comm])

theorem eq_zero_of_nice (ha : 0 < a) {z : Lp ℝ 2 (ms a)} (h : ∀ c ∈ nice a, inner ℝ z c = 0) : z = 0 := by
  have hz : AEStronglyMeasurable z volume :=
    (Lp.aestronglyMeasurable z).mono_ac (fun s hs => by simpa [ms, not_le.2 ha] using hs)
  have := detect hz fun B c hc => by
    have h1 := h _ (toLp_mem hc)
    rw [inner_ms ha] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left ha.ne'
    rw [← h2]
    refine integral_congr_ae (((ms_ae ha).1 (co_memLp (a := a) hc).coeFn_toLp).mono fun σ hσ => ?_)
    simp only [hσ]
  exact Lp.ext (((ms_aeeq ha).2 this).trans (Lp.coeFn_zero _ _ _).symm)

theorem nice_dense (ha : 0 < a) : DenseRange (nice a).subtype := by
  have h : (nice a).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    exact fun z hz => eq_zero_of_nice ha fun c hc => by rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 hz c hc
  have := (Submodule.dense_iff_topologicalClosure_eq_top).2 h
  simpa [DenseRange] using this

end WaveTransform.Nice
