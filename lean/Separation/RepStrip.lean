/-
The forward half of "Completeness of Separation", regularity: the local matrices agree, so that one Hermitian matrix serves on a whole connected open set.
-/
import Separation.RepGlob

namespace Separation.Rep

open MeasureTheory Set Filter Topology Complex Separation.Cauchy Separation.Wirt PhaseRule PhaseRule.LinearTest ComplexConjugate Separation.Herm Separation.Ext Matrix

variable {m n lam ρ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {K : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}

/-- `K` solves `∂_w² K = (P / 8 + E) K` on `S` in the sense of distributions. -/
def Weak (m n lam ρ : ℝ) (E : ℂ) (S : Set (ℝ × ℝ)) (K : ℝ × ℝ → ℝ) : Prop :=
  ∀ χ : ℝ × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ S →
    ∫ p, (K p : ℂ) * (pd (pd χ) p - (coeff m n lam ρ (wc p) + E) * χ p) = 0

/-- The matrix near a point. -/
theorem exists_ball (hF : Basis m n lam ρ E F) (hS : IsOpen S) (hs : S ⊆ wc ⁻¹' Om) (hK : LocallyIntegrableOn K S) (hW : Weak m n lam ρ E S K) {p₀ : ℝ × ℝ} (hp : p₀ ∈ S) :
    ∃ r > 0, Metric.ball p₀ r ⊆ S ∧ ∃ C : Matrix (Fin 2) (Fin 2) ℂ, C.IsHermitian ∧ ∀ᵐ p, p ∈ Metric.ball p₀ r → (K p : ℂ) = fm C F (wc p) := by
  obtain ⟨R, hR, hRS⟩ := Metric.isOpen_iff.1 hS p₀ hp
  have hr : 0 < R / 4 := by positivity
  let b : ContDiffBump p₀ := ⟨2 * (R / 4), 3 * (R / 4), by positivity, by linarith⟩
  have hwc : ∀ ζ : ℂ, wc (ζ.re, ζ.im) = ζ := fun ζ => by unfold wc; exact re_add_im ζ
  set Ω : Set ℂ := {ζ | (ζ.re, ζ.im) ∈ S} with hΩ
  have hΩo : IsOpen Ω := hS.preimage (by fun_prop : Continuous fun ζ : ℂ => (ζ.re, ζ.im))
  have hΩS : wc ⁻¹' Ω = S := by ext p; simp [hΩ, wc]
  have hΩOm : Ω ⊆ Om := fun ζ hζ => by have := hs hζ; rwa [mem_preimage, hwc] at this
  have hp' : wc p₀ ∈ Om := hs hp
  set c := wr (F 0) (F 1) (wc p₀) with hc
  have hc0 : c ≠ 0 := hF.wr _ hp'
  have s1 : Sol Ω (fun w => coeff m n lam ρ w + E) (F 0) := (hF.sol 0).mono hΩOm
  have s2 : Sol Ω (fun w => coeff m n lam ρ w + E) (fun w => c⁻¹ * F 1 w) := by
    have := ((hF.sol 0).comb (hF.sol 1) isOpen_Om 0 c⁻¹).mono hΩOm
    simpa using this
  have hwr : ∀ w ∈ Ω, wr (F 0) (fun w => c⁻¹ * F 1 w) w = 1 := fun w hw => by
    have h1 := (hF.sol 0).wr_const (hF.sol 1) isOpen_Om preconnected_Om (hΩOm hw) hp'
    have h2 : deriv (fun w => c⁻¹ * F 1 w) w = c⁻¹ * deriv (F 1) w := (((hF.sol 1).hasDerivAt isOpen_Om (hΩOm hw)).const_mul c⁻¹).deriv
    rw [← hc] at h1
    unfold LinearTest.wr at h1 ⊢
    rw [h2]
    calc _ = c⁻¹ * (F 0 w * deriv (F 1) w - deriv (F 0) w * F 1 w) := by ring
      _ = 1 := by rw [h1, inv_mul_cancel₀ hc0]
  obtain ⟨g₁, g₂, hg1, hg2, h⟩ := exists_local (K := K) (η := fun p => (b p : ℂ)) (O := Metric.ball p₀ (R / 4)) (ε := R / 4) hΩo s1 s2 hwr (by rwa [hΩS]) (by rw [hΩS]; exact hW)
    (ofRealCLM.contDiff.comp b.contDiff) (b.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)) (by
      rw [hΩS]
      have h1 : tsupport (fun p => (b p : ℂ)) ⊆ tsupport b := closure_mono fun p hp => by
        rw [Function.mem_support] at hp ⊢; exact fun h => hp (by simp [h])
      refine h1.trans (b.tsupport_eq.subset.trans ((Metric.closedBall_subset_ball ?_).trans hRS))
      show 3 * (R / 4) < R; linarith) Metric.isOpen_ball hr fun z hz w hw => by
      have : b w = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall]; rw [Metric.mem_ball] at hz; rw [← dist_eq_norm] at hw
        show _ ≤ 2 * (R / 4); linarith [dist_triangle w z p₀])
      simp [this]
  have hsub : Metric.ball p₀ (R / 4) ⊆ S := (Metric.ball_subset_ball (by linarith)).trans hRS
  refine ⟨R / 4, hr, hsub, ?_⟩
  refine exists_fm hF Metric.isOpen_ball (convex_ball _ _) (Metric.mem_ball_self hr) rfl (fun ζ hζ => hΩOm (hsub hζ))
    (g := fun a => if a = 0 then g₁ else fun w => conj c⁻¹ * g₂ w) (fun a => ?_) ?_
  · fin_cases a
    · exact hg1
    · exact hg2.const_mul _
  · filter_upwards [h] with p hp hpO
    rw [hp hpO, Fin.sum_univ_two]
    simp only [ite_true, one_ne_zero, ite_false, map_mul, conj_conj]; ring

/-- Two matrices that serve near the same point are equal. -/
theorem matrix_unique (hF : Basis m n lam ρ E F) {O : Set (ℝ × ℝ)} (hO : IsOpen O) {p₀ : ℝ × ℝ} (h0 : p₀ ∈ O) (hs : O ⊆ wc ⁻¹' Om) {C C' : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ᵐ p, p ∈ O → fm C F (wc p) = fm C' F (wc p)) : C = C' := by
  have hwc : ∀ ζ : ℂ, wc (ζ.re, ζ.im) = ζ := fun ζ => by unfold wc; exact re_add_im ζ
  have h1 : (fun p => fm C F (wc p)) =ᵐ[volume.restrict O] fun p => fm C' F (wc p) := (ae_restrict_iff' hO.measurableSet).2 h
  have h2 := Measure.eqOn_open_of_ae_eq h1 hO ((fm_cont hF C).comp continuous_wc.continuousOn hs) ((fm_cont hF C').comp continuous_wc.continuousOn hs)
  refine sub_eq_zero.1 (fm_zero hF (U := {ζ | (ζ.re, ζ.im) ∈ O}) (hO.preimage (by fun_prop : Continuous fun ζ : ℂ => (ζ.re, ζ.im))) (fun ζ hζ => ?_) (w₀ := wc p₀) (by simpa [wc] using h0) fun w hw => ?_)
  · have := hs hζ; rwa [mem_preimage, hwc] at this
  · have := h2 hw
    dsimp only at this
    rw [hwc] at this
    rw [fm_sub, this, sub_self]

/-- **Weak solutions are Hermitian forms of the basis.** -/
theorem exists_matrix (hF : Basis m n lam ρ E F) (hS : IsOpen S) (hc : IsPreconnected S) {p₀ : ℝ × ℝ} (h0 : p₀ ∈ S) (hs : S ⊆ wc ⁻¹' Om) (hK : LocallyIntegrableOn K S)
    (hW : Weak m n lam ρ E S K) : ∃ C : Matrix (Fin 2) (Fin 2) ℂ, C.IsHermitian ∧ ∀ᵐ p, p ∈ S → (K p : ℂ) = fm C F (wc p) := by
  obtain ⟨r₀, hr0, hb0, C, hC, h⟩ := exists_ball hF hS hs hK hW h0
  refine ⟨C, hC, ?_⟩
  set A : Set (ℝ × ℝ) := {p | ∃ r > 0, ∀ᵐ x, x ∈ Metric.ball p r → (K x : ℂ) = fm C F (wc x)} with hA
  have Ao : IsOpen A := Metric.isOpen_iff.2 fun p ⟨r, hr, hp⟩ => ⟨r, hr, fun p' hp' => by
    refine ⟨r - dist p' p, sub_pos.2 hp', ?_⟩
    filter_upwards [hp] with x hx hx'
    exact hx (Metric.ball_subset_ball' (by linarith) hx')⟩
  have hSA : S ⊆ A := by
    refine hc.subset_of_closure_inter_subset Ao ⟨p₀, h0, r₀, hr0, h⟩ fun p ⟨hpc, hpS⟩ => ?_
    obtain ⟨r, hr, hb, C', -, h'⟩ := exists_ball hF hS hs hK hW hpS
    obtain ⟨a, haA, ha⟩ := Metric.mem_closure_iff.1 hpc r hr
    obtain ⟨r', hr', h2⟩ := haA
    have h3 : C = C' := matrix_unique hF (Metric.isOpen_ball.inter Metric.isOpen_ball) (p₀ := a) (O := Metric.ball a r' ∩ Metric.ball p r)
      ⟨Metric.mem_ball_self hr', by rwa [Metric.mem_ball, dist_comm]⟩ ((inter_subset_right.trans hb).trans hs) (by
        filter_upwards [h2, h'] with x h4 h5 hx
        rw [← h4 hx.1, h5 hx.2])
    exact ⟨r, hr, by rw [h3]; exact h'⟩
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun p hp => ?_
  have hpS : p ∈ S := by by_contra h; exact hp fun h' => absurd h' h
  obtain ⟨r, hr, h2⟩ := hSA hpS
  refine ⟨Metric.ball p r ∩ {x | ¬(x ∈ S → (K x : ℂ) = fm C F (wc x))}, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hr)) self_mem_nhdsWithin, ?_⟩
  have h4 := ae_iff.1 h2
  exact measure_mono_null (fun x hx => show ¬_ from fun h3 => hx.2 fun _ => h3 hx.1) h4

end Separation.Rep
