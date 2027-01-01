/-
"Which Wave at Zero?" (`masses.tex`), Theorem 1.1, second part, for every wave family.
-/
import ZeroWaves.WaveOvD

namespace ZeroWaves.Overlap

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Ser ZeroWaves.OvB ZeroWaves.OvC

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ}

/-- Every family is the constructed one, up to signs. -/
theorem compare (hE : E.Adm) (hU : IsWaveFamily E U θ) : ∃ (Θ : ℕ → ℝ → ℝ) (k c : ℕ → ℝ), ∀ R, E.Freq R → Good.Ph E R (Θ R) ∧ k R ^ 2 = 1 ∧ Real.sin (c R) = 0 ∧ Real.cos (c R) = k R ∧
    (∀ σ, θ R σ = Θ R σ + c R) ∧ ∀ σ, ∀ p ∈ E.rad ×ˢ Icc 0 Real.pi, (U R σ).1 p = k R * Fs (pa E) R (Θ R) l0 σ p ∧ (U R σ).2 p = k R * Gs (pa E) R (Θ R) l0 σ p := by
  obtain ⟨Θ, h1, h2⟩ := Exist.family hE
  have h : ∀ R, ∃ k c : ℝ, E.Freq R → k ^ 2 = 1 ∧ Real.sin c = 0 ∧ Real.cos c = k ∧ (∀ σ, θ R σ = Θ R σ + c) ∧
      ∀ σ, ∀ p ∈ E.rad ×ˢ Icc 0 Real.pi, (U R σ).1 p = k * Fs (pa E) R (Θ R) l0 σ p ∧ (U R σ).2 p = k * Gs (pa E) R (Θ R) l0 σ p := fun R => by
    by_cases hR : E.Freq R
    · obtain ⟨k, c, h3⟩ := Same.same hU h2 hR
      exact ⟨k, c, fun _ => h3⟩
    · exact ⟨0, 0, fun h => absurd h hR⟩
  choose k c h3 using h
  exact ⟨Θ, k, c, fun R hR => ⟨h1 R hR, h3 R hR⟩⟩

theorem free_shift {R : ℕ} {a c k : ℝ} (h1 : Real.sin c = 0) (h2 : Real.cos c = k) (σ : ℝ) (p : ℝ × ℝ) :
    (freeWave R σ (a + c)).1 p = k * (freeWave R σ a).1 p ∧ (freeWave R σ (a + c)).2 p = k * (freeWave R σ a).2 p := by
  simp only [freeWave, ← add_assoc, Real.sin_add _ c, Real.cos_add _ c, h1, h2]
  constructor <;> ring

theorem overlaps (hE : E.Adm) (hU : IsWaveFamily E U θ) {R L : ℕ} (hR : E.Freq R) (hL : E.Freq L) (σ τ : ℝ) :
    (∀ Y, IntegrableOn (fun p => (U R σ).1 p * (U L τ).1 p + (U R σ).2 p * (U L τ).2 p) (cyl (E.rad ∩ Iio Y))) ∧
      Tendsto (fun Y => (∫ p in cyl (E.rad ∩ Iio Y), ((U R σ).1 p * (U L τ).1 p + (U R σ).2 p * (U L τ).2 p)) -
          ∫ p in cyl (Ioo 0 Y), ((freeWave R σ (θ R σ)).1 p * (freeWave L τ (θ L τ)).1 p + (freeWave R σ (θ R σ)).2 p * (freeWave L τ (θ L τ)).2 p)) atTop
        (𝓝 (if R = L then if σ = τ then R * deriv (θ R) σ else R * Real.sin (θ R σ - θ R τ) / (σ - τ) else 0)) := by
  obtain ⟨Θ, k, c, h⟩ := compare hE hU
  obtain ⟨P, k1, s1, c1, t1, u1⟩ := h R hR
  obtain ⟨P', k2, s2, c2, t2, u2⟩ := h L hL
  obtain ⟨i, l⟩ := overlap P P' hR hL (fun h => by rw [h]) σ τ
  have e1 : ∀ p ∈ cyl E.rad, (U R σ).1 p * (U L τ).1 p + (U R σ).2 p * (U L τ).2 p = (k R * k L) * ud E R L (Θ R) (Θ L) σ τ p := fun p hp => by
    have hp' : p ∈ E.rad ×ˢ Icc 0 Real.pi := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
    rw [(u1 σ p hp').1, (u1 σ p hp').2, (u2 τ p hp').1, (u2 τ p hp').2, ud]; ring
  have e2 : ∀ p, (freeWave R σ (θ R σ)).1 p * (freeWave L τ (θ L τ)).1 p + (freeWave R σ (θ R σ)).2 p * (freeWave L τ (θ L τ)).2 p = (k R * k L) * fd R L σ τ (Θ R σ) (Θ L τ) p := fun p => by
    rw [t1, t2, (free_shift s1 c1 σ p).1, (free_shift s1 c1 σ p).2, (free_shift s2 c2 τ p).1, (free_shift s2 c2 τ p).2, fd]; ring
  have mJ : ∀ Y, MeasurableSet (cyl (E.rad ∩ Iio Y)) := fun Y => ((rad_meas E).inter measurableSet_Iio).prod measurableSet_Ioo
  have e3 : (if R = L then if σ = τ then R * deriv (θ R) σ else R * Real.sin (θ R σ - θ R τ) / (σ - τ) else 0) = (k R * k L) * lm R L (Θ R) (Θ L) σ τ := by
    by_cases hRL : R = L
    · subst hRL
      have h1 : deriv (θ R) σ = deriv (Θ R) σ := by rw [show θ R = fun σ => Θ R σ + c R from funext t1, deriv_add_const]
      simp only [lm, ite_true, h1, t1, add_sub_add_right_eq_sub, ← pow_two, k1, one_mul]
    · simp only [lm, hRL, ite_false, mul_zero]
  refine ⟨fun Y => IntegrableOn.congr_fun ((i Y).const_mul (k R * k L)) (fun p hp => (e1 p ⟨hp.1.1, hp.2⟩).symm) (mJ Y), ?_⟩
  rw [e3]
  refine (l.const_mul (k R * k L)).congr fun Y => ?_
  rw [setIntegral_congr_fun (mJ Y) fun p hp => e1 p ⟨hp.1.1, hp.2⟩]
  simp only [e2]
  rw [integral_const_mul, integral_const_mul]; ring

end ZeroWaves.Overlap
