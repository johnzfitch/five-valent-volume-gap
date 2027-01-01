/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the phase, with its reflection `θ(-σ) + θ(σ) = 2 θ(0)` modulo `π`.
-/
import ZeroWaves.WaveEst

namespace ZeroWaves.Good

open Complex Set Filter Topology ZeroWaves.Lift ZeroWaves.Phase ZeroWaves.Fun
open scoped ComplexConjugate

open Classical in
/-- The sign of the reflection. -/
noncomputable def eps (E : End) (R : ℕ) : ℝ := if E.Free R then -1 else 1

theorem eps_or (E : End) (R : ℕ) : eps E R = 1 ∨ eps E R = -1 := by unfold eps; split_ifs <;> simp

/-- All that is used of the phase. -/
structure Ph (E : End) (R : ℕ) (θ : ℝ → ℝ) : Prop where
  good : Fun.Good E R θ
  phase : ∀ σ ≠ 0, exp (2 * θ σ * I) = E.phaseFactor R σ
  zero : exp (2 * θ 0 * I) = eps E R
  refl : ∀ s : ℝ, exp (θ s * I) * exp (θ (-s) * I) = eps E R

theorem phaseFactor_neg (E : End) {R : ℕ} (hR : 0 < R) {σ : ℝ} (hσ : σ ≠ 0) : E.phaseFactor R σ * E.phaseFactor R (-σ) = 1 := by
  have h1 := (vq_an E hR hσ).2
  have h2 : conj (vq E R σ) ≠ 0 := (map_ne_zero _).2 h1
  rw [phaseFactor_eq, phaseFactor_eq]
  have h3 : vq E R ((-σ : ℝ) : ℂ) = conj (vq E R σ) := by rw [conj_vq]; push_cast; rfl
  rw [h3, conj_conj]
  field_simp

theorem exists_ph {E : End} (hE : E.Adm) {R : ℕ} (hR : E.Freq R) : ∃ θ, Ph E R θ := by
  obtain ⟨θ, h1, h2, h3, h4⟩ := exists_phase hE hR
  have h0 : exp (2 * θ 0 * I) = eps E R := by
    unfold eps; split_ifs with h
    · rw [h3 h]; simp
    · rw [h4 h]; simp
  refine ⟨θ, ⟨hR.1, h1, Gate.gate hE hR h4⟩, h2, h0, ?_⟩
  have hc : Continuous θ := continuous_iff_continuousAt.2 fun s => (h1.analyticAt s).continuousAt
  set f : ℝ → ℂ := fun s => exp (θ s * I) * exp (θ (-s) * I) with hf
  have fc : Continuous f := by fun_prop
  have fs : ∀ s, f s = 1 ∨ f s = -1 := fun s => by
    have : f s ^ 2 = 1 := by
      have e : f s ^ 2 = exp (2 * θ s * I) * exp (2 * θ (-s) * I) := by
        rw [hf]; simp only; rw [mul_pow, ← exp_nat_mul, ← exp_nat_mul]; congr 2 <;> (push_cast; ring)
      rw [e]
      by_cases hs : s = 0
      · subst hs
        rw [neg_zero, h0]
        rcases eps_or E R with h | h <;> rw [h] <;> norm_num
      · rw [h2 s hs, h2 (-s) (neg_ne_zero.2 hs), phaseFactor_neg E hR.1 hs]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (this.trans (one_pow 2).symm)
  have h5 : ∀ s, f s = f 0 := fun s => by
    have hre : ∀ s, (f s).re = 1 ∨ (f s).re = -1 := fun s => by rcases fs s with h | h <;> simp [h]
    have hcr : Continuous fun s => (f s).re := by fun_prop
    by_contra hne
    have hne' : (f s).re ≠ (f 0).re := fun h => hne (by rcases fs s with a | a <;> rcases fs 0 with b | b <;> rw [a, b] at h ⊢ <;> norm_num at h)
    have hm : (0 : ℝ) ∈ uIcc (f s).re (f 0).re := by
      rcases hre s with a | a <;> rcases hre 0 with b | b <;> rw [a, b] at hne' ⊢ <;> simp [mem_uIcc] at *
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (f := fun s => (f s).re) hcr.continuousOn hm
    rcases hre x with a | a <;> simp only at hx <;> rw [hx] at a <;> norm_num at a
  intro s
  rw [← h0, show exp (θ s * I) * exp (θ (-s) * I) = f s from rfl, h5, hf]
  simp only
  rw [neg_zero, ← exp_add]; congr 1; ring

variable {E : End} {R : ℕ} {θ : ℝ → ℝ}

theorem Ph.reflect (P : Ph E R θ) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) :
    Fs (Ser.pa E) R θ Fam.l0 (-σ) (y, t) = -eps E R * Fs (Ser.pa E) R θ Fam.l0 σ (y, t) ∧
      Gs (Ser.pa E) R θ Fam.l0 (-σ) (y, t) = eps E R * Gs (Ser.pa E) R θ Fam.l0 σ (y, t) :=
  Est.reflect P.good (eps_or E R) P.refl hy t σ

/-- **Purity at zero energy.** -/
theorem Ph.pure (P : Ph E R θ) {y : ℝ} (hy : y ∈ E.rad) (t : ℝ) :
    (E.Free R → Gs (Ser.pa E) R θ Fam.l0 0 (y, t) = 0) ∧ (¬E.Free R → Fs (Ser.pa E) R θ Fam.l0 0 (y, t) = 0) := by
  have h := P.reflect hy t 0
  rw [neg_zero] at h
  constructor <;> intro hf
  · have := h.2; rw [eps, ite_eq_left hf] at this; linarith
  · have := h.1; rw [eps, ite_eq_right hf] at this; linarith

end ZeroWaves.Good
