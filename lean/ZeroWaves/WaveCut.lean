/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the radial cutoffs of the standing waves are in the graphs of `H` and `H*`, for `σ ≠ 0`.
-/
import ZeroWaves.WaveLeftB
import ZeroWaves.WaveRightA
import ZeroWaves.WaveRightC

namespace ZeroWaves.CutW

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Ser ZeroWaves.LeftC
open scoped ContDiff

variable {E : End} {R : ℕ} {θ : ℝ → ℝ}

/-- The condition on the cutoffs. -/
def CutP (E : End) (σ : ℝ) (F G : ℝ × ℝ → ℝ) : Prop := ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∃ a ∈ E.rad, ∃ b, ∀ y, (y ≤ a → χ y = 1) ∧ (b ≤ y → χ y = 0)) →
    (∃ q ∈ E.graph, q.1 =ᵐ[volume.restrict (cyl E.rad)] (fun p => χ p.1 * F p) ∧
      q.2 =ᵐ[volume.restrict (cyl E.rad)] fun p => σ * (χ p.1 * G p) + 2 * deriv χ p.1 * dt F p) ∧
    ∃ h k : Cyl E.rad, h =ᵐ[volume.restrict (cyl E.rad)] (fun p => χ p.1 * G p) ∧
      k =ᵐ[volume.restrict (cyl E.rad)] (fun p => σ * (χ p.1 * F p) + 2 * deriv χ p.1 * dt G p) ∧ ∀ x ∈ E.graph, inner ℝ x.2 h = inner ℝ x.1 k

theorem HH_per (a : ℕ → ℂ) (R : ℕ) (Θ : ℂ → ℂ) (l : List (ℂ × ℕ × ℕ)) (ζ : ℂ) (y t : ℝ) :
    H.HH a R Θ l ζ y (t + 2 * Real.pi) = (-1) ^ R * H.HH a R Θ l ζ y t := by
  have e1 : Complex.exp (-Prod.pt y (t + 2 * Real.pi)) = Complex.exp (-Prod.pt y t) := by
    rw [show -Prod.pt y (t + 2 * Real.pi) = -Prod.pt y t - 2 * Real.pi * Complex.I by simp only [Prod.pt]; push_cast; ring, Complex.exp_periodic.sub_eq]
  have e2 : Complex.exp (-Prod.pc y (t + 2 * Real.pi)) = Complex.exp (-Prod.pc y t) := by
    rw [show -Prod.pc y (t + 2 * Real.pi) = -Prod.pc y t + 2 * Real.pi * Complex.I by simp only [Prod.pc]; push_cast; ring, Complex.exp_periodic]
  have e3 : Prod.ph R ζ y (t + 2 * Real.pi) = (-1) ^ R * Prod.ph R ζ y t := by
    rw [Prod.ph, Prod.ph, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  induction l with
  | nil => simp [H.HH]
  | cons q l ih =>
    rw [H.HH_cons, H.HH_cons, ih, H.T1, H.T1, Prod.TT_eq, Prod.TT_eq, e1, e2, e3]; ring

theorem KK_per (a : ℕ → ℂ) (R : ℕ) (θ : ℝ → ℝ) (l : List (ℂ × ℕ × ℕ)) (y t σ : ℝ) : KK a R θ l y (t + 2 * Real.pi) σ = (-1) ^ R * KK a R θ l y t σ := by
  have h : (fun s : ℝ => (H.HH a R (cx θ) l s y (t + 2 * Real.pi)).re) = fun s : ℝ => (-1) ^ R * (H.HH a R (cx θ) l s y t).re := funext fun s => by
    rw [HH_per, show ((-1 : ℂ) ^ R) = (((-1) ^ R : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul]
  simp only [KK, Cauchy.Lo, h]
  by_cases hσ : σ = 0
  · subst hσ; rw [dslope_same, dslope_same]; exact deriv_const_mul_field _
  · rw [dslope_of_ne _ hσ, dslope_of_ne _ hσ, slope_def_field, slope_def_field]; ring

/-- The values at the walls. -/
theorem walls (a : ℕ → ℂ) (R : ℕ) (θ : ℝ → ℝ) (l : List (ℂ × ℕ × ℕ)) (σ y : ℝ) : Fs a R θ l σ (y, 0) = 0 ∧ (Even R → Fs a R θ l σ (y, Real.pi) = 0) ∧
    (¬Even R → Gs a R θ l σ (y, Real.pi) = 0) := by
  have h := KK_per a R θ l y (-Real.pi) σ
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  refine ⟨by simp [Fs], fun hR => ?_, fun hR => ?_⟩
  · rw [hR.neg_one_pow] at h; simp only [Fs, h]; ring
  · rw [(Nat.not_even_iff_odd.1 hR).neg_one_pow] at h; simp only [Gs, h]; ring

theorem dt_F (Q : Good E R θ) {l} (hl : Rch l) {p : ℝ × ℝ} (hp : p.1 ∈ E.rad) (σ : ℝ) : dt (Fs (pa E) R θ l σ) p = -Gs (pa E) R θ (H.Dt l) σ p := (Fs_t Q hl hp p.2 σ).deriv
theorem dt_G (Q : Good E R θ) {l} (hl : Rch l) {p : ℝ × ℝ} (hp : p.1 ∈ E.rad) (σ : ℝ) : dt (Gs (pa E) R θ l σ) p = -Fs (pa E) R θ (H.Dt l) σ p := (Gs_t Q hl hp p.2 σ).deriv

theorem meas (E : End) : MeasurableSet (cyl E.rad) := (rad_open E).measurableSet.prod measurableSet_Ioo

theorem left_pos {m dn : ℕ} (P : Good.Ph (.left m dn) R θ) (hF : (End.left m dn).Freq R) {σ : ℝ} (hσ : 0 < σ) :
    CutP (.left m dn) σ (Fs (pa (.left m dn)) R θ l0 σ) (Gs (pa (.left m dn)) R θ l0 σ) := by
  rintro χ hχ ⟨a, ha, b, hab⟩
  have ha : 0 < a := ha
  have h : Cut χ a b := ⟨hχ, fun y => (hab y).1, fun y => (hab y).2⟩
  obtain ⟨F, G, Fs', Gs', hP, hE⟩ := LeftB.left_pt P hF hσ
  have hsub : ∀ {A : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ A ((End.left m dn).rad ×ˢ univ) → ContinuousOn (fun p => -A p) {p : ℝ × ℝ | 0 < p.1} := fun hA =>
    (hA.continuousOn.mono fun p hp => ⟨hp, trivial⟩).neg
  have mem := ae_restrict_mem (μ := volume) (meas (.left m dn))
  constructor
  · obtain ⟨q, h1, h2, h3⟩ := LeftC.cutF hP h ha (hsub (Gs_smooth P.good (.t .base) σ)) fun p hp h0 => by
      have := Fs_t P.good .base (y := p.1) h0 p.2 σ
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => ((hE p.1 h0 t).1).symm)
    refine ⟨q, h1, ?_, ?_⟩
    · filter_upwards [h2, mem] with p a1 a2
      refine a1.trans ?_
      rw [← (hE p.1 a2.1 p.2).1]
    · filter_upwards [h3, mem] with p a1 a2
      refine a1.trans ?_
      rw [← (hE p.1 a2.1 p.2).2, dt_F P.good .base a2.1]
  · obtain ⟨u, v, h1, h2, h3⟩ := LeftC.cutG hP h ha (hsub (Fs_smooth P.good (.t .base) σ)) fun p hp h0 => by
      have := Gs_t P.good .base (y := p.1) h0 p.2 σ
      exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => ((hE p.1 h0 t).2).symm)
    refine ⟨u, v, ?_, ?_, h3⟩
    · filter_upwards [h1, mem] with p a1 a2
      refine a1.trans ?_
      rw [← (hE p.1 a2.1 p.2).2]
    · filter_upwards [h2, mem] with p a1 a2
      refine a1.trans ?_
      rw [← (hE p.1 a2.1 p.2).1, dt_G P.good .base a2.1]

theorem right_pos {lam : ℤ} (P : Good.Ph (.right lam) R θ) (hF : (End.right lam).Freq R) {σ : ℝ} (hσ : 0 < σ) :
    CutP (.right lam) σ (Fs (pa (.right lam)) R θ l0 σ) (Gs (pa (.right lam)) R θ l0 σ) := by
  rintro χ hχ ⟨a, -, b, hab⟩
  have h : Cut χ a b := ⟨hχ, fun y => (hab y).1, fun y => (hab y).2⟩
  obtain ⟨C, Y, hC, hb⟩ := RightA.tail P hF hσ
  have sm : ∀ {A : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ A ((End.right lam).rad ×ˢ univ) → ContDiff ℝ ∞ A := fun hA => by
    have : (End.right lam).rad ×ˢ (univ : Set ℝ) = univ := univ_prod_univ
    rwa [this, contDiffOn_univ] at hA
  have hc : 0 ≤ cst := Real.sqrt_nonneg _
  have hpar : Even R ↔ Even lam := hF.2
  have e1 : ∀ {x y D : ℝ}, |x| ≤ D → |y| ≤ D → |cst * ((x - y) / 2)| ≤ cst * D ∧ |cst * ((y + x) / 2)| ≤ cst * D := fun {x y D} h1 h2 => by
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    obtain ⟨h5, h6⟩ := abs_le.1 h2
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    exact ⟨mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hc, mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hc⟩
  have bd : ∀ y ≤ Y, ∀ t ∈ Icc 0 Real.pi, |Fs (pa (.right lam)) R θ l0 σ (y, t)| ≤ cst * C * Real.exp y ∧ |Gs (pa (.right lam)) R θ l0 σ (y, t)| ≤ cst * C * Real.exp y ∧
      |-Gs (pa (.right lam)) R θ (H.Dt l0) σ (y, t)| ≤ cst * C := fun y hy t ht => by
    have a1 : |t| ≤ Real.pi := by rw [abs_of_nonneg ht.1]; exact ht.2
    obtain ⟨b1, b2⟩ := hb y hy t a1
    obtain ⟨b3, b4⟩ := hb y hy (-t) (by rwa [abs_neg])
    rw [abs_neg, mul_assoc]
    exact ⟨(e1 b3 b1).1, (e1 b3 b1).2, (e1 b4 b2).2⟩
  have mem := ae_restrict_mem (μ := volume) (meas (.right lam))
  have w := fun y => walls (pa (.right lam)) R θ l0 σ y
  constructor
  · obtain ⟨q, h1, h2, h3⟩ := RightC.cutF (lam := lam) (sm (Fs_smooth P.good .base σ)) (sm (Gs_smooth P.good .base σ)) (Ft := fun p => -Gs (pa (.right lam)) R θ (H.Dt l0) σ p)
      (fun s t => Fs_t P.good .base (y := s) trivial t σ) (fun s t => (equation P.good (y := s) trivial t σ).1) (fun s => (w s).1) (fun he s => (w s).2.1 (hpar.2 he))
      (mul_nonneg hc hC) bd h
    refine ⟨q, h1, h2, ?_⟩
    filter_upwards [h3, mem] with p a1 a2
    refine a1.trans ?_
    rw [dt_F P.good .base a2.1]
  · obtain ⟨u, v, h1, h2, h3⟩ := RightC.cutG (lam := lam) (sm (Fs_smooth P.good .base σ)) (sm (Gs_smooth P.good .base σ)) (Gt := fun p => -Fs (pa (.right lam)) R θ (H.Dt l0) σ p)
      (fun s t => Gs_t P.good .base (y := s) trivial t σ) (fun s t => (equation P.good (y := s) trivial t σ).2) (fun he s => (w s).2.2 (fun h => he (hpar.1 h)))
      (mul_nonneg hc hC) (fun y hy t ht => ⟨(bd y hy t ht).1, (bd y hy t ht).2.1⟩) h
    refine ⟨u, v, h1, ?_, h3⟩
    filter_upwards [h2, mem] with p a1 a2
    refine a1.trans ?_
    rw [dt_G P.good .base a2.1]

/-- The change of the sign of the energy. -/
theorem CutP.flip {σ ε : ℝ} {F G F' G' : ℝ × ℝ → ℝ} (h : CutP E σ F G) (hF : ∀ p, p.1 ∈ E.rad → F' p = -ε * F p) (hG : ∀ p, p.1 ∈ E.rad → G' p = ε * G p) : CutP E (-σ) F' G' := by
  have d1 : ∀ p : ℝ × ℝ, p.1 ∈ E.rad → dt F' p = -ε * dt F p := fun p hp => by
    rw [dt, dt, ← deriv_const_mul_field]; congr 1; funext t; exact hF (p.1, t) hp
  have d2 : ∀ p : ℝ × ℝ, p.1 ∈ E.rad → dt G' p = ε * dt G p := fun p hp => by
    rw [dt, dt, ← deriv_const_mul_field]; congr 1; funext t; exact hG (p.1, t) hp
  have mem := ae_restrict_mem (μ := volume) (meas E)
  intro χ h1 h2
  obtain ⟨⟨q, q1, q2, q3⟩, u, v, u1, u2, u3⟩ := h χ h1 h2
  constructor
  · refine ⟨-ε • q, Submodule.smul_mem _ _ q1, ?_, ?_⟩
    · filter_upwards [q2, Lp.coeFn_smul (-ε) q.1, mem] with p a1 a2 a3
      rw [Prod.smul_fst, a2, Pi.smul_apply, a1, hF p a3.1, smul_eq_mul]; ring
    · filter_upwards [q3, Lp.coeFn_smul (-ε) q.2, mem] with p a1 a2 a3
      rw [Prod.smul_snd, a2, Pi.smul_apply, a1, hG p a3.1, d1 p a3.1, smul_eq_mul]; ring
  · refine ⟨ε • u, ε • v, ?_, ?_, fun x hx => by rw [inner_smul_right, inner_smul_right, u3 x hx]⟩
    · filter_upwards [u1, Lp.coeFn_smul ε u, mem] with p a1 a2 a3
      rw [a2, Pi.smul_apply, a1, hG p a3.1, smul_eq_mul]; ring
    · filter_upwards [u2, Lp.coeFn_smul ε v, mem] with p a1 a2 a3
      rw [a2, Pi.smul_apply, a1, hF p a3.1, d2 p a3.1, smul_eq_mul]; ring

/-- **The cutoffs at every energy `σ ≠ 0`.** -/
theorem cut_ne (P : Good.Ph E R θ) (hF : E.Freq R) {σ : ℝ} (hσ : σ ≠ 0) : CutP E σ (Fs (pa E) R θ l0 σ) (Gs (pa E) R θ l0 σ) := by
  have pos : ∀ {σ : ℝ}, 0 < σ → CutP E σ (Fs (pa E) R θ l0 σ) (Gs (pa E) R θ l0 σ) := fun h => by
    cases E with
    | left m dn => exact left_pos P hF h
    | right lam => exact right_pos P hF h
  rcases lt_or_gt_of_ne hσ with h | h
  · have := (pos (neg_pos.2 h)).flip (ε := Good.eps E R) (F' := Fs (pa E) R θ l0 σ) (G' := Gs (pa E) R θ l0 σ)
      (fun p hp => by have := (P.reflect hp p.2 (-σ)).1; rwa [neg_neg] at this) (fun p hp => by have := (P.reflect hp p.2 (-σ)).2; rwa [neg_neg] at this)
    rwa [neg_neg] at this
  · exact pos h

end ZeroWaves.CutW
