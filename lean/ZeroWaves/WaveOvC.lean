/-
"Which Wave at Zero?" (`masses.tex`), Section 3: the overlaps of the constructed waves.
-/
import ZeroWaves.WaveOvB

namespace ZeroWaves.OvC

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Ser ZeroWaves.Pair ZeroWaves.LeftC ZeroWaves.OvB
open scoped ContDiff

variable {E : End} {R L : ℕ} {θ θ' : ℝ → ℝ}

/-- The two densities of the constructed waves. -/
noncomputable def ud (E : End) (R L : ℕ) (θ θ' : ℝ → ℝ) (σ τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Fs (pa E) R θ l0 σ p * Fs (pa E) L θ' l0 τ p + Gs (pa E) R θ l0 σ p * Gs (pa E) L θ' l0 τ p
noncomputable def ub (E : End) (R L : ℕ) (θ θ' : ℝ → ℝ) (σ τ : ℝ) (p : ℝ × ℝ) : ℝ :=
  bdry (Fs (pa E) R θ l0 σ) (Gs (pa E) R θ l0 σ) (Fs (pa E) L θ' l0 τ) (Gs (pa E) L θ' l0 τ) p

theorem ud_cont (Q : Good E R θ) (Q' : Good E L θ') (σ τ : ℝ) : ContinuousOn (ud E R L θ θ' σ τ) (E.rad ×ˢ univ) :=
  ((Fs_smooth Q .base σ).continuousOn.mul (Fs_smooth Q' .base τ).continuousOn).add ((Gs_smooth Q .base σ).continuousOn.mul (Gs_smooth Q' .base τ).continuousOn)

theorem ub_cont (Q : Good E R θ) (Q' : Good E L θ') (σ τ : ℝ) : ContinuousOn (ub E R L θ θ' σ τ) (E.rad ×ˢ univ) := by
  have h1 := (Fs_smooth Q .base σ).continuousOn
  have h2 := (Gs_smooth Q .base σ).continuousOn
  have h3 := (Fs_smooth Q' .base τ).continuousOn
  have h4 := (Gs_smooth Q' .base τ).continuousOn
  have h5 := (Fs_smooth Q (.t .base) σ).continuousOn
  have h6 := (Gs_smooth Q (.t .base) σ).continuousOn
  have h7 := (Fs_smooth Q' (.t .base) τ).continuousOn
  have h8 := (Gs_smooth Q' (.t .base) τ).continuousOn
  refine (((h1.mul h7.neg).sub (h3.mul h5.neg)).sub ((h6.neg.mul h4).sub (h8.neg.mul h2))).congr fun p hp => ?_
  rw [ub, bdry, CutW.dt_F Q .base hp.1, CutW.dt_F Q' .base hp.1, CutW.dt_G Q .base hp.1, CutW.dt_G Q' .base hp.1]; rfl

/-- The band. -/
def bnd (Y : ℝ) : Set (ℝ × ℝ) := cyl (Ico Y (Y + 1))

theorem bnd_meas (Y : ℝ) : MeasurableSet (bnd Y) := measurableSet_Ico.prod measurableSet_Ioo

theorem bnd_vol (Y : ℝ) : volume (bnd Y) = ENNReal.ofReal Real.pi := by
  rw [bnd, cyl, Measure.volume_eq_prod, Measure.prod_prod]; simp

theorem bnd_int {Y : ℝ} {g : ℝ × ℝ → ℝ} (hY : Y ∈ E.rad) (hg : ContinuousOn g (E.rad ×ˢ univ)) : IntegrableOn g (bnd Y) :=
  ((hg.mono (prod_mono (fun _ hy => rad_up hY hy.1) (subset_univ _))).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self)

theorem bnd_le {Y : ℝ} {g : ℝ × ℝ → ℝ} {C : ℝ} (h : ∀ p ∈ bnd Y, |g p| ≤ C) : |∫ p in bnd Y, g p| ≤ C * Real.pi := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := bnd Y) (f := g) (C := C) (by rw [bnd_vol]; exact ENNReal.ofReal_lt_top) h
  rwa [Measure.real, bnd_vol, ENNReal.toReal_ofReal Real.pi_pos.le, Real.norm_eq_abs] at this

/-- An integral of a function with support in `y < Y + 1`. -/
theorem split {I J : Set ℝ} (hI : MeasurableSet I) {Y : ℝ} (hJ : I ∩ Iio Y = J) (hB : Ico Y (Y + 1) ⊆ I) {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g (cyl I)) (h0 : ∀ p, Y + 1 ≤ p.1 → g p = 0) :
    ∫ p in cyl I, g p = (∫ p in cyl J, g p) + ∫ p in bnd Y, g p := by
  have m1 : MeasurableSet (cyl J) := by rw [← hJ]; exact (hI.inter measurableSet_Iio).prod measurableSet_Ioo
  have s1 : cyl J ⊆ cyl I := by rw [← hJ]; exact prod_mono inter_subset_left le_rfl
  have s2 : bnd Y ⊆ cyl I := prod_mono hB le_rfl
  have hd : Disjoint (cyl J) (bnd Y) := by
    rw [← hJ]; exact disjoint_left.2 fun p h1 h2 => absurd h1.1.2 (not_lt.2 h2.1.1)
  rw [← setIntegral_union hd (bnd_meas Y) (hg.mono_set s1) (hg.mono_set s2)]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hI.prod measurableSet_Ioo) (union_subset s1 s2) fun p hp => ?_
  refine h0 p (not_lt.1 fun h => hp.2 ?_)
  rcases lt_or_ge p.1 Y with h1 | h1
  · exact Or.inl ⟨by rw [← hJ]; exact ⟨hp.1.1, h1⟩, hp.1.2⟩
  · exact Or.inr ⟨⟨h1, h⟩, hp.1.2⟩

theorem to_bnd {I : Set ℝ} (hI : MeasurableSet I) {Y : ℝ} (hB : Ico Y (Y + 1) ⊆ I) {g : ℝ × ℝ → ℝ} (h0 : ∀ p : ℝ × ℝ, p.1 ∉ Ico Y (Y + 1) → g p = 0) :
    ∫ p in cyl I, g p = ∫ p in bnd Y, g p :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hI.prod measurableSet_Ioo) (prod_mono hB le_rfl) fun p hp => h0 p fun h => hp.2 ⟨h, hp.1.2⟩

theorem rad_meas (E : End) : MeasurableSet E.rad := (rad_open E).measurableSet

/-- The free densities. -/
theorem fd_eq (Q : Good E R θ) (Q' : Good E L θ') (σ τ : ℝ) (p : ℝ × ℝ) :
    Fs 0 R θ l0 σ p * Fs 0 L θ' l0 τ p + Gs 0 R θ l0 σ p * Gs 0 L θ' l0 τ p = fd R L σ τ (θ σ) (θ' τ) p ∧
    bdry (Fs 0 R θ l0 σ) (Gs 0 R θ l0 σ) (Fs 0 L θ' l0 τ) (Gs 0 L θ' l0 τ) p = fb R L σ τ (θ σ) (θ' τ) p := by
  have h1 : DifferentiableAt ℝ θ 0 := (Q.hol.analyticAt 0).differentiableAt
  have h2 : DifferentiableAt ℝ θ' 0 := (Q'.hol.analyticAt 0).differentiableAt
  rw [Fs0 R θ h1, Fs0 L θ' h2, Gs0 R θ h1, Gs0 L θ' h2]; exact ⟨rfl, rfl⟩

/-- The limit. -/
noncomputable def lm (R L : ℕ) (θ θ' : ℝ → ℝ) (σ τ : ℝ) : ℝ := if R = L then if σ = τ then R * deriv θ σ else R * Real.sin (θ σ - θ' τ) / (σ - τ) else 0

variable {χ : ℝ → ℝ} {Y M : ℝ}

/-- The overlap with the cutoff. -/
noncomputable def ov (E : End) (R L : ℕ) (θ θ' : ℝ → ℝ) (χ : ℝ → ℝ) (Y σ τ : ℝ) : ℝ :=
  (∫ p in cyl E.rad, χ p.1 ^ 2 * ud E R L θ θ' σ τ p) - ∫ p in cyl (Ioo 0 (Y + 1)), χ p.1 ^ 2 * fd R L σ τ (θ σ) (θ' τ) p

theorem inner_ud {σ τ : ℝ} {f u p r f' u' p' r' : Cyl E.rad} (h : Cutd E σ χ (Fs (pa E) R θ l0 σ) (Gs (pa E) R θ l0 σ) f u p r)
    (h' : Cutd E τ χ (Fs (pa E) L θ' l0 τ) (Gs (pa E) L θ' l0 τ) f' u' p' r') :
    IntegrableOn (fun p => χ p.1 ^ 2 * ud E R L θ θ' σ τ p) (cyl E.rad) ∧ inner ℝ f f' + inner ℝ u u' = ∫ p in cyl E.rad, χ p.1 ^ 2 * ud E R L θ θ' σ τ p := by
  have i1 := integrable_mul h.hf h'.hf
  have i2 := integrable_mul h.hu h'.hu
  have e : ∀ p : ℝ × ℝ, χ p.1 ^ 2 * ud E R L θ θ' σ τ p = (χ p.1 * Fs (pa E) R θ l0 σ p) * (χ p.1 * Fs (pa E) L θ' l0 τ p) + (χ p.1 * Gs (pa E) R θ l0 σ p) * (χ p.1 * Gs (pa E) L θ' l0 τ p) :=
    fun p => by rw [ud]; ring
  simp only [e]
  exact ⟨i1.add i2, by rw [inner_int h.hf h'.hf, inner_int h.hu h'.hu]; exact (integral_add i1 i2).symm⟩

/-- Different energies. -/
theorem ov_ne (P : Good.Ph E R θ) (P' : Good.Ph E L θ') (hR : E.Freq R) (hL : E.Freq L) (hs : R = L → θ = θ') {S C : ℝ}
    (hC : ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S, ∀ p : ℝ × ℝ, 1 ≤ p.1 →
      |(ub E R L θ θ' σ τ p - fb R L σ τ (θ σ) (θ' τ) p) - (ub E R L θ θ' σ σ p - fb R L σ σ (θ σ) (θ' σ) p)| ≤ C * Real.exp (-(p.1 / 2)) * |σ - τ|)
    (h : Cut χ Y (Y + 1)) (hY : 1 ≤ Y) (hM : ∀ y, |2 * χ y * deriv χ y| ≤ M) {σ τ : ℝ} (hσ : σ ∈ Icc (-S) S) (hτ : τ ∈ Icc (-S) S) (hne : σ ≠ τ) :
    |ov E R L θ θ' χ Y σ τ - lm R L θ θ' σ τ| ≤ M * (C * Real.exp (-(Y / 2))) * Real.pi := by
  have hYr : Y ∈ E.rad := rad_pos (by linarith)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have pc : Even R ↔ Even L := hR.2.trans hL.2.symm
  have z : ∀ y, y ∉ Ico Y (Y + 1) → 2 * χ y * deriv χ y = 0 := fun y hy => by
    rcases le_total y Y with h1 | h1
    · rw [h.d_one h1, mul_zero]
    · rw [h.zero y (not_lt.1 fun h2 => hy ⟨h1, h2⟩)]; ring
  have cw : Continuous fun p : ℝ × ℝ => 2 * χ p.1 * deriv χ p.1 := by
    have := h.smooth.continuous; have := h.cont'; fun_prop
  have hB1 : Ico Y (Y + 1) ⊆ E.rad := fun y hy => rad_up hYr hy.1
  have hB2 : Ico Y (Y + 1) ⊆ Ioo 0 (Y + 1) := fun y hy => ⟨by linarith [hy.1], hy.2⟩
  -- the difference of the boundary terms
  let D : ℝ → ℝ := fun τ => ∫ p in bnd Y, (2 * χ p.1 * deriv χ p.1) * (ub E R L θ θ' σ τ p - fb R L σ τ (θ σ) (θ' τ) p)
  have iu : ∀ τ, IntegrableOn (fun p : ℝ × ℝ => (2 * χ p.1 * deriv χ p.1) * ub E R L θ θ' σ τ p) (bnd Y) := fun τ => bnd_int hYr (cw.continuousOn.mul (ub_cont P.good P'.good σ τ))
  have iv : ∀ τ, IntegrableOn (fun p : ℝ × ℝ => (2 * χ p.1 * deriv χ p.1) * fb R L σ τ (θ σ) (θ' τ) p) (bnd Y) := fun τ => bnd_int hYr (cw.mul (fb_cont ..)).continuousOn
  have key : ∀ τ, (σ - τ) * ov E R L θ θ' χ Y σ τ = D τ + if R = L then R * Real.sin (θ σ - θ' τ) else 0 := fun τ => by
    obtain ⟨f, u, p, r, c1⟩ := exists_cutd (Close.cut_all P hR σ) h hYr
    obtain ⟨f', u', p', r', c2⟩ := exists_cutd (Close.cut_all P' hL τ) h hYr
    have e1 := c1.pair c2
    rw [(inner_ud c1 c2).2, to_bnd (rad_meas E) hB1 (g := fun p => 2 * χ p.1 * deriv χ p.1 * bdry _ _ _ _ p) fun p hp => by rw [z _ hp, zero_mul]] at e1
    have e2 := J_pair hR.1 pc h (by linarith) σ τ (θ σ) (θ' τ)
    rw [to_bnd measurableSet_Ioo hB2 (g := fun p => 2 * χ p.1 * deriv χ p.1 * fb _ _ _ _ _ _ p) fun p hp => by rw [z _ hp, zero_mul]] at e2
    have e3 : D τ = (∫ p in bnd Y, (2 * χ p.1 * deriv χ p.1) * ub E R L θ θ' σ τ p) - ∫ p in bnd Y, (2 * χ p.1 * deriv χ p.1) * fb R L σ τ (θ σ) (θ' τ) p := by
      rw [← integral_sub (iu τ) (iv τ)]; exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
    rw [ov, mul_sub, e1, e2, e3]; simp only [ub]; ring
  have k0 : D σ = 0 := by
    have := key σ
    rw [sub_self, zero_mul] at this
    split_ifs at this with hRL
    · rw [hs hRL, sub_self, Real.sin_zero, mul_zero, add_zero] at this; exact this.symm
    · rw [add_zero] at this; exact this.symm
  have k1 : |D τ| ≤ M * (C * Real.exp (-(Y / 2))) * Real.pi * |σ - τ| := by
    have e : D τ = ∫ p in bnd Y, (2 * χ p.1 * deriv χ p.1) * ((ub E R L θ θ' σ τ p - fb R L σ τ (θ σ) (θ' τ) p) - (ub E R L θ θ' σ σ p - fb R L σ σ (θ σ) (θ' σ) p)) := by
      rw [← sub_zero (D τ), ← k0]
      have i : ∀ τ, IntegrableOn (fun p : ℝ × ℝ => (2 * χ p.1 * deriv χ p.1) * (ub E R L θ θ' σ τ p - fb R L σ τ (θ σ) (θ' τ) p)) (bnd Y) := fun τ =>
        ((iu τ).sub (iv τ)).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
      rw [← integral_sub (i τ) (i σ)]; exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
    rw [e]
    refine (bnd_le (C := M * (C * Real.exp (-(Y / 2)) * |σ - τ|)) fun p hp => ?_).trans (le_of_eq (by ring))
    rw [abs_mul]
    refine mul_le_mul (hM _) ((hC σ hσ τ hτ p (hY.trans hp.1.1)).trans ?_) (abs_nonneg _) hM0
    have : 0 ≤ C := by
      by_contra hn
      have := (abs_nonneg _).trans (hC σ hσ τ hτ p (hY.trans hp.1.1))
      nlinarith [Real.exp_pos (-(p.1 / 2)), abs_pos.2 (sub_ne_zero.2 hne), mul_pos (Real.exp_pos (-(p.1 / 2))) (abs_pos.2 (sub_ne_zero.2 hne))]
    have h5 : Y ≤ p.1 := hp.1.1
    gcongr
  have hd : 0 < |σ - τ| := abs_pos.2 (sub_ne_zero.2 hne)
  have e : ov E R L θ θ' χ Y σ τ - lm R L θ θ' σ τ = D τ / (σ - τ) := by
    have h1 := key τ
    have h2 : σ - τ ≠ 0 := sub_ne_zero.2 hne
    rw [lm, eq_div_iff h2]
    split_ifs at h1 ⊢
    · field_simp; linarith
    · linarith
  rw [e, abs_div, div_le_iff₀ hd]; exact k1

end ZeroWaves.OvC
