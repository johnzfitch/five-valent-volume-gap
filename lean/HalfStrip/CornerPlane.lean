/-
The corner with two zero traces, part 4: the energy of the part of `F` that is orthogonal to the bound states, and the a priori estimate in the
plane. The constant is linear in `1 / (1/2 - γ₂)` (its square is quadratic).
-/
import HalfStrip.CornerWave

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {m : ℕ} {u : Fin m → ℝ → ℝ} {c M : ℝ} {F Fy Fyy Fx Fxx Fxy k : ℝ → ℝ → ℝ}

theorem Wave.deriv_form (hu : Bound m u) (h : Wave ((m : ℝ) ^ 2 - 1 / 4) c M F Fy Fyy Fx Fxx Fxy k) (y : ℝ) :
    HasDerivAt (fun y => pform u (F y) (F y)) (2 * pform u (F y) (Fy y)) y := by
  have hs := fun j => (hu.smooth j).continuous
  have h1 := (h.s.mul h.s).hasDerivAt ((h.sy.mul h.s).add (h.s.mul h.sy)) (fun y x => (h.dy y x).mul (h.dy y x)) y
  have h2 : ∀ j : Fin m, HasDerivAt (fun y => ∫ x, F y x * u j x) (∫ x, Fy y x * u j x) y := fun j =>
    (h.s.fn_mul (hs j)).hasDerivAt (h.sy.fn_mul (hs j)) (fun y x => (h.dy y x).mul_const _) y
  have h3 := h1.sub (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (h2 j).mul (h2 j))
  refine h3.congr_deriv ?_
  have e1 : ∫ x, (Fy y x * F y x + F y x * Fy y x) = 2 * ∫ x, F y x * Fy y x := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by ring)
  rw [e1, pform, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The energy without the bound states. -/
noncomputable def energy (m : ℕ) (u : Fin m → ℝ → ℝ) (F Fy Fx : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  pform u (Fy y) (Fy y) + ((∫ x, Fx y x * Fx y x) - (∫ x, F y x * F y x * (((m : ℝ) ^ 2 - 1 / 4) / Real.cosh x ^ 2)) +
    ∑ j : Fin m, ((j : ℝ) + 1 / 2) ^ 2 * ((∫ x, F y x * u j x) * ∫ x, F y x * u j x))

theorem Wave.form_le_energy (hu : Bound m u) (h : Wave ((m : ℝ) ^ 2 - 1 / 4) c M F Fy Fyy Fx Fxx Fxy k) (y : ℝ) :
    pform u (Fy y) (Fy y) ≤ energy m u F Fy Fx y := by
  have h1 := hu.pos (F y) (h.smooth y) (h.s.compact y)
  have h2 : deriv (F y) = Fx y := funext fun x => (h.dx y x).deriv
  rw [h2, ← integral_const_mul] at h1
  refine le_add_of_nonneg_right (h1.trans_eq ?_)
  congr 1
  · congr 1
    · exact integral_congr_ae (.of_forall fun x => by ring)
    · exact integral_congr_ae (.of_forall fun x => by ring)
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem Wave.deriv_energy (hu : Bound m u) (h : Wave ((m : ℝ) ^ 2 - 1 / 4) c M F Fy Fyy Fx Fxx Fxy k) (y : ℝ) :
    HasDerivAt (energy m u F Fy Fx) (2 * pform u (Fy y) (k y)) y := by
  have hs := fun j => (hu.smooth j).continuous
  have hp := continuous_pot ((m : ℝ) ^ 2 - 1 / 4)
  have h1 := (h.sy.mul h.sy).hasDerivAt ((h.syy.mul h.sy).add (h.sy.mul h.syy)) (fun y x => (h.dyy y x).mul (h.dyy y x)) y
  have h2 := (h.sx.mul h.sx).hasDerivAt ((h.sxy.mul h.sx).add (h.sx.mul h.sxy)) (fun y x => (h.dxy y x).mul (h.dxy y x)) y
  have h3 := ((h.s.mul h.s).fn_mul hp).hasDerivAt (((h.sy.mul h.s).add (h.s.mul h.sy)).fn_mul hp)
    (fun y x => ((h.dy y x).mul (h.dy y x)).mul_const _) y
  have h4 : ∀ j : Fin m, HasDerivAt (fun y => ∫ x, F y x * u j x) (∫ x, Fy y x * u j x) y := fun j =>
    (h.s.fn_mul (hs j)).hasDerivAt (h.sy.fn_mul (hs j)) (fun y x => (h.dy y x).mul_const _) y
  have h5 : ∀ j : Fin m, HasDerivAt (fun y => ∫ x, Fy y x * u j x) (((j : ℝ) + 1 / 2) ^ 2 * (∫ x, F y x * u j x) + ∫ x, k y x * u j x) y :=
    fun j => by
      rw [← h.comp_eq hu j y]; exact (h.sy.fn_mul (hs j)).hasDerivAt (h.syy.fn_mul (hs j)) (fun y x => (h.dyy y x).mul_const _) y
  have h6 := (h1.sub (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (h5 j).mul (h5 j))).add
    ((h2.sub h3).add (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => ((h4 j).mul (h4 j)).const_mul (((j : ℝ) + 1 / 2) ^ 2)))
  refine h6.congr_deriv ?_
  have i1 := ((h.syy.mul h.sy).add (h.sy.mul h.syy)).integrable y
  have i2 := ((h.sxy.mul h.sx).add (h.sx.mul h.sxy)).integrable y
  have i3 := (((h.sy.mul h.s).add (h.s.mul h.sy)).fn_mul hp).integrable y
  have i4 := ((h.sxx.mul h.sy).add (h.sx.mul h.sxy)).integrable y
  have i5 := (h.sy.mul h.sk).integrable y
  have e0 := integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (h.dxx y x).mul (h.dyx y x)) i4 ((h.sx.mul h.sy).integrable y)
  have i12 : Integrable fun x => (Fyy y x * Fy y x + Fy y x * Fyy y x) + ((Fxy y x * Fx y x + Fx y x * Fxy y x) -
      (Fy y x * F y x + F y x * Fy y x) * (((m : ℝ) ^ 2 - 1 / 4) / Real.cosh x ^ 2)) := i1.add (i2.sub i3)
  have e1 : (∫ x, (Fyy y x * Fy y x + Fy y x * Fyy y x)) + ((∫ x, (Fxy y x * Fx y x + Fx y x * Fxy y x)) -
      ∫ x, (Fy y x * F y x + F y x * Fy y x) * (((m : ℝ) ^ 2 - 1 / 4) / Real.cosh x ^ 2)) = 2 * ∫ x, Fy y x * k y x := by
    have i6 : Integrable fun x => 2 * (Fxx y x * Fy y x + Fx y x * Fxy y x) := i4.const_mul 2
    have i7 : Integrable fun x => (Fxy y x * Fx y x + Fx y x * Fxy y x) -
      (Fy y x * F y x + F y x * Fy y x) * (((m : ℝ) ^ 2 - 1 / 4) / Real.cosh x ^ 2) := i2.sub i3
    have e2 : 2 * ∫ x, Fy y x * k y x = 2 * (∫ x, Fy y x * k y x) + 2 * ∫ x, (Fxx y x * Fy y x + Fx y x * Fxy y x) := by
      rw [e0]; ring
    rw [e2, ← integral_sub i2 i3, ← integral_add i1 i7, ← integral_const_mul, ← integral_const_mul, ← integral_add (i5.const_mul 2) i6]
    exact integral_congr_ae (.of_forall fun x => by simp only [h.eq y x]; ring)
  have e3 : ∑ j : Fin m, ((((j : ℝ) + 1 / 2) ^ 2 * (∫ x, F y x * u j x) + ∫ x, k y x * u j x) * (∫ x, Fy y x * u j x) +
        (∫ x, Fy y x * u j x) * (((j : ℝ) + 1 / 2) ^ 2 * (∫ x, F y x * u j x) + ∫ x, k y x * u j x)) -
      ∑ j : Fin m, ((j : ℝ) + 1 / 2) ^ 2 * ((∫ x, Fy y x * u j x) * (∫ x, F y x * u j x) + (∫ x, F y x * u j x) * ∫ x, Fy y x * u j x) =
      2 * ∑ j : Fin m, (∫ x, Fy y x * u j x) * ∫ x, k y x * u j x := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [pform]
  linarith

/-- **The a priori estimate in the plane.** -/
theorem Wave.apriori (hu : Bound m u) (h : Wave ((m : ℝ) ^ 2 - 1 / 4) c M F Fy Fyy Fx Fxx Fxy k) {γ₁ γ₂ K : ℝ} {W W' : ℝ → ℝ}
    (hW : IsWeight γ₁ γ₂ K W W') (hγ : γ₂ < 1 / 2) :
    (Integrable fun y => W y * ∫ x, F y x * F y x) ∧ (Integrable fun y => W y * ∫ x, k y x * k y x) ∧
      ∫ y, W y * ∫ x, F y x * F y x ≤ (1 / γ₁ ^ 4 + m * (4 / (1 / 2 - γ₂) ^ 2)) * ∫ y, W y * ∫ x, k y x * k y x := by
  have hs := fun j => (hu.smooth j).continuous
  have hγ₁ := hW.pos₁
  have ebF := h.s.eb hγ₁ h.b
  have ebFy := h.sy.eb hγ₁ h.by'
  have ebFx := h.sx.eb hγ₁ h.bx
  have ebk := h.sk.eb hγ₁ h.bk
  have cF := (h.s.mul h.s).continuous_integral
  have cFy := (h.sy.mul h.sy).continuous_integral
  have ck := (h.sk.mul h.sk).continuous_integral
  have cu : ∀ {f : ℝ → ℝ → ℝ}, Slice c f → ∀ j, Continuous fun y => ∫ x, f y x * u j x := fun hf j => (hf.fn_mul (hs j)).continuous_integral
  have cp : ∀ {f g : ℝ → ℝ → ℝ}, Slice c f → Slice c g → Continuous fun y => pform u (f y) (g y) := fun hf hg =>
    (hf.mul hg).continuous_integral.sub (continuous_finsetSum _ fun j _ => (cu hf j).mul (cu hg j))
  have pz : ∀ {f g : ℝ → ℝ → ℝ}, Slice c f → Slice c g → ∀ y, c ≤ y → pform u (f y) (g y) = 0 := fun {f g} hf hg y hy => by
    rw [pform, (hf.mul hg).integral_zero hy, Finset.sum_eq_zero fun j _ => by rw [(hf.fn_mul (hs j)).integral_zero hy, zero_mul], sub_zero]
  have ple : ∀ {f : ℝ → ℝ → ℝ}, Slice c f → ∀ y, pform u (f y) (f y) ≤ ∫ x, f y x * f y x := fun hf y =>
    sub_le_self _ (Finset.sum_nonneg fun j _ => mul_self_nonneg _)
  have p0 : ∀ {f : ℝ → ℝ → ℝ}, Slice c f → ∀ y, 0 ≤ pform u (f y) (f y) := fun hf y => pform_nonneg hs hu.orth (hf.cont_right y) (hf.compact y)
  have E0 : ∀ y, 0 ≤ energy m u F Fy Fx y := fun y => (p0 h.sy y).trans (h.form_le_energy hu y)
  have cE : Continuous (energy m u F Fy Fx) := continuous_iff_continuousAt.2 fun y => (h.deriv_energy hu y).continuousAt
  have zE : ∀ y, c ≤ y → energy m u F Fy Fx y = 0 := fun y hy => by
    rw [energy, pz h.sy h.sy y hy, (h.sx.mul h.sx).integral_zero hy, ((h.s.mul h.s).fn_mul (continuous_pot _)).integral_zero hy,
      Finset.sum_eq_zero fun j _ => by rw [(h.s.fn_mul (hs j)).integral_zero hy]; ring]
    ring
  have ebE : EB γ₁ (energy m u F Fy Fx) := by
    have h0 : 0 ≤ ∑ j : Fin m, ((j : ℝ) + 1 / 2) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    refine (ebFy.add (ebFx.add ((ebF.const_mul (abs_nonneg ((m : ℝ) ^ 2 - 1 / 4))).add (ebF.const_mul h0)))).mono fun y => ?_
    have e1 := ple h.sy y
    have e2 : -(∫ x, F y x * F y x * (((m : ℝ) ^ 2 - 1 / 4) / Real.cosh x ^ 2)) ≤ |(m : ℝ) ^ 2 - 1 / 4| * ∫ x, F y x * F y x := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_mono (((h.s.mul h.s).fn_mul (continuous_pot _)).integrable y).neg (((h.s.mul h.s).integrable y).const_mul _) fun x => ?_
      have := neg_le_of_abs_le (abs_pot_le ((m : ℝ) ^ 2 - 1 / 4) x)
      have := mul_self_nonneg (F y x)
      simp only; nlinarith
    have e3 : ∑ j : Fin m, ((j : ℝ) + 1 / 2) ^ 2 * ((∫ x, F y x * u j x) * ∫ x, F y x * u j x) ≤
        (∑ j : Fin m, ((j : ℝ) + 1 / 2) ^ 2) * ∫ x, F y x * F y x := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [← sq]; exact comp_sq_le hu (h.s.cont_right y) (h.s.compact y) j
    rw [energy]; linarith
  have cs : ∀ {f g : ℝ → ℝ → ℝ}, Slice c f → Slice c g → ∀ y, pform u (f y) (g y) ^ 2 ≤ pform u (f y) (f y) * pform u (g y) (g y) :=
    fun hf hg y => pform_sq_le hs hu.orth (hf.cont_right y) (hf.compact y) (hg.cont_right y) (hg.compact y)
  have key1 : ∫ y, W y * energy m u F Fy Fx y ≤ (∫ y, W y * ∫ x, k y x * k y x) / γ₁ ^ 2 := by
    refine hW.estimate' (R := fun y => 2 * pform u (Fy y) (k y)) (c := c) (σ := 0) (fun y => (h.deriv_energy hu y).congr_deriv (by ring))
      (continuous_const.mul (cp h.sy h.sk)) ck E0 (fun y => integral_nonneg fun x => mul_self_nonneg _) zE
      (fun y hy => (h.sk.mul h.sk).integral_zero hy) ebE ebk (fun y => ?_) hγ₁ (.inl fun y => by linarith [hW.lower y])
    have := mul_le_mul (h.form_le_energy hu y) (ple h.sk y) (p0 h.sk y) (E0 y)
    calc (2 * pform u (Fy y) (k y)) ^ 2 = 4 * pform u (Fy y) (k y) ^ 2 := by ring
      _ ≤ _ := by linarith [cs h.sy h.sk y]
  have key2 : ∫ y, W y * pform u (F y) (F y) ≤ (∫ y, W y * energy m u F Fy Fx y) / γ₁ ^ 2 := by
    refine hW.estimate' (R := fun y => 2 * pform u (F y) (Fy y)) (c := c) (σ := 0) (fun y => (h.deriv_form hu y).congr_deriv (by ring))
      (continuous_const.mul (cp h.s h.sy)) cE (p0 h.s) E0 (pz h.s h.s) zE (ebF.mono (ple h.s)) ebE (fun y => ?_) hγ₁
      (.inl fun y => by linarith [hW.lower y])
    have := mul_le_mul_of_nonneg_left (h.form_le_energy hu y) (p0 h.s y)
    calc (2 * pform u (F y) (Fy y)) ^ 2 = 4 * pform u (F y) (Fy y) ^ 2 := by ring
      _ ≤ _ := by linarith [cs h.s h.sy y]
  have iF := hW.integrable' cF (fun y => integral_nonneg fun x => mul_self_nonneg _) (fun y hy => (h.s.mul h.s).integral_zero hy) ebF
  have ik := hW.integrable' ck (fun y => integral_nonneg fun x => mul_self_nonneg _) (fun y hy => (h.sk.mul h.sk).integral_zero hy) ebk
  refine ⟨iF, ik, ?_⟩
  have ip := hW.integrable' (cp h.s h.s) (p0 h.s) (pz h.s h.s) (ebF.mono (ple h.s))
  have ia : ∀ j : Fin m, Integrable fun y => W y * (∫ x, F y x * u j x) ^ 2 := fun j =>
    hW.integrable' ((cu h.s j).pow 2) (fun y => sq_nonneg _) (fun y hy => by rw [(h.s.fn_mul (hs j)).integral_zero hy]; norm_num)
      (ebF.mono fun y => comp_sq_le hu (h.s.cont_right y) (h.s.compact y) j)
  have e : ∫ y, W y * ∫ x, F y x * F y x = (∫ y, W y * pform u (F y) (F y)) + ∑ j : Fin m, ∫ y, W y * (∫ x, F y x * u j x) ^ 2 := by
    rw [← integral_finsetSum _ fun j _ => ia j, ← integral_add ip (integrable_finsetSum _ fun j _ => ia j)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [pform, sq]
    rw [← Finset.mul_sum]; ring
  have s1 : ∑ j : Fin m, ∫ y, W y * (∫ x, F y x * u j x) ^ 2 ≤ m * (4 / (1 / 2 - γ₂) ^ 2 * ∫ y, W y * ∫ x, k y x * k y x) := by
    refine (Finset.sum_le_sum fun j _ => h.comp_est hu hW hγ j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have s2 : ∫ y, W y * pform u (F y) (F y) ≤ ((∫ y, W y * ∫ x, k y x * k y x) / γ₁ ^ 2) / γ₁ ^ 2 := key2.trans (by gcongr)
  rw [e]
  calc _ ≤ ((∫ y, W y * ∫ x, k y x * k y x) / γ₁ ^ 2) / γ₁ ^ 2 + m * (4 / (1 / 2 - γ₂) ^ 2 * ∫ y, W y * ∫ x, k y x * k y x) := add_le_add s2 s1
    _ = _ := by field_simp

end HalfStrip.Corner
