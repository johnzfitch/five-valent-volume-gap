/-
Lemma 3.1 of `strip.tex`, the corner: the mixed derivative of a member of the domain is square integrable on bounded strips.

The equation `h + W₀ I h = g` is solved in `L²` of the box with the corner bound, and `F = I h` follows from the uniqueness at the corner.
The rest `V/2 - W₀` is bounded, so its product with `F` belongs to the right side `g`. The exponent `α` in `InDomain` is not used.
-/
import HalfStrip.LocalPot
import HalfStrip.LocalOp

namespace HalfStrip.Corner

open MeasureTheory Set

/-- The operator `h ↦ W₀ I h` on `L²` of a box. -/
theorem exists_model_op (S T : ℝ) : ∃ A : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T)),
    (∀ u : Lp ℝ 2 (volume.restrict (box S T)), A u =ᵐ[volume.restrict (box S T)] fun p => cw p * dprim u p) ∧ ‖A‖ < 1 := by
  have hmem : ∀ᵐ p ∂volume.restrict (box S T), p ∈ box S T := ae_restrict_mem (measurableSet_box S T)
  have hi : ∀ h : ℝ × ℝ → ℝ, MemLp h 2 (volume.restrict (box S T)) → IntegrableOn h (box S T) := fun h hh => hh.integrable one_le_two
  obtain ⟨A, h1, h2⟩ := exists_clm (μ := volume.restrict (box S T)) (ν := volume.restrict (box S T)) (fun h p => cw p * dprim h p)
    (Real.sqrt_nonneg (1 / 3))
    (fun h hh => measurable_cw.aestronglyMeasurable.mul (aestronglyMeasurable_dprim (hi h hh)))
    (fun h h' hh hh' => hmem.mono fun p hp => by simp only; rw [dprim_add (hi h hh) (hi h' hh') hp.1.2 hp.2.2, mul_add])
    (fun a h hh => .of_forall fun p => by simp only; rw [dprim_const_mul]; ring)
    (fun h h' hh => hmem.mono fun p hp => by simp only; rw [dprim_congr hh hp.1.2 hp.2.2])
    (fun h hh => by rw [Real.sq_sqrt (by norm_num)]; exact lintegral_cw_dprim_le hh.aestronglyMeasurable)
  exact ⟨A, h1, h2.trans_lt (by rw [Real.sqrt_lt' one_pos]; norm_num)⟩

/-- The equation `h + W₀ I h = g` has a solution in `L²` of a box. -/
theorem exists_solution {S T : ℝ} {g : ℝ × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (box S T))) :
    ∃ h, MemLp h 2 (volume.restrict (box S T)) ∧ ∀ᵐ p ∂volume.restrict (box S T), h p = g p - cw p * dprim h p := by
  obtain ⟨A, h1, h2⟩ := exists_model_op S T
  obtain ⟨B, hB⟩ := isUnit_one_sub_of_norm_lt_one (x := -A) (by rwa [norm_neg])
  set u := (↑B⁻¹ : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T))) (hg.toLp g)
  have hu : u + A u = hg.toLp g := by
    have : ((B : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T))) * ↑B⁻¹) (hg.toLp g) = hg.toLp g := by
      rw [Units.mul_inv]; rfl
    rw [hB] at this
    simpa [u] using this
  refine ⟨u, Lp.memLp u, ?_⟩
  filter_upwards [h1 u, hg.coeFn_toLp, Lp.coeFn_add u (A u)] with p a1 a2 a3
  rw [hu, a2, Pi.add_apply, a1] at a3
  linarith

/-- On each bounded strip a member of the domain is the double primitive of a square integrable function `h`, with
`G = 2 h + V F`. -/
theorem exists_mixed {lam c : ℝ} {q : H × H} {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) {S : ℝ} (hS : 0 ≤ S)
    (hI : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi →
      IntegrableOn (fun p => q.2 p - potential 0 (1 / 2) lam c p * F p) (Ioc 0 s ×ˢ Ioc 0 t) ∧
        F (s, t) = 1 / 2 * ∫ p in Ioc 0 s ×ˢ Ioc 0 t, (q.2 p - potential 0 (1 / 2) lam c p * F p)) :
    MemLp (fun p => (q.2 p - potential 0 (1 / 2) lam c p * F p) / 2) 2 (volume.restrict (box S Real.pi)) := by
  set μ := volume.restrict (box S Real.pi) with hμ
  have hpi := Real.pi_pos
  have hmem : ∀ᵐ p ∂μ, p ∈ box S Real.pi := ae_restrict_mem (measurableSet_box _ _)
  obtain ⟨C, -, hC⟩ := potential_half_bound lam c S
  obtain ⟨M, hM0, hM⟩ := exists_bound hF S
  have hFm : AEStronglyMeasurable F μ := ContinuousOn.aesm_box hF S
  have hFL : MemLp F 2 μ := MemLp.of_bound hFm M (hmem.mono fun p hp => by simpa using hM p hp)
  have hG : MemLp (fun p => q.2 p) 2 μ := (Lp.memLp q.2).mono_measure (restrict_box_le S)
  have hW : MemLp (fun p => (potential 0 (1 / 2) lam c p / 2 - cw p) * F p) 2 μ :=
    memLp_two_of_bound hFL (by fun_prop) (hmem.mono fun p hp => hC p hp)
  set g : ℝ × ℝ → ℝ := fun p => 1 / 2 * q.2 p - (potential 0 (1 / 2) lam c p / 2 - cw p) * F p with hg
  have hgL : MemLp g 2 μ := (hG.const_mul (1 / 2)).sub hW
  have hgi : IntegrableOn g (box S Real.pi) := hgL.integrable one_le_two
  obtain ⟨h, hh, hhe⟩ := exists_solution hgL
  have hhi : IntegrableOn h (box S Real.pi) := hh.integrable one_le_two
  have hk : ∀ p, (q.2 p - potential 0 (1 / 2) lam c p * F p) / 2 = g p - cw p * F p := fun p => by simp only [hg]; ring
  have hki : IntegrableOn (fun p => (q.2 p - potential 0 (1 / 2) lam c p * F p) / 2) (box S Real.pi) :=
    (hI S Real.pi hS ⟨hpi.le, le_rfl⟩).1.div_const 2
  have hcF : IntegrableOn (fun p => cw p * F p) (box S Real.pi) :=
    (hgi.sub hki).congr (.of_forall fun p => by simp only [Pi.sub_apply, hk]; ring)
  have hch : IntegrableOn (fun p => cw p * dprim h p) (box S Real.pi) :=
    (hgi.sub hhi).congr (hhe.mono fun p hp => by simp only [Pi.sub_apply]; rw [hp]; ring)
  have hFd : ∀ p ∈ box S Real.pi, F p = dprim (fun p => g p - cw p * F p) p := fun p hp => by
    have := (hI p.1 p.2 hp.1.1.le ⟨hp.2.1.le, hp.2.2⟩).2
    rw [← integral_const_mul] at this
    refine this.trans (integral_congr_ae (.of_forall fun x => ?_))
    simp only [← hk]; ring
  have hD0 := eq_zero_of_dprim_model (S := S) (T := Real.pi) (M := M + ∫ q in box S Real.pi, |h q|) (D := fun p => F p - dprim h p)
    ((hcF.sub hch).congr (.of_forall fun p => by simp only [Pi.sub_apply]; ring))
    (fun p hp => (abs_sub _ _).trans (add_le_add (hM p hp) ((abs_integral_le_integral_abs).trans
      (setIntegral_mono_set hhi.abs (.of_forall fun _ => abs_nonneg _) (box_subset hp).eventuallyLE))))
    (fun p hp => by
      have e1 : dprim h p = dprim (fun p => g p - cw p * dprim h p) p := dprim_congr hhe hp.1.2 hp.2.2
      have e2 := hFd p hp
      rw [dprim_sub hgi hch hp.1.2 hp.2.2] at e1
      rw [dprim_sub hgi hcF hp.1.2 hp.2.2] at e2
      have e3 := dprim_sub hcF hch (p := p) hp.1.2 hp.2.2
      simp only [mul_sub]
      rw [e3]
      linarith)
  refine hh.ae_eq ?_
  filter_upwards [hhe, hmem] with p h1 h2
  rw [hk, h1, sub_eq_zero.1 (hD0 p h2)]

end HalfStrip.Corner
