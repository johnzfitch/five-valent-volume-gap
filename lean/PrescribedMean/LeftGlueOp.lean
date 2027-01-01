/-
The left end, part 22: the operator `K` of the glued problem as a compact operator on `ℝ^(m+n) ⊕ L²`.
-/
import PrescribedMean.LeftGlue

namespace PrescribedMean.LeftGlueOp

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom LeftNorm LeftSeq LeftExt LeftFred LeftPhi LeftGlue

/-- The data: `m` numbers, `n` numbers and a function. -/
abbrev Xs (m n : ℕ) : Type := WithLp 2 (EuclideanSpace ℝ (Fin m ⊕ Fin n) × H)

variable {m n : ℕ}

noncomputable def p1 (x : Xs m n) : ℝ × ℝ → ℝ := phi m (fun j => x.fst (Sum.inl j)) (ri x.snd)

noncomputable def p2 (x : Xs m n) : ℝ × ℝ → ℝ := phi n (fun j => x.fst (Sum.inr j)) (rj x.snd)

theorem p1_sol (x : Xs m n) : Sol m 1 (p1 x) (ri x.snd) := phi_sol _ _ _

theorem p2_sol (x : Xs m n) : Sol n 1 (p2 x) (rj x.snd) := phi_sol _ _ _

theorem p1_lin (x y : Xs m n) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) : p1 (x + c • y) p = p1 x p + c * p1 y p := by
  rw [p1, p1, p1, ← phi_lin m _ _ _ _ c hp]
  have : ri (x + c • y).snd = ri x.snd + c • ri y.snd := by
    rw [WithLp.add_snd, WithLp.smul_snd, map_add, map_smul]
  rw [this]; rfl

theorem p2_lin (x y : Xs m n) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) : p2 (x + c • y) p = p2 x p + c * p2 y p := by
  rw [p2, p2, p2, ← phi_lin n _ _ _ _ c hp]
  have : rj (x + c • y).snd = rj x.snd + c • rj y.snd := by
    rw [WithLp.add_snd, WithLp.smul_snd, map_add, map_smul]
  rw [this]; rfl

theorem eg_bd (m n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x : Xs m n, eg (p1 x) (ri x.snd) ≤ C * ‖x‖ ^ 2 ∧ eg (p2 x) (rj x.snd) ≤ C * ‖x‖ ^ 2 := by
  obtain ⟨C₁, hC1, h1⟩ := phi_eg m
  obtain ⟨C₂, hC2, h2⟩ := phi_eg n
  refine ⟨C₁ * (1 + ‖ri‖ ^ 2) + C₂ * (1 + ‖rj‖ ^ 2), by positivity, fun x => ?_⟩
  have e : ‖x‖ ^ 2 = (∑ j : Fin m, x.fst (Sum.inl j) ^ 2 + ∑ j : Fin n, x.fst (Sum.inr j) ^ 2) + ‖x.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  have s1 : 0 ≤ ∑ j : Fin m, x.fst (Sum.inl j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have s2 : 0 ≤ ∑ j : Fin n, x.fst (Sum.inr j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have r : ∀ R : H →L[ℝ] H, ‖R x.snd‖ ^ 2 ≤ ‖R‖ ^ 2 * ‖x.snd‖ ^ 2 := fun R => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (R.le_opNorm _) 2
  have key : ∀ (R : H →L[ℝ] H) (S : ℝ), S ≤ ‖x‖ ^ 2 - ‖x.snd‖ ^ 2 → S + ‖R x.snd‖ ^ 2 ≤ (1 + ‖R‖ ^ 2) * ‖x‖ ^ 2 := fun R S hS => by
    have a1 := r R
    have a2 : ‖x.snd‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [e]; linarith
    have a3 := mul_le_mul_of_nonneg_left a2 (sq_nonneg ‖R‖)
    nlinarith [sq_nonneg ‖x.snd‖]
  have k1 := (h1 (fun j => x.fst (Sum.inl j)) (ri x.snd)).trans (mul_le_mul_of_nonneg_left (key ri _ (by rw [e]; linarith)) hC1)
  have k2 := (h2 (fun j => x.fst (Sum.inr j)) (rj x.snd)).trans (mul_le_mul_of_nonneg_left (key rj _ (by rw [e]; linarith)) hC2)
  have q1 : 0 ≤ C₁ * ((1 + ‖ri‖ ^ 2) * ‖x‖ ^ 2) := by positivity
  have q2 : 0 ≤ C₂ * ((1 + ‖rj‖ ^ 2) * ‖x‖ ^ 2) := by positivity
  exact ⟨k1.trans (by linarith), k2.trans (by linarith)⟩

/-- The product with the potential. -/
noncomputable def vq (x : Xs m n) (p : ℝ × ℝ) : ℝ := V m n p * gl (p1 x) (p2 x) p

noncomputable def dq (x : Xs m n) : ℝ × ℝ → ℝ := gd m n (p1 x) (p2 x)

theorem vq_aesm (x : Xs m n) : AEStronglyMeasurable (vq x) (volume.restrict strip) :=
  (measurable_potential _ _ _ _).aestronglyMeasurable.mul (gl_aesm (cont_aesm (p1_sol x).1.cont) (cont_aesm (p2_sol x).1.cont))

theorem dq_aesm (x : Xs m n) : AEStronglyMeasurable (dq x) (volume.restrict strip) := gd_aesm _ _ (cont_aesm (p1_sol x).1.cont) (cont_aesm (p2_sol x).1.cont)

theorem q_bd (m n : ℕ) : ∃ K, 0 ≤ K ∧ ∀ (x : Xs m n) (M : ℝ), ‖x‖ ≤ M → (∀ p ∈ strip, |vq x p| ≤ K * M * (af (3 / 8) p.1 * bf (7 / 8) p.2)) ∧
    ∀ p ∈ strip, |dq x p| ≤ K * M * (Real.exp (-p.1) * (1 + p.1)) := by
  obtain ⟨C, hC, h1⟩ := eg_bd m n
  obtain ⟨K, hK, h2⟩ := glue_bd m n
  refine ⟨K * √C, by positivity, fun x M hM => ?_⟩
  have hM0 := (norm_nonneg x).trans hM
  have h3 : C * ‖x‖ ^ 2 ≤ C * M ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hM 2) hC
  have e : √(C * M ^ 2) = √C * M := by rw [Real.sqrt_mul hC, Real.sqrt_sq hM0]
  have h4 := fun p hp => h2 _ _ _ _ (C * M ^ 2) (p1_sol x) ((h1 x).1.trans h3) (p2_sol x) ((h1 x).2.trans h3) p hp
  rw [e, ← mul_assoc] at h4
  exact ⟨fun p hp => (h4 p hp).1, fun p hp => (h4 p hp).2⟩

theorem vq_ae (x : Xs m n) : ∃ c, ∀ᵐ p ∂volume.restrict strip, |vq x p| ≤ c * (af (3 / 8) p.1 * bf (7 / 8) p.2) := by
  obtain ⟨K, -, h⟩ := q_bd m n
  exact ⟨_, (ae_restrict_mem measurableSet_strip).mono (h x _ le_rfl).1⟩

theorem mn_vq (x : Xs m n) : MemLp (mn (vq x)) 2 (volume.restrict (Ioi 0)) := by
  obtain ⟨c, hc⟩ := vq_ae x; exact mn_memLp (vq_aesm x) hc

theorem dq_memLp (x : Xs m n) : MemLp (dq x) 2 (volume.restrict strip) := by
  obtain ⟨K, hK, h⟩ := q_bd m n
  exact memLp_exp (dq_aesm x) (mul_nonneg hK (norm_nonneg x)) ((ae_restrict_mem measurableSet_strip).mono (h x _ le_rfl).2)

/-- The mean of the product. -/
noncomputable def hq (x : Xs m n) : Rad (Ioi 0) := (√Real.pi)⁻¹ • (mn_vq x).toLp _

theorem hq_ae (x : Xs m n) : hq x =ᵐ[volume.restrict (Ioi 0)] fun s => (√Real.pi)⁻¹ * mn (vq x) s := by
  filter_upwards [Lp.coeFn_smul (√Real.pi)⁻¹ ((mn_vq x).toLp _), (mn_vq x).coeFn_toLp] with s a1 a2
  rw [hq, a1, Pi.smul_apply, a2, smul_eq_mul]

noncomputable def kq (x : Xs m n) : H := (dq_memLp x).toLp _ - LeftMean.jm (hq x)

theorem gl_lin (x y : Xs m n) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ strip) : gl (p1 (x + c • y)) (p2 (x + c • y)) p = gl (p1 x) (p2 x) p + c * gl (p1 y) (p2 y) p := by
  by_cases h : p ∈ lo
  · rw [gl_lo h, gl_lo h, gl_lo h, p1_lin x y c (strip_subset_closedStrip hp)]
  · rw [gl_hi h, gl_hi h, gl_hi h, p2_lin x y c (strip_subset_closedStrip (flip_strip hp))]

theorem dq_lin (x y : Xs m n) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ strip) : dq (x + c • y) p = dq x p + c * dq y p := by
  rw [dq, dq, dq]
  by_cases h : p ∈ lo
  · rw [gd_lo h, gd_lo h, gd_lo h, p1_lin x y c (strip_subset_closedStrip hp)]; ring
  · rw [gd_hi h, gd_hi h, gd_hi h, p2_lin x y c (strip_subset_closedStrip (flip_strip hp))]; ring

theorem vq_slice (x : Xs m n) : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), IntegrableOn (fun t => vq x (s, t)) (Ioo 0 Real.pi) := by
  obtain ⟨c, hc⟩ := vq_ae x
  have h1 := vq_aesm x
  rw [LeftMean.strip_prod] at h1
  filter_upwards [LeftMean.ae_slices hc, h1.prodMk_left] with s a1 a2
  exact Integrable.mono' ((bf_int (θ := 7 / 8) (by norm_num)).const_mul (c * af (3 / 8) s)) a2 (a1.mono fun t ht => by rw [Real.norm_eq_abs, mul_assoc]; exact ht)

theorem mn_lin (x y : Xs m n) (c : ℝ) : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), mn (vq (x + c • y)) s = mn (vq x) s + c * mn (vq y) s := by
  filter_upwards [vq_slice x, vq_slice y, ae_restrict_mem measurableSet_Ioi] with s a1 a2 hs
  rw [mn, mn, mn, ← integral_const_mul, ← integral_add a1 (a2.const_mul c)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [vq]; rw [gl_lin x y c (p := (s, t)) ⟨hs, ht⟩]; ring

theorem hq_lin (x y : Xs m n) (c : ℝ) : hq (x + c • y) = hq x + c • hq y := by
  refine Lp.ext ?_
  filter_upwards [hq_ae (x + c • y), hq_ae x, hq_ae y, mn_lin x y c, Lp.coeFn_add (hq x) (c • hq y), Lp.coeFn_smul c (hq y)] with s a1 a2 a3 a4 a5 a6
  rw [a1, a5, Pi.add_apply, a6, Pi.smul_apply, a2, a3, a4, smul_eq_mul]; ring

theorem kq_lin (x y : Xs m n) (c : ℝ) : kq (x + c • y) = kq x + c • kq y := by
  have h1 : (dq_memLp (x + c • y)).toLp _ = (dq_memLp x).toLp _ + c • (dq_memLp y).toLp _ := by
    refine Lp.ext ?_
    filter_upwards [(dq_memLp (x + c • y)).coeFn_toLp, (dq_memLp x).coeFn_toLp, (dq_memLp y).coeFn_toLp, Lp.coeFn_add ((dq_memLp x).toLp _) (c • (dq_memLp y).toLp _),
      Lp.coeFn_smul c ((dq_memLp y).toLp _), ae_restrict_mem measurableSet_strip] with p a1 a2 a3 a4 a5 hp
    rw [a1, a4, Pi.add_apply, a5, Pi.smul_apply, a2, a3, dq_lin x y c hp, smul_eq_mul]
  rw [kq, kq, kq, h1, hq_lin, map_add, map_smul, smul_sub]; abel

theorem kq_cpt : Cpt (kq : Xs m n → H) := fun x ⟨M, hM⟩ => by
  obtain ⟨C, hC, h1⟩ := eg_bd m n
  obtain ⟨K, hK, h2⟩ := q_bd m n
  have hM0 := (norm_nonneg _).trans (hM 0)
  have h3 : ∀ k, C * ‖x k‖ ^ 2 ≤ C * M ^ 2 := fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM k) 2) hC
  obtain ⟨ψ, hψ, -, P, -, hl1, -⟩ := seqc (Or.inr rfl) (fun k => p1_sol (x k)) (fun k => (h1 (x k)).1.trans (h3 k))
  obtain ⟨θ, hθ, -, Q, -, hl2, -⟩ := seqc (Or.inr rfl) (fun k => p2_sol (x (ψ k))) (fun k => (h1 (x (ψ k))).2.trans (h3 _))
  set φ := ψ ∘ θ with hφ
  have hm := ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ))) measurableSet_strip
  obtain ⟨g1, l1⟩ := l2_dct (μ := volume.restrict strip) (f := fun k => dq (x (φ k))) (f₀ := gd m n P Q) (fun k => dq_memLp _)
    ((af_strip (θ := 3 / 8) (by norm_num)).const_mul (K * M * 2)) (fun k => hm.mono fun p hp => ((h2 _ M (hM _)).2 p hp).trans (by
      have := exp_growth (le_of_lt (show 0 < p.1 from hp.1))
      rw [mul_assoc (K * M)]; exact mul_le_mul_of_nonneg_left this (by positivity)))
    (hm.mono fun p hp => by
      by_cases h : p ∈ lo
      · simp only [dq, gd_lo h]; exact ((hl1 p (strip_subset_closedStrip hp)).comp hθ.tendsto_atTop).const_mul _
      · simp only [dq, gd_hi h]; exact ((hl2 _ (strip_subset_closedStrip (flip_strip hp))).const_mul _).neg)
  obtain ⟨g2, l2⟩ := mn_dct (u := fun k => vq (x (φ k))) (u₀ := fun p => V m n p * gl P Q p) (fun k => vq_aesm _) (c := K * M)
    (fun k => hm.mono fun p hp => (h2 _ M (hM _)).1 p hp) (hm.mono fun p hp => by
      by_cases h : p ∈ lo
      · simp only [vq, gl_lo h]; exact ((hl1 p (strip_subset_closedStrip hp)).comp hθ.tendsto_atTop).const_mul _
      · simp only [vq, gl_hi h]; exact (hl2 _ (strip_subset_closedStrip (flip_strip hp))).const_mul _)
  exact ⟨φ, hψ.comp hθ, _, l1.sub ((LeftMean.jm.continuous.tendsto _).comp (l2.const_smul (√Real.pi)⁻¹))⟩

/-- **The compact operator.** -/
theorem exists_K (m n : ℕ) : ∃ K : Xs m n →L[ℝ] H, (∀ x, K x = kq x) ∧ Cpt K := by
  have h0 : kq (0 : Xs m n) = 0 := by
    have := kq_lin (0 : Xs m n) 0 1
    rw [one_smul, one_smul, add_zero] at this
    exact left_eq_add.1 this
  set K : Xs m n →ₗ[ℝ] H := ⟨⟨kq, fun x y => by simpa using kq_lin x y 1⟩, fun c x => by simpa [h0] using kq_lin 0 x c⟩
  obtain ⟨C, hC⟩ := Cpt.bounded (K := K) kq_cpt
  exact ⟨K.mkContinuous C hC, fun _ => rfl, kq_cpt⟩

end PrescribedMean.LeftGlueOp
