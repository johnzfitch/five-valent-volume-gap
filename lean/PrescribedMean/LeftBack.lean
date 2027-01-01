/-
The left end, part 23: a pair for `(m, n)` with a closed wall, plus a function `c(s) θ(t)` with a jump at `t = π/2`, comes from data of the glued problem.
-/
import PrescribedMean.LeftGlueOp

namespace PrescribedMean.LeftBack

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom LeftNorm LeftSeq LeftExt LeftFred LeftPhi LeftGlue
open LeftFlip LeftGlueOp

/-- The factor with the jump. -/
noncomputable def th (t : ℝ) : ℝ := if t ≤ Real.pi / 2 then t else t - Real.pi

theorem th_meas : Measurable th := Measurable.ite measurableSet_Iic measurable_id (measurable_id.sub_const _)

theorem th_bd {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : |th t| ≤ Real.pi := by
  rw [th]; split_ifs
  · rw [abs_of_pos ht.1]; exact ht.2.le
  · rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1]

theorem pr_neg (k : ℝ → ℝ) (s : ℝ) : pr (fun s => -k s) s = -pr k s := integral_neg _

theorem ae_lt : ∀ᵐ p ∂volume.restrict strip, p.2 ≠ Real.pi / 2 := ae_restrict_of_ae (ae_snd_ne _)

theorem gd_memLp {m n : ℕ} {F₁ G₁ F₂ G₂ : ℝ × ℝ → ℝ} (h1 : Sol m 1 F₁ G₁) (h2 : Sol n 1 F₂ G₂) : MemLp (gd m n F₁ F₂) 2 (volume.restrict strip) := by
  obtain ⟨K, hK, h⟩ := glue_bd m n
  exact memLp_exp (gd_aesm _ _ (cont_aesm h1.1.cont) (cont_aesm h2.1.cont)) (mul_nonneg hK (Real.sqrt_nonneg _))
    ((ae_restrict_mem measurableSet_strip).mono fun p hp => (h _ _ _ _ _ h1 (le_max_left _ (eg F₂ G₂)) h2 (le_max_right _ _) p hp).2)

theorem back {m n : ℕ} {F G : ℝ × ℝ → ℝ} (h : Sol m (2 * n) F G) {k : ℝ → ℝ} (hk : MemLp k 2 (volume.restrict (Ioi 0))) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ s ≤ δ, k s = 0) : ∃ x : Xs m n, (∀ p ∈ closedStrip, gl (p1 x) (p2 x) p = F p + pr k p.1 * th p.2) ∧
      ∀ᵐ p ∂volume.restrict strip, x.snd p + dq x p = G p + V m n p * (pr k p.1 * th p.2) + 2 * k p.1 := by
  obtain ⟨F₁, h1, e1⟩ := half h hk hδ h0
  obtain ⟨F₂, h2, e2⟩ := half (sol_flip h) (k := fun s => -k s) hk.neg hδ (fun s hs => by rw [h0 s hs, neg_zero])
  have hD := gd_memLp h1 h2
  have hT : MemLp (fun p => G p + V m n p * (pr k p.1 * th p.2) + 2 * k p.1 - gd m n F₁ F₂ p) 2 (volume.restrict strip) :=
    ((h.1.img.add (psi_memLp m n hk hδ h0 th_meas fun t ht => th_bd ht)).add ((fst_strip hk).const_mul 2)).sub hD
  set f : H := hT.toLp _ with hf
  have hfe := hT.coeFn_toLp
  obtain ⟨a, ha⟩ := phi_onto h1 (ri f) (by
    filter_upwards [ri_ae f, hfe, ae_restrict_mem measurableSet_strip] with p a1 a2 a3
    rw [a1]
    by_cases hl : p ∈ lo
    · rw [indicator_of_mem hl, indicator_of_mem hl, hf, a2, gd_lo hl, e1 p (strip_subset_closedStrip a3) hl, th, ite_eq_left (show p.2 ≤ Real.pi / 2 from hl)]
    · rw [indicator_of_notMem hl, indicator_of_notMem hl])
  obtain ⟨b, hb⟩ := phi_onto h2 (rj f) (by
    filter_upwards [rj_ae f, measurePreserving_flip.quasiMeasurePreserving.ae hfe, ae_restrict_mem measurableSet_strip, ae_lt] with p a1 a2 a3 a4
    rw [a1]
    by_cases hl : p ∈ lo
    · have hl' : Corner.flip p ∉ lo := fun h => a4 (le_antisymm hl (by have : Real.pi - p.2 ≤ Real.pi / 2 := h; linarith))
      have h3 : ¬ (Corner.flip p).2 ≤ Real.pi / 2 := hl'
      rw [indicator_of_mem hl, indicator_of_mem hl, hf, a2, gd_hi hl', Corner.flip_flip, e2 p (strip_subset_closedStrip a3) hl, th, ite_eq_right h3, pr_neg, pot_flip n m (Corner.flip p)]
      simp only [Corner.flip, sub_sub_cancel]; ring
    · rw [indicator_of_notMem hl, indicator_of_notMem hl])
  set x : Xs m n := WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim a b), f) with hx
  have hp1 : ∀ p ∈ closedStrip, p1 x p = F₁ p := fun p hp => (ha p hp).symm
  have hp2 : ∀ p ∈ closedStrip, p2 x p = F₂ p := fun p hp => (hb p hp).symm
  refine ⟨x, fun p hp => ?_, ?_⟩
  · by_cases hl : p ∈ lo
    · rw [gl_lo hl, hp1 p hp, e1 p hp hl, th, ite_eq_left (show p.2 ≤ Real.pi / 2 from hl)]
    · rw [gl_hi hl, hp2 _ (flip_mem hp), e2 _ (flip_mem hp) (flip_lo hl), th, ite_eq_right (show ¬ p.2 ≤ Real.pi / 2 from hl), Corner.flip_flip, pr_neg]
      simp only [Corner.flip]; ring
  · filter_upwards [hfe, ae_restrict_mem measurableSet_strip] with p a1 a2
    have h3 : dq x p = gd m n F₁ F₂ p := by
      rw [dq]
      by_cases hl : p ∈ lo
      · rw [gd_lo hl, gd_lo hl, hp1 p (strip_subset_closedStrip a2)]
      · rw [gd_hi hl, gd_hi hl, hp2 _ (strip_subset_closedStrip (flip_strip a2))]
    rw [h3, show x.snd = f from rfl, hf, a1]; ring

/-- The mean of a function of `s`. -/
theorem mn_fst (k : ℝ → ℝ) (s : ℝ) : mn (fun p => k p.1) s = Real.pi * k s := by
  rw [mn]; simp only; rw [setIntegral_const, measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul]

theorem mn_congr {u v : ℝ × ℝ → ℝ} (h : u =ᵐ[volume.restrict strip] v) : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), mn u s = mn v s := by
  filter_upwards [LeftMean.ae_slices h] with s hs using integral_congr_ae hs

/-- **From the pairs to the kernel.** -/
theorem of_sol {m n : ℕ} {P : ℝ × ℝ → ℝ} {h : Rad (Ioi 0)} (hP : Sol m (2 * n) P (LeftMean.jm h)) :
    ∃ x : Xs m n, x.snd + kq x = 0 ∧ hq x = h ∧ ∀ p ∈ closedStrip, gl (p1 x) (p2 x) p = P p := by
  obtain ⟨x, h1, h2⟩ := back hP (k := fun _ => 0) MemLp.zero one_pos fun _ _ => rfl
  have h0 : ∀ s, pr (fun _ => (0 : ℝ)) s = 0 := fun s => by simp [pr]
  simp only [h0, zero_mul, mul_zero, add_zero] at h1 h2
  have h3 : hq x = h := by
    refine Lp.ext ?_
    have e1 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), mn (vq x) s = mn (fun p => V m ((2 * n : ℕ) / 2) p * P p) s :=
      mn_congr ((ae_restrict_mem measurableSet_strip).mono fun p hp => by rw [vq, h1 p (strip_subset_closedStrip hp), hf2])
    filter_upwards [hq_ae x, e1, mn_img (ev2 n) hP, mn_congr (LeftMean.jm_ae h)] with s a1 a2 a3 a4
    rw [a1, a2, ← a3, a4, mn_fst fun s => h s / √Real.pi]
    have : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp; rw [Real.sq_sqrt Real.pi_pos.le]
  refine ⟨x, ?_, h3, h1⟩
  rw [kq, h3]
  refine Lp.ext ?_
  filter_upwards [h2, Lp.coeFn_add x.snd ((dq_memLp x).toLp _ - LeftMean.jm h), Lp.coeFn_sub ((dq_memLp x).toLp _) (LeftMean.jm h), (dq_memLp x).coeFn_toLp,
    Lp.coeFn_zero ℝ 2 (volume.restrict strip)] with p a1 a2 a3 a4 a5
  rw [a2, Pi.add_apply, a3, Pi.sub_apply, a4, a5, Pi.zero_apply]; linarith

end PrescribedMean.LeftBack
