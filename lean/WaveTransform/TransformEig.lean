/-
The transform, part 21: `Ω V c = V (σ c)` for nice coefficients, by cutoffs of width `n`.
-/
import WaveTransform.TransformSyn

namespace WaveTransform.Eig

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves WaveTransform.Wave WaveTransform.Ker WaveTransform.Nice WaveTransform.Iso WaveTransform.Mover WaveTransform.Syn
open scoped ContDiff

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ} {R : ℕ} {c : ℝ → ℝ} {B : ℝ}

theorem co_mul (h : Co c B) : Co (fun σ => σ * c σ) (B * (B + 1)) := by
  have hB := h.nonneg
  refine ⟨measurable_id.mul h.meas, fun x => ?_, fun x hx => ?_⟩
  · rw [abs_mul]
    by_cases hx : |x| ≤ B
    · exact mul_le_mul hx ((h.le x).trans (by linarith)) (abs_nonneg _) hB
    · rw [h.zero x (not_le.1 hx), abs_zero, mul_zero]; positivity
  · by_cases h1 : |x| ≤ B
    · by_cases h2 : |c x| = 0
      · rw [abs_eq_zero.1 h2, mul_zero]
      · nlinarith [mul_nonneg hB hB]
    · rw [h.zero x (not_le.1 h1), mul_zero]

theorem co_mul' (h : Co c B) : Co (fun σ => σ * c σ) (max B (B * (B + 1))) := (co_mul h).mono (le_max_right _ _)

/-- Integrals of functions that vanish for `y ≥ Y`. -/
theorem to_mu {f : ℝ × ℝ → ℝ} {Y : ℝ} (h : ∀ᵐ p ∂volume.restrict (cyl E.rad), Y ≤ p.1 → f p = 0) : ∫ p in cyl E.rad, f p = ∫ p, f p ∂mu E Y := by
  rw [← mu_eq]
  refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
  filter_upwards [h, ae_restrict_mem (CutW.meas E)] with p hp hm hn using hp (not_lt.1 fun h' => hn ⟨⟨hm.1, h'⟩, hm.2⟩)

/-- Fubini against a function that vanishes for `y ≥ Y`. -/
theorem pair_band {A : ℝ → ℝ × ℝ → ℝ} {C Y : ℝ} (hA : Kr (mu E Y) B C A) (h : Co c B) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (cyl E.rad)))
    (h0 : ∀ᵐ p ∂volume.restrict (cyl E.rad), Y ≤ p.1 → f p = 0) :
    Integrable (fun σ => (∫ p in cyl E.rad, f p * A σ p) * c σ) ∧ ∫ p in cyl E.rad, f p * sup A c p = ∫ σ, (∫ p in cyl E.rad, f p * A σ p) * c σ := by
  have hf' : MemLp f 2 (mu E Y) := by rw [← mu_eq]; exact hf.restrict _
  have e : ∀ g : ℝ × ℝ → ℝ, ∫ p in cyl E.rad, f p * g p = ∫ p, f p * g p ∂mu E Y := fun g => to_mu (h0.mono fun p hp hY => by rw [hp hY, zero_mul])
  simp only [e]
  exact pair_one hA h hf'

theorem core {A D : ℝ → ℝ × ℝ → ℝ} (hA : ∀ Y, ∃ C, Kr (mu E Y) B C A) (hD : ∀ Y, ∃ C, Kr (mu E Y) (max B (B * (B + 1))) C D) (h : Co c B)
    (mA : MemLp (sup A c) 2 (volume.restrict (cyl E.rad))) (mD : MemLp (sup D fun σ => σ * c σ) 2 (volume.restrict (cyl E.rad))) (y1 y2 : Cyl E.rad) {M : ℝ}
    (hc : ∀ n : ℕ, 1 ≤ n → ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ y, |χ y| ≤ 1) ∧ (∀ y ≤ (n : ℝ), χ y = 1) ∧ (∀ y, 2 * (n : ℝ) ≤ y → χ y = 0) ∧
      ∀ σ ∈ Icc (-B) B, |(∫ p in cyl E.rad, χ p.1 * y1 p * A σ p) - σ * ∫ p in cyl E.rad, χ p.1 * y2 p * D σ p| ≤ M / √n) :
    ∫ p in cyl E.rad, y1 p * sup A c p = ∫ p in cyl E.rad, y2 p * sup D (fun σ => σ * c σ) p := by
  choose! χ x1 x2 x3 x4 x5 using hc
  have i1 : Integrable (fun p => y1 p * sup A c p) (volume.restrict (cyl E.rad)) := (Lp.memLp y1).integrable_mul mA
  have i2 : Integrable (fun p => y2 p * sup D (fun σ => σ * c σ) p) (volume.restrict (cyl E.rad)) := (Lp.memLp y2).integrable_mul mD
  -- removal of the cutoff
  have lim : ∀ f : ℝ × ℝ → ℝ, Integrable f (volume.restrict (cyl E.rad)) → Tendsto (fun n : ℕ => ∫ p in cyl E.rad, χ n p.1 * f p) atTop (𝓝 (∫ p in cyl E.rad, f p)) := fun f hf => by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖f p‖) ?_ ?_ hf.norm (.of_forall fun p => ?_)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact ((x1 n hn).comp continuous_fst).aestronglyMeasurable.mul hf.1
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact .of_forall fun p => by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (x2 n hn _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈p.1⌉₊] with n hn h2
      rw [x3 n hn _ (Nat.ceil_le.1 h2), one_mul]
  have mul_mem : ∀ n : ℕ, 1 ≤ n → ∀ z : Cyl E.rad, MemLp (fun p => χ n p.1 * z p) 2 (volume.restrict (cyl E.rad)) := fun n hn z =>
    (Lp.memLp z).of_le (((x1 n hn).comp continuous_fst).aestronglyMeasurable.mul (Lp.aestronglyMeasurable z)) (.of_forall fun p => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (x2 n hn _))
  have z0 : ∀ n : ℕ, 1 ≤ n → ∀ z : Cyl E.rad, ∀ᵐ p ∂volume.restrict (cyl E.rad), 2 * (n : ℝ) ≤ p.1 → χ n p.1 * z p = 0 := fun n hn z =>
    .of_forall fun p hp => by rw [x4 n hn _ hp, zero_mul]
  have t := (lim _ i1).sub (lim _ i2)
  have hM : 0 ≤ ∫ σ, |c σ| := integral_nonneg fun _ => abs_nonneg _
  have t0 : Tendsto (fun n : ℕ => (∫ p in cyl E.rad, χ n p.1 * (y1 p * sup A c p)) - ∫ p in cyl E.rad, χ n p.1 * (y2 p * sup D (fun σ => σ * c σ) p)) atTop (𝓝 0) := by
    have s : Tendsto (fun n : ℕ => (∫ σ, |c σ|) * (M / √n)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ => M / √(n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa using this.const_mul (∫ σ, |c σ|)
    refine squeeze_zero_norm' ?_ s
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨C, k⟩ := hA (2 * n)
    obtain ⟨C', k'⟩ := hD (2 * n)
    obtain ⟨a1, a2⟩ := pair_band k h (mul_mem n hn y1) (z0 n hn y1)
    obtain ⟨b1, b2⟩ := pair_band k' (co_mul' h) (mul_mem n hn y2) (z0 n hn y2)
    simp only [← mul_assoc] at a2 b2 b1 ⊢
    rw [a2, b2, ← integral_sub a1 b1, ← integral_mul_const]
    refine norm_integral_le_of_norm_le ((Iso.Co.int h).norm.mul_const _) (.of_forall fun σ => ?_)
    by_cases hσ : |σ| ≤ B
    · have := x5 n hn σ (abs_le.1 hσ)
      rw [show ∀ a b : ℝ, a * c σ - b * σ * c σ = c σ * (a - σ * b) by intros; ring, norm_mul]
      exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    · simp [h.zero σ (not_le.1 hσ)]
  exact sub_eq_zero.1 (tendsto_nhds_unique t t0)

/-- Slow cutoffs. -/
theorem slow : ∃ m : ℝ, 0 ≤ m ∧ ∀ n : ℕ, 1 ≤ n → ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y, |χ y| ≤ 1) ∧ (∀ y ≤ (n : ℝ), χ y = 1) ∧ (∀ y, 2 * (n : ℝ) ≤ y → χ y = 0) ∧
    (∀ y, |deriv χ y| ≤ m / n) ∧ ∀ y, y ∉ Icc (n : ℝ) (2 * n) → deriv χ y = 0 := by
  obtain ⟨ρ, m, r1, r2, r3, r4, r5⟩ := PrescribedMean.Right.exists_cut
  refine ⟨|m|, abs_nonneg m, fun n hn => ?_⟩
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have d : ∀ y, deriv (fun y : ℝ => ρ (y / n - 1)) y = deriv ρ (y / n - 1) * (1 / n) := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => y / n - 1) (1 / n) y := ((hasDerivAt_id y).div_const _).sub_const 1
    exact ((r1.differentiable (by simp) _).hasDerivAt.comp y h1).deriv
  refine ⟨fun y => ρ (y / n - 1), r1.comp ((contDiff_id.div_const _).sub contDiff_const), fun y => r4 _, fun y hy => r2 _ ?_, fun y hy => r3 _ ?_, fun y => ?_, fun y hy => ?_⟩
  · rw [sub_nonpos, div_le_one n0]; exact hy
  · rw [le_sub_iff_add_le, le_div_iff₀ n0]; linarith
  · rw [d, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / n), mul_one_div]
    exact div_le_div_of_nonneg_right ((r5 _).trans (le_abs_self m)) n0.le
  · rcases not_and_or.1 hy with h | h
    · have : (fun y : ℝ => ρ (y / n - 1)) =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [eventually_lt_nhds (not_le.1 h)] with z hz
        exact r2 _ (by rw [sub_nonpos, div_le_one n0]; exact hz.le)
      rw [this.deriv_eq, deriv_const]
    · have : (fun y : ℝ => ρ (y / n - 1)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [eventually_gt_nhds (not_le.1 h)] with z hz
        exact r3 _ (by rw [le_sub_iff_add_le, le_div_iff₀ n0]; linarith)
      rw [this.deriv_eq, deriv_const]

/-- The cut waves, with the bound on the term with the derivative of the cutoff. -/
theorem cuts (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (B : ℝ) : ∃ M, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → ∃ χ : ℝ → ℝ, Continuous χ ∧ (∀ y, |χ y| ≤ 1) ∧
    (∀ y ≤ (n : ℝ), χ y = 1) ∧ (∀ y, 2 * (n : ℝ) ≤ y → χ y = 0) ∧ ∀ σ ∈ Icc (-B) B, ∃ f u p r : Cyl E.rad,
      f =ᵐ[volume.restrict (cyl E.rad)] (fun x => χ x.1 * u1 E U R σ x) ∧ u =ᵐ[volume.restrict (cyl E.rad)] (fun x => χ x.1 * u2 E U R σ x) ∧
      ‖p‖ ≤ M / √n ∧ ‖r‖ ≤ M / √n ∧ (f, σ • u + p) ∈ E.graph ∧ ∀ x ∈ E.graph, inner ℝ x.2 u = inner ℝ x.1 (σ • f + r) := by
  obtain ⟨m, hm, hs⟩ := slow
  obtain ⟨C, hC, hf⟩ := far hE hU hR B
  refine ⟨2 * m * C * √Real.pi, by positivity, fun n hn => ?_⟩
  obtain ⟨χ, x1, x2, x3, x4, x5, x6⟩ := hs n hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨χ, x1.continuous, x2, x3, x4, fun σ hσ => ?_⟩
  obtain ⟨⟨q, q1, q2, q3⟩, u, v, w1, w2, w3⟩ := (hU.solution R hR σ).cutoff χ x1 ⟨n, Fun.rad_pos (by linarith), 2 * n, fun y => ⟨x3 y, x4 y⟩⟩
  have mem := ae_restrict_mem (μ := volume) (CutW.meas E)
  set K : Set (ℝ × ℝ) := Icc (n : ℝ) (2 * n) ×ˢ Icc 0 Real.pi
  have hK : volume.real K = n * Real.pi := by
    have : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := rfl
    rw [this, measureReal_prod_prod]
    rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le Real.pi_pos.le]; ring
  have hKv : volume K ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have small : ∀ (z : Cyl E.rad) (F : ℝ × ℝ → ℝ), (z =ᵐ[volume.restrict (cyl E.rad)] fun x => 2 * deriv χ x.1 * dt F x) →
      (∀ x ∈ cyl E.rad, 1 ≤ x.1 → |dt F x| ≤ C) → ‖z‖ ≤ 2 * m * C * √Real.pi / √n := fun z F h1 h2 => by
    have h3 := Vec.norm_le z (measurableSet_Icc.prod measurableSet_Icc) hKv (C := 2 * (m / n) * C) (by positivity) (by
      filter_upwards [h1, mem] with x h4 h5
      rw [h4]
      by_cases hx : x.1 ∈ Icc (n : ℝ) (2 * n)
      · have hxK : x ∈ K := ⟨hx, Ioo_subset_Icc_self h5.2⟩
        rw [show (Icc (n : ℝ) (2 * n) ×ˢ Icc 0 Real.pi) = K from rfl, indicator_of_mem hxK, abs_mul, abs_mul, abs_two]
        have := x5 x.1
        have := h2 x h5 (n1.trans hx.1)
        gcongr
      · rw [x6 _ hx, mul_zero, zero_mul, abs_zero]; exact indicator_nonneg (fun _ _ => by positivity) _)
    refine h3.trans (le_of_eq ?_)
    rw [hK, Real.sqrt_mul (by positivity)]
    have hsq : √(n : ℝ) * √n = n := Real.mul_self_sqrt (by positivity)
    have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
    field_simp
    rw [sq, hsq]; ring
  refine ⟨q.1, u, q.2 - σ • u, v - σ • q.1, ?_, ?_, small _ (U R σ).1 ?_ fun x h1 h2 => (hf σ hσ x h1 h2).2.2.1, small _ (U R σ).2 ?_ fun x h1 h2 => (hf σ hσ x h1 h2).2.2.2, ?_, fun x hx => ?_⟩
  · filter_upwards [q2, mem] with x h1 h2 using by rw [h1, u1, indicator_of_mem h2]
  · filter_upwards [w1, mem] with x h1 h2 using by rw [h1, u2, indicator_of_mem h2]
  · filter_upwards [q3, w1, Lp.coeFn_sub q.2 (σ • u), Lp.coeFn_smul σ u] with x a1 a2 a3 a4
    rw [a3, Pi.sub_apply, a4, Pi.smul_apply, a1, a2, smul_eq_mul]; ring
  · filter_upwards [q2, w2, Lp.coeFn_sub v (σ • q.1), Lp.coeFn_smul σ q.1] with x a1 a2 a3 a4
    rw [a3, Pi.sub_apply, a4, Pi.smul_apply, a1, a2, smul_eq_mul]; ring
  · rw [add_sub_cancel]; exact q1
  · rw [add_sub_cancel]; exact w3 x hx

theorem kr1 (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (B Y : ℝ) : ∃ C, Kr (mu E Y) B C (u1 E U R) := (kr hE hU hR B Y).imp fun _ h => h.1
theorem kr2 (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (B Y : ℝ) : ∃ C, Kr (mu E Y) B C (u2 E U R) := (kr hE hU hR B Y).imp fun _ h => h.2

theorem inner_cut {χ : ℝ → ℝ} {g : ℝ × ℝ → ℝ} (y f : Cyl E.rad) (h : f =ᵐ[volume.restrict (cyl E.rad)] fun x => χ x.1 * g x) :
    ∫ p in cyl E.rad, χ p.1 * y p * g p = inner ℝ y f := by
  rw [inner_lp]; exact integral_congr_ae (h.mono fun p hp => by simp only [hp]; ring)

/-- **`Ω V c = V (σ c)`** for nice `c`. -/
theorem eig (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (d d' : nice (wt R)) (h : Co c B) (e : d =ᵐ[ms (wt R)] c) (e' : d' =ᵐ[ms (wt R)] fun σ => σ * c σ) :
    Omega.Om E.graph (V0 hE hU hR d) (V0 hE hU hR d') := by
  obtain ⟨M, hM, hc⟩ := cuts hE hU hR B
  obtain ⟨n1, n2, -⟩ := norm_sup hE hU hR h
  obtain ⟨n1', n2', -⟩ := norm_sup hE hU hR (co_mul h)
  obtain ⟨a1, a2⟩ := V0_ae hE hU hR d
  obtain ⟨b1, b2⟩ := V0_ae hE hU hR d'
  rw [(s_eq hR e).1] at a1
  rw [(s_eq hR e).2] at a2
  rw [(s_eq hR e').1] at b1
  rw [(s_eq hR e').2] at b2
  have conv : ∀ (y z : Cyl E.rad) (g : ℝ × ℝ → ℝ), (z =ᵐ[volume.restrict (cyl E.rad)] fun p => wt R * g p) → inner ℝ y z = wt R * ∫ p in cyl E.rad, y p * g p := fun y z g hz => by
    rw [inner_lp, ← integral_const_mul]
    exact integral_congr_ae (hz.mono fun p hp => by simp only [hp]; ring)
  refine ⟨Omega.mem_of_adj (Close.graph_closed E) fun y y' hy => ?_, fun x hx => ?_⟩
  · rw [conv y' _ _ a1, conv y _ _ b2]
    congr 1
    refine core (kr1 hE hU hR B) (kr2 hE hU hR _) h n1 n2' y' y (M := M * ‖y‖) fun n hn => ?_
    obtain ⟨χ, x1, x2, x3, x4, x5⟩ := hc n hn
    refine ⟨χ, x1, x2, x3, x4, fun σ hσ => ?_⟩
    obtain ⟨f, u, p, r, g1, g2, g3, g4, g5, g6⟩ := x5 σ hσ
    rw [inner_cut y' f g1, inner_cut y u g2]
    have := hy _ g5
    simp only [inner_add_left, real_inner_smul_left] at this
    rw [real_inner_comm f y', ← this, real_inner_comm u y, add_sub_cancel_left, mul_div_right_comm]
    exact (abs_real_inner_le_norm _ _).trans (by gcongr)
  · rw [conv x.2 _ _ a2, conv x.1 _ _ b1]
    congr 1
    refine core (kr2 hE hU hR B) (kr1 hE hU hR _) h n2 n1' x.2 x.1 (M := M * ‖x.1‖) fun n hn => ?_
    obtain ⟨χ, x1, x2, x3, x4, x5⟩ := hc n hn
    refine ⟨χ, x1, x2, x3, x4, fun σ hσ => ?_⟩
    obtain ⟨f, u, p, r, g1, g2, g3, g4, g5, g6⟩ := x5 σ hσ
    rw [inner_cut x.2 u g2, inner_cut x.1 f g1, g6 x hx, inner_add_right, real_inner_smul_right, add_sub_cancel_left, mul_div_right_comm, mul_comm (M / √n)]
    exact (abs_real_inner_le_norm _ _).trans (by gcongr)

end WaveTransform.Eig
