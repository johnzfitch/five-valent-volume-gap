/-
"Which Wave at Zero?" (`masses.tex`), Section 2, the right end at energies `σ > 0`: the standing wave for `y → -∞`.
-/
import ZeroWaves.WaveSol
import ZeroWaves.WaveTailB
import ZeroWaves.WaveFun
import PhaseRule.LinearTestParam

namespace ZeroWaves.RightA

open Complex Set Filter Topology ZeroWaves.Sl ZeroWaves.Phase ZeroWaves.Ser PhaseRule PhaseRule.Connection
open scoped ComplexConjugate

theorem amp_gz (lam : ℤ) (z : ℂ) : (End.right lam).amp z = gz (lam / 2) z := by
  simp only [End.amp, gz, two_cpow]
  rw [mul_div_assoc]
  push_cast
  ring_nf

theorem qR_cq (lam : ℝ) (E w : ℂ) : qR 0 0 lam 0 E w = Tl.cq lam 1 E w := by
  unfold qR Tl.cq; rw [rr_zero]; push_cast; ring

variable {lam : ℤ} {R : ℕ} {θ : ℝ → ℝ}

/-- The normalised solution. -/
noncomputable def nk (lam : ℤ) (z w : ℂ) : ℂ := (gz ((lam : ℝ) / 2) z)⁻¹ * ks ((lam : ℝ) / 2) z w

theorem model {z : ℂ} (hz : z.im ≠ 0) : Connection.Sol (Tl.cq lam 1 (z ^ 2 / 4)) (nk lam z) ∧ HasMultiplier (mu z) (nk lam z) ∧
    GrowsLike lam 1 (nk lam z) 1 ∧ ∀ w ∈ RH, (nk lam z w, deriv (nk lam z) w) ≠ 0 := by
  obtain ⟨h1, h2, -, h3⟩ := (right_model 0 0 lam).1 z hz
  have e : qR (0 : ℕ) 0 lam 0 (z ^ 2 / 4) = Tl.cq lam 1 (z ^ 2 / 4) := funext fun w => by push_cast; exact qR_cq lam _ w
  rw [e] at h1
  have hg : gz ((lam : ℝ) / 2) z ≠ 0 := by
    have := (amp_an (.right lam) hz).2
    rwa [amp_gz] at this
  have s1 : Connection.Sol (Tl.cq lam 1 (z ^ 2 / 4)) (nk lam z) := Sol.smul h1 _
  have s3 : GrowsLike lam 1 (nk lam z) 1 := by
    have := Tendsto.const_mul (gz ((lam : ℝ) / 2) z)⁻¹ h3
    rw [inv_mul_cancel₀ hg] at this
    exact this.congr fun x => by rw [nk]; ring
  refine ⟨s1, fun w hw => by rw [nk, nk, h2 w hw]; ring, s3, fun w hw h0 => ?_⟩
  have h4 : ∀ r : ℝ, 0 < r → nk lam z r = 0 := fun r hr => by
    by_contra h5
    exact data_ne (Tl.cq_diff _ _ _).differentiableOn s1 (w := r) (w' := w) (by simpa [RH] using hr) hw (fun h => h5 (congrArg Prod.fst h)) h0
  refine one_ne_zero (tendsto_nhds_unique s3 (tendsto_const_nhds.congr' ?_))
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [h4 r hr, zero_div]

/-- **The standing wave for `y → -∞`.** -/
theorem tail (P : Good.Ph (.right lam) R θ) (hF : (End.right lam).Freq R) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C Y : ℝ, 0 ≤ C ∧ ∀ y ≤ Y, ∀ t, |t| ≤ Real.pi → |Fam.KK (pa (.right lam)) R θ Fam.l0 y t σ| ≤ C * Real.exp y ∧
      |Fam.KK (pa (.right lam)) R θ (H.Dt Fam.l0) y t σ| ≤ C := by
  set κ := kap R σ with hκ
  have hk : κ.im ≠ 0 := im_kap hF.1 hσ.ne'
  have hk' : (-κ).im ≠ 0 := by rw [neg_im]; exact neg_ne_zero.2 hk
  have a1 := (amp_an (.right lam) hk).2
  have a2 := (amp_an (.right lam) hk').2
  obtain ⟨l, hl⟩ := KK_im P hσ.ne'
  have hpar : (lam - (R : ℕ)) % 2 = 0 := by
    have h := hF.2
    simp only [End.Integral, Nat.even_iff, Int.even_iff] at h
    omega
  have hκ2 : κ = R / 2 + (σ / R : ℝ) * I := by rw [hκ, kap]; push_cast; ring
  obtain ⟨ω, s, e, t₀, r, hω, hωn, hωe, hμ, hs, hs1, he, -, hr, -, hκr, -⟩ := LinearTest.exists_param (m := 0) (dn := R) hpar rfl (p := σ / R) (div_pos hσ (by exact_mod_cast hF.1))
  obtain ⟨f1, f2, f3, f4⟩ := model (lam := lam) hk
  obtain ⟨g1, g2, g3, g4⟩ := model (lam := lam) hk'
  rw [neg_sq] at g1
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have m1 : mu κ = ω * s := by rw [← hμ, mu, hκ2]
  have m2 : mu (-κ) = e * ω / s := by
    have h1 : mu κ * mu (-κ) = 1 := by rw [mu, mu, ← exp_add]; simp
    rw [m1] at h1
    rw [eq_div_iff hsC]
    refine mul_left_cancel₀ hω ?_
    linear_combination h1 - hωe
  have hne : mu κ ≠ mu (-κ) := fun h => by
    rw [m1, m2, mul_comm (e : ℂ), mul_div_assoc] at h
    have h1 := mul_left_cancel₀ hω h
    rw [eq_div_iff hsC] at h1
    have h2 : s * s = e := by exact_mod_cast h1
    refine hs1 ?_
    have h3 : (e - 1) * (e + 1) = 0 := by linear_combination he
    rcases mul_eq_zero.1 h3 with h3 | h3
    · linear_combination h2 + h3
    · nlinarith [mul_self_nonneg s]
  have Hr : LinearTest.Hp ⊆ RH := fun w hw => show 0 < w.re from zero_lt_one.trans hw
  have Q : Tl.Pr lam 1 (κ ^ 2 / 4) (mu κ) (mu (-κ)) (nk lam κ) (nk lam (-κ)) :=
    ⟨⟨f1.1.mono Hr, fun w hw => f1.2 w (Hr hw)⟩, ⟨g1.1.mono Hr, fun w hw => g1.2 w (Hr hw)⟩, fun w hw => f2 w (Hr hw), fun w hw => g2 w (Hr hw), fun w hw =>
      wronskian_ne_zero (Tl.cq_diff _ _ _).differentiableOn f1 g1 f2 g2 hne (Hr hw) (f4 w (Hr hw)) (g4 w (Hr hw))⟩
  obtain ⟨C, X, hb⟩ := Tl.at_infinity Q one_pos hω m1 m2 hs hs1 he hr (by rw [← hκr]) (by simp) f3 g3
  have ek : ∀ y t : ℝ, Fam.KK (pa (.right lam)) R θ Fam.l0 y t σ = -l * (nk lam κ (-Prod.pt y t) * conj (nk lam (-κ) (-Prod.pt y t))).im := fun y t => by
    rw [hl y trivial t]
    simp only [so, amp_gz, nk, ← hκ, div_eq_inv_mul]
    rw [LinearTest.im_mul_conj_swap]; ring
  have hre : ∀ y t : ℝ, (-Prod.pt y t).re = -y ∧ (-Prod.pt y t).im = -t := fun y t => by simp [Prod.pt]
  refine ⟨|l| * |C|, -max X 2, by positivity, fun y hy t ht => ?_⟩
  obtain ⟨r1, r2⟩ := hre y t
  have hyX : X ≤ -y := (le_max_left _ _).trans (by linarith)
  have hy2 : 2 ≤ -y := (le_max_right X 2).trans (by linarith)
  obtain ⟨b1, b2⟩ := hb (-Prod.pt y t) (by rwa [r1]) (by rwa [r2, abs_neg])
  rw [r1, neg_neg] at b1
  constructor
  · rw [ek, abs_mul, abs_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)) (abs_nonneg l)
  · have hin : -Prod.pt y t ∈ RH := by show 0 < (-Prod.pt y t).re; rw [r1]; linarith
    have hO : IsOpen RH := isOpen_lt continuous_const continuous_re
    have d0 : HasDerivAt (fun t : ℝ => -Prod.pt y t) (-I) t := by
      have h1 := (((hasDerivAt_id (t : ℂ)).mul_const I).const_add (y : ℂ)).neg.comp_ofReal
      simpa [Prod.pt] using h1
    have df := ((f1.1 _ hin).differentiableAt (hO.mem_nhds hin)).hasDerivAt.scomp t d0
    have dg := ((g1.1 _ hin).differentiableAt (hO.mem_nhds hin)).hasDerivAt.scomp t d0
    have h2 := (df.mul (HasDerivAt.star dg))
    have h3 := (imCLM.hasFDerivAt.comp_hasDerivAt t h2).const_mul (-l)
    have h4 := (Fun.kt P.good .base (y := y) trivial t σ).unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ek y t))
    have h5 : Fam.KK (pa (.right lam)) R θ (H.Dt Fam.l0) y t σ =
        l * (deriv (nk lam κ) (-Prod.pt y t) * conj (nk lam (-κ) (-Prod.pt y t)) - nk lam κ (-Prod.pt y t) * conj (deriv (nk lam (-κ)) (-Prod.pt y t))).re := by
      rw [h4]
      simp only [Function.comp_apply, smul_eq_mul, star_def, imCLM_apply, map_mul, map_neg, conj_I]
      simp only [add_im, mul_im, mul_re, sub_re, neg_re, neg_im, I_re, I_im, conj_re, conj_im]
      ring
    rw [h5, abs_mul]
    exact mul_le_mul_of_nonneg_left (b2.trans (le_abs_self C)) (abs_nonneg l)

end ZeroWaves.RightA
