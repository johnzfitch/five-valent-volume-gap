/-
Theorem 8.1, right end, part 12: the estimate of the distance of `J h - β κ G₀` from the zero modes.
-/
import WaveTransform.RemainRight

namespace WaveTransform.RRight

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right RComp RKer RLim RProf RMaj RSrc ZeroWaves.Fun
open scoped ContDiff

variable {σ : ℤ} {k : ℕ}

/-- The constant in `Λ = o e^(-dY) κ`. -/
noncomputable def ome (σ : ℝ) (k : ℕ) : ℝ := (if k = 0 then 1 / 4 else -(σ * k / 2)) / (2 ^ dd k * √Real.pi)

theorem Lam_kap (σ : ℝ) (k : ℕ) {h : X} {η : ℝ → ℝ} {c e : ℝ} (P : Prof h η c e) (Y s : ℝ) : Lam σ k (JJ η Y) (Y + e) s = ome σ k * Real.exp (-(dd k * Y)) * kap (dd k) Y h s := by
  rw [P.kap_eq, Lam, ← intervalIntegral.integral_const_mul]
  have h1 := intervalIntegral.integral_comp_sub_right (fun x => ome σ k * Real.exp (-(dd k * Y)) * (Real.exp (-(dd k * x)) * η x)) Y (a := s) (b := Y + e)
  rw [show Y + e - Y = e by ring] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have e1 : uu r ^ dd k = Real.exp (-(dd k * Y)) * Real.exp (-(dd k * (r - Y))) / 2 ^ dd k := by
    rw [uu, div_pow, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring
  have e2 : qc σ k r = (if k = 0 then 1 / 4 else -(σ * k / 2)) * uu r ^ dd k := by simp only [qc, dd]; split_ifs <;> ring
  rw [e2, e1, ome, JJ]; ring

/-- The value of `A` at the right end. -/
noncomputable def Ar (σ : ℝ) (k : ℕ) : ℝ := if k = 0 then -1 / 16 else -(σ * k / 2)

theorem cancel (σ : ℝ) (k : ℕ) {s : ℝ} (hs : s ^ 2 = 1) (t : ℝ) : ome σ k * Prf k (-Real.cos t) + bet (Ar σ k) s (dd k) * (s * cst * Real.cos (dd k * t)) = 0 := by
  have hc : cst ≠ 0 := by rw [cst]; positivity
  have hp : √Real.pi ≠ 0 := by positivity
  have e : bet (Ar σ k) s (dd k) * (s * cst * Real.cos (dd k * t)) = Ar σ k / (2 * dd k * √Real.pi) * Real.cos (dd k * t) := by
    have hd : (dd k : ℝ) ≠ 0 := by rw [dd]; split_ifs <;> norm_num
    have : bet (Ar σ k) s (dd k) * (s * cst * Real.cos (dd k * t)) = s ^ 2 * (Ar σ k / (2 * dd k * √Real.pi) * Real.cos (dd k * t)) := by rw [bet]; field_simp
    rw [this, hs, one_mul]
  rw [e, Prf_cos, ome, Ar]
  by_cases hk : k = 0
  · simp only [hk, dd, ite_true]; push_cast; field_simp; ring
  · simp only [hk, dd, ite_false]; push_cast; field_simp; ring

set_option maxHeartbeats 1000000 in
theorem edge (hσ : σ ^ 2 = 1) (k : ℕ) {G₀ : ℝ × ℝ → ℝ} (hm₀ : AEStronglyMeasurable G₀ μc) (lo : MemLp (fun p : ℝ × ℝ => (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) p.1 * G₀ p) 2 μc)
    (wk : ∀ F, IsRightCore (Even (2 * (σ * k))) F → ∫ p, G₀ p * endOp (rightV (2 * (σ * k))) F p ∂μc = 0) : REnd.Edge (.right (2 * (σ * k))) (dd k) (Ar σ k) G₀ := by
  intro s D hs ⟨C₀, hC₀, has⟩ _
  obtain ⟨G, z, C, hC, h1, h2, h3, h4⟩ := cmp (abs_sig hσ) k
  choose gz cz mz ez using h1
  have hd1 : 0 < dd k := by rw [dd]; split_ifs <;> norm_num
  have hdr : (0 : ℝ) < dd k := by exact_mod_cast hd1
  set β := bet (Ar σ k) s (dd k)
  set oo := ome σ k
  have cz' : ∀ n, Continuous (z n) := fun n => by rw [ez]; exact continuous_ZZ (cz n)
  have mz' : MemLp (z 0) 2 μc := by rw [ez]; exact mz 0
  have ulim : Tendsto (fun n : ℕ => uu (1 + n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).div_const 2
    simpa [uu, Function.comp_def] using h2
  have lim : ∀ p, Tendsto (fun n => z n p) atTop (𝓝 (G p)) := fun p => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun n : ℕ => C * uu (1 + n) * om 1 p.1) ?_ (by simpa using (ulim.const_mul C).mul_const (om 1 p.1)))
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (p.1 - 1)
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    exact h2 n p (by linarith)
  have mG : AEStronglyMeasurable G μc := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (cz' n).aestronglyMeasurable) (ae_of_all _ lim)
  have hu1 : uu 1 ≤ 1 := by rw [uu]; linarith [Real.exp_le_one_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)]
  let Δ : ℝ × ℝ → ℝ := fun p => oo * G p + β * G₀ p
  have ew : ∀ s, Real.exp (-(s / 2)) ≤ 2 * w s := fun s => by
    refine le_of_sq_le_sq ?_ (by have := w_pos s; positivity)
    have : Real.exp (-(s / 2)) ^ 2 = Real.exp (-s) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, mul_pow, w_sq, uu]; linarith [Real.exp_pos (-s)]
  set C' := |oo| * C + |β| * C₀
  have hC' : 0 ≤ C' := by positivity
  -- the bound of the difference at infinity
  have hi : ∀ p : ℝ × ℝ, 1 ≤ p.1 → |Δ p| ≤ C' * Real.exp (-(3 / 4 * p.1)) := fun p hp => by
    have a1 := h3 p hp
    have a2 := has p hp
    have a3 : uu p.1 ≤ Real.exp (-(3 / 4 * p.1)) := by
      rw [uu]; have : Real.exp (-p.1) ≤ Real.exp (-(3 / 4 * p.1)) := Real.exp_le_exp.2 (by linarith)
      linarith [Real.exp_pos (-p.1)]
    have e : Δ p = oo * (G p - Prf k (-Real.cos p.2)) + β * (G₀ p - s * cst * Real.cos (dd k * p.2)) := by linear_combination cancel (σ : ℝ) k hs p.2
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ |oo| * (C * Real.exp (-(3 / 4 * p.1))) + |β| * (C₀ * Real.exp (-(3 / 4 * p.1))) := by gcongr; exact a1.trans (by gcongr)
      _ = _ := by ring
  have low : ∀ p : ℝ × ℝ, p.1 ≤ 1 → |G p| ≤ |z 0 p| + C * mm p.1 := fun p hp => by
    have := h2 0 p (by simpa using hp)
    rw [om_low hp, Nat.cast_zero, add_zero] at this
    have hxp := inv_pos.2 (xx_pos p.1)
    have b1 := abs_sub_abs_le_abs_sub (G p) (z 0 p)
    rw [abs_sub_comm] at b1
    have b2 : C * uu 1 * (xx p.1)⁻¹ ≤ C * mm p.1 := by rw [mm, ite_eq_left hp]; gcongr; exact mul_le_of_le_one_right hC hu1
    linarith
  have mΔ : MemLp Δ 2 μc := by
    have hM : MemLp (fun p : ℝ × ℝ => (|oo| * C + 2 * C') * mm p.1 + |oo| * |z 0 p| + |β| * |(Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) p.1 * G₀ p|) 2 μc :=
      ((mm_cyl.const_mul _).add (mz'.norm.const_mul _)).add (lo.norm.const_mul _)
    refine hM.mono ((mG.const_mul oo).add (hm₀.const_mul β)) (ae_of_all _ fun p => ?_)
    have hmp := mm_pos p.1
    refine le_trans ?_ (le_abs_self _)
    rw [Real.norm_eq_abs]
    by_cases hp : p.1 ≤ 1
    · rw [indicator_of_mem (show p.1 ∈ Iic (1 : ℝ) from hp), one_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul_of_nonneg_left (low p hp) (abs_nonneg oo)
      have : 0 ≤ 2 * C' * mm p.1 := by positivity
      linarith
    · have a1 := hi p (not_le.1 hp).le
      have a2 : Real.exp (-(3 / 4 * p.1)) ≤ 2 * mm p.1 := by
        rw [mm, ite_eq_right hp]; exact (Real.exp_le_exp.2 (by linarith [not_le.1 hp])).trans (ew _)
      have a3 : C' * Real.exp (-(3 / 4 * p.1)) ≤ 2 * C' * mm p.1 := by calc _ ≤ C' * (2 * mm p.1) := by gcongr
                                                                          _ = _ := by ring
      have : 0 ≤ |oo| * C * mm p.1 + |oo| * |z 0 p| + |β| * |(Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) p.1 * G₀ p| := by positivity
      linarith
  -- the difference is a zero mode
  have zΔ : mΔ.toLp Δ ∈ zeroModes (rightGraph (2 * (σ * k))) := by
    refine mem_zeroModes fun F hF => ?_
    have mH := memLp_endOp (2 * (σ * k)) hF
    set H := endOp (rightV (2 * (σ * k))) F
    obtain ⟨S, hS⟩ := hF.2.1
    set K := 1 + (w S)⁻¹
    have hwS := w_pos S
    have hK : 1 ≤ K := le_add_of_nonneg_right (inv_pos.2 hwS).le
    have hin : ∀ᵐ p ∂μc, p ∈ cyl univ := ae_restrict_mem measurableSet_cyl
    have hz : ∀ p ∈ cyl univ, S < p.1 → H p = 0 := fun p hp h => endOp_zero _ hS hp (h.trans_le (le_abs_self _))
    have hom : ∀ p ∈ cyl univ, om 1 p.1 * |H p| ≤ K * mm p.1 * |H p| := fun p hp => by
      by_cases h : p.1 ≤ S
      · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hmp := mm_pos p.1
        by_cases h1 : p.1 ≤ 1
        · rw [om_low h1, mm, ite_eq_left h1]; exact le_mul_of_one_le_left (inv_pos.2 (xx_pos _)).le hK
        · rw [om_high (not_le.1 h1), mm, ite_eq_right h1]
          have : 1 ≤ (w S)⁻¹ * w p.1 := by rw [← div_eq_inv_mul, one_le_div hwS]; exact w_anti h
          rw [add_mul]; linarith [w_pos p.1]
      · rw [hz p hp (not_le.1 h), abs_zero, mul_zero, mul_zero]
    have bG : ∀ p : ℝ × ℝ, |G p| ≤ |z 0 p| + (1 + 2 * C) * om 1 p.1 := fun p => by
      have hop := om_pos 1 p.1
      by_cases hp : p.1 ≤ 1
      · have := low p hp
        rw [mm, ite_eq_left hp, ← om_low hp] at this
        have : 0 ≤ (1 + C) * om 1 p.1 := by positivity
        linarith
      · have hp1 := (not_le.1 hp).le
        have b1 := h3 p hp1
        have b2 : |Prf k (-Real.cos p.2)| ≤ 1 := by
          rw [Prf_cos, abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (by split_ifs <;> norm_num)
        have b3 := abs_sub_abs_le_abs_sub (G p) (Prf k (-Real.cos p.2))
        have b4 : C * uu p.1 ≤ C := mul_le_of_le_one_right hC ((uanti hp1).trans hu1)
        rw [om_high (not_le.1 hp)]
        linarith [abs_nonneg (z 0 p)]
    let Do : ℝ × ℝ → ℝ := fun p => (|z 0 p| + (1 + 3 * C) * K * mm p.1) * |H p|
    have iD : Integrable Do μc := (mz'.norm.add (mm_cyl.const_mul ((1 + 3 * C) * K))).integrable_mul mH.norm
    have dG : ∀ p ∈ cyl univ, |G p * H p| ≤ Do p := fun p hp => by
      rw [abs_mul]
      have b1 := mul_le_mul_of_nonneg_right (bG p) (abs_nonneg (H p))
      have b2 := hom p hp
      have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 1 + 2 * C)
      have b4 : 0 ≤ C * (K * mm p.1 * |H p|) := by have := mm_pos p.1; positivity
      simp only [Do]; nlinarith
    have iG : Integrable (fun p => G p * H p) μc := iD.mono' (mG.mul mH.aestronglyMeasurable) (by filter_upwards [hin] with p hp using dG p hp)
    have wG : ∫ p, G p * H p ∂μc = 0 := by
      have t1 : Tendsto (fun n => ∫ p, z n p * H p ∂μc) atTop (𝓝 (∫ p, G p * H p ∂μc)) := by
        refine tendsto_integral_filter_of_dominated_convergence Do (Eventually.of_forall fun n => (cz' n).aestronglyMeasurable.mul mH.aestronglyMeasurable) ?_ iD (ae_of_all _ fun p => (lim p).mul_const _)
        obtain ⟨n₀, hn₀⟩ := exists_nat_ge (S - 1)
        filter_upwards [eventually_ge_atTop n₀] with n hn
        have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
        filter_upwards [hin] with p hp
        by_cases h : p.1 ≤ S
        · have b1 := h2 n p (by linarith)
          have hop := om_pos 1 p.1
          have b2 : C * uu (1 + n) * om 1 p.1 ≤ C * om 1 p.1 := by
            gcongr; exact mul_le_of_le_one_right hC ((uanti (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans hu1)
          have b3 := abs_sub_abs_le_abs_sub (z n p) (G p)
          have b4 : |z n p| ≤ |z 0 p| + (1 + 3 * C) * om 1 p.1 := by linarith [bG p]
          have b5 := mul_le_mul_of_nonneg_right b4 (abs_nonneg (H p))
          have b6 := mul_le_mul_of_nonneg_left (hom p hp) (by positivity : 0 ≤ 1 + 3 * C)
          rw [Real.norm_eq_abs, abs_mul]
          simp only [Do]; nlinarith
        · rw [hz p hp (not_le.1 h), mul_zero, norm_zero]
          have := mm_pos p.1
          simp only [Do]; positivity
      have t2 : ∀ n, ∫ p, z n p * H p ∂μc = 0 := fun n => by
        have := zeroMode_orth (ZZ_mem hσ (cz n) (mz n)) hF
        rw [← this]
        refine integral_congr_ae ?_
        filter_upwards [(mz n).coeFn_toLp] with p hp
        rw [hp, ez]
      simp only [t2] at t1
      exact tendsto_nhds_unique t1 tendsto_const_nhds
    have iΔ : Integrable (fun p => Δ p * H p) μc := mΔ.integrable_mul mH
    have iG₀ : Integrable (fun p => β * (G₀ p * H p)) μc := (iΔ.sub (iG.const_mul oo)).congr (ae_of_all _ fun p => by simp only [Pi.sub_apply, Δ]; ring)
    have e1 : ∫ p, mΔ.toLp Δ p * H p ∂μc = ∫ p, (oo * (G p * H p) + β * (G₀ p * H p)) ∂μc := by
      refine integral_congr_ae ?_
      filter_upwards [mΔ.coeFn_toLp] with p hp
      rw [hp]; simp only [Δ]; ring
    rw [e1, integral_add (iG.const_mul oo) iG₀, integral_const_mul, integral_const_mul, wG, wk F hF]; ring
  -- the estimate
  refine ⟨(C + 4 * C' * ‖ev hdr‖) * ‖mm_cyl.toLp _‖, 1, by positivity, fun {h η c e} P Y hY (J W ρ : Cyl univ) hJ hW _ _ => ?_⟩
  change Metric.infDist (J - (β * Real.exp (-(dd k * Y))) • W : Cyl univ) (zeroModes (rightGraph (2 * (σ * k))) : Set (Cyl univ)) ≤ _
  replace hJ : J =ᵐ[μc] fun p => η (p.1 - Y) / √Real.pi := hJ
  replace hW : W =ᵐ[μc] fun p => kap (dd k) Y h p.1 * G₀ p := hW
  obtain ⟨g, g1, g2, g3, -⟩ := h4 P Y hY
  set κ := kap (dd k) Y h
  set Ex := Real.exp (-(((dd k : ℝ) + 1 / 4) * Y))
  have hκ : ∀ y, |κ y| ≤ ‖ev hdr‖ * ‖h‖ := fun y => by
    refine (kap_le hdr Y h y).trans ?_
    have h1 := (le_abs_self _).trans (cs (exp_memLp hdr) (Lp.memLp h).norm)
    have hn : ‖(Lp.memLp h).norm.toLp _‖ = ‖h‖ := by rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable h), Lp.norm_def]
    rw [hn] at h1
    refine le_trans (le_of_eq (integral_congr_ae (ae_of_all _ fun x => ?_))) h1
    simp only [abs_mul, Real.abs_exp, Real.norm_eq_abs]
  have hzm := Submodule.sub_mem _ (ZZ_mem hσ g1 g2) (Submodule.smul_mem _ (Real.exp (-(dd k * Y)) * κ Y) zΔ)
  refine (Metric.infDist_le_dist_of_mem hzm).trans ?_
  rw [dist_eq_norm]
  refine (norm_maj mm_cyl (A := (C + 4 * C' * ‖ev hdr‖) * Ex * ‖h‖) ?_ (by positivity)).trans (le_of_eq (by ring))
  filter_upwards [Lp.coeFn_sub (J - (β * Real.exp (-(dd k * Y))) • W) (g2.toLp _ - (Real.exp (-(dd k * Y)) * κ Y) • mΔ.toLp Δ), Lp.coeFn_sub J ((β * Real.exp (-(dd k * Y))) • W),
    Lp.coeFn_smul (β * Real.exp (-(dd k * Y))) W, Lp.coeFn_sub (g2.toLp _) ((Real.exp (-(dd k * Y)) * κ Y) • mΔ.toLp Δ), Lp.coeFn_smul (Real.exp (-(dd k * Y)) * κ Y) (mΔ.toLp Δ), hJ, hW, g2.coeFn_toLp, mΔ.coeFn_toLp]
    with p a1 a2 a3 a4 a5 a6 a7 a8 a9
  rw [a1, Pi.sub_apply, a2, Pi.sub_apply, a3, Pi.smul_apply, a4, Pi.sub_apply, a5, Pi.smul_apply, a6, a7, a8, a9, smul_eq_mul, smul_eq_mul]
  have hmp := mm_pos p.1
  have hL := Lam_kap (σ : ℝ) k P Y p.1
  have e1 : η (p.1 - Y) / √Real.pi - β * Real.exp (-(dd k * Y)) * (κ p.1 * G₀ p) - (ZZ σ k g 0 p - Real.exp (-(dd k * Y)) * κ Y * Δ p) =
      (JJ η Y p.1 + Lam σ k (JJ η Y) (Y + e) p.1 * G p - ZZ σ k g 0 p) + Real.exp (-(dd k * Y)) * (κ Y - κ p.1) * Δ p := by
    rw [hL, JJ]; simp only [Δ]; ring
  change |η (p.1 - Y) / √Real.pi - β * Real.exp (-(dd k * Y)) * (κ p.1 * G₀ p) - (ZZ σ k g 0 p - Real.exp (-(dd k * Y)) * κ Y * Δ p)| ≤ _
  rw [e1]
  have b1 : |JJ η Y p.1 + Lam σ k (JJ η Y) (Y + e) p.1 * G p - ZZ σ k g 0 p| ≤ C * Ex * ‖h‖ * mm p.1 := (g3 p).trans (by
    have : Real.exp (-(((dd k : ℝ) + 1 / 2) * Y)) ≤ Ex := Real.exp_le_exp.2 (by linarith)
    gcongr)
  have b2 : |Real.exp (-(dd k * Y)) * (κ Y - κ p.1) * Δ p| ≤ 4 * C' * ‖ev hdr‖ * Ex * ‖h‖ * mm p.1 := by
    by_cases hp : p.1 ≤ Y
    · have : κ Y = κ p.1 := by simp only [κ]; rw [P.kap_near Y (y := Y) (by linarith [P.pos]), P.kap_near Y (y := p.1) (by linarith [P.pos])]
      rw [this, sub_self, mul_zero, zero_mul, abs_zero]; positivity
    · have hp1 := not_le.1 hp
      have hp2 : ¬p.1 ≤ 1 := by linarith
      have c1 := hi p (by linarith)
      have c2 : |κ Y - κ p.1| ≤ 2 * (‖ev hdr‖ * ‖h‖) := (abs_sub _ _).trans (by linarith [hκ Y, hκ p.1])
      have c3 : Real.exp (-(3 / 4 * p.1)) ≤ Real.exp (-(Y / 4)) * (2 * mm p.1) := by
        rw [mm, ite_eq_right hp2]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (ew p.1) (Real.exp_pos _).le)
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have c4 : Real.exp (-(dd k * Y)) * Real.exp (-(Y / 4)) = Ex := by rw [← Real.exp_add]; congr 1; ring
      rw [abs_mul, abs_mul, Real.abs_exp]
      calc _ ≤ Real.exp (-(dd k * Y)) * (2 * (‖ev hdr‖ * ‖h‖)) * (C' * (Real.exp (-(Y / 4)) * (2 * mm p.1))) := by
            gcongr; exact c1.trans (by gcongr)
        _ = 4 * C' * ‖ev hdr‖ * (Real.exp (-(dd k * Y)) * Real.exp (-(Y / 4))) * ‖h‖ * mm p.1 := by ring
        _ = _ := by rw [c4]
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq (by ring)))

end WaveTransform.RRight
