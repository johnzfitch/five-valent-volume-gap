/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.1: the weights of the sectors in a good order of the outer spins (`half_grid`).
-/
import PairingMeasurements.StateHalf
import PairingMeasurements.StateOrdK

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form
open ConservedQuantity.Middle (nu)

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- The weight of a wave on the grid in one sector. -/
lemma sec_weight (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {R : ℕ} (hR0 : 0 < R) (hR : R ≤ S) (hR2 : R % 2 = S % 2) {Cg : ℝ} (hCg : 0 ≤ Cg) {H : ℤ} (hH : H ∈ sectors S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ (U : EuclideanSpace ℂ (Gs (spins S d b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d b))) (w : Matrix (Gs (spins S d b)) (Gs (spins S d b)) ℂ), IsIso (spins S d b) U →
      (∀ v, toEuclideanLin (pairCas (spins S d b) 0 4) (U v) = U (toEuclideanLin (of fun p r : Gs (spins S d b) => (xm (spins S d b) p.1 r.1 : ℂ)) v)) →
      (∀ v, toEuclideanLin (pairCas (spins S d b) 2 3) (U v) = U (toEuclideanLin w v)) → (∀ p r : Gs (spins S d b), r.1.1 = p.1.1 + 2 → w p r = (wm (spins S d b) p.1 r.1 : ℂ)) →
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ p : ℝ, |p| ≤ 1 → ∀ α β : ℂ, ‖α‖ = 1 → ‖β‖ = 1 → ∀ F : EuclideanSpace ℂ (Gs (spins S d b)),
        (∀ q : Gs (spins S d b), ‖F q - (α * wf p (nu q.1) * Middle.col S R σ (q.1.1 - q.1.2) + β * wf (-p) (nu q.1) * Middle.col S R (-σ) (q.1.1 - q.1.2))‖ ≤ Cg * (1 / nu q.1 + 1 / √(bigM d b))) →
        |‖pr (spins S d b) (yy d b H) (U F)‖ ^ 2 - (if H = R ∨ H = -(R : ℤ) then kap S R * bigL d b else 0)| ≤ C := by
  obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, -, hmod⟩ := model_par hev hH
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  obtain ⟨C₁, hC₁, h1⟩ := wave_coef S hS (1 + (d 0 + d 1 + d 2 + d 3 : ℕ)) al Cg (by positivity) hal hCg
  obtain ⟨C₂, hC₂, h2⟩ := wave_coef_kap S hS (1 + (d 0 + d 1 + d 2 + d 3 : ℕ)) al Cg (by positivity) hal hCg
  obtain ⟨K, hK0, hK⟩ := er_sum
  have hk0 : 0 ≤ kap S R := zero_le_one.trans (one_le_kap S R)
  refine ⟨C₁ ^ 2 * K + ((2 * √(kap S R) * C₂ + C₂ ^ 2) * K + kap S R + kap S R * C₀), by positivity, ?_⟩
  filter_upwards [hmod 1, eventually_ge_atTop (8 * (2 + (d 0 + d 1 + d 2 + d 3)))] with b hbm hb8 U w hU hX hW hw σ hσ p hp1 α β hα hβ F hFw
  obtain ⟨hF, hM1, hM2⟩ := fam_spins S d hb8
  obtain ⟨mo⟩ := hbm.1
  obtain ⟨hD, hn0, hn3, hn1, hn2⟩ := hbm.2 mo
  obtain ⟨P, P', hP⟩ := model_pair mo
  have hev' : Even (spins S d b 0 + spins S d b 1 + spins S d b 2 + spins S d b 3 + spins S d b 4) := by
    change Even (S + (b + d 0) + (b + d 1) + (b + d 2) + (b + d 3))
    rw [show S + (b + d 0) + (b + d 1) + (b + d 2) + (b + d 3) = (S + d 0 + d 1 + d 2 + d 3) + 2 * (2 * b) by ring]
    exact hev.add (even_two_mul _)
  have hy : ((yy d b H : ℕ) : ℝ) = spins S d b 4 + H := by
    have h4 : ((yy d b H : ℕ) : ℝ) = b + d 3 + H := by exact_mod_cast mo.hy
    rw [h4]; change _ = (((b + d 3 : ℕ) : ℝ)) + H; push_cast; ring
  generalize hDD : dat _ _ _ _ mo.F = D at *
  have hnp : (1 : ℝ) ≤ D.n := by exact_mod_cast hn0
  have hM0 : 0 < bigM d b := by linarith
  have hKn := hK (bigM d b) D.n hM0 (by linarith)
  have hN : ‖pr (spins S d b) (yy d b H) (U F)‖ ^ 2 = ∑ i ∈ range D.n, ‖co mo.e (U F) i‖ ^ 2 := by
    rw [norm_co hP.frame (pr_mem (y := (yy d b H : ℕ)) (hU.mem F))]
    exact sum_congr rfl fun i hi => by rw [co_pr hP.frame _ (mem_range.1 hi)]
  rw [hN]
  have hlog : |Real.log D.n - bigL d b| ≤ C₀ := by rw [abs_sub_comm]; exact hn3.trans (div_le_self hC₀ hnp)
  have hR0' : (0 : ℝ) < R := by exact_mod_cast hR0
  -- a sector of the wave
  have hin : ∀ q : ℝ, (∃ c : ℂ, ‖c‖ = √(kap S R) ∧ ∀ i < D.n, ‖co mo.e (U F) i - c * wf q (1 + i)‖ ≤ C₂ * er (bigM d b) i) →
      |∑ i ∈ range D.n, ‖co mo.e (U F) i‖ ^ 2 - kap S R * bigL d b| ≤ C₁ ^ 2 * K + ((2 * √(kap S R) * C₂ + C₂ ^ 2) * K + kap S R + kap S R * C₀) := fun q ⟨c, hc, hz⟩ => by
    have h3 := wave_weight hKn hC₂ hn0 hz
    rw [hc, Real.sq_sqrt hk0] at h3
    have h4 := mul_le_mul_of_nonneg_left hlog hk0
    rw [← abs_of_nonneg hk0, ← abs_mul, abs_of_nonneg hk0, mul_sub] at h4
    have h5 : 0 ≤ C₁ ^ 2 * K := by positivity
    have h6 := (abs_sub_le _ _ _).trans (add_le_add h3 h4)
    linarith
  by_cases hy1 : ((yy d b H : ℕ) : ℝ) = spins S d b 4 - σ * R
  · have hHR : H = R ∨ H = -(R : ℤ) := by
      have h3 : (H : ℝ) = -σ * R := by linarith
      rcases hσ with rfl | rfl
      · right; exact_mod_cast (show (H : ℝ) = -(R : ℝ) by linarith)
      · left; exact_mod_cast (show (H : ℝ) = (R : ℝ) by linarith)
    rw [ite_eq_left hHR]
    exact hin p (h2 _ _ hF hev' U w hU hX hW hw R hR0 hR hR2 σ hσ p hp1 α β hα hβ F hFw _ D mo.e hD.al hP.frame hP.pres hy1)
  by_cases hy2 : ((yy d b H : ℕ) : ℝ) = spins S d b 4 + σ * R
  · have hHR : H = R ∨ H = -(R : ℤ) := by
      have h3 : (H : ℝ) = σ * R := by linarith
      rcases hσ with rfl | rfl
      · left; exact_mod_cast (show (H : ℝ) = (R : ℝ) by linarith)
      · right; exact_mod_cast (show (H : ℝ) = -(R : ℝ) by linarith)
    rw [ite_eq_left hHR]
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    refine hin (-p) (h2 _ _ hF hev' U w hU hX hW hw R hR0 hR hR2 (-σ) hσ' (-p) (by rw [abs_neg]; exact hp1) β α hβ hα F (fun q => ?_) _ D mo.e hD.al hP.frame hP.pres (by rw [hy2]; ring))
    rw [neg_neg, neg_neg, add_comm (β * _ * _)]; exact hFw q
  · have hHR : ¬(H = R ∨ H = -(R : ℤ)) := by
      rintro (h3 | h3)
      · have h4 : (H : ℝ) = R := by exact_mod_cast h3
        rcases hσ with rfl | rfl
        · exact hy2 (by linarith)
        · exact hy1 (by linarith)
      · have h4 : (H : ℝ) = -(R : ℝ) := by exact_mod_cast h3
        rcases hσ with rfl | rfl
        · exact hy1 (by linarith)
        · exact hy2 (by linarith)
    rw [ite_eq_right hHR, sub_zero, abs_of_nonneg (sum_nonneg fun i _ => by positivity)]
    have h6 := (h1 _ _ hF hev' U w hU hX hW hw R hR0 hR hR2 σ hσ p hp1 α β hα hβ F hFw _ D mo.e hD.al hP.frame hP.pres).2 hy1 hy2
    have h7 : ∑ i ∈ range D.n, ‖co mo.e (U F) i‖ ^ 2 ≤ C₁ ^ 2 * K := by
      refine le_trans (sum_le_sum fun i hi => ?_) ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hKn (sq_nonneg _)))
      refine (pow_le_pow_left₀ (norm_nonneg _) (h6 i (mem_range.1 hi)) 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg (er_nonneg _ _) (by positivity))) (sq_nonneg _)
    have h8 : 0 ≤ (2 * √(kap S R) * C₂ + C₂ ^ 2) * K + kap S R + kap S R * C₀ := by positivity
    linarith

/-- **The weights of the sectors in a good order.** -/
theorem half_grid (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {i R : ℕ} {ϑ : ℝ} (hR0 : 0 < R) (hR : R ≤ S) (hR2 : R % 2 = S % 2) (hw : WaveRec S d i R ϑ) : Half S d i R := by
  obtain ⟨Cg, A, hCg, hA, hg⟩ := hw
  have key := fun (H : ℤ) (hH : H ∈ sectors S) => sec_weight hS hev hR0 hR hR2 hCg hH
  choose! C hC hb using key
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  refine ⟨(2 * #(sectors S) + 2) * (288 + ∑ H ∈ sectors S, C H), ?_⟩
  filter_upwards [hg, (eventually_all_finset _).2 hb, hL.eventually_ge_atTop 1, rest_small d Cg, eventually_ge_atTop S] with b hg hb hL1 hrest hbS ψ hψ
  obtain ⟨U, w, hU, hX, hW, hw⟩ := exists_iso (spins S d b) hS
  obtain ⟨σ, p, α, β, g, F, hσ, hp1, -, hα, hβ, hgn, hFw, hψF⟩ := hg ψ hψ U hU
  have hψ1 : ‖ψ‖ = 1 := by rcases hψ with h | h <;> exact h.2.1
  have hψi : ψ ∈ invariantSpace (spins S d b) := by rcases hψ with h | h <;> exact h.1
  have hLp : 0 < bigL d b := by linarith
  have hsC : 0 ≤ ∑ H ∈ sectors S, C H := sum_nonneg hC
  have hRS : (R : ℤ) ∈ sectors S := mem_image.2 ⟨(S + R) / 2, mem_range.2 (by omega), by push_cast; omega⟩
  have hRS' : -(R : ℤ) ∈ sectors S := mem_image.2 ⟨(S - R) / 2, mem_range.2 (by omega), by omega⟩
  have hδ : ‖ψ - g • U F‖ ≤ 16 / bigL d b := by
    refine (le_of_sq_le_sq (hψF.trans hrest) (by positivity)).trans ?_
    have h1 : 1 / √(bigL d b) ≤ 1 := by rw [div_le_one (Real.sqrt_pos.2 hLp), Real.one_le_sqrt]; exact hL1
    have h2 : Real.exp (-(bigL d b) * (1 / 16)) ≤ 16 / bigL d b := by
      have h3 := Real.add_one_le_exp (bigL d b * (1 / 16))
      rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      linarith
    calc _ ≤ 1 * Real.exp (-(bigL d b) * (1 / 16)) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ _ := by rw [one_mul]; exact h2
  have hg2 : ‖g‖ ^ 2 ≤ 1 / bigL d b := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hgn 2).trans (le_of_eq ?_)
    rw [div_pow, one_pow, Real.sq_sqrt hLp.le]
  have hall : ∀ H ∈ sectors S, |‖pr (spins S d b) (yy d b H) ψ‖ ^ 2 - (if H = (R : ℤ) ∨ H = -(R : ℤ) then ‖g‖ ^ 2 * (kap S R * bigL d b) else 0)| ≤ (288 + ∑ H ∈ sectors S, C H) / bigL d b := fun H hH => by
    have h1 := hb H hH U w hU hX hW hw σ hσ p hp1 α β hα hβ F hFw
    have h2 : |‖pr (spins S d b) (yy d b H) ψ‖ ^ 2 - ‖g‖ ^ 2 * ‖pr (spins S d b) (yy d b H) (U F)‖ ^ 2| ≤ 288 / bigL d b := by
      have e1 : pr (spins S d b) (yy d b H) (ψ - g • U F) = pr (spins S d b) (yy d b H) ψ - g • pr (spins S d b) (yy d b H) (U F) := by unfold pr op; rw [map_sub, map_smul]
      have h3 := (norm_pr (spins S d b) (yy d b H) (ψ - g • U F)).trans hδ
      have h4 := norm_pr (spins S d b) (yy d b H) ψ
      rw [hψ1] at h4
      rw [e1] at h3
      rw [← mul_pow, ← norm_smul]
      have h5 := (abs_norm_sub_norm_le _ _).trans h3
      have h6 : 16 / bigL d b ≤ 16 := div_le_self (by norm_num) hL1
      have h7 := norm_nonneg (pr (spins S d b) (yy d b H) ψ)
      have h8 := norm_nonneg (g • pr (spins S d b) (yy d b H) (U F))
      generalize ‖pr (spins S d b) (yy d b H) ψ‖ = x at *
      generalize ‖g • pr (spins S d b) (yy d b H) (U F)‖ = y at *
      rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul, abs_of_nonneg (add_nonneg h7 h8), show 288 / bigL d b = 16 / bigL d b * 18 by ring]
      exact mul_le_mul h5 (by linarith [(abs_le.1 h5).1]) (by positivity) (by positivity)
    have h3 : |‖g‖ ^ 2 * ‖pr (spins S d b) (yy d b H) (U F)‖ ^ 2 - (if H = (R : ℤ) ∨ H = -(R : ℤ) then ‖g‖ ^ 2 * (kap S R * bigL d b) else 0)| ≤ (∑ H ∈ sectors S, C H) / bigL d b := by
      rw [show (if H = (R : ℤ) ∨ H = -(R : ℤ) then ‖g‖ ^ 2 * (kap S R * bigL d b) else 0) = ‖g‖ ^ 2 * (if H = (R : ℤ) ∨ H = -(R : ℤ) then kap S R * bigL d b else 0) by rw [mul_ite, mul_zero],
        ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg ‖g‖), div_eq_mul_one_div, mul_comm]
      exact mul_le_mul (h1.trans (single_le_sum hC hH)) hg2 (sq_nonneg _) hsC
    rw [add_div]
    exact (abs_sub_le _ _ _).trans (add_le_add h2 h3)
  have hfin := halves (s := sectors S) (R := R) (by omega) hRS hRS' (f := fun H => ‖pr (spins S d b) (yy d b H) ψ‖ ^ 2) ((pr_total d hbS hψi).trans (by rw [hψ1, one_pow])) (by positivity) hall rfl
  rw [sector_pr d hbS hRS, sector_pr d hbS hRS', mul_div_assoc]
  refine ⟨hfin.1, hfin.2.1, (sum_congr rfl fun H hH => ?_).le.trans hfin.2.2⟩
  rw [sector_pr d hbS (mem_filter.1 hH).1]

end PairingMeasurements.StateSite
