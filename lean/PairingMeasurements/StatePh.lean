/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.2: the waves in the two sectors of the record with the limit of their phase, `2 |t| L → ϑ`. The statement is `NearState` with this
addition (`NearPh`); the start in a good order is `start_ph`.
-/
import PairingMeasurements.StateRecB
import PairingMeasurements.StateStartB

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip
open ConservedQuantity.Middle (nu)
open PairingMeasurements.Wave (ew)

/-- The phase in the two sectors of the record. -/
def Ph (d : Fin 4 → ℕ) (b : ℕ) (H : ℤ) (R : ℕ) (ϑ A t : ℝ) : Prop := (H = R ∨ H = -(R : ℤ)) → |2 * |t| * bigL d b - ϑ| ≤ A / bigL d b

/-- `NearState` with the phase. -/
def NearPh (S : ℕ) (d : Fin 4 → ℕ) (i R : ℕ) (ϑ : ℝ) : Prop := ∃ θ C A : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 ≤ C ∧ 0 ≤ A ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ H ∈ sectors S, ∀ m : Model S d b H, ∃ (t : ℝ) (c : ℂ),
  |t| * bigL d b ≤ A ∧ Ph d b H R ϑ A t ∧ Near (spins S d b) 1 2 (dat _ _ _ _ m.F) m.e θ (scl b) (C / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ)

/-- Finitely many sectors. -/
lemma ph_of_sec {S : ℕ} {d : Fin 4 → ℕ} {i R : ℕ} {ϑ θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 4) (h : ∀ H ∈ sectors S, ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ m : Model S d b H, ∃ (t : ℝ) (c : ℂ),
    |t| * bigL d b ≤ A ∧ Ph d b H R ϑ A t ∧ Near (spins S d b) 1 2 (dat _ _ _ _ m.F) m.e θ (bigL d b) (C / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ)) : NearPh S d i R ϑ := by
  choose! C A hC hA h using h
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  refine ⟨θ, ∑ H ∈ sectors S, C H, ∑ H ∈ sectors S, A H, hθ, hθ1, sum_nonneg hC, sum_nonneg hA, ?_⟩
  filter_upwards [(eventually_all_finset _).2 h, hL.eventually_ge_atTop 1] with b hb hL1 ψ hψ H hH m
  obtain ⟨t, c, h1, hp, h2⟩ := hb H hH ψ hψ m
  exact ⟨t, c, h1.trans (single_le_sum hA hH), fun k => (hp k).trans (div_le_div_of_nonneg_right (single_le_sum hA hH) (by linarith)),
    near_scale (near_mono h2 (div_le_div_of_nonneg_right (single_le_sum hC hH) (Real.sqrt_nonneg _))) hθ.le (scl_le d b) (div_nonneg (sum_nonneg hC) (Real.sqrt_nonneg _))⟩

/-- **The start**, with the phase. -/
theorem start_ph {S : ℕ} {d : Fin 4 → ℕ} (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {i R : ℕ} {ϑ : ℝ} (hR0 : 0 < R) (hR : R ≤ S) (hR2 : R % 2 = S % 2) (hw : WaveRec S d i R ϑ) : NearPh S d i R ϑ := by
  obtain ⟨Cg, A, hCg, hA, hg⟩ := hw
  refine ph_of_sec (θ := 1 / 4) (by norm_num) le_rfl fun H hH => ?_
  obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, -, hmod⟩ := model_par hev hH
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  obtain ⟨C₁, hC₁, h1⟩ := wave_coef S hS (1 + (d 0 + d 1 + d 2 + d 3 : ℕ)) al Cg (by positivity) hal hCg
  obtain ⟨c₂, C₂, n₂, hc₂, hC₂, h2⟩ := ew_near al be Δ 1 hbe zero_le_one
  obtain ⟨C₃, hC₃, h3⟩ := band_coef al 4 hal (by norm_num)
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = 2 * C₁ + C₁ / c₂ * (2 * C₂) + 1 := ⟨_, rfl⟩
  have hC50 : 1 ≤ C₅ := by rw [hC₅]; exact le_add_of_nonneg_left (by positivity)
  refine ⟨C₁ / c₂ + C₃ * C₅, A, by positivity, hA, ?_⟩
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  filter_upwards [hg, hmod (max n₂ 1), eventually_ge_atTop (8 * (2 + (d 0 + d 1 + d 2 + d 3))), hL.eventually_ge_atTop 1, rest_small d Cg] with b hb hbm hb8 hL1 hrest ψ hψ mo
  obtain ⟨hF, hM1, hM2⟩ := fam_spins S d hb8
  obtain ⟨hD, hn0, -, hn1, hn2⟩ := hbm.2 mo
  obtain ⟨P, P', hP⟩ := model_pair mo
  obtain ⟨U, w, hU, hX, hW, hw⟩ := exists_iso (spins S d b) hS
  obtain ⟨σ, p, α, β, g, F, hσ, hp1, ⟨hpL, hpT⟩, hα, hβ, hgn, hFw, hψF⟩ := hb ψ hψ U hU
  have hev' : Even (spins S d b 0 + spins S d b 1 + spins S d b 2 + spins S d b 3 + spins S d b 4) := by
    change Even (S + (b + d 0) + (b + d 1) + (b + d 2) + (b + d 3))
    rw [show S + (b + d 0) + (b + d 1) + (b + d 2) + (b + d 3) = (S + d 0 + d 1 + d 2 + d 3) + 2 * (2 * b) by ring]
    exact hev.add (even_two_mul _)
  have hy : ((yy d b H : ℕ) : ℝ) = spins S d b 4 + H := by
    have h4 : ((yy d b H : ℕ) : ℝ) = b + d 3 + H := by exact_mod_cast mo.hy
    rw [h4]; change _ = (((b + d 3 : ℕ) : ℝ)) + H; push_cast; ring
  generalize hDD : dat _ _ _ _ mo.F = D at *
  have hnp : (1 : ℝ) ≤ D.n := by exact_mod_cast (le_max_right _ _).trans hn0
  have hn00 : (0 : ℝ) < D.n := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hM0 : 0 < bigM d b := by linarith
  have hsL : 0 < √(bigL d b) := Real.sqrt_pos.2 (by linarith)
  have hinv : ψ - g • U F ∈ invariantSpace (spins S d b) := Submodule.sub_mem _ (by rcases hψ with h | h <;> exact h.1) (Submodule.smul_mem _ _ (hU.mem _))
  have hexp : Real.exp (bigL d b) ≤ 4 * D.n := by unfold bigL; rw [Real.exp_log hM0]; linarith
  -- the rest
  let ρ : ℕ → ℝ := fun i => ‖co mo.e (ψ - g • U F) i‖
  have hρ : ∑ i ∈ range D.n, ρ i ^ 2 ≤ (1 / √(bigL d b) * C₅ * Real.exp (-(bigL d b) * (1 / 16))) ^ 2 := by
    have q1 := norm_co hP.frame (pr_mem (y := (yy d b H : ℕ)) hinv)
    have q2 : ∑ i ∈ range D.n, ρ i ^ 2 = ∑ i ∈ range D.n, ‖co mo.e (pr (spins S d b) (yy d b H : ℕ) (ψ - g • U F)) i‖ ^ 2 := sum_congr rfl fun i hi => by rw [co_pr hP.frame _ (mem_range.1 hi)]
    rw [q2, ← q1]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_pr _ _ _) 2).trans (hψF.trans (hrest.trans ?_))
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact le_mul_of_one_le_right (by positivity) hC50
  have hco : ∀ i, co mo.e ψ i = g * co mo.e (U F) i + co mo.e (ψ - g • U F) i := fun i => by
    simp only [co_inner, inner_sub_right, inner_smul_right]; ring
  have hera : ∀ i, er (bigM d b) i ≤ 2 * er D.n i := fun i => er_mono hM0 hn00 (by linarith) i
  -- the conclusion from the coordinates
  have hfin : ∀ (t : ℝ) (c : ℂ), |t| * bigL d b ≤ A → Ph d b H R ϑ A t → ‖c‖ ≤ C₁ / c₂ / √(bigL d b) → (∀ i < D.n, ‖co mo.e ψ i - c * ew D t i‖ ≤ 1 / √(bigL d b) * C₅ * er D.n i + ρ i) →
      ∃ (t : ℝ) (c : ℂ), |t| * bigL d b ≤ A ∧ Ph d b H R ϑ A t ∧ Near (spins S d b) 1 2 D mo.e (1 / 4) (bigL d b) ((C₁ / c₂ + C₃ * C₅) / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ) := fun t c ht hph hc hz => by
    refine ⟨t, c, ht, hph, hc.trans ?_, fun k hk => ?_⟩
    · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hsL.le
    · have hv : pr (spins S d b) (yy d b H) ψ - c • SectorRow.vec D mo.e (ew D t) = SectorRow.vec D mo.e fun i => co mo.e ψ i - c * ew D t i := by
        rw [vec_sub, State.vec_smul]
        congr 1
        rw [← vec_co hP.frame (pr_mem (y := (yy d b H : ℕ)) (by rcases hψ with h | h <;> exact h.1))]
        exact (vec_congr fun i hi => (co_pr hP.frame _ hi).symm).symm
      rw [hv]
      refine (h3 _ _ D mo.e _ 1 2 hP.frame hD.al (bigL d b) (1 / √(bigL d b) * C₅) D.n (by linarith) (by positivity) hexp hn00 _ ρ hz (fun i _ => norm_nonneg _) hρ k hk).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (ep_pos _ _ _).le
      rw [add_div, show C₃ * (1 / √(bigL d b) * C₅) = C₃ * C₅ / √(bigL d b) by ring]
      exact le_add_of_nonneg_left (by positivity)
  -- a sector with a wave
  have hmatch : ∀ q : ℝ, |q| ≤ 1 → |q| = |p| → (∃ c : ℂ, ‖c‖ ≤ C₁ ∧ ∀ i < D.n, ‖co mo.e (U F) i - c * wf q (1 + i)‖ ≤ C₁ * er (bigM d b) i) →
      ∃ (t : ℝ) (c : ℂ), |t| * bigL d b ≤ A ∧ Ph d b H R ϑ A t ∧ Near (spins S d b) 1 2 D mo.e (1 / 4) (bigL d b) ((C₁ / c₂ + C₃ * C₅) / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ) := fun q hq hqp hc => by
    have hqL : |q| * bigL d b ≤ A := by rw [hqp]; exact hpL
    obtain ⟨c, hc1, hc3⟩ := hc
    have hq2 : |q / 2| ≤ |q| := by rw [abs_div, abs_two]; linarith [abs_nonneg q]
    obtain ⟨κ, hκ1, hκ2, hκ⟩ := h2 D hD ((le_max_left _ _).trans hn0) (q / 2) (hq2.trans hq)
    have hκ0 : κ ≠ 0 := norm_pos_iff.1 (hc₂.trans_le hκ1)
    have hcn : ‖g * c / κ‖ ≤ C₁ / c₂ / √(bigL d b) := by
      rw [norm_div, norm_mul, div_div, mul_comm c₂, ← div_div, div_eq_mul_one_div C₁, mul_comm C₁]
      exact div_le_div₀ (by positivity) (mul_le_mul hgn hc1 (norm_nonneg _) (by positivity)) hc₂ hκ1
    refine hfin (q / 2) (g * c / κ) ((mul_le_mul_of_nonneg_right hq2 (by linarith)).trans hqL) (fun _ => by rw [show 2 * |q / 2| = |p| by rw [abs_div, abs_two, hqp]; ring]; exact hpT) hcn fun i hi => ?_
    have e1 : ((√(1 + (i : ℝ)))⁻¹ : ℝ) * Complex.exp (Complex.I * ((-(2 * (q / 2) * Real.log (1 + i)) : ℝ) : ℂ)) = wf q (1 + i) := by
      unfold wf Middle.ph; congr 2; push_cast; ring
    have h5 := hκ i hi
    rw [e1, mul_assoc] at h5
    replace h5 := h5.trans (mul_le_mul_of_nonneg_left (ew_er hi) hC₂)
    have h6 := (hc3 i hi).trans (mul_le_mul_of_nonneg_left (hera i) hC₁)
    have e2 : co mo.e ψ i - g * c / κ * ew D (q / 2) i = g * (co mo.e (U F) i - c * wf q (1 + i)) - g * c / κ * (ew D (q / 2) i - κ * wf q (1 + i)) + co mo.e (ψ - g • U F) i := by
      rw [hco i]; field_simp; ring
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h7 := mul_le_mul hgn h6 (norm_nonneg _) (by positivity)
    have h8 := mul_le_mul hcn h5 (norm_nonneg _) (by positivity)
    have h9 : 0 ≤ 1 / √(bigL d b) * er D.n i := mul_nonneg (by positivity) (er_nonneg _ _)
    rw [hC₅]
    linear_combination h7 + h8 + h9
  by_cases hy1 : ((yy d b H : ℕ) : ℝ) = spins S d b 4 - σ * R
  · exact hmatch p hp1 rfl ((h1 _ _ hF hev' U w hU hX hW hw R hR0 hR hR2 σ hσ p hp1 α β hα hβ F hFw _ D mo.e hD.al hP.frame hP.pres).1 hy1)
  by_cases hy2 : ((yy d b H : ℕ) : ℝ) = spins S d b 4 + σ * R
  · have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    refine hmatch (-p) (by rw [abs_neg]; exact hp1) (abs_neg p)
      ((h1 _ _ hF hev' U w hU hX hW hw R hR0 hR hR2 (-σ) hσ' (-p) (by rw [abs_neg]; exact hp1) β α hβ hα F (fun q => ?_) _ D mo.e hD.al hP.frame hP.pres).1 (by rw [hy2]; ring))
    rw [neg_neg, neg_neg, add_comm (β * _ * _)]; exact hFw q
  · have hnot : ¬(H = R ∨ H = -(R : ℤ)) := by
      rintro (h3 | h3)
      · have h4 : (H : ℝ) = R := by exact_mod_cast h3
        rcases hσ with rfl | rfl
        · exact hy2 (by linarith)
        · exact hy1 (by linarith)
      · have h4 : (H : ℝ) = -(R : ℝ) := by exact_mod_cast h3
        rcases hσ with rfl | rfl
        · exact hy1 (by linarith)
        · exact hy2 (by linarith)
    refine hfin 0 0 (by rw [abs_zero, zero_mul]; exact hA) (fun hHR => (hnot hHR).elim) (by rw [norm_zero]; positivity) fun i hi => ?_
    have h6 := ((h1 _ _ hF hev' U w hU hX hW hw R hR0 hR hR2 σ hσ p hp1 α β hα hβ F hFw _ D mo.e hD.al hP.frame hP.pres).2 hy1 hy2 i hi).trans (mul_le_mul_of_nonneg_left (hera i) hC₁)
    rw [zero_mul, sub_zero, hco i]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul]
    have h7 := mul_le_mul hgn h6 (norm_nonneg _) (by positivity)
    have h9 : 0 ≤ 1 / √(bigL d b) * (C₁ / c₂ * (2 * C₂) + 1) * er D.n i := mul_nonneg (by positivity) (er_nonneg _ _)
    rw [hC₅]; linarith

end PairingMeasurements.StateSite
