/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 6: the coordinates of a state in a sector are those of an exact wave with the parameter `± p / 2`, up to a small
error (`sec_coords`).
-/
import PairingMeasurements.StateStartB
import ConservedQuantity.DigamGrid

namespace ConservedQuantity.Digam

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave PairingMeasurements PairingMeasurements.StateSite PairingMeasurements.SectorRow PairingMeasurements.Radial PairingMeasurements.SectorDat Filter Topology PairingMeasurements.State HalfStrip
open ConservedQuantity.Middle (nu)
open PairingMeasurements.Wave (ew Par mm ga)

/-- The conclusion of `wave_grid` for one `b`. -/
def GridWave (S i : ℕ) (r : ℕ × ℕ) (C : ℝ) (b : ℕ) (p : ℝ) : Prop := IsFrequency S 0 0 0 (b + 1) r p ∧
  ∀ ψ, IsState S 0 b i ψ → ∀ U : EuclideanSpace ℂ (Gs (spins S 0 b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S 0 b)), IsIso (spins S 0 b) U →
    ∃ (σ : ℝ) (α β g : ℂ) (F : EuclideanSpace ℂ (Gs (spins S 0 b))), (σ = 1 ∨ σ = -1) ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ‖g‖ ≤ 1 / √(bigL 0 b) ∧
      (∀ q : Gs (spins S 0 b), ‖F q - (α * wf p (nu q.1) * Middle.col S r.1 σ (q.1.1 - q.1.2) + β * wf (-p) (nu q.1) * Middle.col S r.1 (-σ) (q.1.1 - q.1.2))‖ ≤ C * (1 / nu q.1 + 1 / √(bigM 0 b))) ∧
      ‖ψ - g • U F‖ ^ 2 ≤ C * bigM 0 b ^ (-(1 / 4) : ℝ)

/-- The value of the real part. -/
noncomputable def tauP (r : ℕ × ℕ) (p : ℝ) : ℝ := (logDeriv Complex.Gamma ((1 + (r.1 / 2 : ℝ) + Complex.I * p) / 2)).re

lemma mm_even {q : ℝ} (hq : 0 < q) (p : ℝ) : mm q (-p) = mm q p := by
  have e : PairingMeasurements.Wave.mt q (-p) = PairingMeasurements.Wave.mt q p := funext fun n => by unfold PairingMeasurements.Wave.mt; rw [neg_div, neg_sq]
  have h1 := PairingMeasurements.Wave.mm_hasSum hq (-p)
  rw [e] at h1
  linarith [h1.unique (PairingMeasurements.Wave.mm_hasSum hq p)]

lemma mm_tau {q p : ℝ} {r : ℕ × ℕ} (hq : q = (1 + (r.1 : ℝ) / 2) / 2) : mm q p = tauP r p ∧ mm q (-p) = tauP r p := by
  have h1 : mm q p = tauP r p := by
    unfold mm tauP; rw [hq]; congr 2; push_cast; ring
  exact ⟨h1, by rw [mm_even (by rw [hq]; positivity), h1]⟩

/-- For four equal spins the parameters satisfy `be + (C - A) = al`. -/
lemma dat_equal {b y : ℕ} (F : Fits b b b y) : (dat b b b y F).be + ((dat b b b y F).C - (dat b b b y F).A) = (dat b b b y F).al := by
  have h1 : ((low b b b y : ℤ) : ℝ) + 2 * (SectorDat.num b b b y : ℕ) = ((top b b b y : ℤ) : ℝ) + 2 := by exact_mod_cast SectorDat.num_eq F
  have h2 : ((top b b b y : ℤ) : ℝ) = min ((b : ℝ) + b) (y + b) := by unfold top; push_cast; rfl
  rw [low_real, h2] at h1
  have h3 : (dat b b b y F).be = 0 := by unfold dat; simp
  have h4 : (dat b b b y F).A = (dat b b b y F).al + (SectorDat.num b b b y : ℕ) := rfl
  have h5 : (dat b b b y F).C = max ((b : ℝ) + b) (y + b) / 2 + 1 := rfl
  have h6 : (dat b b b y F).al = max |(b : ℝ) - b| |(y : ℝ) - b| / 2 := rfl
  have h7 := max_add_min ((b : ℝ) + b) (y + b)
  have h8 := max_sub_min_eq_abs ((b : ℝ) + b) (y + b)
  have h9 : max |(b : ℝ) - b| |(y : ℝ) - b| = |(y : ℝ) - b| := by rw [sub_self, abs_zero]; exact max_eq_right (abs_nonneg _)
  rw [show (y : ℝ) + b - (b + b) = y - b by ring] at h8
  rw [h9] at h1 h6
  rw [h3, h4, h5, h6]
  linarith

theorem sec_coords {S i : ℕ} {r : ℕ × ℕ} (hS : 0 < S) (hS2 : Even S) (hR0 : 0 < r.1) (hR : r.1 ≤ S) (hR2 : r.1 % 2 = S % 2) {Cg : ℝ} (hCg : 0 ≤ Cg) {p : ℕ → ℝ} (hg : ∀ᶠ b in atTop, GridWave S i r Cg b (p b))
    {H : ℤ} (hH : H ∈ sectors S) : ∃ al be Δ C₀ K : ℝ, |be| ≤ al ∧ be + Δ = al ∧ 0 ≤ K ∧ ∀ᶠ b : ℕ in atTop, ∃ (m : Model S 0 b H) (P P' : ℕ → ℕ → ℝ),
      Pair (spins S 0 b) (yy 0 b H) 1 2 2 3 (dat _ _ _ _ m.F) (dat _ _ _ _ m.F') P P' m.e ∧ Par al be Δ (dat _ _ _ _ m.F) ∧ |bigL 0 b - Real.log (dat _ _ _ _ m.F).n| ≤ C₀ / (dat _ _ _ _ m.F).n ∧
      ((dat _ _ _ _ m.F).n : ℝ) ≤ 2 * b ∧ (b : ℝ) ≤ 2 * (dat _ _ _ _ m.F).n ∧ ∀ ψ, IsState S 0 b i ψ → ∃ (t : ℝ) (c : ℂ) (ρ : ℕ → ℝ), |t| ≤ 1 ∧ ‖c‖ ≤ K / √(bigL 0 b) ∧
        (c = 0 ∨ mm (ga (dat _ _ _ _ m.F)) (2 * t) = tauP r (p b)) ∧ (∀ i, 0 ≤ ρ i) ∧ ∑ i ∈ range (dat _ _ _ _ m.F).n, ρ i ^ 2 ≤ K * bigM 0 b ^ (-(1 / 4) : ℝ) ∧
        ∀ i < (dat _ _ _ _ m.F).n, ‖co m.e ψ i - c * ew (dat _ _ _ _ m.F) t i‖ ≤ K / √(bigL 0 b) * er (dat _ _ _ _ m.F).n i + ρ i := by
  have hev : Even (S + (0 : Fin 4 → ℕ) 0 + (0 : Fin 4 → ℕ) 1 + (0 : Fin 4 → ℕ) 2 + (0 : Fin 4 → ℕ) 3) := by simpa using hS2
  obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, hqh, hmod⟩ := model_par hev hH
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  have hsum : be + Δ = al := by
    obtain ⟨b, ⟨m⟩, h⟩ := (hmod 0).exists
    have h1 := (h m).1
    have h2 := dat_equal (b := b) (y := yy 0 b H) m.F
    have h3 := h1.CA
    have h4 := h1.al
    have h5 := h1.be
    change (dat _ _ _ _ m.F).be + ((dat _ _ _ _ m.F).C - (dat _ _ _ _ m.F).A) = (dat _ _ _ _ m.F).al at h2
    linarith
  obtain ⟨C₁, hC₁, h1⟩ := wave_coef S hS (1 + ((0 : Fin 4 → ℕ) 0 + (0 : Fin 4 → ℕ) 1 + (0 : Fin 4 → ℕ) 2 + (0 : Fin 4 → ℕ) 3 : ℕ)) al Cg (by positivity) hal hCg
  obtain ⟨c₂, C₂, n₂, hc₂, hC₂, h2⟩ := ew_near al be Δ 1 hbe zero_le_one
  obtain ⟨C₅, hC₅⟩ : ∃ C₅ : ℝ, C₅ = 2 * C₁ + C₁ / c₂ * (2 * C₂) + 1 := ⟨_, rfl⟩
  have hC50 : 1 ≤ C₅ := by rw [hC₅]; exact le_add_of_nonneg_left (by positivity)
  refine ⟨al, be, Δ, C₀, C₁ / c₂ + C₅ + Cg, hbe, hsum, by positivity, ?_⟩
  have hL : Tendsto (bigL 0) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto 0)
  filter_upwards [hg, hmod (max n₂ 1), eventually_ge_atTop (8 * (2 + ((0 : Fin 4 → ℕ) 0 + (0 : Fin 4 → ℕ) 1 + (0 : Fin 4 → ℕ) 2 + (0 : Fin 4 → ℕ) 3))), hL.eventually_ge_atTop 1] with b hb hbm hb8 hL1
  obtain ⟨mo⟩ := hbm.1
  obtain ⟨P, P', hP⟩ := model_pair mo
  obtain ⟨hD, hn0, hLn, hn1, hn2⟩ := hbm.2 mo
  refine ⟨mo, P, P', hP, hD, hLn, hn1, hn2, fun ψ hψ => ?_⟩
  obtain ⟨hF, hM1, hM2⟩ := fam_spins S 0 hb8
  obtain ⟨U, w, hU, hX, hW, hw⟩ := exists_iso (spins S 0 b) hS
  obtain ⟨⟨hp0, -⟩, hb⟩ := hb
  obtain ⟨σ, α, β, g, F, hσ, hα, hβ, hgn, hFw, hψF⟩ := hb ψ hψ U hU
  have hp1 : |p b| ≤ 1 := by rw [abs_of_pos hp0.1]; exact hp0.2.le
  generalize p b = p at *
  have hev' : Even (spins S 0 b 0 + spins S 0 b 1 + spins S 0 b 2 + spins S 0 b 3 + spins S 0 b 4) := by
    change Even (S + (b + (0 : Fin 4 → ℕ) 0) + (b + (0 : Fin 4 → ℕ) 1) + (b + (0 : Fin 4 → ℕ) 2) + (b + (0 : Fin 4 → ℕ) 3))
    rw [show S + (b + (0 : Fin 4 → ℕ) 0) + (b + (0 : Fin 4 → ℕ) 1) + (b + (0 : Fin 4 → ℕ) 2) + (b + (0 : Fin 4 → ℕ) 3) = (S + (0 : Fin 4 → ℕ) 0 + (0 : Fin 4 → ℕ) 1 + (0 : Fin 4 → ℕ) 2 + (0 : Fin 4 → ℕ) 3) + 2 * (2 * b) by ring]
    exact hev.add (even_two_mul _)
  have hy : ((yy 0 b H : ℕ) : ℝ) = spins S 0 b 4 + H := by
    have h4 : ((yy 0 b H : ℕ) : ℝ) = b + (0 : Fin 4 → ℕ) 3 + H := by exact_mod_cast mo.hy
    rw [h4]; change _ = (((b + (0 : Fin 4 → ℕ) 3 : ℕ) : ℝ)) + H; push_cast; ring
  generalize hDD : dat _ _ _ _ mo.F = D at *
  have hnp : (1 : ℝ) ≤ D.n := by exact_mod_cast (le_max_right _ _).trans hn0
  have hn00 : (0 : ℝ) < D.n := by linarith
  have hb0 : (0 : ℝ) < b := by linarith
  have hM0 : 0 < bigM 0 b := by linarith
  have hsL : 0 < √(bigL 0 b) := Real.sqrt_pos.2 (by linarith)
  have hinv : ψ - g • U F ∈ invariantSpace (spins S 0 b) := Submodule.sub_mem _ (by rcases hψ with h | h <;> exact h.1) (Submodule.smul_mem _ _ (hU.mem _))
  -- the rest
  let ρ : ℕ → ℝ := fun i => ‖co mo.e (ψ - g • U F) i‖
  have hρ : ∑ i ∈ range D.n, ρ i ^ 2 ≤ Cg * bigM 0 b ^ (-(1 / 4) : ℝ) := by
    have q1 := norm_co hP.frame (pr_mem (y := (yy 0 b H : ℕ)) hinv)
    have q2 : ∑ i ∈ range D.n, ρ i ^ 2 = ∑ i ∈ range D.n, ‖co mo.e (pr (spins S 0 b) (yy 0 b H : ℕ) (ψ - g • U F)) i‖ ^ 2 := sum_congr rfl fun i hi => by rw [co_pr hP.frame _ (mem_range.1 hi)]
    rw [q2, ← q1]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_pr _ _ _) 2).trans hψF
  have hco : ∀ i, co mo.e ψ i = g * co mo.e (U F) i + co mo.e (ψ - g • U F) i := fun i => by
    simp only [co_inner, inner_sub_right, inner_smul_right]; ring
  have hera : ∀ i, er (bigM 0 b) i ≤ 2 * er D.n i := fun i => er_mono hM0 hn00 (by linarith) i
  -- the conclusion from the coordinates
  have hfin : ∀ (t : ℝ) (c : ℂ), |t| ≤ 1 → ‖c‖ ≤ C₁ / c₂ / √(bigL 0 b) → (c = 0 ∨ mm (ga D) (2 * t) = tauP r p) → (∀ i < D.n, ‖co mo.e ψ i - c * ew D t i‖ ≤ 1 / √(bigL 0 b) * C₅ * er D.n i + ρ i) →
      ∃ (t : ℝ) (c : ℂ) (ρ : ℕ → ℝ), |t| ≤ 1 ∧ ‖c‖ ≤ (C₁ / c₂ + C₅ + Cg) / √(bigL 0 b) ∧ (c = 0 ∨ mm (ga D) (2 * t) = tauP r p) ∧ (∀ i, 0 ≤ ρ i) ∧ ∑ i ∈ range D.n, ρ i ^ 2 ≤ (C₁ / c₂ + C₅ + Cg) * bigM 0 b ^ (-(1 / 4) : ℝ) ∧
        ∀ i < D.n, ‖co mo.e ψ i - c * ew D t i‖ ≤ (C₁ / c₂ + C₅ + Cg) / √(bigL 0 b) * er D.n i + ρ i := fun t c ht hc hm hz => by
    refine ⟨t, c, ρ, ht, hc.trans ?_, hm, fun i => norm_nonneg _, hρ.trans ?_, fun i hi => (hz i hi).trans ?_⟩
    · exact div_le_div_of_nonneg_right (by have : 0 ≤ C₅ + Cg := by positivity
                                           linarith) hsL.le
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
    · refine add_le_add_left (mul_le_mul_of_nonneg_right ?_ (er_nonneg _ _)) _
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by have : 0 ≤ C₁ / c₂ := by positivity
                                           linarith) hsL.le
  have hga : ∀ s : ℝ, s = 1 ∨ s = -1 → ((yy 0 b H : ℕ) : ℝ) = spins S 0 b 4 + s * r.1 → ga D = (1 + (r.1 : ℝ) / 2) / 2 := fun s hs he => by
    have h3 : (H : ℝ) = s * r.1 := by linarith
    have h4 : |(H : ℝ)| = r.1 := by rw [h3]; rcases hs with rfl | rfl <;> simp
    have h5 : qh 0 0 H = (1 + |(H : ℝ)| / 2) / 2 := by unfold qh PairingMeasurements.kap; simp [abs_div]
    unfold ga Box.sg; rw [hD.al, hD.be, ← h4, ← h5, ← hqh]; ring
  -- a sector with a wave
  have hmatch : ∀ q : ℝ, |q| ≤ 1 → mm (ga D) q = tauP r p → (∃ c : ℂ, ‖c‖ ≤ C₁ ∧ ∀ i < D.n, ‖co mo.e (U F) i - c * wf q (1 + i)‖ ≤ C₁ * er (bigM 0 b) i) →
      ∃ (t : ℝ) (c : ℂ) (ρ : ℕ → ℝ), |t| ≤ 1 ∧ ‖c‖ ≤ (C₁ / c₂ + C₅ + Cg) / √(bigL 0 b) ∧ (c = 0 ∨ mm (ga D) (2 * t) = tauP r p) ∧ (∀ i, 0 ≤ ρ i) ∧ ∑ i ∈ range D.n, ρ i ^ 2 ≤ (C₁ / c₂ + C₅ + Cg) * bigM 0 b ^ (-(1 / 4) : ℝ) ∧
        ∀ i < D.n, ‖co mo.e ψ i - c * ew D t i‖ ≤ (C₁ / c₂ + C₅ + Cg) / √(bigL 0 b) * er D.n i + ρ i := fun q hq hqL hc => by
    obtain ⟨c, hc1, hc3⟩ := hc
    have hq2 : |q / 2| ≤ |q| := by rw [abs_div, abs_two]; linarith [abs_nonneg q]
    obtain ⟨κ, hκ1, hκ2, hκ⟩ := h2 D hD ((le_max_left _ _).trans hn0) (q / 2) (hq2.trans hq)
    have hκ0 : κ ≠ 0 := norm_pos_iff.1 (hc₂.trans_le hκ1)
    have hcn : ‖g * c / κ‖ ≤ C₁ / c₂ / √(bigL 0 b) := by
      rw [norm_div, norm_mul, div_div, mul_comm c₂, ← div_div, div_eq_mul_one_div C₁, mul_comm C₁]
      exact div_le_div₀ (by positivity) (mul_le_mul hgn hc1 (norm_nonneg _) (by positivity)) hc₂ hκ1
    refine hfin (q / 2) (g * c / κ) (hq2.trans hq) hcn (Or.inr (by rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]; exact hqL)) fun i hi => ?_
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
    have h9 : 0 ≤ 1 / √(bigL 0 b) * er D.n i := mul_nonneg (by positivity) (er_nonneg _ _)
    rw [hC₅]
    linear_combination h7 + h8 + h9
  by_cases hy1 : ((yy 0 b H : ℕ) : ℝ) = spins S 0 b 4 - σ * r.1
  · exact hmatch p hp1 (mm_tau (hga (-σ) (by rcases hσ with rfl | rfl <;> simp) (by rw [hy1]; ring))).1 ((h1 _ _ hF hev' U w hU hX hW hw r.1 hR0 hR hR2 σ hσ p hp1 α β hα hβ F hFw _ D mo.e hD.al hP.frame hP.pres).1 hy1)
  by_cases hy2 : ((yy 0 b H : ℕ) : ℝ) = spins S 0 b 4 + σ * r.1
  · have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
    refine hmatch (-p) (by rw [abs_neg]; exact hp1) (mm_tau (hga σ hσ hy2)).2
      ((h1 _ _ hF hev' U w hU hX hW hw r.1 hR0 hR hR2 (-σ) hσ' (-p) (by rw [abs_neg]; exact hp1) β α hβ hα F (fun q => ?_) _ D mo.e hD.al hP.frame hP.pres).1 (by rw [hy2]; ring))
    rw [neg_neg, neg_neg, add_comm (β * _ * _)]; exact hFw q
  · refine hfin 0 0 (by rw [abs_zero]; exact zero_le_one) (by rw [norm_zero]; positivity) (Or.inl rfl) fun i hi => ?_
    have h6 := ((h1 _ _ hF hev' U w hU hX hW hw r.1 hR0 hR hR2 σ hσ p hp1 α β hα hβ F hFw _ D mo.e hD.al hP.frame hP.pres).2 hy1 hy2 i hi).trans (mul_le_mul_of_nonneg_left (hera i) hC₁)
    rw [zero_mul, sub_zero, hco i]
    refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
    rw [norm_mul]
    have h7 := mul_le_mul hgn h6 (norm_nonneg _) (by positivity)
    have h9 : 0 ≤ 1 / √(bigL 0 b) * (C₁ / c₂ * (2 * C₂) + 1) * er D.n i := mul_nonneg (by positivity) (er_nonneg _ _)
    rw [hC₅]; linarith

end ConservedQuantity.Digam
