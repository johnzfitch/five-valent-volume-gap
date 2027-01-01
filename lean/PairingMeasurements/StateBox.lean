/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.2: the eigenvectors of `D` near the bottom of a sector are sines (`first_vectors`, for every sector and every order of the outer
spins), and the probabilities of the levels on a state (`box_probability_state`).
-/
import PairingMeasurements.SpecModel
import PairingMeasurements.SpecAng
import PairingMeasurements.SpecBox
import PairingMeasurements.StatePhB

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form PairingMeasurements.Spec
open PairingMeasurements.Wave (ew Par mm mm_zero cq)

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- The sine with the index `s` in a sector: `∑ᵢ (1 + i)^(-1/2) sin (π (s + 1) log (1 + i) / L) eᵢ`, where `eᵢ` is the basis of the sector in the spin of the pair `(1, 2)`. -/
noncomputable def sinePhys {b : ℕ} {H : ℤ} (m : Model S d b H) (s : ℕ) : EuclideanSpace ℂ (SpinIndex (spins S d b)) := SectorRow.vec (dat _ _ _ _ m.F) m.e (sine (bigL d b) s)

/-- The length of the basis. -/
lemma model_len (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) : ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ b in atTop, Nonempty (Model S d b H) ∧ ∀ m : Model S d b H,
    1 ≤ (dat _ _ _ _ m.F).n ∧ |bigL d b - Real.log (dat _ _ _ _ m.F).n| ≤ c := by
  obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, -, hmod⟩ := model_par hev hH
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [hmod 1] with b hb
  refine ⟨hb.1, fun m => ?_⟩
  obtain ⟨-, h2, h3, -⟩ := hb.2 m
  exact ⟨h2, h3.trans (div_le_self hC₀ (by exact_mod_cast h2))⟩

/-- **The first levels, the eigenvectors.** In every sector a unit eigenvector of `D` at the level with the index `s` tends to the normalized sine, up to a phase. -/
theorem first_vectors (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (s : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, Nonempty (Model S d b H) ∧ ∀ m : Model S d b H, 0 < ‖sinePhys m s‖ ∧
    ∀ φ ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 → act (opD (spins S d b) (bigL d b) 0) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
      1 - ε ≤ ang (sinePhys m s) φ := by
  obtain ⟨al, be, Δ, C₀, Ct, hbe, hΔ, hC₀, hCt, hq, hsec⟩ := sec_model hev hH
  have hq0 : 0 < qh d 0 H := by unfold qh; positivity
  have hη := eta_pos hq0
  obtain ⟨n₁, h1⟩ := eig_sine al be Δ C₀ Ct hbe hΔ hC₀ hCt s hε
  obtain ⟨c, hc, hlen⟩ := model_len hev hH
  obtain ⟨L₀, δ, hL₀, hδ, h2⟩ := ang_lim s 0 c hc one_pos
  have hbox := (Metric.tendsto_nhds.1 (box hev hH s)) (eta (qh d 0 H)) hη
  have eX : Real.pi ^ 2 * (1 / 4 * ∑' k : ℕ, 1 / (qh d 0 H + k) ^ 3) * (s + 1) ^ 2 = xs (qh d 0 H) s := by unfold xs cq; ring
  have eτ : mm (qh d 0 H) 0 = tau d 0 H := mm_zero hq0
  filter_upwards [hsec n₁, hlen, hbox, (tendsto_bigL_top d).eventually_ge_atTop L₀] with b hb hl hbx hL
  refine ⟨hb.1, fun m => ?_⟩
  obtain ⟨D', P, P', Ξ, hs, hn, hiso, hΞ⟩ := hb.2 m
  obtain ⟨l1, l2⟩ := hl.2 m
  have hL0 : 0 < bigL d b := by linarith
  have hpos := (h2 (bigL d b) _ hL l1 l2).1
  have e1 : Ξ (sinev (dat _ _ _ _ m.F) (bigL d b) s) = sinePhys m s := by
    rw [hΞ]
    exact vec_congr fun i hi => by unfold ex; rw [dite_eq_left hi]; rfl
  have hv0 : 0 < ‖sinev (dat _ _ _ _ m.F) (bigL d b) s‖ := by
    have h3 := norm_toLp (D := dat _ _ _ _ m.F) (sine (bigL d b) s)
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    change ‖sinev (dat _ _ _ _ m.F) (bigL d b) s‖ ^ 2 = _ at h3
    rw [← h0] at h3
    rw [← h3] at hpos
    norm_num at hpos
  refine ⟨by rw [← e1, hiso.norm]; exact hv0, fun φ hφ hφ1 hφe => ?_⟩
  obtain ⟨v, hv, hve⟩ := hiso.eig (Matrix.isSymmetric_toEuclideanLin_iff.2 (mt_herm _)) (opD_symm _ _) hφ hφe
  have hv1 : ‖v‖ = 1 := by rw [← hiso.norm, hv, hφ1]
  have h4 := h1 _ D' P P' _ hs hn v _ hv1 hve (by
    rw [hq, eτ]
    rw [eX, Real.dist_eq] at hbx
    have hL2 : 0 < bigL d b ^ 2 := by positivity
    rw [le_div_iff₀ hL2, ← abs_of_pos hL2, ← abs_mul, abs_of_pos hL2]
    refine le_of_eq_of_le (congrArg abs ?_) hbx.le
    field_simp; ring) hv0
  have e2 : ang (sinePhys m s) φ = ang (sinev (dat _ _ _ _ m.F) (bigL d b) s) v := by
    unfold ang; rw [← e1, ← hv, hiso.inner_eq, hiso.norm, hiso.norm]
  rw [e2]; exact h4

/-- A large cosine as a bound of the component. -/
lemma ang_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {u φ : V} {ε : ℝ} (hφ : ‖φ‖ = 1) (hu : 0 < ‖u‖) (hε1 : ε ≤ 1) (h : 1 - ε ≤ ang u φ) : (1 - 2 * ε) * ‖u‖ ^ 2 ≤ ‖inner ℂ u φ‖ ^ 2 := by
  have h1 : ‖inner ℂ u φ‖ = ang u φ * ‖u‖ := by unfold ang; rw [hφ, mul_one]; field_simp
  rw [h1, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 1 - ε) h 2, sq_nonneg ε]

/-- The state in the two sectors of its record, as a plane wave. -/
lemma state_plane {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {H : ℤ} (hH : H = r.1 ∨ H = -r.1) : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
    ∀ mo : Model S d b H, ∃ (t : ℝ) (c : ℂ), |2 * |t| * bigL d b - Real.pi * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2)| ≤ K / bigL d b ∧
      ‖pr (spins S d b) (yy d b H) ψ - c • SectorRow.vec (dat _ _ _ _ mo.F) mo.e (plane t)‖ ≤ K / √(bigL d b) := by
  have hev := hp.2.1
  have hHS : H ∈ sectors S := record_sector hr.1 hH
  obtain ⟨θ, C, A, hθ, -, hC, hA, h⟩ := ph_all hp hr
  obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, -, hmod⟩ := model_par hev hHS
  obtain ⟨C₁, hC₁, h1⟩ := near_norm hθ
  obtain ⟨c₂, C₂, n₂, hc₂, hC₂, h2⟩ := ew_near al be Δ A hbe hA
  obtain ⟨E, hE0, hE⟩ := er_sum
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  refine ⟨A + (C₁ * C + C * (2 * C₂ * √E)), by positivity, ?_⟩
  filter_upwards [h, hmod (max n₂ 1), eventually_ge_atTop (8 * (2 + (d 0 + d 1 + d 2 + d 3))), hL.eventually_ge_atTop 1] with b hb hm hb8 hL1 ψ hψ mo
  obtain ⟨p1, p2, p3, p4, -⟩ := hm.2 mo
  obtain ⟨t, c, ht, hph, hc, hN⟩ := hb ψ hψ H hHS mo
  obtain ⟨P, P', hP⟩ := model_pair mo
  have hn1 : 1 ≤ (dat _ _ _ _ mo.F).n := (le_max_right _ _).trans p2
  have hsz := size_near (S := S) d hC₀ hb8 p4 hn1 p3
  have hsL : 0 < √(bigL d b) := Real.sqrt_pos.2 (by linarith)
  have hr0 := h1 (by decide : (1 : Fin 5) ≠ 2) hsz (by positivity) _ hN
  have ht2 : |t| ≤ A := by nlinarith [abs_nonneg t]
  have hnp : (0 : ℝ) < (dat _ _ _ _ mo.F).n := by exact_mod_cast hn1
  obtain ⟨κ, -, -, hκ⟩ := h2 _ p1 ((le_max_left _ _).trans p2) t ht2
  have hF := hP.frame
  generalize dat _ _ _ _ mo.F = D at *
  refine ⟨t, c * κ, (hph hH).trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by linarith)), ?_⟩
  have e0 : SectorRow.vec D mo.e (ew D t) - κ • SectorRow.vec D mo.e (plane t) = SectorRow.vec D mo.e fun i => ew D t i - κ * plane t i := by rw [vec_sub, State.vec_smul]
  have herr : ‖SectorRow.vec D mo.e (ew D t) - κ • SectorRow.vec D mo.e (plane t)‖ ≤ 2 * C₂ * √E := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [e0, norm_vec hF, mul_pow, Real.sq_sqrt hE0]
    have h3 := hE D.n D.n hnp (by linarith)
    refine le_trans (sum_le_sum fun i hi => ?_) ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg (2 * C₂))))
    have hi' := mem_range.1 hi
    have h4 : ‖ew D t i - κ * plane t i‖ ≤ 2 * C₂ * er D.n i := by
      refine (hκ i hi').trans ?_
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left (ew_er hi') hC₂).trans (le_of_eq (by ring))
    refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg (er_nonneg _ _) (by positivity))) (sq_nonneg _)
  have e1 : pr (spins S d b) (yy d b H) ψ - (c * κ) • SectorRow.vec D mo.e (plane t) = (pr (spins S d b) (yy d b H) ψ - c • SectorRow.vec D mo.e (ew D t)) + c • (SectorRow.vec D mo.e (ew D t) - κ • SectorRow.vec D mo.e (plane t)) := by
    rw [smul_sub, smul_smul]; abel
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have h5 := mul_le_mul hc herr (norm_nonneg _) (by positivity)
  refine (add_le_add hr0 h5).trans ?_
  have e2 : C₁ * (C / √(bigL d b)) + C / √(bigL d b) * (2 * C₂ * √E) = (C₁ * C + C * (2 * C₂ * √E)) / √(bigL d b) := by ring
  rw [e2]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hA) hsL.le

set_option maxHeartbeats 800000 in
/-- **Theorem 1.2**, the probabilities of the levels. -/
theorem box_probability_state {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {H : ℤ} (hH : H = r.1 ∨ H = -r.1) (s : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ φ ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 →
      act (opD (spins S d b) (bigL d b) 0) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
        |‖inner ℂ φ (act (sector (spins S d b) H) ψ)‖ ^ 2 / ‖act (sector (spins S d b) H) ψ‖ ^ 2 - boxProb (Real.pi * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2)) s| < ε := by
  have hev := hp.2.1
  have hHS : H ∈ sectors S := record_sector hr.1 hH
  obtain ⟨K, hK, h1⟩ := state_plane hp hr hH
  obtain ⟨c, hc, hlen⟩ := model_len hev hHS
  obtain ⟨L₀, δ, hL₀, hδ, h2⟩ := ang_lim s (Real.pi * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2)) c hc (half_pos hε)
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = min 1 ((ε / 32) ^ 2 / 2) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  have h3 := first_vectors hev hHS s hε₁0
  obtain ⟨Ch, h4⟩ := half_all hp hr
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  filter_upwards [h1, hlen, h3, h4, hL.eventually_ge_atTop (L₀ + K / δ + 4 * |Ch| + (64 * K / ε) ^ 2), eventually_ge_atTop S] with b h1 hl h3 h4 hL1 hbS ψ hψ φ hφ hφ1 hφe
  have z1 : 0 ≤ K / δ := by positivity
  have z2 : 0 ≤ (64 * K / ε) ^ 2 := sq_nonneg _
  have z3 := abs_nonneg Ch
  have hL0 : 0 < bigL d b := by linarith
  obtain ⟨mo⟩ := hl.1
  obtain ⟨l1, l2⟩ := hl.2 mo
  obtain ⟨t, c', ht, hv⟩ := h1 ψ hψ mo
  obtain ⟨a1, a2⟩ := h3.2 mo
  have a3 := ang_sq hφ1 a1 (by rw [hε₁]; exact min_le_left _ _) (a2 φ hφ hφ1 hφe)
  obtain ⟨b1, b2, b3⟩ := h2 (bigL d b) _ (by linarith) l1 l2
  have b4 := b3 t (ht.trans (by rw [div_le_iff₀ hL0, mul_comm, ← div_le_iff₀ hδ]; linarith))
  obtain ⟨P, P', hP⟩ := model_pair mo
  have hF := hP.frame
  rw [sector_pr d hbS hHS]
  -- the weight of the sector
  have hwt : 1 / 4 ≤ ‖pr (spins S d b) (yy d b H) ψ‖ ^ 2 := by
    obtain ⟨g1, g2, -⟩ := h4 ψ hψ
    have hCL : Ch / bigL d b ≤ 1 / 4 := by rw [div_le_iff₀ hL0]; linarith [le_abs_self Ch]
    rcases hH with hH | hH <;> subst hH
    · rw [sector_pr d hbS hHS] at g1; linarith [(abs_le.1 (g1.trans hCL)).1]
    · rw [sector_pr d hbS hHS] at g2; linarith [(abs_le.1 (g2.trans hCL)).1]
  have hv1 : 1 / 2 ≤ ‖pr (spins S d b) (yy d b H) ψ‖ := le_of_sq_le_sq (by linarith) (norm_nonneg _)
  generalize pr (spins S d b) (yy d b H) ψ = v at *
  have hv0 : 0 < ‖v‖ := by linarith
  have hφ0 : 0 < ‖φ‖ := by rw [hφ1]; exact one_pos
  -- the two vectors in the coordinates
  have hpl : ‖SectorRow.vec (dat _ _ _ _ mo.F) mo.e (plane t)‖ ^ 2 = ∑ i ∈ range (dat _ _ _ _ mo.F).n, (√(1 + (i : ℝ)))⁻¹ ^ 2 := by
    rw [norm_vec hF]
    refine sum_congr rfl fun i _ => ?_
    unfold plane
    rw [norm_mul, norm_cexp, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsi : ‖sinePhys mo s‖ ^ 2 = ∑ i ∈ range (dat _ _ _ _ mo.F).n, ‖sine (bigL d b) s i‖ ^ 2 := norm_vec hF _
  have hin : inner ℂ (sinePhys mo s) (SectorRow.vec (dat _ _ _ _ mo.F) mo.e (plane t)) = ∑ i ∈ range (dat _ _ _ _ mo.F).n, star (sine (bigL d b) s i) * plane t i := by
    rw [inner_co hF (vec_mem hF _)]
    unfold sinePhys
    exact sum_congr rfl fun i hi => by rw [co_vec hF _ (mem_range.1 hi), co_vec hF _ (mem_range.1 hi)]
  have hpl0 : 0 < ‖SectorRow.vec (dat _ _ _ _ mo.F) mo.e (plane t)‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 => by rw [← hpl, ← h0] at b2; norm_num at b2
  rw [← hsi, ← hpl, ← hin] at b4
  generalize SectorRow.vec (dat _ _ _ _ mo.F) mo.e (plane t) = B at *
  generalize sinePhys mo s = A at *
  have f1 : ‖inner ℂ A B‖ ^ 2 / (‖A‖ ^ 2 * ‖B‖ ^ 2) = ang A B ^ 2 := by unfold ang; rw [div_pow, mul_pow]
  have f2 : ‖inner ℂ φ v‖ ^ 2 / ‖v‖ ^ 2 = ang φ v ^ 2 := by unfold ang; rw [div_pow, mul_pow, hφ1, one_pow, one_mul]
  rw [f1] at b4
  rw [f2]
  -- the errors of the angles
  have g1 : |ang φ B - ang A B| ≤ ε / 16 := by
    refine (ang_proj B hφ1 a1 hpl0 a3).trans ?_
    have : √(2 * ε₁) ≤ ε / 32 := by
      rw [Real.sqrt_le_left (by positivity)]
      have := min_le_right 1 ((ε / 32) ^ 2 / 2)
      rw [← hε₁] at this; linarith
    linarith
  have g2 : |ang φ v - ang φ B| ≤ ε / 16 := by
    rw [ang_symm φ v, ang_symm φ B]
    refine (ang_near (u := v) (A := B) (r := v - c' • B) (a := c') φ (by abel) hv0 hpl0 hφ0).trans ?_
    have hsL : 0 < √(bigL d b) := Real.sqrt_pos.2 hL0
    have k1 : 64 * K / ε ≤ √(bigL d b) := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hε] at k1
    have k2 : ‖v - c' • B‖ ≤ ε / 64 := hv.trans (by rw [div_le_iff₀ hsL]; linarith)
    rw [div_le_iff₀ hv0]
    nlinarith
  have g3 : |ang φ v - ang A B| ≤ ε / 8 := (abs_sub_le _ _ _).trans ((add_le_add g2 g1).trans (by linarith))
  obtain ⟨u1, u2⟩ := ang_bounds φ v
  obtain ⟨u3, u4⟩ := ang_bounds A B
  have g4 : |ang φ v ^ 2 - ang A B ^ 2| ≤ ε / 4 := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg u1 u3)]
    calc _ ≤ 2 * (ε / 8) := mul_le_mul (by linarith) g3 (abs_nonneg _) zero_le_two
      _ = _ := by ring
  have := abs_sub_le (ang φ v ^ 2) (ang A B ^ 2) (boxProb (Real.pi * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2)) s)
  linarith

end PairingMeasurements.StateSite
