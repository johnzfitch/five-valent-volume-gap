/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 5: the wave of a state on the grid for four equal outer spins, with its frequency (`wave_grid`).
-/
import PairingMeasurements.StateStart
import ConservedQuantity.ReadDefs

namespace ConservedQuantity.Digam

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave PairingMeasurements PairingMeasurements.StateSite PairingMeasurements.SectorRow Filter Topology PairingMeasurements.State HalfStrip TwoReflections TwoReflections.Mode PhaseRule
open ConservedQuantity.Middle (nu site_pos alphaW betaW norm_alphaW norm_betaW flat_wave)
open VolumeGap hiding ph ph_mul

lemma bigM_zero (b : ℕ) : bigM 0 b = (b : ℝ) + 1 := by
  unfold bigM secondSmallest; simp [List.mergeSort]

/-- **The wave of a state on the grid, with its frequency.** -/
theorem wave_grid {S : ℕ} (hS : 0 < S) (hS2 : Even S) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S 0 0 0 0 i r) : 0 < r.1 ∧ r.1 ≤ S ∧ r.1 % 2 = S % 2 ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ b : ℕ in atTop, ∃ p, IsFrequency S 0 0 0 (b + 1) r p ∧ ∀ ψ, IsState S 0 b i ψ → ∀ U : EuclideanSpace ℂ (Gs (spins S 0 b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S 0 b)), IsIso (spins S 0 b) U →
      ∃ (σ : ℝ) (α β g : ℂ) (F : EuclideanSpace ℂ (Gs (spins S 0 b))), (σ = 1 ∨ σ = -1) ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ‖g‖ ≤ 1 / √(bigL 0 b) ∧
        (∀ q : Gs (spins S 0 b), ‖F q - (α * wf p (nu q.1) * Middle.col S r.1 σ (q.1.1 - q.1.2) + β * wf (-p) (nu q.1) * Middle.col S r.1 (-σ) (q.1.1 - q.1.2))‖ ≤ C * (1 / nu q.1 + 1 / √(bigM 0 b))) ∧
        ‖ψ - g • U F‖ ^ 2 ≤ C * bigM 0 b ^ (-(1 / 4) : ℝ) := by
  obtain ⟨s0, hs0⟩ := hS2
  have hp : HasPattern 0 0 0 (0 : ℕ) 0 0 0 := by unfold HasPattern; simp
  obtain ⟨e, -, hu0, h⟩ := Count.cluster_wave (m := 0) (dn := 0) (lam := 0) hS (by omega) (by simp) (by simp)
  obtain rfl : r = (e i).1 := hu0 i r hr.1 ((ThreePairings.Word.bigM_tendsto 0).frequently hr.2.frequently)
  obtain ⟨J, -, C, hC, B₀, h⟩ := h i
  obtain ⟨hR0, hR, hR2⟩ := (e i).2
  have hL := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto 0)
  refine ⟨hR0, hR, hR2, 2 * (√C + 1) + C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop B₀, hL.eventually_ge_atTop (C + 1), eventually_ge_atTop 1] with b hb hbL hb1
  have hbL' : C + 1 ≤ Real.log (bigM 0 b) := hbL
  obtain ⟨-, p, hp0, heq, -, W, hW, -, -, hN, hu, -⟩ := h (b + 0) (b + 0) (b + 0) (b + 0) (pattern_shift hp b) (hb.trans le_secondSmallest) (bigM 0 b) rfl
  refine ⟨p, ⟨hp0, ?_⟩, fun ψ hψ U hU => ?_⟩
  · rw [← bigM_zero]; exact heq
  have hLp : 0 < bigL 0 b := by unfold bigL; linarith
  have hM1 : 0 < bigM 0 b := by
    by_contra hc
    have h1 : Real.log (bigM 0 b) = Real.log (-(bigM 0 b)) := (Real.log_neg_eq_log _).symm
    have h2 : (0 : ℝ) ≤ HalfStrip.secondSmallest (b + 0) (b + 0) (b + 0) (b + 0) := Nat.cast_nonneg _
    unfold bigM at hc; linarith
  obtain ⟨N, hN'⟩ : ∃ N : ℝ, N = ∑ s : gridSite S (b + 0) (b + 0) (b + 0) (b + 0), ‖W s‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN'] at hN hu
  have hNL : bigL 0 b ≤ N := by
    have h1 := (abs_le.1 hN).1
    have h2 := kappa_pos S (e i).1.1
    have h3 : Real.log (bigM 0 b) ≤ kappa S (e i).1.1 * Real.log (bigM 0 b) := le_mul_of_one_le_left (by linarith) h2
    unfold bigL; linarith
  -- the function of the state, with the sign of the level
  obtain ⟨k, u, hu1, hu2, hu3⟩ : ∃ (k : ℕ) (u : Gs (spins S 0 b) → ℂ), U (ung (spins S 0 b) u) = ψ ∧ ∑ s, ‖u s‖ ^ 2 = 1 ∧
      ∀ s : gridSite S (b + 0) (b + 0) (b + 0) (b + 0), ∑ s' : gridSite S (b + 0) (b + 0) (b + 0) (b + 0), (gridMatrix 2 2 S (b + 0) (b + 0) (b + 0) (b + 0) s s' : ℂ) * ((-1) ^ (k * dia S s') * u s') =
        level (gridMatrix 2 2 S (b + 0) (b + 0) (b + 0) (b + 0)) i * ((-1) ^ (k * dia S s) * u s) := by
    rcases hψ with hψ | hψ
    · obtain ⟨u, rfl⟩ := hU.exists_fun hψ.1
      have h6 := (hU.eigen _ u).2 hψ.2.2
      refine ⟨0, u, rfl, by rw [← ung_norm, ← U.norm_map, hψ.2.1, one_pow], fun s => ?_⟩
      simp only [zero_mul, pow_zero, one_mul]
      exact h6 s
    · obtain ⟨u, rfl⟩ := hU.exists_fun hψ.1
      have h6 := (hU.eigen _ u).2 hψ.2.2
      refine ⟨1, u, rfl, by rw [← ung_norm, ← U.norm_map, hψ.2.1, one_pow], fun s => ?_⟩
      simp only [one_mul]
      exact Count.flip_eigen hS (fun s => (h6 s).trans (by push_cast; rfl)) s
  have sg : ∀ n : ℕ, ‖(-1 : ℂ) ^ n‖ = 1 := fun n => by rw [norm_pow, norm_neg, norm_one, one_pow]
  have sq : ∀ n : ℕ, (-1 : ℂ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  obtain ⟨ζ, z1, z2⟩ := hu (fun s => (-1) ^ (k * dia S s) * u s) hu3 ((sum_congr rfl fun s _ => by rw [norm_mul, sg, one_mul]).trans hu2)
  have hN0 : 0 < N := hLp.trans_le hNL
  refine ⟨(-1) ^ k, alphaW S (e i).1.1 0 p (bigM 0 b), betaW p (bigM 0 b), ζ * ((√N)⁻¹ : ℝ), WithLp.toLp 2 fun q => star (chi S q.1) * ((-1) ^ (k * dia S q) * W q.1), ?_,
    norm_alphaW _ _ _ hp0.1 _, norm_betaW _ _, ?_, fun q => ?_, ?_⟩
  · rcases Nat.even_or_odd k with hk | hk
    · exact Or.inl hk.neg_one_pow
    · exact Or.inr hk.neg_one_pow
  · rw [norm_mul, z1, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
    exact inv_anti₀ (Real.sqrt_pos.2 hLp) (Real.sqrt_le_sqrt hNL)
  · have hnu : 1 / 2 < nu q.1 := site_pos hS q.2
    have hnu0 : 0 < nu q.1 := by linarith
    have w1 := flat_wave hS (e i).1.1 0 p hM1 q.2
    have e1 : (alphaW S (e i).1.1 0 p (bigM 0 b)) * wf p (nu q.1) * Middle.col S (e i).1.1 ((-1) ^ k) (q.1.1 - q.1.2) + betaW p (bigM 0 b) * wf (-p) (nu q.1) * Middle.col S (e i).1.1 (-(-1) ^ k) (q.1.1 - q.1.2) =
        star (chi S q.1) * ((-1) ^ (k * dia S q) * flat S (e i).1.1 0 p (bigM 0 b) q.1) := by
      have c1 := dia_col S (e i).1.1 1 k q.1
      have c2 := dia_col S (e i).1.1 (-1) k q.1
      rw [mul_one] at c1
      rw [mul_neg_one] at c2
      rw [wf_wave S _ p _ _ hnu0] at w1
      rw [← c1, ← c2]; linear_combination (-(-1) ^ (k * dia S q)) * w1
    have hchi : ‖star (chi S q.1)‖ = 1 := by rw [norm_star]; unfold ConservedQuantity.chi; rw [norm_pow, Complex.norm_I, one_pow]
    change ‖star (chi S q.1) * ((-1) ^ (k * dia S q) * W q.1) - _‖ ≤ _
    rw [e1, ← mul_sub, ← mul_sub, norm_mul, norm_mul, hchi, sg, one_mul, one_mul]
    have h5 := hW q.1 q.2
    have h6 : Mode.row q.1 = nu q.1 := by unfold Mode.row Middle.nu; ring
    rw [h6] at h5
    have h7 : nu q.1 ^ (-(5 / 2) : ℝ) ≤ 4 * (1 / nu q.1) ^ 2 := by
      have h8 : nu q.1 ^ (-(5 / 2) : ℝ) = (1 / nu q.1) ^ 2 * (√(nu q.1))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hnu0.le, one_div, ← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hnu0.le, ← Real.rpow_add hnu0]; norm_num
      have h9 : (√(nu q.1))⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (Real.sqrt_pos.2 hnu0) (by norm_num)]
        exact Real.le_sqrt_of_sq_le (by linarith)
      rw [h8, mul_comm]; exact mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
    have t0 : 0 ≤ 1 / nu q.1 := by positivity
    have t1 : 0 ≤ 1 / √(bigM 0 b) := by positivity
    have t2 : (1 / √(bigM 0 b)) ^ 2 = 1 / bigM 0 b := by rw [div_pow, one_pow, Real.sq_sqrt hM1.le]
    refine le_of_sq_le_sq (h5.trans ?_) (by positivity)
    rw [← t2]
    calc C * (nu q.1 ^ (-(5 / 2) : ℝ) + (1 / √(bigM 0 b)) ^ 2) ≤ C * (4 * (1 / nu q.1 + 1 / √(bigM 0 b)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          nlinarith [mul_nonneg t0 t1, sq_nonneg (1 / √(bigM 0 b))]
      _ = (2 * √C * (1 / nu q.1 + 1 / √(bigM 0 b))) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
      _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
  · have e2 : ψ - (ζ * ((√N)⁻¹ : ℝ)) • U (WithLp.toLp 2 fun q => star (chi S q.1) * ((-1) ^ (k * dia S q) * W q.1)) =
        U (ung (spins S 0 b) fun s => u s - ζ * ((√N)⁻¹ : ℝ) * ((-1) ^ (k * dia S s) * W s.1)) := by
      rw [← hu1, ← map_smul, ← map_sub]
      congr 1
      ext s
      change star (chi S s.1) * u s - ζ * ((√N)⁻¹ : ℝ) * (star (chi S s.1) * _) = star (chi S s.1) * (u s - _)
      ring
    rw [e2, U.norm_map, ung_norm]
    have hMp : 0 ≤ bigM 0 b ^ (-(1 / 4) : ℝ) := by positivity
    refine le_trans (le_of_eq (sum_congr rfl fun s _ => ?_)) (z2.trans (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg C]) hMp))
    congr 1
    rw [← one_mul ‖u s - _‖, ← sg (k * dia S s), ← norm_mul]
    congr 1
    linear_combination (-(ζ * ((√N)⁻¹ : ℝ) * W s.1)) * sq (k * dia S s)

end ConservedQuantity.Digam
