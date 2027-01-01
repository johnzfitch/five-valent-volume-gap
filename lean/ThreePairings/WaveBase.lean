/-
"The Three Pairings on One State" (`pairings.tex`), Lemma "The wave", in the good order of the outer spins: explicit vectors near all eigenvectors at the fixed levels, and the
limits of their scalar products with a cut in the spin `l₂₃` (`good_wave`).
-/
import ThreePairings.Levels
import ThreePairings.WaveIso
import ThreePairings.WaveLimit
import ThreePairings.WordOver
import TwoReflections.CountMain

namespace ThreePairings.Wave

open Matrix HalfStrip ConservedQuantity ConservedQuantity.Middle TwoReflections TwoReflections.Mode Filter Topology MeasureTheory PhaseRule ThreePairings.Word
open VolumeGap hiding ph ph_mul

variable {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ}

/-- The record of a level is unique. -/
lemma record_unique (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) {i : ℕ} {r r' : ℕ × ℕ} (h : IsRecordOf S d m dn lam i r) (h' : IsRecordOf S d m dn lam i r') : r = r' := by
  by_contra hne
  have hL := Real.tendsto_log_atTop.comp (bigM_tendsto d)
  have key : ∀ r : ℕ × ℕ, IsRecordOf S d m dn lam i r → ∀ᶠ b in atTop, predictedLevel S m dn lam (bigM d b) i = Count.pred S m dn lam (Real.log (bigM d b)) r := fun r hr => by
    filter_upwards [hr.2, hL.eventually (Count.pred_spec (S := S) (m := m) (dn := dn) (lam := lam) r), (bigM_tendsto d).eventually_gt_atTop 0] with b h1 h2 h3
    refine h2.2 _ ?_
    rw [Function.comp_apply, Real.exp_log h3]; exact h1
  have k1 := key r h
  have k2 := key r' h'
  rcases Count.sep_records (S := S) (m := m) hn hpar h.1 h'.1 hne with h4 | h4
  · obtain ⟨b, h5, h6, h7⟩ := ((hL.eventually h4.lt).and (k1.and k2)).exists
    rw [Function.comp_apply, ← h6, ← h7] at h5; exact lt_irrefl _ h5
  · obtain ⟨b, h5, h6, h7⟩ := ((hL.eventually h4.lt).and (k1.and k2)).exists
    rw [Function.comp_apply, ← h6, ← h7] at h5; exact lt_irrefl _ h5

/-- The frequency times the logarithm. -/
lemma freq_limit {M p : ℕ → ℝ} {R j : ℕ} (hM : Tendsto M atTop atTop) (hp : ∀ᶠ b in atTop, p b ∈ Set.Ioo (0 : ℝ) 1 ∧
      p b * Real.log (M b) - 2 * gammaPhase (S / 2) (p b) + phase (triple m dn lam) (R / 2) (p b) = Real.pi * (j + 1 - delta m dn lam R / 2)) :
    Tendsto (fun b => p b * Real.log (M b)) atTop (𝓝 (Real.pi * (j + 1 - delta m dn lam R / 2))) := by
  have hL := Real.tendsto_log_atTop.comp hM
  obtain ⟨h0, -, K, hK0, hK⟩ := Count.psi_facts S m dn lam R
  set T := Real.pi * ((j : ℝ) + 1 - delta m dn lam R / 2)
  have h1 : ∀ᶠ b in atTop, |p b * Real.log (M b) - T| ≤ K * (|T| + K) / Real.log (M b) := by
    filter_upwards [hp, hL.eventually_gt_atTop 0] with b ⟨h2, h3⟩ h4
    have h4' : 0 < Real.log (M b) := h4
    have h5 := hK 0 ⟨le_rfl, zero_le_one⟩ (p b) ⟨h2.1.le, h2.2.le⟩
    rw [h0, sub_zero, sub_zero, abs_of_pos h2.1] at h5
    have h6 : p b * Real.log (M b) - T = -Count.psi S m dn lam R (p b) := by unfold Count.psi; linarith
    have h7 : p b * Real.log (M b) ≤ |T| + K := by
      have := (abs_le.1 h5).1
      have := le_abs_self T
      nlinarith [h2.2]
    rw [h6, abs_neg, mul_div_assoc]
    exact h5.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ h4').2 h7) hK0.le)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h1 (tendsto_const_nhds.div_atTop hL)

/-- The normalised explicit wave as a function on the grid. -/
noncomputable def wv (S : ℕ) (lam : ℤ) (R k : ℕ) (p M : ℝ) (s : ℤ × ℤ) : ℂ :=
  (-1) ^ (k * dia S s) * (((√(2 * kappa S R * Real.log M))⁻¹ : ℝ) * flat S R lam p M s)

/-- The scalar products of two explicit waves with a cut. -/
lemma wave_inner (hS : 0 < S) (hn : dn % 2 = S % 2) (hp : HasPattern m dn lam (d 0) (d 1) (d 2) (d 3)) (R R' : ℕ) (k k' : ℕ) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1)
    {U : ∀ b, EuclideanSpace ℂ (Gs (spins S d b)) →ₗᵢ[ℂ] Sp (spins S d b)} (hU : ∀ b, IsIso (spins S d b) (U b)) {p p' : ℕ → ℝ}
    (h1 : ∀ᶠ b in atTop, p b ∈ Set.Ioo (0 : ℝ) 1) (h1' : ∀ᶠ b in atTop, p' b ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun b => inner ℂ (U b (ung (spins S d b) fun s => wv S lam R k (p b) (bigM d b) s)) (G S d b 0 (le c) (U b (ung (spins S d b) fun s => wv S lam R' k' (p' b) (bigM d b) s))) -
      nsum S R R' lam (p b) (p' b) (bigM d b) (k + k') c) atTop (𝓝 0) := by
  obtain ⟨C, C₁, hC, h⟩ := grid_cut (m := m) (lam := lam) hS hn R R'
  have hL := Real.tendsto_log_atTop.comp (bigM_tendsto d)
  have hκ : 0 < kappa S R := one_pos.trans_le (kappa_pos S R)
  have hκ' : 0 < kappa S R' := one_pos.trans_le (kappa_pos S R')
  have lim : Tendsto (fun b => (√(2 * kappa S R * Real.log (bigM d b)))⁻¹ * (√(2 * kappa S R' * Real.log (bigM d b)))⁻¹ * C) atTop (𝓝 0) := by
    have t : ∀ κ : ℝ, 0 < κ → Tendsto (fun b => (√(2 * κ * Real.log (bigM d b)))⁻¹) atTop (𝓝 0) := fun κ hκ =>
      (Real.tendsto_sqrt_atTop.comp (hL.const_mul_atTop (show 0 < 2 * κ by positivity))).inv_tendsto_atTop
    have := ((t _ hκ).mul (t _ hκ')).mul_const C
    simpa using this
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [h1, h1', fine_ev S d, rpow_small (d := d) (p := c - 1) (by linarith [hc.2]) (ε := 1 / 2) (by norm_num), (bigM_tendsto d).eventually_ge_atTop (2 * C₁)]
    with b hb hb' hf hs hM
  set M := bigM d b with hMd
  have hM1 : 1 < M := hf.1
  have hM0 : 0 < M := by linarith
  have hY : M ^ c + C₁ ≤ M := by
    have e : M ^ (c - 1) = M ^ c / M := by rw [Real.rpow_sub hM0, Real.rpow_one]
    rw [e, div_le_iff₀ hM0] at hs
    linarith
  have hg := h (b + d 0) (b + d 1) (b + d 2) (b + d 3) (pattern_shift hp b) (p b) (p' b) (alphaW S R lam (p b) M) (betaW (p b) M) (alphaW S R' lam (p' b) M) (betaW (p' b) M)
    ((-1) ^ (k + k')) (M ^ c) hb hb' (norm_alphaW _ _ _ hb.1 _) (norm_betaW _ _) (norm_alphaW _ _ _ hb'.1 _) (norm_betaW _ _) (by rw [abs_pow, abs_neg, abs_one, one_pow])
    (Real.one_le_rpow hM1.le hc.1) hY
  set ν := (√(2 * kappa S R * Real.log M))⁻¹ * (√(2 * kappa S R' * Real.log M))⁻¹ with hν
  have hν0 : 0 ≤ ν := by positivity
  have e1 : inner ℂ (U b (ung (spins S d b) fun s => wv S lam R k (p b) M s)) (G S d b 0 (le c) (U b (ung (spins S d b) fun s => wv S lam R' k' (p' b) M s))) =
      (ν : ℂ) * ∑ q ∈ gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3), (if 1 + (q.1 : ℝ) / 2 ≤ M ^ c then ((((-1) ^ (k + k')) ^ dia S q : ℝ) : ℂ) *
        ((starRingEnd ℂ) (wave S R (p b) (alphaW S R lam (p b) M) (betaW (p b) M) q) * wave S R' (p' b) (alphaW S R' lam (p' b) M) (betaW (p' b) M) q) else 0) := by
    have e2 := (hU b).pair (fun l => le c (observable (spins S d b) M 0 l)) (ung (spins S d b) fun s => wv S lam R' k' (p' b) M s)
    have e3 : G S d b 0 (le c) (U b (ung (spins S d b) fun s => wv S lam R' k' (p' b) M s)) = U b (WithLp.toLp 2 fun q : Gs (spins S d b) =>
      le c (observable (spins S d b) M 0 ((q.1.1 : ℝ) / 2)) * (ung (spins S d b) fun s => wv S lam R' k' (p' b) M s) q) := e2
    rw [e3, LinearIsometry.inner_map_map, PiLp.inner_apply, Finset.mul_sum]
    refine (Finset.sum_coe_sort (gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3)) (fun q : ℤ × ℤ => inner ℂ (star (ConservedQuantity.chi S q) * wv S lam R k (p b) M q)
      (le c (observable (spins S d b) M 0 ((q.1 : ℝ) / 2)) * (star (ConservedQuantity.chi S q) * wv S lam R' k' (p' b) M q)))).trans (Finset.sum_congr rfl fun q hq => ?_)
    have w1 := flat_wave hS R lam (p b) hM0 hq
    have w2 := flat_wave hS R' lam (p' b) hM0 hq
    have q0 := mem_gridSite.1 hq
    have l0 : (0 : ℝ) ≤ (q.1 : ℝ) / 2 := by
      have h3 : (0 : ℤ) ≤ q.1 := by omega
      have : (0 : ℝ) ≤ q.1 := by exact_mod_cast h3
      linarith
    have l1 : (q.1 : ℝ) / 2 ≤ top S d b 0 := by
      have h3 : q.1 ≤ ((b + d 0 : ℕ) : ℤ) + ((b + d 1 : ℕ) : ℤ) := q0.1.2.2.1
      have h4 : (q.1 : ℝ) ≤ ((b + d 0 : ℕ) : ℝ) + ((b + d 1 : ℕ) : ℝ) := by exact_mod_cast h3
      change _ ≤ (((b + d 0 : ℕ) : ℝ) + ((b + d 1 : ℕ) : ℝ)) / 2
      linarith
    have cut : observable (spins S d b) M 0 ((q.1 : ℝ) / 2) ≤ c ↔ 1 + (q.1 : ℝ) / 2 ≤ M ^ c := obs_le_iff S d hM1 0 l0 l1 c
    have f1 : star (ConservedQuantity.chi S q) * wv S lam R k (p b) M q = (-1) ^ (k * dia S q) * (((√(2 * kappa S R * Real.log M))⁻¹ : ℝ) *
        wave S R (p b) (alphaW S R lam (p b) M) (betaW (p b) M) q) := by rw [← w1]; unfold wv; ring
    have f2 : star (ConservedQuantity.chi S q) * wv S lam R' k' (p' b) M q = (-1) ^ (k' * dia S q) * (((√(2 * kappa S R' * Real.log M))⁻¹ : ℝ) *
        wave S R' (p' b) (alphaW S R' lam (p' b) M) (betaW (p' b) M) q) := by rw [← w2]; unfold wv; ring
    rw [f1, f2, RCLike.inner_apply]
    simp only [map_mul, map_pow, map_neg, map_one, Complex.conj_ofReal]
    split_ifs with hq2
    · rw [le_of_le (cut.2 hq2), hν]
      push_cast
      rw [← pow_mul, add_mul, pow_add]; ring
    · rw [Word.le_of_lt (not_le.1 fun h => hq2 (cut.1 h))]; ring
  rw [e1]
  unfold nsum
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hν0]
  exact mul_le_mul_of_nonneg_left hg hν0

end ThreePairings.Wave
