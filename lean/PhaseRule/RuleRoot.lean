/-
The approximate level of one record for large `L`: existence, uniqueness, and the leading term. Two levels whose equations have different analytic
germs separate by a power of `1 / L`.
-/
import PhaseRule.Phase
import PhaseRule.RuleBeta

namespace PhaseRule.Rule

open Filter Topology Set FreeEnd

/-- The phase vanishes at zero, is continuous, and has a Lipschitz bound on `[0, 1]`. -/
lemma phase_facts (D : Fin 3 → ℝ) (r : ℝ) : phase D r 0 = 0 ∧ Continuous (phase D r) ∧
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |phase D r p' - phase D r p| ≤ M * |p' - p| := by
  obtain ⟨g, h1, -, h3, -⟩ := PhaseAux.exists_odd_extension D r
  have h4 : phase D r = g := funext h3
  refine ⟨by simp [phase], ?_, ?_⟩
  · rw [h4]
    exact continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  · have h5 : Continuous (deriv g) := continuous_iff_continuousAt.2 fun x => (h1 x).deriv.continuousAt
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) h5.continuousOn
    refine ⟨max M 1, lt_max_of_lt_right one_pos, fun p hp p' hp' => ?_⟩
    rw [h4]
    exact (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (fun x _ => (h1 x).differentiableAt)
      (fun x hx => (hM x hx).trans (le_max_left _ _)) hp hp'

section Root

variable {φ : ℝ → ℝ} {M T : ℝ}

lemma root_bound (h0 : φ 0 = 0) (hM : ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |φ p' - φ p| ≤ M * |p' - p|) {L p : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (h : p * L + φ p = T) : |p * L - T| ≤ M * p := by
  have h1 := hM 0 (by simp) p ⟨hp.1.le, hp.2.le⟩
  rw [h0, sub_zero, sub_zero, abs_of_pos hp.1] at h1
  rwa [show p * L - T = -φ p by linarith, abs_neg]

lemma root_unique (hM : ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |φ p' - φ p| ≤ M * |p' - p|) {L p p' : ℝ} (hL : M < L)
    (hp : p ∈ Ioo (0 : ℝ) 1) (hp' : p' ∈ Ioo (0 : ℝ) 1) (h : p * L + φ p = T) (h' : p' * L + φ p' = T) : p = p' := by
  have h1 := hM p ⟨hp.1.le, hp.2.le⟩ p' ⟨hp'.1.le, hp'.2.le⟩
  have h2 : φ p' - φ p = -((p' - p) * L) := by linarith
  rw [h2, abs_neg, abs_mul] at h1
  have h4 : |p' - p| * (L - M) ≤ 0 := by nlinarith [le_abs_self L, abs_nonneg (p' - p)]
  have h5 : |p' - p| = 0 := le_antisymm (by nlinarith [abs_nonneg (p' - p)]) (abs_nonneg _)
  linarith [abs_eq_zero.1 h5]

lemma root_exists (hc : Continuous φ) (h0 : φ 0 = 0) (hM : ∀ p ∈ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1, |φ p' - φ p| ≤ M * |p' - p|) (hT : 0 < T)
    {L : ℝ} (hL : M + T < L) : ∃ p ∈ Ioo (0 : ℝ) 1, p * L + φ p = T := by
  have h1 := hM 0 (by simp) 1 (by simp)
  rw [h0, sub_zero, sub_zero, abs_one, mul_one] at h1
  have h2 := (abs_le.1 h1).1
  exact intermediate_value_Ioo (f := fun p => p * L + φ p) zero_le_one (by fun_prop) ⟨by simpa [h0] using hT, by simp only [one_mul]; linarith⟩

end Root

section Levels

variable {m dn : ℕ} {lam : ℤ}

open Classical in
/-- The approximate level of the record, for large `L`. -/
noncomputable def approx (m dn : ℕ) (lam : ℤ) (L : ℝ) (q : ℕ × ℕ) : ℝ := if h : ∃ y, IsApprox m dn lam L q y then h.choose else 0

lemma approx_spec (q : ℕ × ℕ) :
    ∀ᶠ L in atTop, IsApprox m dn lam L q (approx m dn lam L q) ∧ ∀ y, IsApprox m dn lam L q y → y = approx m dn lam L q := by
  obtain ⟨h0, hc, M, -, hM⟩ := phase_facts (triple m dn lam) (q.1 / 2)
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  filter_upwards [eventually_gt_atTop (M + target m dn lam q)] with L hL
  obtain ⟨p, hp, h1⟩ := root_exists hc h0 hM hT hL
  have hex : ∃ y, IsApprox m dn lam L q y := ⟨_, p, hp, rfl, h1⟩
  have h2 : IsApprox m dn lam L q (approx m dn lam L q) := by
    rw [approx, dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨h2, fun y hy => ?_⟩
  obtain ⟨p₁, hp₁, h3, h4⟩ := h2
  obtain ⟨p₂, hp₂, h5, h6⟩ := hy
  rw [h3, h5, root_unique hM (by linarith) hp₁ hp₂ h4 h6]

/-- The approximate level through its root: the equation and the leading term. -/
lemma approx_root (q : ℕ × ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ L in atTop, ∃ p ∈ Ioo (0 : ℝ) 1, approx m dn lam L q = q.1 * p ∧
    p * L + phase (triple m dn lam) (q.1 / 2) p = target m dn lam q ∧ |p * L - target m dn lam q| ≤ M / L := by
  obtain ⟨h0, hc, M, hM0, hM⟩ := phase_facts (triple m dn lam) (q.1 / 2)
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  refine ⟨M * (2 * target m dn lam q), by positivity, ?_⟩
  filter_upwards [approx_spec q, eventually_gt_atTop (2 * M)] with L hs hL
  obtain ⟨⟨p, hp, h1, h2⟩, -⟩ := hs
  have h2 : p * L + phase (triple m dn lam) (q.1 / 2) p = target m dn lam q := h2
  have h3 := root_bound h0 hM hp h2
  refine ⟨p, hp, h1, h2, h3.trans ?_⟩
  have hL0 : 0 < L := by linarith
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ hL0).2 ?_) hM0.le
  have h4 := (abs_le.1 h3).2
  nlinarith [hp.1]

lemma tendsto_approx (q : ℕ × ℕ) : Tendsto (fun L => L * approx m dn lam L q) atTop (𝓝 (beta m dn lam q)) := by
  obtain ⟨M, hM, h⟩ := approx_root (m := m) (dn := dn) (lam := lam) q
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun L : ℝ => q.1 * (M / L)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_mul (q.1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h] with L hs
  obtain ⟨p, -, h2, -, h3⟩ := hs
  rw [h2, beta_eq, Real.norm_eq_abs, show L * (q.1 * p) - q.1 * target m dn lam q = q.1 * (p * L - target m dn lam q) by ring, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)

end Levels

/-- The separation of two roots, with the sign of the difference of the germs given. -/
lemma sep_of_sign {h h' : ℝ → ℝ} (ha' : AnalyticAt ℝ h' 0) {n : ℕ} {k : ℝ} (hk : 0 < k) (hD : ∀ᶠ y in 𝓝[>] 0, k * y ^ n ≤ h y - h' y)
    {y y' : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (he : ∀ᶠ L in atTop, L * y L + h (y L) = b) (he' : ∀ᶠ L in atTop, L * y' L + h' (y' L) = b)
    (ht : Tendsto (fun L => L * y L) atTop (𝓝 b)) (ht' : Tendsto (fun L => L * y' L) atTop (𝓝 b)) :
    ∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, y L + a / L ^ n ≤ y' L := by
  have hz : ∀ {z : ℝ → ℝ}, Tendsto (fun L => L * z L) atTop (𝓝 b) → Tendsto z atTop (𝓝 0) := fun {z} hz => by
    have h1 := hz.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    field_simp
  obtain ⟨K, s, hs, hK⟩ := (ha'.contDiffAt (n := 1)).exists_lipschitzOnWith
  have h1 : ∀ᶠ L in atTop, b / 2 < L * y L := ht.eventually_const_lt (by linarith)
  have h2 : Tendsto y atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hz ht, by
    filter_upwards [h1, eventually_gt_atTop 0] with L h3 h4
    exact pos_of_mul_pos_right (by linarith : 0 < L * y L) h4.le⟩
  refine ⟨n + 1, k * (b / 2) ^ n / 2, by positivity, ?_⟩
  filter_upwards [he, he', h1, h2.eventually hD, (hz ht).eventually hs, (hz ht').eventually hs, eventually_gt_atTop (K : ℝ), eventually_gt_atTop 0]
    with L h3 h4 h5 h6 h7 h8 h9 h10
  have h11 := hK.dist_le_mul _ h8 _ h7
  rw [Real.dist_eq, Real.dist_eq] at h11
  have hy : b / 2 / L < y L := (div_lt_iff₀ h10).2 (by linarith)
  have h12 : k * (b / 2 / L) ^ n ≤ h (y L) - h' (y L) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy.le n) hk.le).trans h6
  have h13 : 0 < k * (b / 2 / L) ^ n := by positivity
  have h14 : y L < y' L := by
    by_contra! hle
    rw [abs_of_nonpos (sub_nonpos.2 hle)] at h11
    nlinarith [(abs_le.1 h11).2]
  rw [abs_of_pos (sub_pos.2 h14)] at h11
  have h15 : k * (b / 2 / L) ^ n ≤ 2 * L * (y' L - y L) := by nlinarith [(abs_le.1 h11).2]
  have h16 : k * (b / 2) ^ n / 2 / L ^ (n + 1) = k * (b / 2 / L) ^ n / (2 * L) := by
    rw [div_pow (b / 2), pow_succ]
    field_simp
  rw [h16, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  linarith

/-- Two roots with the same leading term and different analytic germs separate by a power of `1 / L`. -/
lemma sep_of_germs {h h' : ℝ → ℝ} (ha : AnalyticAt ℝ h 0) (ha' : AnalyticAt ℝ h' 0) (hne : ¬ ∀ᶠ y in 𝓝 0, h y - h' y = 0)
    {y y' : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (he : ∀ᶠ L in atTop, L * y L + h (y L) = b) (he' : ∀ᶠ L in atTop, L * y' L + h' (y' L) = b)
    (ht : Tendsto (fun L => L * y L) atTop (𝓝 b)) (ht' : Tendsto (fun L => L * y' L) atTop (𝓝 b)) :
    (∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, y L + a / L ^ n ≤ y' L) ∨ ∃ (n : ℕ) (a : ℝ), 0 < a ∧ ∀ᶠ L in atTop, y' L + a / L ^ n ≤ y L := by
  obtain ⟨n, k, hk, hk0, hkD⟩ := (ha.fun_sub ha').exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  simp only [sub_zero, smul_eq_mul] at hkD
  rcases hk0.lt_or_gt with h1 | h1
  · refine .inr (sep_of_sign (h := h') (h' := h) (n := n) (k := -(k 0) / 2) ha (by linarith) ?_ hb he' he ht' ht)
    filter_upwards [nhdsWithin_le_nhds hkD, nhdsWithin_le_nhds (hk.continuousAt.eventually_lt_const (show k 0 < k 0 / 2 by linarith)),
      self_mem_nhdsWithin] with x h2 h3 h4
    have := pow_pos (show (0 : ℝ) < x from h4) n
    nlinarith
  · refine .inl (sep_of_sign (h := h) (h' := h') (n := n) (k := k 0 / 2) ha' (by linarith) ?_ hb he he' ht ht')
    filter_upwards [nhdsWithin_le_nhds hkD, nhdsWithin_le_nhds (hk.continuousAt.eventually_const_lt (show k 0 / 2 < k 0 by linarith)),
      self_mem_nhdsWithin] with x h2 h3 h4
    have := pow_pos (show (0 : ℝ) < x from h4) n
    nlinarith

end PhaseRule.Rule
