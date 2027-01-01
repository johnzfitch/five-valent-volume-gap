/-
The argument of `Q` on the vertical line through a frequency: `Q(κ) = (-1)^δ e^{2iφ(p)} conj Q(κ)` for `κ = r + ip`, `p > 0`.
-/
import PhaseRule.Phase

namespace PhaseRule.Rule

open Complex Filter Topology ComplexConjugate

variable (D : Fin 3 → ℝ)

lemma calG_conj (z : ℂ) : calG D (conj z) = conj (calG D z) := by
  have h1 : (1 + conj z) = conj (1 + z) := by simp
  have h2 : ∀ i, (1 + D i + conj z) / 2 = conj ((1 + D i + z) / 2) := fun i => by simp [map_ofNat]
  simp only [calG, h1, h2, Gamma_conj]
  simp

lemma bigQ_conj (z : ℂ) : bigQ D (conj z) = conj (bigQ D z) := by
  rw [bigQ, bigQ, ← map_neg, calG_conj, calG_conj, map_div₀]

/-- The quotient `Q(r + ip) / Q(r - ip)`. -/
noncomputable def quot (r p : ℝ) : ℂ := bigQ D (r + p * I) / bigQ D (r - p * I)

lemma im_ne {r p : ℝ} (hp : 0 < p) : ((r : ℂ) + p * I).im ≠ 0 := by simpa using hp.ne'

lemma im_ne' {r p : ℝ} (hp : 0 < p) : ((r : ℂ) - p * I).im ≠ 0 := by simpa using hp.ne'

lemma conj_line (r p : ℝ) : conj ((r : ℂ) + p * I) = r - p * I := by simp; ring

lemma quot_mul (r : ℝ) {p : ℝ} (hp : 0 < p) : bigQ D (r + p * I) = quot D r p * conj (bigQ D (r + p * I)) := by
  rw [← bigQ_conj, conj_line, quot, div_mul_cancel₀ _ (PhaseAux.bigQ_ne_zero D (im_ne' hp))]

/-- The limit of the quotient at the real axis is the sign of the order. -/
lemma tendsto_quot (r : ℝ) {e : ℤ} (he : meromorphicOrderAt (bigQ D) (r : ℂ) = e) :
    Tendsto (quot D r) (𝓝[>] 0) (𝓝 ((-1) ^ e)) := by
  have h1 := (PhaseAux.order_bigQ D r).1
  obtain ⟨k, hk, hk0, h3⟩ := (meromorphicOrderAt_eq_int_iff h1).1 he
  have hline : ∀ s : ℂ, Tendsto (fun p : ℝ => (r : ℂ) + p * s) (𝓝[>] 0) (𝓝 (r : ℂ)) := fun s => by
    have : Continuous fun p : ℝ => (r : ℂ) + p * s := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl : ∀ s : ℂ, s ≠ 0 → Tendsto (fun p : ℝ => (r : ℂ) + p * s) (𝓝[>] 0) (𝓝[≠] (r : ℂ)) := fun s hs => by
    refine tendsto_nhdsWithin_iff.2 ⟨hline s, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with p hp h
    have hp : 0 < p := hp
    simp [hs, hp.ne'] at h
  have h4 := (hl I I_ne_zero).eventually h3
  have h5 := (hl (-I) (neg_ne_zero.2 I_ne_zero)).eventually h3
  have h6 : Tendsto (fun p : ℝ => (-1 : ℂ) ^ e * (k (r + p * I) / k (r + p * (-I)))) (𝓝[>] 0) (𝓝 ((-1) ^ e * (k r / k r))) :=
    tendsto_const_nhds.mul ((hk.continuousAt.tendsto.comp (hline I)).div (hk.continuousAt.tendsto.comp (hline (-I))) hk0)
  rw [div_self hk0, mul_one] at h6
  refine h6.congr' ?_
  filter_upwards [h4, h5, self_mem_nhdsWithin] with p h7 h8 hp
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < p from hp).ne'
  rw [quot, show (r : ℂ) - p * I = r + p * (-I) by ring, h7, h8, add_sub_cancel_left, add_sub_cancel_left, smul_eq_mul, smul_eq_mul,
    mul_div_mul_comm, ← div_zpow, mul_neg, div_neg, div_self (mul_ne_zero hp I_ne_zero)]

lemma quot_eq (r : ℝ) {e : ℤ} (he : meromorphicOrderAt (bigQ D) (r : ℂ) = e) {p : ℝ} (hp : 0 < p) :
    quot D r p = (-1) ^ e * exp (2 * phase D r p * I) := by
  obtain ⟨g, h1, -, h3, h4⟩ := PhaseAux.exists_odd_extension D r
  set v : ℝ → ℂ := fun p => quot D r p * exp (-(2 * phase D r p * I)) with hv
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt v 0 x := fun x hx => by
    have hx : 0 < x := hx
    have ha := (PhaseAux.analyticAt_bigQ D (im_ne (r := r) hx)).differentiableAt.hasDerivAt
    have hb := (PhaseAux.analyticAt_bigQ D (im_ne' (r := r) hx)).differentiableAt.hasDerivAt
    have hn := PhaseAux.bigQ_ne_zero D (im_ne (r := r) hx)
    have hn' := PhaseAux.bigQ_ne_zero D (im_ne' (r := r) hx)
    have hl : HasDerivAt (fun p : ℝ => (r : ℂ) + p * I) I x := by
      simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const I).const_add (r : ℂ)
    have hl' : HasDerivAt (fun p : ℝ => (r : ℂ) - p * I) (-I) x := by
      simpa using ((hasDerivAt_id' x).ofReal_comp.mul_const I).const_sub (r : ℂ)
    have ha' : HasDerivAt (fun p : ℝ => bigQ D (r + p * I)) (I * deriv (bigQ D) (r + x * I)) x := by
      have := ha.scomp x hl
      exact this
    have hb' : HasDerivAt (fun p : ℝ => bigQ D (r - p * I)) (-I * deriv (bigQ D) (r - x * I)) x := by
      have := hb.scomp x hl'
      exact this
    have h5 := ha'.div hb' hn'
    have h6 : HasDerivAt (phase D r) (phaseDeriv D r x) x := (funext h3 : phase D r = g) ▸ h4 x hx.ne'
    have h7 : HasDerivAt (fun p => exp (-(2 * phase D r p * I))) (exp (-(2 * phase D r x * I)) * -(2 * phaseDeriv D r x * I)) x :=
      ((h6.ofReal_comp.const_mul 2).mul_const I).neg.cexp
    refine (HasDerivAt.mul h5 h7).congr_deriv ?_
    have h9 : (2 : ℂ) * phaseDeriv D r x = deriv (bigQ D) (r + x * I) / bigQ D (r + x * I) + deriv (bigQ D) (r - x * I) / bigQ D (r - x * I) := by
      have h10 : deriv (bigQ D) (r - x * I) / bigQ D (r - x * I) = conj (deriv (bigQ D) (r + x * I) / bigQ D (r + x * I)) := by
        have h11 := PhaseAux.logDeriv_bigQ D (im_ne' (r := r) hx)
        have h12 := PhaseAux.logDeriv_bigQ D (im_ne (r := r) hx)
        rw [logDeriv_apply] at h11 h12
        rw [h11, h12, ← conj_line, ← map_neg, PhaseAux.logG_conj, PhaseAux.logG_conj, map_add]
      rw [h10, add_conj, phaseDeriv, logDeriv_apply]
      push_cast
      ring
    simp only [Pi.div_apply]
    rw [h9]
    clear ha hb ha' hb' h5 h7 h9
    generalize exp (-(2 * phase D r x * I)) = z
    generalize bigQ D (r + x * I) = A at *
    generalize bigQ D (r - x * I) = B at *
    field_simp
    ring
  have hc : ∀ x ∈ Set.Ioi (0 : ℝ), v x = v p := fun x hx =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hy]
        ext
        simpa using (hd y hy).deriv) hx hp
  have h0 : Tendsto v (𝓝[>] 0) (𝓝 ((-1) ^ e * exp (-(2 * phase D r 0 * I)))) := by
    refine (tendsto_quot D r he).mul ?_
    have h5 : Continuous (phase D r) := by
      rw [funext h3]
      exact continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
    have h6 : Continuous fun p => exp (-(2 * phase D r p * I)) := by fun_prop
    exact (h6.tendsto 0).mono_left nhdsWithin_le_nhds
  have h5 : v p = (-1) ^ e := by
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (h0.trans_eq ?_)
    · filter_upwards [self_mem_nhdsWithin] with x hx using (hc x hx).symm
    · simp [phase]
  rw [← h5, hv]
  simp only
  rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- For a frequency of a pattern: the reflection of `Q` with the sign `(-1)^δ`. -/
theorem bigQ_reflect {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {R : ℕ} (hR0 : 0 < R)
    (hR : R % 2 = dn % 2) {p : ℝ} (hp : 0 < p) :
    bigQ (triple m dn lam) ((R : ℂ) / 2 + p * I) = (-1) ^ delta m dn lam R * exp (2 * phase (triple m dn lam) (R / 2) p * I) *
      conj (bigQ (triple m dn lam) ((R : ℂ) / 2 + p * I)) := by
  obtain ⟨e, h1, h2⟩ := order_parity hpar hmn hR0 hR
  have hcast : (((R : ℝ) / 2 : ℝ) : ℂ) = (R : ℂ) / 2 := by push_cast; rfl
  have h3 := quot_mul (triple m dn lam) ((R : ℝ) / 2) hp
  rw [quot_eq _ _ (hcast ▸ h1) hp, hcast] at h3
  have h4 : (-1 : ℂ) ^ e = (-1) ^ delta m dn lam R := by
    rw [← Int.emod_add_mul_ediv e 2, h2, zpow_add₀ (by norm_num), zpow_mul]
    simp
  rwa [h4] at h3

end PhaseRule.Rule
