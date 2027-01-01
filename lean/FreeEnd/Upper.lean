/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4: the upper bound for the min-max values by trial functions on the
long rectangle, glued to the solutions of the two ends.
-/
import FreeEnd.UpperAbstract
import FreeEnd.UpperRect

namespace FreeEnd.Upper

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-! ### The records -/

/-- The scalar frequency `j + x` of a record. -/
noncomputable def freq (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) : ℝ := q.2 + offset m dn lam q.1

theorem freq_nonneg (q : ℕ × ℕ) : 0 ≤ freq m dn lam q := add_nonneg (Nat.cast_nonneg _) (Count.offset_nonneg _)

theorem two_offset (R : ℕ) : ∃ N : ℤ, offset m dn lam R + offset m dn lam R = N := by
  unfold offset
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩

theorem freq_ne_zero {q : ℕ × ℕ} (h : ¬leftFree m dn q.1) : freq m dn lam q ≠ 0 := by
  have h1 := Count.half_le_offset (m := m) (dn := dn) (lam := lam) (R := q.1) fun h' => h h'.1
  have h2 : (0 : ℝ) ≤ q.2 := Nat.cast_nonneg _
  unfold freq; linarith

/-- The mode is zero at the right end if this end is not free. -/
theorem md_one {q : ℕ × ℕ} (h : ¬rightFree lam q.1) : md (leftFree m dn q.1) (freq m dn lam q) 1 = 0 := by
  unfold md freq offset
  by_cases h1 : leftFree m dn q.1
  · simp only [h1, h, and_false, or_false, ite_true, ite_false]
    rw [Real.cos_eq_zero_iff]
    exact ⟨q.2, by push_cast; ring⟩
  · simp only [h1, h, and_false, or_false, ite_false]
    rw [show Real.pi * (q.2 + 1) * 1 = ((q.2 + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _

theorem exists_ends (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {q : ℕ × ℕ} (hq : IsRecord dn q) :
    ∃ P A C, Ends m dn lam (q.1 / 2) (md (leftFree m dn q.1) (freq m dn lam q) 0) (md (leftFree m dn q.1) (freq m dn lam q) 1) P A C := by
  obtain ⟨h1, h2⟩ := hq
  obtain ⟨P, C₁, a1, a2, a3, a4, a5⟩ := left_data hmn q.1
  obtain ⟨A, C₂, b1, b2, b3, b4, b5, b6⟩ := right_data (lam := lam) h1 (by omega) (md_one (m := m) (dn := dn) (q := q))
  obtain ⟨C₃, c1, c2⟩ := pot_decay m (dn / 2)
  obtain ⟨C₄, d1, d2⟩ := deriv_cutoff_bound
  have e1 : C₁ ≤ C₁ + C₂ + C₃ + C₄ := by linarith
  have e2 : C₂ ≤ C₁ + C₂ + C₃ + C₄ := by linarith
  have e3 : C₃ ≤ C₁ + C₂ + C₃ + C₄ := by linarith
  refine ⟨P, A, C₁ + C₂ + C₃ + C₄, a1, a2, by positivity, fun p hp => (a4 p hp).trans e1, fun s hs t ht => ?_, b1, b2, b3,
    fun U hU t ht => (b5 U hU t ht).trans (by gcongr), fun U hU t ht => (b6 U hU t ht).trans (mul_le_mul_of_nonneg_right e2 hU.1),
    fun p hp => (c2 p hp).trans (by gcongr), fun a x => (d2 a x).trans (by linarith)⟩
  rw [md_zero]
  exact (a5 s hs t ht).trans (by gcongr)

/-! ### The length -/

theorem weight_ends {L s : ℝ} (hL : 1 ≤ L) (h9 : 9 * Real.log L ≤ L) (hs : 0 < s) :
    (s ≤ L - 3 * Real.log L + 1 → Real.exp (-(3 * Real.log L)) ≤ 3 / L ^ 2 * (1 / (1 + s))) ∧
      (L - 3 * Real.log L ≤ s → Real.exp (-s) ≤ 3 / L ^ 2 * (1 / (1 + s))) := by
  have hL0 : 0 < L := by linarith
  have hlog := Real.log_nonneg hL
  have e : Real.exp (-(3 * Real.log L)) = 1 / L ^ 3 := by
    rw [Real.exp_neg, show 3 * Real.log L = Real.log (L ^ 3) by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity), one_div]
  constructor
  · intro h
    rw [e, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 + s ≤ 3 * L := by linarith
    calc 1 * (L ^ 2 * (1 + s)) ≤ 1 * (L ^ 2 * (3 * L)) := by gcongr
      _ = _ := by ring
  · intro h
    rw [mul_one_div, le_div_iff₀ (by linarith)]
    have h1 : 1 + s ≤ 2 * Real.exp (s / 2) := by linarith [Real.add_one_le_exp (s / 2)]
    calc Real.exp (-s) * (1 + s) ≤ Real.exp (-s) * (2 * Real.exp (s / 2)) := by gcongr
      _ = 2 * Real.exp (-(s / 2)) := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.exp (-(3 * Real.log L)) := by gcongr; linarith
      _ = 2 / L ^ 3 := by rw [e]; ring
      _ ≤ 3 / L ^ 2 := by gcongr <;> linarith

/-! ### One length -/

theorem minMax_le_of_len (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) : ∃ K : ℝ, ∀ c, 0 < c → 1 ≤ len c →
    2 ≤ 3 * Real.log (len c) → 9 * Real.log (len c) ≤ len c → 2 ≤ len c - 6 * Real.log (len c) →
      minMaxValue (stripGraph m (dn / 2) lam c (Even dn)) i ≤ formLevel m dn lam i / (len c - 6 * Real.log (len c)) + K / len c ^ 2 := by
  obtain ⟨Q, hcard, hQ, -⟩ := Count.exists_records m dn lam i
  choose P A C hE using fun q : Q => exists_ends hpar hmn (hQ q q.2).1
  set KK : Q → ℝ := fun q => 13 * C q ^ 2 + 9 * (|(lam : ℝ)| + 3 + C q) + 3 * (|(lam : ℝ)| + 3) * C q with hKK
  have hKK0 : ∀ q, 0 ≤ KK q := fun q => by have := (hE q).nonneg; positivity
  set S := ∑ q, KK q
  have hKS : ∀ q, KK q ≤ S := fun q => Finset.single_le_sum (fun q _ => hKK0 q) (Finset.mem_univ q)
  set W : ℝ := ‖memLp_weight.toLp _‖
  refine ⟨(i + 1) * (S * 3 * W), fun c hc hL hb h9 hM => ?_⟩
  set L := len c with hLdef
  set b := 3 * Real.log L with hbdef
  set T := L - b with hTdef
  have hMe : L - 6 * Real.log L = T - b := by rw [hTdef, hbdef]; ring
  rw [hMe] at hM ⊢
  have hbT : b < T := by linarith
  have h0 : 0 < T - b := by linarith
  have hL0 : 0 < L := by linarith
  have hcL : c ^ 2 * Real.exp (T + b) = 1 := by
    rw [hTdef, sub_add_cancel, hLdef, len, Real.exp_log (by positivity)]; field_simp
  -- the abbreviations for one record
  let l : Q → Prop := fun q => leftFree m dn q.1.1
  let k : Q → ℝ := fun q => freq m dn lam q.1
  let r : Q → ℝ := fun q => (q.1.1 : ℝ) / 2
  have herr : ∀ q : Q, ∀ p ∈ strip, |err m (dn / 2) lam (l q) (k q) (r q) b T c (P q) (A q) p| ≤ S * (3 / L ^ 2) * (1 / (1 + p.1)) := fun q p hp => by
    obtain ⟨w1, w2⟩ := weight_ends hL h9 (show 0 < p.1 from hp.1)
    have hs : 0 < p.1 := hp.1
    refine (err_le (hE q) hb hbT hcL hp w1 w2).trans ?_
    rw [← mul_assoc]
    gcongr
    exact hKS q
  have m1 := fun q : Q => memLp_trial (b := b) (T := T) (hE q) hbT (by linarith) hc
  have m2 := fun q : Q => memLp_image (b := b) (T := T) (hE q) hbT (by linarith) (herr q)
  have m3 := fun q : Q => memLp_rect (β := fun t => Real.sin (r q * t)) (continuous_md (l q) (k q)) (by fun_prop) b T
  have m4 := fun q : Q => memLp_rect (β := fun t => 2 * r q / (T - b) * Real.cos (r q * t)) (continuous_md' (l q) (k q)) (by fun_prop) b T
  have hR : ∀ q : Q, 0 < q.1.1 := fun q => (hQ q q.2).1.1
  have hRp : ∀ q q' : Q, q.1.1 % 2 = q'.1.1 % 2 := fun q q' => (hQ q q.2).1.2.trans (hQ q' q'.2).1.2.symm
  have hNN : ∀ q : Q, ∃ N : ℤ, k q + k q = N := fun q => by
    obtain ⟨N, hN⟩ := two_offset (m := m) (dn := dn) (lam := lam) q.1.1
    exact ⟨2 * q.1.2 + N, by push_cast; rw [← hN]; simp only [k, freq]; ring⟩
  -- two records with the same frequency
  have hsame : ∀ q q' : Q, q ≠ q' → q.1.1 = q'.1.1 → l q = l q' ∧ k q ≠ k q' ∧ (∃ n : ℤ, k q - k q' = n) ∧ ∃ N : ℤ, k q + k q' = N := fun q q' hne h => by
    obtain ⟨N, hN⟩ := two_offset (m := m) (dn := dn) (lam := lam) q'.1.1
    refine ⟨by simp only [l, h], fun h1 => ?_, ⟨(q.1.2 : ℤ) - q'.1.2, ?_⟩, ⟨q.1.2 + q'.1.2 + N, ?_⟩⟩
    · simp only [k, freq, h, add_left_inj, Nat.cast_inj] at h1
      exact hne (Subtype.ext (Prod.ext h h1))
    · push_cast; simp only [k, freq, h]; ring
    · push_cast; rw [← hN]; simp only [k, freq, h]; ring
  have hnormp : ∀ q : Q, ‖(m3 q).toLp _‖ ^ 2 = (T - b) * (∫ x in (0 : ℝ)..1, md (l q) (k q) x * md (l q) (k q) x) * (Real.pi / 2) := fun q => by
    rw [← real_inner_self_eq_norm_sq, inner_toLp, integral_rect (by linarith) hbT, orth_sin (hR q) rfl, ite_eq_left rfl]
  refine (minMax_le (y := formLevel m dn lam i / (T - b)) (ν := 1) (δ := S * (3 / L ^ 2) * W) (by rw [Fintype.card_coe, hcard])
    (e := fun q => (m1 q).toLp _) (g := fun q => (m2 q).toLp _) (p := fun q => (m3 q).toLp _) (v := fun q => (m4 q).toLp _)
    (fun q => trial_mem (hE q) hpar (fun hdn => ?_) hb hbT hc (m1 q) (m2 q)) (fun q q' => ?_) (fun q q' hne => ?_) (fun q q' hne => ?_)
    (div_nonneg (Count.formLevel_nonneg _ _ _ _) h0.le) one_pos (fun q => ?_) (fun q => ?_) fun q => ?_).trans (le_of_eq (by ring))
  · obtain ⟨j, hj⟩ : ∃ j, q.1.1 = 2 * j := ⟨q.1.1 / 2, by have := (hQ q q.2).1.2; rw [Nat.even_iff.1 hdn] at this; omega⟩
    rw [hj, show ((2 * j : ℕ) : ℝ) / 2 * Real.pi = j * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi j
  · rw [inner_toLp, inner_toLp]
    exact integral_congr_ae (.of_forall fun p => trial_mul_rect _ _ _ _ _ _ p)
  · rw [inner_toLp, integral_rect (by linarith) hbT, orth_sin (hR q) (hRp q q')]
    split_ifs with h
    · obtain ⟨h1, h2, ⟨n, hn⟩, N, hN⟩ := hsame q q' hne h
      rw [h1, orth_md _ (freq_nonneg _) (freq_nonneg _) h2 hn hN]; ring
    · ring
  · have e : ∀ t : ℝ, 2 * r q / (T - b) * Real.cos (r q * t) * (2 * r q' / (T - b) * Real.cos (r q' * t)) =
        2 * r q / (T - b) * (2 * r q' / (T - b)) * (Real.cos (r q * t) * Real.cos (r q' * t)) := fun t => by ring
    rw [inner_toLp, integral_rect (by linarith) hbT]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, orth_cos (hR q) (hRp q q')]
    split_ifs with h
    · obtain ⟨h1, h2, ⟨n, hn⟩, N, hN⟩ := hsame q q' hne h
      rw [h1, orth_md' _ (freq_nonneg _) (freq_nonneg _) h2 hn hN]; ring
    · ring
  · obtain ⟨N, hN⟩ := hNN q
    have h1 := norm_md (l := l q) (k := k q) (fun h => freq_ne_zero h) hN
    refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg _)).2
    rw [hnormp]
    calc (1 : ℝ) ^ 2 ≤ 2 * (1 / 2) * (3 / 2) := by norm_num
      _ ≤ _ := by gcongr; exact Real.pi_gt_three.le
  · obtain ⟨N, hN⟩ := hNN q
    have h1 := norm_md' (l := l q) (k := k q) hN
    have hx := Count.formLevel_nonneg m dn lam i
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e : ∀ t : ℝ, 2 * r q / (T - b) * Real.cos (r q * t) * (2 * r q / (T - b) * Real.cos (r q * t)) =
        (2 * r q / (T - b)) ^ 2 * (Real.cos (r q * t) * Real.cos (r q * t)) := fun t => by ring
    rw [mul_pow, hnormp, ← real_inner_self_eq_norm_sq, inner_toLp, integral_rect (by linarith) hbT]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, orth_cos (hR q) rfl, ite_eq_left rfl]
    have hv := (hQ q q.2).2
    have hv0 := Count.recordValue_nonneg (m := m) (dn := dn) (lam := lam) q.1
    have hI : 0 ≤ ∫ x in (0 : ℝ)..1, md (l q) (k q) x * md (l q) (k q) x := by
      have := norm_md (l := l q) (k := k q) (fun h => freq_ne_zero h) hN
      linarith
    have hpi := Real.pi_pos
    calc _ ≤ (T - b) * ((Real.pi * k q) ^ 2 * ∫ x in (0 : ℝ)..1, md (l q) (k q) x * md (l q) (k q) x) * ((2 * r q / (T - b)) ^ 2 * (Real.pi / 2)) := by gcongr
      _ = (recordValue m dn lam q.1 / (T - b)) ^ 2 * ((T - b) * (∫ x in (0 : ℝ)..1, md (l q) (k q) x * md (l q) (k q) x) * (Real.pi / 2)) := by
        have : recordValue m dn lam q.1 = 2 * r q * (Real.pi * k q) := by simp only [recordValue, r, k, freq]; ring
        rw [this]; ring
      _ ≤ _ := by gcongr
  · rw [← MemLp.toLp_sub]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [((m2 q).sub (m4 q)).coeFn_toLp, memLp_weight.coeFn_toLp, ae_restrict_mem measurableSet_strip] with p h1 h2 hp
    have hs : 0 < p.1 := hp.1
    rw [h1, h2, Pi.sub_apply, ← main_eq, image, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (1 + p.1))]
    exact herr q p hp

/-! ### The limit -/

theorem tendsto_len : Tendsto len (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun c : ℝ => c ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun c hc => pow_pos (show (0 : ℝ) < c from hc) 2⟩
    have := (continuous_pow 2 : Continuous fun c : ℝ => c ^ 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1)
  refine h2.congr fun c => ?_
  simp only [len, Function.comp_apply, one_div]

/-- **The upper bound**, by trial functions. -/
theorem form_upper (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] 0, len c * minMaxValue (stripGraph m (dn / 2) lam c (Even dn)) i ≤ formLevel m dn lam i + ε := by
  obtain ⟨K, hK⟩ := minMax_le_of_len hpar hmn i
  set x := formLevel m dn lam i
  have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hlim : Tendsto (fun L : ℝ => x / (1 - 6 * (Real.log L / L)) + K * L⁻¹) atTop (𝓝 (x / (1 - 6 * 0) + K * 0)) :=
    (tendsto_const_nhds.div (tendsto_const_nhds.sub (hlog.const_mul 6)) (by norm_num)).add (tendsto_inv_atTop_zero.const_mul K)
  rw [mul_zero, mul_zero, sub_zero, div_one, add_zero] at hlim
  have ev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 2 ≤ 3 * Real.log L ∧ 9 * Real.log L ≤ L ∧ 2 ≤ L - 6 * Real.log L ∧
      x / (1 - 6 * (Real.log L / L)) + K * L⁻¹ ≤ x + ε := by
    filter_upwards [eventually_ge_atTop 6, Real.tendsto_log_atTop.eventually_ge_atTop 1, hlog.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 9)),
      hlim.eventually (ge_mem_nhds (by linarith : x < x + ε))] with L h1 h2 h3 h4
    have h5 : 9 * Real.log L ≤ L := by
      rw [div_lt_iff₀ (by linarith)] at h3; linarith
    exact ⟨by linarith, by linarith, h5, by linarith, h4⟩
  filter_upwards [tendsto_len.eventually ev, eventually_mem_nhdsWithin] with c ⟨h1, h2, h3, h4, h5⟩ hc
  refine le_trans ?_ h5
  have hL : 0 < len c := by linarith
  refine (mul_le_mul_of_nonneg_left (hK c hc h1 h2 h3 h4) hL.le).trans (le_of_eq ?_)
  have h6 : len c - 6 * Real.log (len c) ≠ 0 := by linarith
  have h7 : 1 - 6 * (Real.log (len c) / len c) = (len c - 6 * Real.log (len c)) / len c := by field_simp
  rw [h7]
  field_simp

end FreeEnd.Upper
