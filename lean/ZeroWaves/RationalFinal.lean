/-
The angular products of the source solutions as reduced rational functions of `q = e^{-s}`.
-/
import ZeroWaves.RationalReduce

namespace ZeroWaves

open Polynomial Filter Topology Asymptotics

lemma U_xq {q : ℝ} (hq : q ≠ 0) (n : ℕ) : aeval (xq q) (Chebyshev.U ℚ ((n : ℤ) - 1)) * (q - q⁻¹) = q ^ n - q⁻¹ ^ n ∧
    aeval (xq q) (Chebyshev.U ℚ (n : ℤ)) * (q - q⁻¹) = q ^ (n + 1) - q⁻¹ ^ (n + 1) := by
  have hx : 2 * xq q = q + q⁻¹ := by unfold xq; field_simp; ring
  have hi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring]; exact h2, ?_⟩
    have h := Chebyshev.U_add_two ℚ ((n : ℤ) - 1)
    rw [show (n : ℤ) - 1 + 2 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, show (n : ℤ) - 1 + 1 = n by ring] at h
    rw [h]
    simp only [map_sub, map_mul, map_ofNat, aeval_X]
    rw [hx, sub_mul, h1, mul_assoc, h2]
    linear_combination (q ^ n - q⁻¹ ^ n) * hi

/-- The Laurent polynomial of the theorem. -/
noncomputable def laur (R L : ℕ) (q : ℝ) : ℝ := q ^ ((R + L) / 2) + q⁻¹ ^ ((R + L) / 2) - q ^ (((R : ℤ) - L) / 2) - q ^ (((L : ℤ) - R) / 2)

lemma laur_eq {R L : ℕ} (h : Even ((R : ℤ) - L)) {q : ℝ} (hq : q ≠ 0) :
    laur R L q = q ^ ((R + L) / 2) * (1 + (q⁻¹ ^ ((R + L) / 2)) ^ 2 - q⁻¹ ^ L - q⁻¹ ^ R) := by
  obtain ⟨k, hk⟩ := h
  have e1 : ((R : ℤ) - L) / 2 = (((R + L) / 2 : ℕ) : ℤ) - (L : ℤ) := by omega
  have e2 : ((L : ℤ) - R) / 2 = (((R + L) / 2 : ℕ) : ℤ) - (R : ℤ) := by omega
  rw [laur, e1, e2, zpow_sub₀ hq, zpow_sub₀ hq, zpow_natCast, zpow_natCast, zpow_natCast]
  simp only [inv_pow]
  field_simp

lemma trace_laur {dn R L : ℕ} (hR : Even ((R : ℤ) - dn)) (hL : Even ((L : ℤ) - dn)) (hR0 : 0 < R) (hL0 : 0 < L) {q : ℝ} (hq : q ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    2 * aeval (xq q) (C (kap dn) * (bP dn * (thP dn R * thP dn L))) = laur R L q := by
  have hi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  have hx : 2 * xq q = q + q⁻¹ := by unfold xq; field_simp; ring
  have h1 : q - 1 ≠ 0 := fun h => hq1 (by rw [sub_eq_zero.mp h, one_pow])
  have h2 : 1 + q ≠ 0 := fun h => hq1 (by rw [show q = -1 by linarith]; norm_num)
  have h3 : 1 + q⁻¹ ≠ 0 := by
    rw [show 1 + q⁻¹ = (1 + q) * q⁻¹ by linear_combination -hi]; exact mul_ne_zero h2 (inv_ne_zero hq)
  have hRL : Even ((R : ℤ) - L) := by have := hR.sub hL; rwa [sub_sub_sub_cancel_right] at this
  rw [laur_eq hRL hq]
  by_cases he : Even dn
  · obtain ⟨r, rfl⟩ : ∃ r, R = 2 * (r + 1) := by
      obtain ⟨n, rfl⟩ := he; obtain ⟨k, hk⟩ := hR; exact ⟨R / 2 - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, L = 2 * (l + 1) := by
      obtain ⟨n, rfl⟩ := he; obtain ⟨k, hk⟩ := hL; exact ⟨L / 2 - 1, by omega⟩
    have a1 := (U_xq hq r).2
    have a2 := (U_xq hq l).2
    simp only [thP, bP, kap, he, ite_true, map_mul, map_sub, map_pow, aeval_X, map_one, aeval_C, eq_ratCast]
    rw [show ((2 * (r + 1) : ℕ) : ℤ) / 2 - 1 = r by omega, show ((2 * (l + 1) : ℕ) : ℤ) / 2 - 1 = l by omega,
      show (2 * (r + 1) + 2 * (l + 1)) / 2 = (r + 1) + (l + 1) by omega]
    have a3 : 4 * (xq q ^ 2 - 1) = (q - q⁻¹) ^ 2 := by linear_combination (2 * xq q + (q + q⁻¹)) * hx + 4 * hi
    generalize aeval (xq q) (Chebyshev.U ℚ (r : ℤ)) = x at *
    generalize aeval (xq q) (Chebyshev.U ℚ (l : ℤ)) = y at *
    have a4 : (q - q⁻¹) ^ 2 * (x * y) = (q ^ (r + 1) - q⁻¹ ^ (r + 1)) * (q ^ (l + 1) - q⁻¹ ^ (l + 1)) := by rw [← a1, ← a2]; ring
    push_cast
    rw [show 2 * (2 * ((xq q ^ 2 - 1) * (x * y))) = 4 * (xq q ^ 2 - 1) * (x * y) by ring, a3, a4, pow_add q (r + 1) (l + 1), pow_add q⁻¹ (r + 1) (l + 1), pow_mul', pow_mul']
    have p1 : q ^ (r + 1) * q⁻¹ ^ (r + 1) = 1 := by rw [← mul_pow, hi, one_pow]
    have p2 : q ^ (l + 1) * q⁻¹ ^ (l + 1) = 1 := by rw [← mul_pow, hi, one_pow]
    generalize q ^ (r + 1) = a at *
    generalize q⁻¹ ^ (r + 1) = a' at *
    generalize q ^ (l + 1) = b at *
    generalize q⁻¹ ^ (l + 1) = b' at *
    linear_combination (-(a' * b') * (b * b') + b * a') * p1 + (-(a' * b') + a * b') * p2
  · obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.mp he
    obtain ⟨r, rfl⟩ : ∃ r, R = 2 * r + 1 := by obtain ⟨k, hk⟩ := hR; exact ⟨R / 2, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, L = 2 * l + 1 := by obtain ⟨k, hk⟩ := hL; exact ⟨L / 2, by omega⟩
    have key : ∀ k : ℕ, aeval (xq q) (Chebyshev.U ℚ (k : ℤ) + Chebyshev.U ℚ ((k : ℤ) - 1)) * (q - 1) = q ^ (k + 1) - q⁻¹ ^ k := by
      intro k
      obtain ⟨b1, b2⟩ := U_xq hq k
      apply mul_right_cancel₀ h3
      rw [map_add]
      rw [pow_succ, pow_succ] at b2
      rw [pow_succ]
      generalize aeval (xq q) (Chebyshev.U ℚ (k : ℤ)) = x at *
      generalize aeval (xq q) (Chebyshev.U ℚ ((k : ℤ) - 1)) = y at *
      linear_combination b1 + b2 + (x + y - q ^ k) * hi
    have a1 := key r
    have a2 := key l
    simp only [thP, bP, kap, he, ite_false, map_mul, map_sub, aeval_X, map_one, one_mul]
    rw [show ((2 * r + 1 : ℕ) : ℤ) / 2 = r by omega, show ((2 * l + 1 : ℕ) : ℤ) / 2 = l by omega,
      show (2 * r + 1 + (2 * l + 1)) / 2 = r + l + 1 by omega]
    generalize aeval (xq q) (Chebyshev.U ℚ (r : ℤ) + Chebyshev.U ℚ ((r : ℤ) - 1)) = x at *
    generalize aeval (xq q) (Chebyshev.U ℚ (l : ℤ) + Chebyshev.U ℚ ((l : ℤ) - 1)) = y at *
    have a3 : 2 * (xq q - 1) = (q - 1) ^ 2 * q⁻¹ := by linear_combination hx + (2 - q) * hi
    have a4 : (q - 1) ^ 2 * (x * y) = (q ^ (r + 1) - q⁻¹ ^ r) * (q ^ (l + 1) - q⁻¹ ^ l) := by rw [← a1, ← a2]; ring
    rw [show 2 * ((xq q - 1) * (x * y)) = 2 * (xq q - 1) * (x * y) by ring, a3, mul_right_comm, a4]
    have p1 : q ^ r * q⁻¹ ^ r = 1 := by rw [← mul_pow, hi, one_pow]
    have p2 : q ^ l * q⁻¹ ^ l = 1 := by rw [← mul_pow, hi, one_pow]
    simp only [pow_succ, pow_add, pow_mul', pow_zero, one_mul]
    generalize q ^ r = a at *
    generalize q⁻¹ ^ r = a' at *
    generalize q ^ l = b at *
    generalize q⁻¹ ^ l = b' at *
    generalize q⁻¹ = z at *
    have e1 : a * b * q * (a' * b' * z) = 1 := by linear_combination (b * b' * (q * z)) * p1 + (q * z) * p2 + hi
    linear_combination (a * b * q) * hi - (a' * b' * z) * e1 + (a' * b * q * z) * p1 + (a * b' * q * z) * p2

lemma rf_inv (d E : ℕ) (c g : ℚ[X]) {q : ℝ} (hq : q ≠ 0) : rf d E c g q + rf d E c g q⁻¹ = 2 * aeval (xq q) c := by
  have h1 : xq q⁻¹ = xq q := by unfold xq; field_simp; ring
  have h2 : sq q⁻¹ = -sq q := by unfold sq; field_simp; ring
  rw [rf, rf, h1, h2, mul_neg, div_neg]; ring

lemma monic_of_tendsto {P Q : ℚ[X]} (hQ : Q.Monic) (h : Tendsto (fun x : ℝ => aeval x P / aeval x Q) atTop (𝓝 1)) :
    P.Monic ∧ P.natDegree = Q.natDegree := by
  have hi : Function.Injective (algebraMap ℚ ℝ) := (algebraMap ℚ ℝ).injective
  have hf : ∀ p : ℚ[X], ∀ x : ℝ, aeval x p = (p.map (algebraMap ℚ ℝ)).eval x := fun p x => (eval_map_algebraMap p x).symm
  simp only [hf] at h
  have hQ' := hQ.map (algebraMap ℚ ℝ)
  have hd : P.degree = Q.degree := by
    rcases lt_trichotomy P.degree Q.degree with h1 | h1 | h1
    · have := div_tendsto_atTop_zero_of_degree_lt (P.map (algebraMap ℚ ℝ)) (Q.map (algebraMap ℚ ℝ)) (by simpa using h1)
      exact absurd (tendsto_nhds_unique h this) one_ne_zero
    · exact h1
    · have := abs_div_tendsto_atTop_atTop_of_degree_gt (P.map (algebraMap ℚ ℝ)) (Q.map (algebraMap ℚ ℝ)) (by simpa using h1) hQ'.ne_zero
      exact absurd h.abs (not_tendsto_nhds_of_tendsto_atTop this _)
  have h2 := div_tendsto_atTop_leadingCoeff_div_of_degree_eq (P.map (algebraMap ℚ ℝ)) (Q.map (algebraMap ℚ ℝ)) (by simpa using hd)
  have h3 := tendsto_nhds_unique h h2
  rw [hQ'.leadingCoeff, div_one, leadingCoeff_map] at h3
  exact ⟨hi (by rw [← h3, map_one]), natDegree_eq_of_degree_eq hd⟩

lemma den_monic (m dn : ℕ) : (den m dn).Monic ∧ (den m dn).natDegree = 2 * expD m dn + expE m dn := by
  have h1 : (1 + X ^ 2 : ℚ[X]).Monic := by rw [add_comm, ← C_1]; exact monic_X_pow_add_C 1 two_ne_zero
  have h2 : (1 + X : ℚ[X]).Monic := by rw [add_comm, ← C_1]; exact monic_X_add_C 1
  have d1 : (1 + X ^ 2 : ℚ[X]).natDegree = 2 := by rw [add_comm, ← C_1]; exact natDegree_X_pow_add_C
  have d2 : (1 + X : ℚ[X]).natDegree = 1 := by rw [add_comm, ← C_1]; exact natDegree_X_add_C 1
  refine ⟨(h1.pow _).mul (h2.pow _), ?_⟩
  rw [den, (h1.pow _).natDegree_mul (h2.pow _), h1.natDegree_pow, h2.natDegree_pow, d1, d2]; ring

lemma den_val (m dn : ℕ) (q : ℝ) : aeval q (den m dn) = (1 + q ^ 2) ^ expD m dn * (1 + q) ^ expE m dn := by simp [den]

/-- The mean in the form of `rf`, with a power `E` as large as needed. -/
lemma mean_rf {m dn R L : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) (hL : L ∈ freeFreq m dn) {c d : ℕ → ℚ}
    (hc : ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R) (hd : ∑ j ∈ Finset.range m, C (d j) * tP m dn j = thP dn L) :
    ∃ (E : ℕ) (g : ℚ[X]), expE m dn ≤ 2 * E + 1 ∧ (expD m dn ≠ 0 → g.eval 0 ≠ 0) ∧
      ∀ q, q ≠ 0 → |q| < 1 → mean (kerF m dn c d) q = rf (expD m dn) E (C (kap dn) * (bP dn * (thP dn R * thP dn L))) g q := by
  have h := rep_ker hm hn hi c d
  rw [hc, hd] at h
  have hE : expE m dn ≤ 4 * m := by unfold expE; split_ifs <;> omega
  have fin : ∀ v : ℚ, (expD m dn ≠ 0 → v ≠ 0) →
      Rat (expD m dn) v (fun q => mean (kerF m dn c d) q - aeval (xq q) (C (kap dn) * (bP dn * (thP dn R * thP dn L)))) →
      ∃ (E : ℕ) (g : ℚ[X]), expE m dn ≤ 2 * E + 1 ∧ (expD m dn ≠ 0 → g.eval 0 ≠ 0) ∧
        ∀ q, q ≠ 0 → |q| < 1 → mean (kerF m dn c d) q = rf (expD m dn) E (C (kap dn) * (bP dn * (thP dn R * thP dn L))) g q := by
    intro v hv ⟨E, g, hg, hf⟩
    obtain ⟨g', hg', hf'⟩ := Rat.raise hg hf (4 * m)
    refine ⟨E + 4 * m, g', by omega, fun h0 => ?_, fun q hq hq1 => ?_⟩
    · rw [hg']; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hv h0)
    · rw [rf, ← hf' q hq hq1]; ring
  by_cases h1 : dn = 1
  · subst h1
    obtain ⟨v, hv⟩ := Rep.mean_rat_pure h
    have e : expD m 1 = 0 := by simp [expD]
    exact fin v (fun h => absurd e h) (by rw [e]; exact hv)
  · have hk : kap dn ≠ 0 := by unfold kap; split_ifs <;> norm_num
    have ht : kap dn * (-1 * (lam m dn c * lam m dn d)) ≠ 0 :=
      mul_ne_zero hk (mul_ne_zero (by norm_num) (mul_ne_zero (corner_zero hm hn hi hR hc) (corner_zero hm hn hi hL hd)))
    obtain ⟨v, hv, hv'⟩ := Rep.mean_rat h (by omega) (by omega) ht
    have e : expD m dn = 2 * m - 1 + (dn - 1) - 1 := by rw [expD, ite_eq_right h1]; omega
    exact fin v (fun _ => hv) (by rw [e]; exact hv')

theorem rational_main {m dn R L : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn)
    (hL : L ∈ freeFreq m dn) {P Q : ℝ → ℝ → ℝ} (hP : IsSource m dn R P) (hQ : IsSource m dn L Q) :
    ∃ N : ℚ[X], N.Monic ∧ N.natDegree = 2 * expD m dn + expE m dn + (R + L) / 2 ∧ N.coeff 0 = (if R = L then 1 else 0) ∧
      N.rootMultiplicity 1 = 2 ∧ IsCoprime N (den m dn) ∧
      (∀ s : ℝ, 0 < s → ∫ t in (0 : ℝ)..Real.pi, P s t * Q s t = aeval (Real.exp (-s)) N / aeval (Real.exp (-s)) (den m dn)) ∧
      ∀ q : ℝ, q ≠ 0 → q ≠ -1 → aeval q N / aeval q (den m dn) + aeval q⁻¹ N / aeval q⁻¹ (den m dn) =
        q ^ ((R + L) / 2) + q⁻¹ ^ ((R + L) / 2) - q ^ (((R : ℤ) - L) / 2) - q ^ (((L : ℤ) - R) / 2) := by
  obtain ⟨c, hc⟩ := exists_coeff hm hi hR
  obtain ⟨d, hd⟩ := exists_coeff hm hi hL
  obtain ⟨E, g, hE, hg, hf⟩ := mean_rf hm hn hi hR hL hc hd
  have hR0 := (thP_one hn hi hR).1
  have hL0 := (thP_one hn hi hL).1
  have hpR := freeFreq_even hR
  have hpL := freeFreq_even hL
  have hRL : Even ((R : ℤ) - L) := by have := hpR.sub hpL; rwa [sub_sub_sub_cancel_right] at this
  set cc := C (kap dn) * (bP dn * (thP dn R * thP dn L)) with hcc
  have n0 : ∀ᶠ q in 𝓝[>] (0 : ℝ), mean (kerF m dn c d) q = rf (expD m dn) E cc g q := by
    filter_upwards [near_zero] with q hq using hf q hq.1.ne' (abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩)
  have n2 : ∀ᶠ q in 𝓝[>] (-1 : ℝ), mean (kerF m dn c d) q = rf (expD m dn) E cc g q := by
    filter_upwards [near_neg_one] with q hq using hf q (near_abs hq).1 (near_abs hq).2
  have l0 : Tendsto (rf (expD m dn) E cc g) (𝓝[>] 0) (𝓝 (((if R = L then 1 else 0 : ℚ)) : ℝ)) := by
    have := (mean_zero hn hi hR hL hc hd).congr' n0
    convert this using 2; split_ifs <;> simp
  obtain ⟨K₁, hK₁, l1⟩ := mean_one (dn := dn) hm (coeff_zero_ne hn hi hR hc) (coeff_zero_ne hn hi hL hd)
  have l1' : Tendsto (fun q => rf (expD m dn) E cc g q / (1 - q) ^ 2) (𝓝[<] 1) (𝓝 K₁) := by
    refine l1.congr' ?_
    filter_upwards [near_one] with q hq
    rw [hf q hq.1.ne' (abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩)]
  have l3 : expE m dn ≠ 0 → ∃ K : ℝ, K ≠ 0 ∧ Tendsto (fun q => (1 + q) ^ expE m dn * rf (expD m dn) E cc g q) (𝓝[>] (-1)) (𝓝 K) := by
    intro h
    have he : ¬Even dn := fun he => h (by simp [expE, he])
    have t : ∀ {T : ℕ} {f : ℕ → ℚ}, T ∈ freeFreq m dn → ∑ j ∈ Finset.range m, C (f j) * tP m dn j = thP dn T → top m dn f ≠ 0 := by
      intro T f hT hf
      obtain ⟨a, b⟩ := corner_neg_one hm hn he hT hf
      exact mul_ne_zero (by exact_mod_cast a) (by exact_mod_cast b)
    obtain ⟨K, hK, hl⟩ := mean_neg_one_odd hm he (t hR hc) (t hL hd)
    refine ⟨K, hK, hl.congr' ?_⟩
    filter_upwards [n2] with q hq
    rw [hq, expE, ite_eq_right he]
  have l2 : (fun q => (1 + q) ^ expE m dn * rf (expD m dn) E cc g q) =O[𝓝[>] (-1)] fun _ => (1 : ℝ) := by
    by_cases he : Even dn
    · obtain ⟨M, hM⟩ := mean_neg_one_even (m := m) he c d
      refine IsBigO.of_bound M ?_
      filter_upwards [near_neg_one, n2] with q hq hq2
      rw [← hq2, expE, ite_eq_left he, pow_zero, one_mul, norm_one, mul_one]
      exact hM q (near_abs hq).1 (near_abs hq).2
    · obtain ⟨K, _, hl⟩ := l3 (by rw [expE, ite_eq_right he]; omega)
      exact hl.isBigO_one ℝ
  obtain ⟨N, N0, N1, Nc, hN⟩ := reduce hg hE hK₁ l0 l1' l2 l3
  have hdv : ∀ q : ℝ, q ≠ -1 → aeval q (den m dn) ≠ 0 := fun q hq => by
    rw [den_val]
    exact mul_ne_zero (by positivity) (pow_ne_zero _ fun h => hq (by linarith))
  have hrf : ∀ q : ℝ, q ≠ 0 → q ^ 2 ≠ 1 → aeval q N / aeval q (den m dn) = rf (expD m dn) E cc g q := fun q hq hq1 => by
    rw [div_eq_iff (hdv q fun h => hq1 (by rw [h]; norm_num)), den_val, hN q hq hq1]
  have hfun : ∀ q : ℝ, q ≠ 0 → q ^ 2 ≠ 1 → rf (expD m dn) E cc g q + rf (expD m dn) E cc g q⁻¹ = laur R L q := fun q hq hq1 => by
    rw [rf_inv _ _ _ _ hq, hcc, trace_laur hpR hpL hR0 hL0 hq hq1]
  have hdeg : N.Monic ∧ N.natDegree = (den m dn * X ^ ((R + L) / 2)).natDegree := by
    refine monic_of_tendsto ((den_monic m dn).1.mul (monic_X_pow _)) ?_
    have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have p : ∀ k : ℕ, k ≠ 0 → Tendsto (fun x : ℝ => x⁻¹ ^ k) atTop (𝓝 0) := fun k hk => by
      have := hinv.pow k; rwa [zero_pow hk] at this
    have hK : (R + L) / 2 ≠ 0 := by omega
    have q1 := l0.comp tendsto_inv_atTop_nhdsGT_zero
    have q2 := ((((p _ hK).pow 2).const_add 1).sub (p L hL0.ne')).sub (p R hR0.ne')
    have q3 := q2.sub ((p _ hK).mul q1)
    rw [zero_mul, sub_zero, sub_zero, sub_zero, zero_pow two_ne_zero, add_zero] at q3
    refine q3.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x ^ 2 ≠ 1 := by nlinarith
    have e := hfun x hx0 hx1
    rw [laur_eq hRL hx0, ← hrf x hx0 hx1] at e
    have e2 : x ^ ((R + L) / 2) * x⁻¹ ^ ((R + L) / 2) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hx0, one_pow]
    have hxk : x ^ ((R + L) / 2) ≠ 0 := pow_ne_zero _ hx0
    rw [map_mul, map_pow, aeval_X, ← div_div, eq_div_iff hxk]
    simp only [Function.comp]
    linear_combination -e - rf (expD m dn) E cc g x⁻¹ * e2
  refine ⟨N, hdeg.1, ?_, N0, N1, Nc, fun s hs => ?_, fun q hq hq1 => ?_⟩
  · rw [hdeg.2, (den_monic m dn).1.natDegree_mul (monic_X_pow _), (den_monic m dn).2, natDegree_X_pow]
  · have hq := Real.exp_pos (-s)
    have hq1 : |Real.exp (-s)| < 1 := by
      rw [abs_of_pos hq, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    rw [integral_eq hR hL hc hd hP hQ hs, hf _ hq.ne' hq1, hrf _ hq.ne' (sq_ne_one hq1)]
  · change _ = laur R L q
    by_cases h1 : q = 1
    · subst h1
      have hr : N.eval 1 = 0 := by
        by_contra h; rw [rootMultiplicity_eq_zero h] at N1; omega
      have := aeval_rat N 1
      rw [Rat.cast_one, hr, Rat.cast_zero] at this
      simp [laur, this]
    · have hq2 : q ^ 2 ≠ 1 := fun h => by
        rcases mul_eq_zero.mp (show (q - 1) * (q + 1) = 0 by linear_combination h) with h | h
        · exact h1 (by linarith)
        · exact hq1 (by linarith)
      have hq3 : q⁻¹ ^ 2 ≠ 1 := by rw [inv_pow]; exact fun h => hq2 (inv_eq_one.mp h)
      rw [hrf q hq hq2, hrf _ (inv_ne_zero hq) hq3, hfun q hq hq2]

end ZeroWaves
