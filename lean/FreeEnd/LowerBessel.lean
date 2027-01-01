/-
The lower bound of `form_limit`, part 15: Bessel's inequality for the test functions of finitely many records.
-/
import FreeEnd.LowerGreen
import FreeEnd.UpperAbstract

namespace FreeEnd.Lower.Bessel

open MeasureTheory Set HalfStrip FreeEnd.Upper FreeEnd.Lower.Sum FreeEnd.Lower.Green

variable {m dn : ℕ} {lam : ℤ}

/-- Bessel's inequality for orthogonal functions with a bound for their squared norms. -/
theorem bessel {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (Q : Finset ι) {g : α → ℝ} (hg : MemLp g 2 μ) {ψ : ι → α → ℝ}
    (hψ : ∀ i ∈ Q, MemLp (ψ i) 2 μ) (ho : ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ∫ x, ψ i x * ψ j x ∂μ = 0) {N : ι → ℝ} (hN : ∀ i ∈ Q, 0 < N i)
    (hn : ∀ i ∈ Q, ∫ x, ψ i x ^ 2 ∂μ ≤ N i) : ∑ i ∈ Q, (∫ x, g x * ψ i x ∂μ) ^ 2 / N i ≤ ∫ x, g x ^ 2 ∂μ := by
  classical
  have inn : ∀ {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ), inner ℝ (hu.toLp u) (hv.toLp v) = ∫ x, u x * v x ∂μ := fun hu hv => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  set G := hg.toLp g with hG
  set v : Q → Lp ℝ 2 μ := fun i => (hψ i i.2).toLp (ψ i) with hv
  have h1 : ∀ i j : Q, i ≠ j → inner ℝ (v i) (v j) = 0 := fun i j hij => by
    rw [hv, inn]; exact ho i i.2 j j.2 fun h => hij (Subtype.ext h)
  have h2 : ∀ i : Q, ‖v i‖ ^ 2 ≤ N i := fun i => by
    rw [← real_inner_self_eq_norm_sq, hv, inn]
    simpa only [← pow_two] using hn i i.2
  have h3 : ∀ i : Q, inner ℝ G (v i) = ∫ x, g x * ψ i x ∂μ := fun i => inn _ _
  have h4 : ‖G‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, inn]; simp only [← pow_two]
  rw [← h4, ← Finset.sum_coe_sort Q]
  set a : Q → ℝ := fun i => inner ℝ G (v i) / N i with ha
  have h5 := norm_sub_sq_real G (∑ i, a i • v i)
  rw [norm_sum_orth h1, inner_sum] at h5
  have h6 : ∑ i, inner ℝ G (a i • v i) = ∑ i : Q, inner ℝ G (v i) ^ 2 / N i := Finset.sum_congr rfl fun i _ => by
    rw [inner_smul_right, ha]; ring
  have h7 : ∑ i, a i ^ 2 * ‖v i‖ ^ 2 ≤ ∑ i : Q, inner ℝ G (v i) ^ 2 / N i := Finset.sum_le_sum fun i _ => by
    have h8 := hN i i.2
    calc _ ≤ a i ^ 2 * N i := mul_le_mul_of_nonneg_left (h2 i) (sq_nonneg _)
      _ = _ := by rw [ha]; field_simp
  rw [h6] at h5
  simp_rw [← h3]
  linarith [sq_nonneg ‖G - ∑ i, a i • v i‖]

/-- The test function of a record. -/
noncomputable def rpsi (m dn : ℕ) (lam : ℤ) (b T : ℝ) (q : ℕ × ℕ) : ℝ × ℝ → ℝ := psi (leftFree m dn q.1) (kk m dn lam q) q.1 b T

theorem kk_nonneg (q : ℕ × ℕ) : 0 ≤ kk m dn lam q := add_nonneg (Nat.cast_nonneg _) (Count.offset_nonneg _)

theorem two_offset (R : ℕ) : ∃ N : ℤ, 2 * offset m dn lam R = N := by
  unfold offset; split_ifs
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩

theorem prod_psi (q q' : ℕ × ℕ) {b T : ℝ} (hbT : b < T) : ∫ p in Ioc b T ×ˢ Ioo 0 Real.pi, rpsi m dn lam b T q p * rpsi m dn lam b T q' p =
    (T - b) * (∫ x in (0 : ℝ)..1, md' (leftFree m dn q.1) (kk m dn lam q) x * md' (leftFree m dn q'.1) (kk m dn lam q') x) *
      ∫ t in (0 : ℝ)..Real.pi, Real.cos (q.1 / 2 * t) * Real.cos (q'.1 / 2 * t) := by
  have hd : T - b ≠ 0 := (sub_pos.2 hbT).ne'
  have c1 := continuous_md' (leftFree m dn q.1) (kk m dn lam q)
  have c2 := continuous_md' (leftFree m dn q'.1) (kk m dn lam q')
  rw [(iter (f := fun p => rpsi m dn lam b T q p * rpsi m dn lam b T q' p) ((continuous_psi _ _ _ _ _).mul (continuous_psi _ _ _ _ _)) hbT.le).2]
  have e : ∀ s, ∫ t in (0 : ℝ)..Real.pi, rpsi m dn lam b T q (s, t) * rpsi m dn lam b T q' (s, t) =
      md' (leftFree m dn q.1) (kk m dn lam q) ((s - b) / (T - b)) * md' (leftFree m dn q'.1) (kk m dn lam q') ((s - b) / (T - b)) *
        ∫ t in (0 : ℝ)..Real.pi, Real.cos (q.1 / 2 * t) * Real.cos (q'.1 / 2 * t) := fun s => by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by simp only [rpsi, psi]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_mul_const]
  congr 1
  have h1 := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := 1)
    (f := fun s => md' (leftFree m dn q.1) (kk m dn lam q) ((s - b) / (T - b)) * md' (leftFree m dn q'.1) (kk m dn lam q') ((s - b) / (T - b))) (T - b) b
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at h1
  rw [← h1]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hd]

theorem orth_rpsi {q q' : ℕ × ℕ} (hq : IsRecord dn q) (hq' : IsRecord dn q') (hne : q ≠ q') {b T : ℝ} (hbT : b < T) :
    ∫ p in Ioc b T ×ˢ Ioo 0 Real.pi, rpsi m dn lam b T q p * rpsi m dn lam b T q' p = 0 := by
  rw [prod_psi q q' hbT]
  by_cases hR : q.1 = q'.1
  · have hj : q.2 ≠ q'.2 := fun h => hne (Prod.ext hR h)
    obtain ⟨N, hN⟩ := two_offset (m := m) (dn := dn) (lam := lam) q.1
    have h1 : kk m dn lam q ≠ kk m dn lam q' := fun h => by
      unfold kk at h; rw [hR] at h
      exact hj (by exact_mod_cast add_right_cancel h)
    have h2 := orth_md' (leftFree m dn q.1) (kk_nonneg (m := m) (dn := dn) (lam := lam) q) (kk_nonneg (m := m) (dn := dn) (lam := lam) q') h1
      (n := (q.2 : ℤ) - q'.2) (N := q.2 + q'.2 + N) (by unfold kk; rw [hR]; push_cast; ring) (by unfold kk; rw [← hR]; push_cast; linarith)
    rw [← hR, h2, mul_zero, zero_mul]
  · rw [orth_cos hq.1 (hq.2.trans hq'.2.symm), ite_eq_right hR, mul_zero]

theorem norm_rpsi {q : ℕ × ℕ} (hq : IsRecord dn q) (hk : kk m dn lam q ≠ 0) {b T : ℝ} (hbT : b < T) :
    ∫ p in Ioc b T ×ˢ Ioo 0 Real.pi, rpsi m dn lam b T q p ^ 2 ≤ (T - b) * ((Real.pi * kk m dn lam q) ^ 2 * (Real.pi / 4)) := by
  have h0 := prod_psi (m := m) (dn := dn) (lam := lam) q q hbT
  simp only [← pow_two] at h0
  rw [h0]
  have h1 := orth_cos (R := q.1) (R' := q.1) hq.1 rfl
  rw [ite_eq_left rfl] at h1
  simp only [← pow_two] at h1
  rw [h1]
  obtain ⟨N, hN⟩ := two_offset (m := m) (dn := dn) (lam := lam) q.1
  have h2 := norm_md' (l := leftFree m dn q.1) (k := kk m dn lam q) (N := q.2 + q.2 + N) (by unfold kk; push_cast; linarith)
  have h3 : ∫ x in (0 : ℝ)..1, md (leftFree m dn q.1) (kk m dn lam q) x * md (leftFree m dn q.1) (kk m dn lam q) x = 1 / 2 := by
    have hN' : (q.2 : ℤ) + q.2 + N ≠ 0 := fun h => by
      have : ((q.2 : ℤ) + q.2 + N : ℤ) = (2 * kk m dn lam q : ℝ) := by unfold kk; push_cast; linarith
      rw [h] at this; push_cast at this
      exact hk (by linarith)
    have e1 : kk m dn lam q - kk m dn lam q = (0 : ℤ) := by push_cast; ring
    have e2 : kk m dn lam q + kk m dn lam q = ((q.2 : ℤ) + q.2 + N : ℤ) := by unfold kk; push_cast; linarith
    unfold md
    split_ifs
    · rw [integral_cc e1 e2, ite_eq_left rfl, ite_eq_right hN']; norm_num
    · rw [integral_ss e1 e2, ite_eq_left rfl, ite_eq_right hN']; norm_num
  rw [h3] at h2
  simp only [← pow_two] at h2
  have hd : 0 < T - b := sub_pos.2 hbT
  have := Real.pi_pos
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hd.le
  nlinarith

end FreeEnd.Lower.Bessel
