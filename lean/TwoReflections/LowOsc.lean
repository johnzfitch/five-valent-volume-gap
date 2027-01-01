/-
"Two Reflections at Fixed Common Spin", the low levels, part 13: the amplitudes of a vector with a small image vary slowly on the scale `log N / log M`.
-/
import TwoReflections.LowSlow
import TwoReflections.LowBound
import TwoReflections.CountPatt
import TwoReflections.ModeMain

namespace TwoReflections.Low

open Finset Real VolumeGap Mode Filter Topology Count

variable {S m dn x y z w : ℕ} {lam : ℤ} {M D : ℝ}

lemma rk_one (S k : ℕ) : 1 ≤ rk S k := by linarith [rk_ge S k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma rk_succ (S k : ℕ) : rk S (k + 1) = rk S k + 1 := by unfold rk; push_cast; ring

lemma harm_up (S a n : ℕ) : ∑ i ∈ range n, 1 / rk S (a + i) ≤ 2 * (log (rk S (a + n)) - log (rk S a)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, rk_succ]
    have h1 := rk_one S (a + n)
    generalize rk S (a + n) = r at *
    have h2 := one_sub_inv_le_log_of_pos (show 0 < (r + 1) / r by positivity)
    rw [log_div (by positivity) (by positivity), inv_div, one_sub_div (by positivity), add_sub_cancel_left] at h2
    have h3 : 1 / r ≤ 2 * (1 / (r + 1)) := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith

lemma sq_up (S a n : ℕ) : ∑ i ∈ range n, 1 / rk S (a + i) ^ 2 ≤ 2 / rk S a - 2 / rk S (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, rk_succ]
    have h1 := rk_one S (a + n)
    generalize rk S (a + n) = r at *
    have h2 : 1 / r ^ 2 ≤ 2 / r - 2 / (r + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos (show 0 < r by linarith) 2, pow_pos (show 0 < r by linarith) 3]
    linarith

/-- The constant of the step of one amplitude. -/
noncomputable def cn (S : ℕ) (D : ℝ) : ℝ := 2 / √(1 / 4) * (2 * (S + 2)) ^ (S + 1) * (80 * D ^ 2 / √(1 / 4))

/-- The change of an amplitude between two rows. -/
lemma osc_two (hS : 0 < S) (hp : HalfStrip.HasPattern m dn lam x y z w) (hdn : dn % 2 = S % 2) (P : Pat S lam x y z w M D) (hM : 32 * D ≤ M)
    (hL : 0 < Real.log M) {F : ℤ × ℤ → ℝ} {Z : ℕ} {A C : ℝ} (hA : 0 ≤ A) (H : Small S x y z w M A F Z) (hC : ∀ k, rk S k ≤ (1 - 1 / 4) * M → T S (amp S F) k ≤ C) {k k' : ℕ}
    (hkk : k ≤ k') (h0 : 8 * D ≤ rk S k) (h1 : (m : ℝ) + dn + S ≤ k) (h2 : rk S k' ≤ M / 2) {n : ℕ} (hn : n ≤ S) :
    |amp S F n k' - amp S F n k| ≤ cn S D * (√(2 * A * ((log (rk S k') - log (rk S k)) / Real.log M)) + 2 * C * (rk S k' / M + 2 / rk S k)) := by
  have hD := P.one
  have hM0 : 0 < M := by linarith
  have hc : 0 ≤ cn S D := by unfold cn; positivity
  obtain ⟨l, rfl⟩ : ∃ l, k' = k + l := ⟨k' - k, by omega⟩
  have hrow : ∀ i ≤ l, rk S (k + i) ≤ (1 - 1 / 4) * M := fun i hi => by
    have : (i : ℝ) ≤ l := by exact_mod_cast hi
    unfold rk at *; push_cast at *; linarith
  have hC0 : 0 ≤ C := (T_nonneg _ _ _).trans (hC k (hrow 0 (Nat.zero_le _)))
  have hr : ∀ i, 0 < rk S i + 1 / 2 := fun i => by linarith [rk_pos S i]
  have step : ∀ i ∈ range l, |amp S F n (k + i + 1) - amp S F n (k + i)| ≤ cn S D * (G S x y z w (amp S F) (k + i) / M + (1 / M + 1 / rk S (k + i) ^ 2) * (2 * C)) := fun i hi => by
    have hi' := mem_range.1 hi
    have a1 : rk S k ≤ rk S (k + i) := by unfold rk; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    refine (step_mid (θ := 1 / 4) hS hp hdn P (by norm_num) (by norm_num) (by linarith) H.src (h0.trans a1)
      (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (hrow i hi'.le) hn).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hc
    have b1 := hC _ (hrow i hi'.le)
    have b2 := hC _ (hrow (i + 1) hi')
    have b3 : 0 ≤ 1 / M + 1 / rk S (k + i) ^ 2 := by positivity
    have b4 := mul_le_mul_of_nonneg_left (show T S (amp S F) (k + i) + T S (amp S F) (k + i + 1) ≤ 2 * C by rw [← add_assoc] at b2; linarith) b3
    linarith
  have tel : amp S F n (k + l) - amp S F n k = ∑ i ∈ range l, (amp S F n (k + i + 1) - amp S F n (k + i)) := (sum_range_sub (fun i => amp S F n (k + i)) l).symm
  rw [tel]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum step).trans ?_)
  rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc
  · rw [← sum_div, div_le_iff₀ hM0]
    have g1 : (∑ i ∈ range l, G S x y z w (amp S F) (k + i)) ^ 2 ≤ (∑ i ∈ range l, (rk S (k + i) + 1 / 2) * G S x y z w (amp S F) (k + i) ^ 2) * ∑ i ∈ range l, 1 / (rk S (k + i) + 1 / 2) :=
      sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun i _ => mul_nonneg (hr _).le (sq_nonneg _)) (fun i _ => by have := hr (k + i); positivity)
        fun i _ => by rw [mul_right_comm, mul_one_div_cancel (hr _).ne', one_mul]
    have g2 : ∑ i ∈ range l, (rk S (k + i) + 1 / 2) * G S x y z w (amp S F) (k + i) ^ 2 ≤ A * M ^ 2 / Real.log M := by
      have H' := H.extend (b := k + l) (by have := rk_ge S (k + l); linarith)
      refine le_trans ?_ H'.out
      have := sum_Ico_eq_sum_range (fun i => (rk S i + 1 / 2) * G S x y z w (amp S F) i ^ 2) k (k + l)
      rw [Nat.add_sub_cancel_left] at this
      rw [← this]
      exact sum_le_sum_of_subset_of_nonneg (fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; exact lt_max_of_lt_right hi.2) fun i _ _ => mul_nonneg (hr i).le (sq_nonneg _)
    have g3 : ∑ i ∈ range l, 1 / (rk S (k + i) + 1 / 2) ≤ 2 * (log (rk S (k + l)) - log (rk S k)) :=
      (sum_le_sum fun i _ => one_div_le_one_div_of_le (rk_pos S _) (by linarith)).trans (harm_up S k l)
    have g4 := g1.trans (mul_le_mul g2 g3 (sum_nonneg fun i _ => by have := hr (k + i); positivity) (by positivity))
    have g5 := abs_le_sqrt g4
    refine (le_abs_self _).trans (g5.trans (le_of_eq ?_))
    rw [show A * M ^ 2 / Real.log M * (2 * (log (rk S (k + l)) - log (rk S k))) = 2 * A * ((log (rk S (k + l)) - log (rk S k)) / Real.log M) * M ^ 2 by ring,
      sqrt_mul' _ (sq_nonneg M), sqrt_sq hM0.le]
  · rw [mul_comm (2 * C)]
    refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
    · rw [mul_one_div]
      refine div_le_div_of_nonneg_right ?_ hM0.le
      have := rk_ge S (k + l); push_cast at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · exact (sq_up S k l).trans (by linarith [show 0 ≤ 2 / rk S (k + l) by have := rk_pos S (k + l); positivity])

/-- **The amplitudes vary slowly.** -/
theorem amp_slow (hS : 0 < S) (hdn : dn % 2 = S % 2) {U : Ultrafilter Quad} (hU : ↑U ≤ patt m dn lam) {F : Quad → ℤ × ℤ → ℝ} {Z : Quad → ℕ} {A : ℝ} (hA : 0 ≤ A)
    (H : ∀ᶠ o in (U : Filter Quad), Small S o.1 o.2.1 o.2.2.1 o.2.2.2 (size o) A (F o) (Z o)) {n : ℕ} (hn : n ≤ S) : Slow U S size fun o k => amp S (F o) n k := by
  set D : ℝ := S + 2 * m + 2 * dn + |(lam : ℝ)| + 1 with hDdef
  have hD : 1 ≤ D := by
    have a1 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    have a2 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have a3 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
    have a4 := abs_nonneg (lam : ℝ)
    linarith
  have hlen : Tendsto (fun o => Real.log (size o)) U atTop := tendsto_len.mono_left hU
  have hsize : Tendsto size U atTop := (tendsto_exp_atTop.comp hlen).congr fun o => exp_log (size_pos o)
  have hpat : ∀ᶠ o in (U : Filter Quad), HalfStrip.HasPattern m dn lam o.1 o.2.1 o.2.2.1 o.2.2.2 := by
    have h : ∀ᶠ o in patt m dn lam, HalfStrip.HasPattern m dn lam o.1 o.2.1 o.2.2.1 o.2.2.2 := eventually_patt.2 ⟨0, fun _ _ _ _ h _ => h⟩
    exact h.filter_mono hU
  have hPat : ∀ o : Quad, HalfStrip.HasPattern m dn lam o.1 o.2.1 o.2.2.1 o.2.2.2 → Pat S lam o.1 o.2.1 o.2.2.1 o.2.2.2 (size o) D := fun o h => by
    have := pat_of_pattern (S := S) h
    push_cast at this; exact this
  obtain ⟨C, hC1, M₀, hC⟩ := amp_bound S m dn hS hdn hD (θ := 1 / 4) (by norm_num) le_rfl hA
  have hbd : ∀ᶠ o in (U : Filter Quad), ∀ k, rk S k ≤ (1 - 1 / 4) * size o → T S (amp S (F o)) k ≤ C := by
    filter_upwards [H, hpat, hsize.eventually_ge_atTop M₀] with o h1 h2 h3
    exact hC _ _ _ _ _ _ h3 h2 (hPat o h2) _ _ h1
  refine ⟨⟨C, ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [hbd] with o h k hk
    exact (le_T _ hn k).trans (h k (by linarith [size_pos o]))
  have hc : 0 < cn S D := by unfold cn; have : 0 < √(1 / 4 : ℝ) := sqrt_pos.2 (by norm_num); positivity
  refine ⟨(ε / (2 * cn S D)) ^ 2 / (2 * A + 1), by positivity, fun η hη => ?_⟩
  have e1 : Tendsto (fun o => 1 / size o ^ η) U (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hη).comp hsize)
  have e2 : ∀ᶠ o in (U : Filter Quad), cn S D * (2 * C * (3 * (1 / size o ^ η))) < ε / 2 := by
    have := ((e1.const_mul 3).const_mul (2 * C)).const_mul (cn S D)
    simp only [mul_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hε))
  have e3 : Tendsto (fun o => size o ^ η) U atTop := (tendsto_rpow_atTop hη).comp hsize
  filter_upwards [H, hpat, hbd, e2, hsize.eventually_ge_atTop (32 * D), hlen.eventually_gt_atTop 0, inside (S := S) hsize hη,
    e3.eventually_ge_atTop (8 * D + m + dn + S + S / 4 + 1)] with o h1 h2 h3 h4 h5 h6 h7 h8 k k' hkk hk hk' hd
  have hM0 := size_pos o
  have hpw : size o ^ η = exp (η * Real.log (size o)) := by rw [rpow_def_of_pos hM0, mul_comm]
  have r1 : size o ^ η ≤ rk S k := by rw [hpw]; exact (le_log_iff_exp_le (rk_pos S k)).1 hk
  have r2 : rk S k' / size o ≤ 1 / size o ^ η := by
    have h9 := (log_le_iff_le_exp (rk_pos S k')).1 hk'
    rw [div_le_div_iff₀ hM0 (rpow_pos_of_pos hM0 _), one_mul, hpw]
    refine (mul_le_mul_of_nonneg_right h9 (exp_pos _).le).trans (le_of_eq ?_)
    rw [← exp_add, show (1 - η) * Real.log (size o) + η * Real.log (size o) = Real.log (size o) by ring, exp_log hM0]
  have p0 := rpow_pos_of_pos hM0 η
  have r3 : 2 / rk S k ≤ 2 * (1 / size o ^ η) := by rw [mul_one_div]; exact div_le_div_of_nonneg_left two_pos.le p0 r1
  have q1 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have q2 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have q3 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  refine (osc_two hS h2 hdn (hPat o h2) h5 h6 hA h1 h3 hkk (by linarith) (by have := h8.trans r1; unfold rk at this; linarith) (h7 k' hk') hn).trans ?_
  have t1 : √(2 * A * ((log (rk S k') - log (rk S k)) / Real.log (size o))) ≤ ε / (2 * cn S D) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have t2 := (div_le_iff₀ h6).2 hd
    refine (mul_le_mul_of_nonneg_left t2 (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (ε / (2 * cn S D))]
  have t3 : 2 * C * (rk S k' / size o + 2 / rk S k) ≤ 2 * C * (3 * (1 / size o ^ η)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have t4 := mul_le_mul_of_nonneg_left (add_le_add t1 t3) hc.le
  rw [mul_add] at t4
  have t5 : cn S D * (ε / (2 * cn S D)) = ε / 2 := by field_simp
  linarith

end TwoReflections.Low
