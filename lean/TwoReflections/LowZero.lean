/-
"Two Reflections at Fixed Common Spin", the low levels, part 20: the limits of a family are orthogonal to the limit of the wave of every record with another
leading term.
-/
import TwoReflections.LowFam
import TwoReflections.LowOrth
import TwoReflections.CountRecords

namespace TwoReflections.Low

open Finset Real VolumeGap Mode Filter Topology Count HalfStrip PhaseRule PhaseRule.Rule

variable {S m dn : ℕ} {lam : ℤ} {U : Ultrafilter Quad}

lemma profile_bound (S R : ℕ) : ∃ B : ℝ, ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B := by
  refine ⟨∑ n ∈ (((1 + Polynomial.X : Polynomial ℤ) ^ ((S + R) / 2) * (1 - Polynomial.X) ^ ((S - R) / 2)).support), ‖((Left.profile S R n : ℤ) : ℂ)‖, fun n => ?_⟩
  by_cases h : n ∈ (((1 + Polynomial.X : Polynomial ℤ) ^ ((S + R) / 2) * (1 - Polynomial.X) ^ ((S - R) / 2)).support)
  · exact single_le_sum (f := fun n => ‖((Left.profile S R n : ℤ) : ℂ)‖) (fun _ _ => norm_nonneg _) h
  · have : Left.profile S R n = 0 := Polynomial.notMem_support_iff.1 h
    rw [this, Int.cast_zero, norm_zero]
    exact sum_nonneg fun _ _ => norm_nonneg _

lemma tendsto_log_sqrt : Tendsto (fun M : ℝ => log M / √M) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  exact h.congr fun M => by rw [sqrt_eq_rpow]

lemma half_real (r : Prop) (c : ℝ) (v : ℂ) : half r ((c : ℂ) * v) = c * half r v := by
  unfold half; split_ifs <;> simp <;> ring

lemma half_sum (r : Prop) {ι : Type*} (s : Finset ι) (f : ι → ℂ) : half r (∑ i ∈ s, f i) = ∑ i ∈ s, half r (f i) := by
  unfold half; split_ifs
  · rw [Complex.re_sum, sum_div]
  · rw [Complex.im_sum, sum_div]

/-- The quasi-mode of a record along the ultrafilter: its place and the pairing of a family with its explicit wave. -/
lemma flat_small (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hU : ↑U ≤ patt m dn lam) {F : Quad → ℤ × ℤ → ℝ}
    {σ : Quad → ℝ} {X : ℝ} (H : Fam S U F σ X) {q : ℕ × ℕ} (hq : IsFixedRecord S q) (hX : X ≠ lead m dn lam q) :
    ∃ p : Quad → ℝ, (∀ᶠ o in (U : Filter Quad), 0 < p o) ∧ Tendsto (fun o => p o * log (size o)) U (𝓝 (target m dn lam q)) ∧
      Tendsto (fun o => ‖∑ s : Gr S o, (F o s : ℂ) * flat S q.1 lam (p o) (size o) s‖ / log (size o)) U (𝓝 0) := by
  obtain ⟨C, F₁, K, hC, B₁, hQ⟩ := quasi_mode_vector hS hn hpar hmn hq
  obtain ⟨B, hB⟩ := profile_bound S q.1
  have hM := size_lim hU
  have hL := (tendsto_len (m := m) (dn := dn) (lam := lam)).mono_left hU
  set C2 := 2 * (F₁ + K + B * 2) ^ 2 * ((S + 1) * (16 * zz + 9)) with hC2
  have h1 : ∀ o : Quad, ∃ (p : ℝ) (W : ℤ × ℤ → ℂ), HasPattern m dn lam o.1 o.2.1 o.2.2.1 o.2.2.2 → max B₁ 16 ≤ secondSmallest o.1 o.2.1 o.2.2.1 o.2.2.2 → Do S m dn lam ≤ size o →
      p ∈ Set.Ioo (0 : ℝ) 1 ∧ p * log (size o) + psi S m dn lam q.1 p = target m dn lam q ∧
        ∑ s : Gr S o, ‖W s - flat S q.1 lam p (size o) s‖ ^ 2 ≤ C2 ∧
        ∑ s : Gr S o, ‖∑ s' : Gr S o, (Ma S o s s' : ℂ) * W s' -
          ((2 * size o * (q.1 * p) : ℝ) : ℂ) * W s‖ ^ 2 ≤ (2 * size o) ^ 2 * (C * (1 / √(size o))) := fun o => by
    by_cases h2 : HasPattern m dn lam o.1 o.2.1 o.2.2.1 o.2.2.2 ∧ max B₁ 16 ≤ secondSmallest o.1 o.2.1 o.2.2.1 o.2.2.2 ∧ Do S m dn lam ≤ size o
    · obtain ⟨p, hp0, -, heq, g, b, b', b'', E, -, q2⟩ := hQ _ _ _ _ h2.1 ((le_max_left _ _).trans h2.2.1) _ rfl
      have hc : ((secondSmallest o.1 o.2.1 o.2.2.1 o.2.2.2 + 1 : ℕ) : ℝ) = size o := by unfold size; push_cast; ring
      rw [hc] at heq E q2
      have h16 : 16 ≤ size o := by
        have : ((16 : ℕ) : ℝ) ≤ secondSmallest o.1 o.2.1 o.2.2.1 o.2.2.2 := by exact_mod_cast (le_max_right _ _).trans h2.2.1
        unfold size; push_cast at this; linarith
      refine ⟨p, mode S m dn q.1 lam p (size o) g b, fun _ _ _ => ⟨hp0, ?_, mode_flat hn hS h2.1 (pat_o h2.1) hp0.1 h16 h2.2.2 hB E, q2⟩⟩
      unfold psi target; linarith
    · exact ⟨0, 0, fun a b c => absurd ⟨a, b, c⟩ h2⟩
  choose p W h2 using h1
  have hsec : Tendsto (fun o : Quad => secondSmallest o.1 o.2.1 o.2.2.1 o.2.2.2) (patt m dn lam) atTop := tendsto_comap.mono_left inf_le_left
  have h3 : ∀ᶠ o in (U : Filter Quad), p o ∈ Set.Ioo (0 : ℝ) 1 ∧ p o * log (size o) + psi S m dn lam q.1 (p o) = target m dn lam q ∧
        ∑ s : Gr S o, ‖W o s - flat S q.1 lam (p o) (size o) s‖ ^ 2 ≤ C2 ∧
        ∑ s : Gr S o, ‖∑ s' : Gr S o, (Ma S o s s' : ℂ) * W o s' -
          ((2 * size o * (q.1 * p o) : ℝ) : ℂ) * W o s‖ ^ 2 ≤ (2 * size o) ^ 2 * (C * (1 / √(size o))) := by
    filter_upwards [patt_ev hU, (hsec.mono_left hU).eventually_ge_atTop (max B₁ 16), hM.eventually_ge_atTop (Do S m dn lam)] with o a b c
    exact h2 o a b c
  -- the place
  obtain ⟨h0, -, Mo, hMo, hMo'⟩ := psi_facts S m dn lam q.1
  have hpl : Tendsto (fun o => p o * log (size o)) U (𝓝 (target m dn lam q)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h4 : Tendsto (fun o => Mo * (2 * target m dn lam q) / log (size o)) U (𝓝 0) := tendsto_const_nhds.div_atTop hL
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h4
    filter_upwards [h3, hL.eventually_gt_atTop (2 * Mo)] with o h5 h6
    have h7 := root_bound h0 hMo' h5.1 h5.2.1
    have hL0 : 0 < log (size o) := by linarith
    rw [Real.norm_eq_abs, mul_div_assoc]
    refine h7.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hL0).2 ?_) hMo.le)
    have h8 := (abs_le.1 h7).2
    nlinarith [h5.1.1]
  refine ⟨p, h3.mono fun o h => h.1.1, hpl, ?_⟩
  -- the distance of the places
  set d := |X - lead m dn lam q| with hd
  have hd0 : 0 < d := abs_pos.2 (sub_ne_zero.2 hX)
  have h4 : ∀ᶠ o in (U : Filter Quad), d / 2 < |σ o / (2 * size o) * log (size o) - q.1 * (p o * log (size o))| :=
    ((H.lim.sub (hpl.const_mul (q.1 : ℝ))).abs).eventually (lt_mem_nhds (half_lt_self hd0))
  have hlim : Tendsto (fun o => 2 / d * √(C * (log (size o) / √(size o))) + √(C2 / log (size o))) U (𝓝 0) := by
    have t1 := ((continuous_sqrt.tendsto _).comp ((tendsto_log_sqrt.comp hM).const_mul C)).const_mul (2 / d)
    have t2 := (continuous_sqrt.tendsto _).comp (tendsto_const_nhds.div_atTop hL : Tendsto (fun o => C2 / log (size o)) U (𝓝 0))
    have := t1.add t2
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun o => div_nonneg (norm_nonneg _) (log_nonneg (by unfold size; linarith [(Nat.cast_nonneg (secondSmallest o.1 o.2.1 o.2.2.1 o.2.2.2) : (0 : ℝ) ≤ _)]))) ?_ hlim
  filter_upwards [h3, h4, H.norm, H.pos, H.eig, hL.eventually_gt_atTop 0] with o h5 h6 h7 h8 h9 h10
  obtain ⟨k1, -, k3, k4⟩ := h5
  have hs0 := size_pos o
  have hq0 : (0 : ℝ) < q.1 := by exact_mod_cast hq.1
  have hA := Ma_symm S o
  have hrr : 0 ≤ C * (1 / √(size o)) := by positivity
  have h11 := orth_place hA (f := fun s : Gr S o => F o s) (W := fun s => W o s) (μ := 2 * size o * (q.1 * p o)) (r := 2 * size o * √(C * (1 / √(size o)))) h8
    (by have := k1.1; positivity) h9 (by rw [mul_pow, sq_sqrt hrr]; exact k4) (by positivity)
  rw [h7] at h11
  set N1 := ‖∑ s : Gr S o, (F o s : ℂ) * W o s‖ with hN1
  have h12 : N1 / log (size o) ≤ 2 / d * √(C * (log (size o) / √(size o))) := by
    have e1 : |σ o - 2 * size o * (q.1 * p o)| = 2 * size o * (|σ o / (2 * size o) * log (size o) - q.1 * (p o * log (size o))| / log (size o)) := by
      rw [show σ o / (2 * size o) * log (size o) - q.1 * (p o * log (size o)) = (σ o - 2 * size o * (q.1 * p o)) * (log (size o) / (2 * size o)) by field_simp,
        abs_mul, abs_of_pos (show 0 < log (size o) / (2 * size o) by positivity)]
      field_simp
    have h13 : d / 2 * (N1 / log (size o)) ≤ √(log (size o)) * √(C * (1 / √(size o))) := by
      rw [e1] at h11
      have h14 : 2 * size o * (|σ o / (2 * size o) * log (size o) - q.1 * (p o * log (size o))| * (N1 / log (size o))) ≤ 2 * size o * (√(log (size o)) * √(C * (1 / √(size o)))) := by
        refine le_trans (le_of_eq ?_) (h11.trans (le_of_eq ?_)) <;> ring
      exact (mul_le_mul_of_nonneg_right h6.le (div_nonneg (norm_nonneg _) h10.le)).trans (le_of_mul_le_mul_left h14 (by positivity))
    rw [← sqrt_mul h10.le, show log (size o) * (C * (1 / √(size o))) = C * (log (size o) / √(size o)) by ring] at h13
    rw [div_mul_eq_mul_div, le_div_iff₀ hd0]
    linarith
  have h15 : ‖∑ s : Gr S o, (F o s : ℂ) * (W o s - flat S q.1 lam (p o) (size o) s)‖ ≤ √(log (size o)) * √C2 := by
    refine (cs_mixed (fun s : Gr S o => F o s) _).trans ?_
    rw [h7]; exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt k3) (sqrt_nonneg _)
  have h16 : ∑ s : Gr S o, (F o s : ℂ) * flat S q.1 lam (p o) (size o) s = ∑ s : Gr S o, (F o s : ℂ) * W o s -
      ∑ s : Gr S o, (F o s : ℂ) * (W o s - flat S q.1 lam (p o) (size o) s) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun s _ => by ring
  have h17 : √(log (size o)) * √C2 / log (size o) = √(C2 / log (size o)) := by
    rw [sqrt_div' _ h10.le, div_eq_div_iff h10.ne' (sqrt_pos.2 h10).ne']
    have := mul_self_sqrt h10.le
    linear_combination √C2 * this
  rw [h16]
  refine (div_le_div_of_nonneg_right (norm_sub_le _ _) h10.le).trans ?_
  rw [add_div, ← h17]
  exact add_le_add h12 (div_le_div_of_nonneg_right h15 h10.le)

/-- The explicit wave of a record on a diagonal has a limit. -/
lemma wave_amp (hU : ↑U ≤ patt m dn lam) {q : ℕ × ℕ} (hq : IsFixedRecord S q) (hlam : (lam - q.1) % 2 = 0) {p : Quad → ℝ} (hp : ∀ᶠ o in (U : Filter Quad), 0 < p o)
    (hτ : Tendsto (fun o => p o * log (size o)) U (𝓝 (target m dn lam q))) (c : ℝ) :
    Amp S U (fun o k => c * half (FreeEnd.rightFree lam q.1) (shp (Right.reflRight S lam q.1 (p o)) (p o * (log (rk S k) - log (size o)))))
      (fun t => c * wv (FreeEnd.rightFree lam q.1) (target m dn lam q * (t - 1))) (|c| + 6 * c ^ 2) := by
  have hM := size_lim hU
  have hb : ∀ᶠ o in (U : Filter Quad), ∀ k, |half (FreeEnd.rightFree lam q.1) (shp (Right.reflRight S lam q.1 (p o)) (p o * (log (rk S k) - log (size o))))| ≤ 1 := by
    filter_upwards [hp] with o h k
    refine (abs_half _ _).trans ?_
    linarith [norm_shp (norm_reflRight S q.1 lam h).le (p o * (log (rk S k) - log (size o)))]
  refine ⟨?_, fun ε hε η hη => ?_, ?_, ?_⟩
  · unfold wv; split_ifs <;> fun_prop
  · filter_upwards [wave_lim (S := S) hq.1 hlam hM hp hτ (ε / (|c| + 1)) (by positivity) η hη] with o h k h1 h2
    have h3 := h k h1 h2
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg c)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg c]
  · filter_upwards [hb] with o h k _
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h k) (abs_nonneg c), sq_nonneg c]
  · filter_upwards [hb, (Ko_facts S hU).1] with o h h1
    have hs0 := size_pos o
    have h2 : ∀ k ∈ Ico (Ko S o) (No o), (c * half (FreeEnd.rightFree lam q.1) (shp (Right.reflRight S lam q.1 (p o)) (p o * (log (rk S k) - log (size o))))) ^ 2 / rk S k ≤
        c ^ 2 * (2 / size o) := fun k hk => by
      have h3 : size o / 2 ≤ rk S k := h1.1.trans (by have : (Ko S o : ℝ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
                                                      unfold rk; linarith)
      have h4 := pow_le_pow_left₀ (abs_nonneg _) (h k) 2
      rw [sq_abs, one_pow] at h4
      rw [mul_pow, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c)
      rw [div_le_div_iff₀ (rk_pos S k) hs0]
      nlinarith
    refine (sum_le_sum h2).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    have h5 : ((No o - Ko S o : ℕ) : ℝ) ≤ 3 * size o := le_trans (by exact_mod_cast Nat.sub_le _ _) (Nat.floor_le (by linarith))
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
    rw [show 3 * size o * (c ^ 2 * (2 / size o)) = 6 * c ^ 2 by field_simp; ring]
    linarith [abs_nonneg c]

/-- **Orthogonality to the waves at the other places.** -/
theorem coef_zero (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hU : ↑U ≤ patt m dn lam) {F : Quad → ℤ × ℤ → ℝ}
    {σ : Quad → ℝ} {X : ℝ} (H : Fam S U F σ X) {g : ℕ → ℝ → ℝ} {C : ℝ} (hg : ∀ n ≤ S, Amp S U (fun o => amp S (F o) n) (g n) C)
    (hz : ∀ᶠ o in (U : Filter Quad), ∀ n ≤ S, ∀ k, No o ≤ k → amp S (F o) n k = 0) {q : ℕ × ℕ} (hq : IsFixedRecord S q) (hX : X ≠ lead m dn lam q) :
    ∑ n ∈ range (S + 1), ∫ t in (0 : ℝ)..1, g n t * (Left.profile S q.1 n / S.choose n * wv (FreeEnd.rightFree lam q.1) (target m dn lam q * (t - 1))) = 0 := by
  obtain ⟨p, hp, hτ, h1⟩ := flat_small hS hn hpar hmn hU H hq hX
  have hlam : (lam - q.1) % 2 = 0 := by have := hq.2.2; omega
  have h2 := tendsto_finset_sum (range (S + 1)) fun n hn' =>
    (hg n (Nat.lt_succ_iff.1 (mem_range.1 hn'))).pair hU (wave_amp hU hq hlam hp hτ (Left.profile S q.1 n / S.choose n))
  refine tendsto_nhds_unique h2 (squeeze_zero_norm' ?_ h1)
  filter_upwards [H.src, hz, patt_ev hU, (tendsto_len.mono_left hU).eventually_gt_atTop 0] with o h3 h4 h5 h6
  rw [pair_flat hS h5 h3 h4 (size_pos o) q.1 (p o), norm_mul, Complex.norm_I, one_mul]
  set V := ∑ n ∈ range (S + 1), ∑ k ∈ range (No o), ((amp S (F o) n k * (Left.profile S q.1 n / S.choose n) / rk S k : ℝ) : ℂ) *
    shp (Right.reflRight S lam q.1 (p o)) (p o * (log (rk S k) - log (size o))) with hV
  have e : ∑ n ∈ range (S + 1), ∑ k ∈ range (No o), amp S (F o) n k * (Left.profile S q.1 n / S.choose n *
      half (FreeEnd.rightFree lam q.1) (shp (Right.reflRight S lam q.1 (p o)) (p o * (log (rk S k) - log (size o))))) / (rk S k * log (size o)) =
      half (FreeEnd.rightFree lam q.1) V / log (size o) := by
    rw [hV, half_sum, sum_div]
    refine sum_congr rfl fun n _ => ?_
    rw [half_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [half_real]
    have := (rk_pos S k).ne'
    field_simp
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos h6]
  exact div_le_div_of_nonneg_right ((abs_half _ _).trans (by linarith [norm_nonneg V])) h6.le

end TwoReflections.Low
