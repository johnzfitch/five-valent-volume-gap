/-
"Two Reflections at Fixed Common Spin", the low levels, part 16: the mass above the row `M / 2` is bounded.
-/
import TwoReflections.LowBound

namespace TwoReflections.Low

open Finset Real VolumeGap Mode

variable {D : ℝ}

/-- **The mass above the middle.** -/
theorem tail_mass (S m dn : ℕ) (hS : 0 < S) (hdn : dn % 2 = S % 2) (hD : 1 ≤ D) {A : ℝ} (hA : 0 ≤ A) : ∃ B : ℝ, ∃ M₀ : ℝ,
    ∀ (x y z w : ℕ) (lam : ℤ) (M : ℝ), M₀ ≤ M → HalfStrip.HasPattern m dn lam x y z w → Pat S lam x y z w M D → ∀ F Z, Small S x y z w M A F Z →
      ∀ K : ℕ, M / 2 ≤ rk S K → ∀ n ≤ S, ∑ k ∈ Ico K ⌊3 * M⌋₊, amp S F n k ^ 2 / rk S k ≤ B := by
  obtain ⟨θ, hθ, hθ1, C', hC'0, M₁, h1⟩ := corner_mass S hD
  obtain ⟨C, hC1, M₂, h2⟩ := amp_bound S m dn hS hdn hD hθ hθ1 hA
  refine ⟨6 * C ^ 2 + 2 * (C' * (C ^ 2 + A)), max (max M₁ M₂) ((S + m + dn + 4) / θ + 2 * (m + dn + S + 4) + exp 1), fun x y z w lam M hM hp P F Z H K hK n hn => ?_⟩
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have d0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have hM3 := (le_max_right _ _).trans hM
  have p0 : 0 < (S + m + dn + 4) / θ := by positivity
  have p1 := exp_pos (1 : ℝ)
  have hM0 : 0 < M := by linarith
  have hL : 1 ≤ Real.log M := (le_log_iff_exp_le hM0).2 (by linarith)
  have hθM : S + m + dn + 4 ≤ θ * M := by
    have : (S + m + dn + 4) / θ ≤ M := by linarith
    rwa [div_le_iff₀ hθ, mul_comm] at this
  have hb3 : ((⌊3 * M⌋₊ : ℕ) : ℝ) ≤ 3 * M := Nat.floor_le (by positivity)
  have H' := H.extend hb3
  have hZb : Z ≤ ⌊3 * M⌋₊ := Nat.le_floor H.len
  rw [max_eq_right hZb] at H'
  set b := ⌊3 * M⌋₊ with hbdef
  have e : ∀ j : ℕ, rk S j = rk S 0 + j := fun j => by unfold rk; push_cast; ring
  have r0 : rk S 0 ≤ S + 1 := by unfold rk; push_cast; linarith
  -- a row next to the high end
  obtain ⟨K₁, hK1, hK2⟩ : ∃ K₁ : ℕ, (1 - 2 * θ) * M ≤ rk S K₁ ∧ rk S K₁ ≤ (1 - θ) * M := by
    have h3 : 0 ≤ (1 - θ) * M - rk S 0 := by nlinarith
    refine ⟨⌊(1 - θ) * M - rk S 0⌋₊, ?_, ?_⟩
    · have := Nat.lt_floor_add_one ((1 - θ) * M - rk S 0)
      rw [e]; linarith
    · have := Nat.floor_le h3
      rw [e]; linarith
  have hK1' : M / 2 ≤ rk S K₁ := by nlinarith
  have hKb : K₁ ≤ b := by
    refine Nat.le_floor ?_
    have := rk_ge S K₁; nlinarith
  have hKm : m + dn ≤ K₁ := by
    have h3 : ((m + dn : ℕ) : ℝ) ≤ K₁ := by push_cast; rw [e] at hK1'; linarith
    exact_mod_cast h3
  have hT := h2 x y z w lam M ((le_max_right _ _).trans ((le_max_left _ _).trans hM)) hp P F b H'
  have hmass := h1 m dn x y z w lam M ((le_max_left _ _).trans ((le_max_left _ _).trans hM)) hdn hp P F H.src K₁ hK1 hKm (b - K₁)
    fun n hn k hk => H'.zero n hn k (by omega)
  have hG : ∑ i ∈ range (b - K₁), (rk S (K₁ + i) + 1 / 2) * G S x y z w (amp S F) (K₁ + i) ^ 2 ≤ A * M ^ 2 := by
    rw [← sum_Ico_eq_sum_range (fun k => (rk S k + 1 / 2) * G S x y z w (amp S F) k ^ 2)]
    refine (sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [mem_Ico] at hk; exact mem_range.2 hk.2) fun k _ _ => ?_).trans (H'.out.trans ?_)
    · exact mul_nonneg (by linarith [rk_pos S k]) (sq_nonneg _)
    · exact div_le_self (by positivity) hL
  have hTK : T S (amp S F) K₁ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (T_nonneg _ _ _) (hT K₁ hK2) 2
  have hcor : ∑ i ∈ range (b - K₁), amp S F n (K₁ + i + 1) ^ 2 ≤ C' * M * (C ^ 2 + A) := by
    refine (single_le_sum (f := fun n => ∑ i ∈ range (b - K₁), amp S F n (K₁ + i + 1) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_range.2 (Nat.lt_succ_of_le hn))).trans
      (hmass.trans (mul_le_mul_of_nonneg_left (add_le_add hTK ?_) (by positivity)))
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; exact hG
  -- the terms
  have term : ∀ k ∈ Ico K b, amp S F n k ^ 2 / rk S k ≤ 2 / M * C ^ 2 + 2 / M * (if K₁ < k then amp S F n k ^ 2 else 0) := fun k hk => by
    have hkr : M / 2 ≤ rk S k := hK.trans (by have : (K : ℝ) ≤ k := by exact_mod_cast (mem_Ico.1 hk).1
                                              unfold rk; linarith)
    have h3 : amp S F n k ^ 2 / rk S k ≤ 2 / M * amp S F n k ^ 2 := by
      rw [div_le_iff₀ (rk_pos S k)]
      have : 1 ≤ 2 / M * rk S k := by rw [div_mul_eq_mul_div, le_div_iff₀ hM0]; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (amp S F n k))]
    refine h3.trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with h4
    · linarith [sq_nonneg C]
    · have h5 : rk S k ≤ (1 - θ) * M := le_trans (by have : (k : ℝ) ≤ K₁ := by exact_mod_cast not_lt.1 h4
                                                     unfold rk; linarith) hK2
      have h6 := pow_le_pow_left₀ (abs_nonneg _) ((le_T (amp S F) hn k).trans (hT k h5)) 2
      rw [sq_abs] at h6; linarith
  refine (sum_le_sum term).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter]
  have h3 : ∑ k ∈ (Ico K b).filter fun k => K₁ < k, amp S F n k ^ 2 ≤ C' * M * (C ^ 2 + A) := by
    refine le_trans ?_ hcor
    rw [← sum_Ico_eq_sum_range (fun k => amp S F n (k + 1) ^ 2) K₁ b, sum_Ico_add' (fun k => amp S F n k ^ 2) K₁ b 1]
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => by rw [mem_filter, mem_Ico] at hk; rw [mem_Ico]; omega) fun _ _ _ => sq_nonneg _
  have h4 : ((Ico K b).card : ℝ) ≤ 3 * M := by
    rw [Nat.card_Ico]; exact le_trans (by exact_mod_cast Nat.sub_le _ _) hb3
  have h5 : ((Ico K b).card : ℝ) * (2 / M * C ^ 2) ≤ 3 * M * (2 / M * C ^ 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
  have h6 : 3 * M * (2 / M * C ^ 2) = 6 * C ^ 2 := by field_simp; ring
  have h7 : 2 / M * (C' * M * (C ^ 2 + A)) = 2 * (C' * (C ^ 2 + A)) := by field_simp
  have h8 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 / M by positivity)
  linarith

end TwoReflections.Low
