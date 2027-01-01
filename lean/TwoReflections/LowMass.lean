/-
"Two Reflections at Fixed Common Spin", the low levels, part 6: the mass near the high end by absorption.
-/
import TwoReflections.LowCorner

namespace TwoReflections.Low

open Finset Real VolumeGap Mode

variable {S m dn x y z w : ℕ} {lam : ℤ} {M D : ℝ}

/-- The step in real variables. -/
lemma step_real {X Y a₁ a₂ b₁ b₂ A A' ρ N : ℝ} (hD : 1 ≤ D) (hM0 : 0 < M) (hN1 : 1 ≤ N) (s1' : 0 ≤ X) (s1 : X ≤ 2 * M) (s2' : 0 ≤ Y) (s2 : Y ≤ 2 * M) (s3 : M * N ≤ X ^ 2)
    (hsm : 48 * D ^ 2 / M ^ 2 ≤ 1 / 2) (o1 : |a₁ - 1| ≤ 48 * D ^ 2 / M ^ 2) (o2 : |a₂ - 1| ≤ 48 * D ^ 2 / M ^ 2) (o3 : |b₁ - 1| ≤ 48 * D ^ 2 / M ^ 2)
    (o4 : |b₂ - 1| ≤ 48 * D ^ 2 / M ^ 2) (hρ : M / 2 ≤ ρ) :
    N * (A' - A) ^ 2 ≤ 32 / M ^ 2 * ((ρ + 1 / 2) * ((X * a₂ * A' - Y * b₁ * A) ^ 2 + (X * a₁ * A - Y * b₂ * A') ^ 2)) + 8 * (384 * D ^ 2) ^ 2 / M ^ 3 * A' ^ 2 := by
  have a1 := abs_le.1 o1
  have a2 := abs_le.1 o2
  have a3 := abs_le.1 o3
  have a4 := abs_le.1 o4
  have hR1 : |X * (a₂ - a₁) + Y * (b₂ - b₁)| ≤ 384 * D ^ 2 / M := by
    have k1 : |X * (a₂ - a₁)| ≤ 2 * M * (2 * (48 * D ^ 2 / M ^ 2)) := by
      rw [abs_mul, abs_of_nonneg s1']; exact mul_le_mul s1 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    have k2 : |Y * (b₂ - b₁)| ≤ 2 * M * (2 * (48 * D ^ 2 / M ^ 2)) := by
      rw [abs_mul, abs_of_nonneg s2']; exact mul_le_mul s2 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans (le_of_eq ?_))
    field_simp; norm_num
  have hR2 : (X * (a₂ - a₁) + Y * (b₂ - b₁)) ^ 2 ≤ (384 * D ^ 2) ^ 2 / M ^ 2 := by rw [← div_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR1 2
  have key : (X * a₁ + Y * b₁) * (A' - A) = X * a₂ * A' - Y * b₁ * A - (X * a₁ * A - Y * b₂ * A') - (X * (a₂ - a₁) + Y * (b₂ - b₁)) * A' := by ring
  have h1 : X / 2 ≤ X * a₁ + Y * b₁ := by
    linarith [mul_nonneg s1' (show 0 ≤ a₁ - 1 / 2 by linarith), mul_nonneg s2' (show 0 ≤ b₁ by linarith)]
  generalize X * (a₂ - a₁) + Y * (b₂ - b₁) = R at *
  generalize X * a₂ * A' - Y * b₁ * A = tm at *
  generalize X * a₁ * A - Y * b₂ * A' = tp at *
  have h2 : M * N / 4 ≤ (X * a₁ + Y * b₁) ^ 2 := by have := pow_le_pow_left₀ (by positivity) h1 2; linarith
  generalize X * a₁ + Y * b₁ = v at *
  have h3 : M * N / 4 * (A' - A) ^ 2 ≤ 4 * (tm ^ 2 + tp ^ 2) + 2 * ((384 * D ^ 2) ^ 2 / M ^ 2) * A' ^ 2 := by
    refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans ?_
    rw [← mul_pow, key]
    have h4 := mul_le_mul_of_nonneg_right hR2 (sq_nonneg A')
    rw [← mul_pow] at h4
    generalize R * A' = e at *
    linarith [sq_nonneg (tm - tp + e), sq_nonneg (tm + tp), show (tm - tp - e) ^ 2 + (tm - tp + e) ^ 2 = 2 * (tm - tp) ^ 2 + 2 * e ^ 2 by ring,
      show (tm - tp) ^ 2 + (tm + tp) ^ 2 = 2 * (tm ^ 2 + tp ^ 2) by ring]
  have h5 : N * (A' - A) ^ 2 = 4 / M * (M * N / 4 * (A' - A) ^ 2) := by field_simp
  rw [h5]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  have h6 : 4 / M * (4 * (tm ^ 2 + tp ^ 2)) ≤ 32 / M ^ 2 * ((ρ + 1 / 2) * (tm ^ 2 + tp ^ 2)) := by
    rw [show 4 / M * (4 * (tm ^ 2 + tp ^ 2)) = 32 / M ^ 2 * (M / 2 * (tm ^ 2 + tp ^ 2)) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  have h7 : 4 / M * (2 * ((384 * D ^ 2) ^ 2 / M ^ 2) * A' ^ 2) = 8 * (384 * D ^ 2) ^ 2 / M ^ 3 * A' ^ 2 := by field_simp; ring
  linarith

/-- One step of the amplitude near the high end, with the distance to the last source of the diagonal. -/
lemma corner_step (P : Pat S lam x y z w M D) (hM : 64 * D ^ 2 ≤ M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {n : ℕ} (hn : n ≤ S) {k N : ℕ}
    (hk : M / 2 ≤ rk S k) (hN : 0 < N) (ht : amp S F n (k + N) ≠ 0) :
    (N : ℝ) * (amp S F n (k + 1) - amp S F n k) ^ 2 ≤ 32 / M ^ 2 * ((rk S k + 1 / 2) * (Tm S x y z w (amp S F) n k ^ 2 + Tp S x y z w (amp S F) n k ^ 2)) +
      8 * (384 * D ^ 2) ^ 2 / M ^ 3 * amp S F n (k + 1) ^ 2 := by
  have hD := P.one
  have hDD : D ≤ D ^ 2 := by nlinarith
  have hM0 : 0 < M := by nlinarith
  obtain ⟨u1, u2, u0⟩ := uk_facts S k
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have sp := P.spin
  have r1 := abs_le.1 P.left
  have r2 := abs_le.1 P.right
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨t1, t2⟩ := src_le hF ht
  have d1 : pl n k + N ≤ ((x : ℝ) + y) / 2 + 1 := by have : pl n (k + N) = pl n k + N := by unfold pl; push_cast; ring
                                                     linarith
  have d2 : ql S n k + N ≤ ((z : ℝ) + w) / 2 + 1 := by have : ql S n (k + N) = ql S n k + N := by unfold ql; push_cast; ring
                                                       linarith
  have l1 : rk S k - D ≤ pl n k := by unfold pl rk; linarith
  have l2 : rk S k - D ≤ ql S n k := by unfold ql rk; linarith
  have omn : ∀ t L u : ℝ, |t| ≤ D → rk S k - D ≤ L → rk S k ≤ u → |om t L (S / 2) u - 1| ≤ 48 * D ^ 2 / M ^ 2 := fun t L u h1 h2 h3 => by
    refine (om_near hD h1 (by positivity) (by linarith) (show 4 * D ≤ rk S k by linarith) (by linarith) h3).trans ?_
    rw [div_le_div_iff₀ (by have := rk_pos S k; positivity) (by positivity)]
    have : M ^ 2 ≤ 4 * rk S k ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 12 * D ^ 2 by positivity)]
  have o1 := omn (((x : ℝ) - y) / 2) (pl n k) (uk S k) P.pair l1 (by linarith [rk_pos S k])
  have o2 := omn (((x : ℝ) - y) / 2) (pl n k) (uk S k + 1) P.pair l1 (by linarith [rk_pos S k])
  have o3 := omn (((z : ℝ) - w) / 2) (ql S n k) (uk S k) P.pair' l2 (by linarith [rk_pos S k])
  have o4 := omn (((z : ℝ) - w) / 2) (ql S n k) (uk S k + 1) P.pair' l2 (by linarith [rk_pos S k])
  have hsm : 48 * D ^ 2 / M ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have s1 := sd_le (M := M) (L := pl n k) (show 0 ≤ ((x : ℝ) + y) / 2 + 1 by positivity) (by linarith)
  have s2 := sd_le (M := M) (L := ql S n k) (show 0 ≤ ((z : ℝ) + w) / 2 + 1 by positivity) (by linarith)
  have s1' := sd_nonneg (((x : ℝ) + y) / 2 + 1) (pl n k)
  have s2' := sd_nonneg (((z : ℝ) + w) / 2 + 1) (ql S n k)
  have s3 : M * N ≤ sd (((x : ℝ) + y) / 2 + 1) (pl n k) ^ 2 := by
    have e : (((x : ℝ) + y) / 2 + 1) ^ 2 - pl n k ^ 2 = (((x : ℝ) + y) / 2 + 1 + pl n k) * (((x : ℝ) + y) / 2 + 1 - pl n k) := by ring
    have h : M * N ≤ (((x : ℝ) + y) / 2 + 1 + pl n k) * (((x : ℝ) + y) / 2 + 1 - pl n k) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    unfold sd
    rw [sq_sqrt (by rw [e]; exact le_trans (by positivity) h), e]; exact h
  have hr0 := rk_pos S k
  unfold Tm Tp lk
  exact step_real hD hM0 hN1 s1' s1 s2' s2 s3 hsm o1 o2 o3 o4 hk

/-- The mass of one diagonal near the high end. -/
lemma mass_one (P : Pat S lam x y z w M D) (hM : 64 * D ^ 2 ≤ M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {n : ℕ} (hn : n ≤ S) {K : ℕ}
    (hK : M / 2 ≤ rk S K) (Z : ℕ) (hZ : ∀ k, K + Z ≤ k → amp S F n k = 0) {θ : ℝ} (hθ : 0 ≤ θ) (hθK : M + 4 * D - rk S K ≤ θ * M) :
    ∑ i ∈ range Z, amp S F n (K + i + 1) ^ 2 ≤ θ * M * (2 * amp S F n K ^ 2 + 64 / M ^ 2 * ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) *
      (Tm S x y z w (amp S F) n (K + i) ^ 2 + Tp S x y z w (amp S F) n (K + i) ^ 2) + 16 * (384 * D ^ 2) ^ 2 / M ^ 3 * ∑ i ∈ range Z, amp S F n (K + i + 1) ^ 2) := by
  have hD := P.one
  have hM0 : 0 < M := by nlinarith
  have hrk : ∀ i, 0 < rk S (K + i) + 1 / 2 := fun i => by linarith [rk_pos S (K + i)]
  set a := amp S F with ha
  have s1 : 0 ≤ ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * (Tm S x y z w a n (K + i) ^ 2 + Tp S x y z w a n (K + i) ^ 2) :=
    sum_nonneg fun i _ => mul_nonneg (hrk i).le (by positivity)
  have s2 : 0 ≤ ∑ i ∈ range Z, a n (K + i + 1) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases h0 : ∀ i ∈ range Z, a n (K + i + 1) = 0
  · have : ∑ i ∈ range Z, a n (K + i + 1) ^ 2 = 0 := sum_eq_zero fun i hi => by rw [h0 i hi]; ring
    rw [this]; positivity
  -- the last source
  push Not at h0
  have hne : ((range Z).filter fun i => a n (K + i + 1) ≠ 0).Nonempty := by
    obtain ⟨i, h1, h2⟩ := h0; exact ⟨i, mem_filter.2 ⟨h1, h2⟩⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image _ id hne
  obtain ⟨ht1, ht2⟩ := mem_filter.1 ht
  have hafter : ∀ i ∈ range Z, i ∉ range (t + 1) → a n (K + i + 1) ^ 2 = 0 := fun i hi h => by
    by_contra h1
    have := hmax i (mem_filter.2 ⟨hi, fun h2 => h1 (by rw [h2]; ring)⟩)
    simp only [id] at this
    exact h (mem_range.2 (by omega))
  have hsub : range (t + 1) ⊆ range Z := range_subset_range.2 (by rw [mem_range] at ht1; omega)
  rw [← sum_subset hsub hafter]
  have h1 := hardy (fun i => a n (K + i)) (t + 1)
  simp only [add_zero, ← add_assoc] at h1
  refine h1.trans ?_
  have hN : (((t + 1 : ℕ) : ℝ)) ≤ θ * M := by
    refine le_trans ?_ hθK
    have h2 := (src_le hF (show amp S F n (K + t + 1) ≠ 0 from ht2)).1
    have r1 := abs_le.1 P.left
    have sp := P.spin
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    unfold pl at h2; unfold rk; push_cast at h2 ⊢; linarith
  have h2 : ∀ i ∈ range (t + 1), (((t + 1 : ℕ) : ℝ) - i) * (a n (K + i + 1) - a n (K + i)) ^ 2 ≤
      32 / M ^ 2 * ((rk S (K + i) + 1 / 2) * (Tm S x y z w a n (K + i) ^ 2 + Tp S x y z w a n (K + i) ^ 2)) + 8 * (384 * D ^ 2) ^ 2 / M ^ 3 * a n (K + i + 1) ^ 2 := fun i hi => by
    rw [mem_range] at hi
    have h3 := corner_step P hM hF hn (k := K + i) (N := t + 1 - i) (hK.trans (by unfold rk; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])) (by omega)
      (by rw [show K + i + (t + 1 - i) = K + t + 1 by omega]; exact ht2)
    rwa [Nat.cast_sub (by omega)] at h3
  have h3 := sum_le_sum h2
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h3
  have h4 : ∑ i ∈ range (t + 1), (rk S (K + i) + 1 / 2) * (Tm S x y z w a n (K + i) ^ 2 + Tp S x y z w a n (K + i) ^ 2) ≤
      ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * (Tm S x y z w a n (K + i) ^ 2 + Tp S x y z w a n (K + i) ^ 2) :=
    sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg (hrk i).le (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 32 / M ^ 2 by positivity)
  have h6 : 0 ≤ ∑ i ∈ range (t + 1), (((t + 1 : ℕ) : ℝ) - i) * (a n (K + i + 1) - a n (K + i)) ^ 2 :=
    sum_nonneg fun i hi => mul_nonneg (sub_nonneg.2 (by exact_mod_cast (mem_range.1 hi).le)) (sq_nonneg _)
  have e1 : 64 / M ^ 2 = 2 * (32 / M ^ 2) := by ring
  have e2 : 16 * (384 * D ^ 2) ^ 2 / M ^ 3 = 2 * (8 * (384 * D ^ 2) ^ 2 / M ^ 3) := by ring
  refine mul_le_mul hN ?_ (by positivity) (by positivity)
  rw [e1, e2]
  linarith

/-- **The mass near the high end.** -/
theorem corner_mass (S : ℕ) (hD : 1 ≤ D) : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ (m dn x y z w : ℕ) (lam : ℤ) (M : ℝ), M₀ ≤ M → dn % 2 = S % 2 →
    HalfStrip.HasPattern m dn lam x y z w → Pat S lam x y z w M D → ∀ F, IsSrc S x y z w F → ∀ K : ℕ, (1 - 2 * θ) * M ≤ rk S K → m + dn ≤ K →
      ∀ Z : ℕ, (∀ n ≤ S, ∀ k, K + Z ≤ k → amp S F n k = 0) → ∑ n ∈ range (S + 1), ∑ i ∈ range Z, amp S F n (K + i + 1) ^ 2 ≤
        C * M * (T S (amp S F) K ^ 2 + 1 / M ^ 2 * ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * G S x y z w (amp S F) (K + i) ^ 2) := by
  set Q : ℝ := 2 * (2 * (2 * (S + 1) ^ 2)) ^ (S + 1) with hQ
  have hQ0 : 0 < Q := by positivity
  set C₁ : ℝ := 2 + 64 * Q * (2100 * D ^ 2) + 16 * (384 * D ^ 2) ^ 2 + 128 * Q with hC₁
  have hC₁0 : 2 ≤ C₁ := by rw [hC₁]; linarith [show 0 ≤ 64 * Q * (2100 * D ^ 2) + 16 * (384 * D ^ 2) ^ 2 + 128 * Q by positivity]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  set θ : ℝ := 1 / (8 * (S + 1) * C₁) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 4 := by
    rw [hθ]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hθC : (S + 1) * (3 * θ) * C₁ ≤ 1 / 2 := by
    have : (S + 1) * (3 * θ) * C₁ = 3 / 8 := by rw [hθ]; field_simp
    rw [this]; norm_num
  refine ⟨θ, hθ0, hθ1, 1, zero_le_one, 64 * D ^ 2 + 4 * D / θ, fun m dn x y z w lam M hM0 hdn hp P F hF K hK hKm Z hZ => ?_⟩
  have hDθ : 0 < 4 * D / θ := by positivity
  have hM : 64 * D ^ 2 ≤ M := by linarith
  have hM1 : 1 ≤ M := by nlinarith
  have hMp : 0 < M := by linarith
  have hDM : 4 * D ≤ θ * M := by
    have : 4 * D / θ ≤ M := by nlinarith [sq_nonneg D]
    rw [div_le_iff₀ hθ0] at this; linarith
  have hK' : M / 2 ≤ rk S K := by nlinarith
  set a := amp S F with ha
  set Eo := ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * G S x y z w a (K + i) ^ 2 with hEo
  have hEo0 : 0 ≤ Eo := sum_nonneg fun i _ => mul_nonneg (by linarith [rk_pos S (K + i)]) (sq_nonneg _)
  set B := ∑ n ∈ range (S + 1), ∑ i ∈ range Z, a n (K + i + 1) ^ 2 with hB
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  set T0 := ∑ n ∈ range (S + 1), a n K ^ 2 with hT0
  have hT00 : 0 ≤ T0 := sum_nonneg fun _ _ => sq_nonneg _
  have hT1 : T0 ≤ T S a K ^ 2 := by
    rw [hT0, T, show ∑ n ∈ range (S + 1), a n K ^ 2 = ∑ n ∈ range (S + 1), |a n K| ^ 2 from sum_congr rfl fun _ _ => (sq_abs _).symm]
    exact sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  have fl := corner_flux hdn hp P (by nlinarith) hF hK' hKm (Z := Z) fun n hn => hZ n hn _ le_rfl
  have hBd : Bd S a M K Z = B + M * T0 := by unfold Bd; rw [sum_add_distrib, ← mul_sum]
  rw [← ha, ← hEo, hBd, ← hQ] at fl
  have one : ∀ n ∈ range (S + 1), ∑ i ∈ range Z, a n (K + i + 1) ^ 2 ≤ 3 * θ * M * (C₁ * (T0 + Eo / M ^ 2 + B / M)) := fun n hn => by
    have hn' := Nat.lt_succ_iff.1 (mem_range.1 hn)
    have h1 := mass_one P hM hF hn' hK' Z (fun k hk => hZ n hn' k hk) (show 0 ≤ 3 * θ by positivity) (by linarith)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h2 := mul_le_mul_of_nonneg_left (fl n hn') (show 0 ≤ 64 / M ^ 2 by positivity)
    have h3 : a n K ^ 2 ≤ T0 := single_le_sum (f := fun n => a n K ^ 2) (fun _ _ => sq_nonneg _) hn
    have h4 : ∑ i ∈ range Z, a n (K + i + 1) ^ 2 ≤ B := single_le_sum (f := fun n => ∑ i ∈ range Z, a n (K + i + 1) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) hn
    have h5 : 16 * (384 * D ^ 2) ^ 2 / M ^ 3 * ∑ i ∈ range Z, a n (K + i + 1) ^ 2 ≤ 16 * (384 * D ^ 2) ^ 2 * (B / M) := by
      rw [show 16 * (384 * D ^ 2) ^ 2 * (B / M) = 16 * (384 * D ^ 2) ^ 2 / M * B by ring]
      refine mul_le_mul ?_ h4 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hMp (by nlinarith [mul_pos hMp hMp])
    have h6 : 64 / M ^ 2 * (Q * (2 * Eo + 2100 * D ^ 2 * M * (B + M * T0))) = 128 * Q * (Eo / M ^ 2) + 64 * Q * (2100 * D ^ 2) * (B / M) + 64 * Q * (2100 * D ^ 2) * T0 := by
      field_simp; ring
    rw [h6] at h2
    have g1 : 0 ≤ Eo / M ^ 2 := by positivity
    have g2 : 0 ≤ B / M := by positivity
    have c1 : 0 ≤ 64 * Q * (2100 * D ^ 2) := by positivity
    have c2 : 0 ≤ 16 * (384 * D ^ 2) ^ 2 := by positivity
    have e : C₁ * (T0 + Eo / M ^ 2 + B / M) = (2 + 64 * Q * (2100 * D ^ 2) + 16 * (384 * D ^ 2) ^ 2 + 128 * Q) * T0 + (2 + 64 * Q * (2100 * D ^ 2) + 16 * (384 * D ^ 2) ^ 2 + 128 * Q) * (Eo / M ^ 2) +
        (2 + 64 * Q * (2100 * D ^ 2) + 16 * (384 * D ^ 2) ^ 2 + 128 * Q) * (B / M) := by rw [hC₁]; ring
    rw [e]
    generalize 64 * Q * (2100 * D ^ 2) = c at *
    generalize 16 * (384 * D ^ 2) ^ 2 = c' at *
    have m1 := mul_nonneg c1 g1
    have m2 := mul_nonneg c2 g1
    have m3 := mul_nonneg c2 hT00
    have m4 := mul_nonneg hQ0.le hT00
    have m5 := mul_nonneg hQ0.le g2
    linarith
  have h1 := sum_le_sum one
  rw [← hB, sum_const, card_range, nsmul_eq_mul] at h1
  have h2 : ((S + 1 : ℕ) : ℝ) * (3 * θ * M * (C₁ * (T0 + Eo / M ^ 2 + B / M))) = ((S + 1) * (3 * θ) * C₁) * (M * (T0 + Eo / M ^ 2) + B) := by push_cast; field_simp
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_right hθC (show 0 ≤ M * (T0 + Eo / M ^ 2) + B by positivity)
  have h4 : 1 * M * (T S a K ^ 2 + 1 / M ^ 2 * Eo) = M * (T S a K ^ 2 + Eo / M ^ 2) := by ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left hT1 hMp.le
  linarith

end TwoReflections.Low
