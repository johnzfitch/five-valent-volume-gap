/-
"Square-root growth for four outer spins of bounded diameter", Section 5, **Lemma (base)**: the bounded band through the
second corner. The weighted maximum over the band absorbs the errors above the row `T = δ K`.
-/
import SquareRootGrowth.DiamBaseError

namespace SquareRootGrowth.Diam

open Finset UniformGap Wave

set_option maxHeartbeats 800000 in
/-- **Lemma (base)**, for every diameter `D` and window `Γ`: smallness at the first corner and a small force give
`|w(i, l)| ≤ C E (i / K)^{1/8}` for `i ≤ R K`. -/
theorem baseBand (D : ℕ) (Γ : ℝ) : BaseBand D Γ := by
  intro δ hδ R₀
  set R : ℝ := max R₀ 0 with hRd
  have hR : 0 ≤ R := le_max_right _ _
  set A : ℝ := |cF D R + c1 D Γ R δ| with hA
  set lam : ℝ := 8 * |c4 D Γ R δ| + 1 with hlamd
  have hlam : 0 < lam := by positivity
  refine ⟨2 * A * Real.exp (lam * (R + 1)), 1 + lam + |Γ| * (R + 2 * D + 5), by positivity, ?_⟩
  intro c w E hwin hK hw hE hcor i l hi
  have hκ := kap_pos c
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hκ1 : 1 ≤ kap c ∧ lam ≤ kap c ∧ |Γ| * (R + 2 * D + 5) ≤ kap c := by
    have : 0 ≤ |Γ| * (R + 2 * D + 5) := by positivity
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨k1, k2, k3⟩ := hκ1
  -- the caps are far
  have hbn : 0 ≤ c.b := by unfold Spins.b; positivity
  have hΓ : 0 < Γ := pos_of_mul_pos_left ((by positivity : 0 < kap c ^ 2).trans_le hwin.lo) hbn
  have hb : kap c * (R + 2 * D + 5) ≤ c.b := by
    rw [abs_of_pos hΓ] at k3
    have h1 : Γ * (R + 2 * D + 5) * kap c ≤ kap c * kap c := by gcongr
    have h2 : Γ * (kap c * (R + 2 * D + 5)) ≤ Γ * c.b := by linarith [hwin.lo]
    exact le_of_mul_le_mul_left h2 hΓ
  have hfar : ∀ i' ≤ i, Far D Γ R c i' := by
    intro i' hi'
    have h1 : (i' : ℝ) ≤ i := by exact_mod_cast hi'
    have h2 : R₀ * kap c ≤ R * kap c := by gcongr; exact le_max_left _ _
    have h3 : 2 * D + 2 ≤ kap c * (2 * D + 2) := le_mul_of_one_le_left (by positivity) k1
    have h4 : 0 ≤ kap c * R := by positivity
    exact ⟨hwin, hR, by linarith, by linarith, by linarith⟩
  have hiR : ∀ i' ≤ i, (i' : ℝ) ≤ R * kap c := by
    intro i' hi'
    have h1 : (i' : ℝ) ≤ i := by exact_mod_cast hi'
    have h2 : R₀ * kap c ≤ R * kap c := by gcongr; exact le_max_left _ _
    linarith
  obtain ⟨M, σ, hL⟩ := exists_lab hwin.fit
  have hE0 : 0 ≤ E := le_trans (by unfold et; positivity) hE
  have hA0 : 0 ≤ A := abs_nonneg _
  have hAle : cF D R + c1 D Γ R δ ≤ A := le_abs_self _
  -- the weighted maximum
  set B : ℝ := 1 + lam / kap c with hBd
  have hB1 : 1 ≤ B := by have : 0 < lam / kap c := by positivity
                         linarith
  have hB2 : B ≤ 2 := by have := (div_le_one hκ).2 k2; linarith
  let S := range (i + 1) ×ˢ range (LL c.S + 1)
  let r : ℕ × ℕ → ℝ := fun p => |w p.1 p.2| / B ^ (p.1 + p.2)
  obtain ⟨⟨i₀, l₀⟩, hmem, hmax⟩ := S.exists_max_image r ⟨(0, 0), by simp [S]⟩
  set Mx := r (i₀, l₀) with hMx
  have hMx0 : 0 ≤ Mx := by simp only [hMx, r]; positivity
  have hwl : ∀ i' l', LL c.S < l' → w i' l' = 0 := fun i' l' h => hw i' l' fun h' => by
    have := (mem_nds hwin.fit).1 h'; unfold LL at h; omega
  have hle : ∀ i' ≤ i, ∀ l', |w i' l'| ≤ Mx * B ^ (i' + l') := by
    intro i' hi' l'
    rcases le_or_gt l' (LL c.S) with h | h
    · have h2 := hmax (i', l') (by simp only [S, mem_product, mem_range]; omega)
      simp only [r] at h2
      rwa [div_le_iff₀ (by positivity)] at h2
    · rw [hwl i' l' h, abs_zero]; positivity
  simp only [S, mem_product, mem_range] at hmem
  have hi₀ : i₀ ≤ i := by omega
  set ρ : ℝ := ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hT : Tgt D Γ R c M σ i₀ l₀ := ⟨hfar i₀ hi₀, hL, hiR i₀ hi₀, by omega⟩
  have hone := one_value hT hw hδ hE hcor hB1 hMx0 fun i' h' l' => hle i' (h'.trans hi₀) l'
  have hMe : |w i₀ l₀| = Mx * B ^ (i₀ + l₀) := by
    simp only [hMx, r]; exact (div_mul_cancel₀ _ (by positivity)).symm
  rw [hMe] at hone
  have hρ' : ((i₀ : ℝ) / kap c) ^ (1 / 8 : ℝ) ≤ ρ := by
    have : (i₀ : ℝ) ≤ i := by exact_mod_cast hi₀
    rw [hρ]; gcongr
  have hS1 : ∑ p ∈ range (i₀ + l₀), B ^ (p + 2) ≤ 4 * kap c / lam * B ^ (i₀ + l₀) := by
    have h1 := geom_bound hlam hκ hBd hB2 (i₀ + l₀)
    have h2 : ∑ p ∈ range (i₀ + l₀), B ^ (p + 2) = B * ∑ p ∈ range (i₀ + l₀), B ^ (p + 1) := by
      rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
    have h3 : 0 ≤ ∑ p ∈ range (i₀ + l₀), B ^ (p + 1) := sum_nonneg fun _ _ => by positivity
    rw [h2]
    calc _ ≤ 2 * (2 * kap c / lam * B ^ (i₀ + l₀)) := mul_le_mul hB2 h1 h3 (by norm_num)
      _ = _ := by ring
  have hc4 : c4 D Γ R δ / kap c * (Mx * ∑ p ∈ range (i₀ + l₀), B ^ (p + 2)) ≤ 1 / 2 * (Mx * B ^ (i₀ + l₀)) := by
    have h5 : 4 * |c4 D Γ R δ| / lam ≤ 1 / 2 := by
      rw [div_le_iff₀ hlam, hlamd]; linarith [abs_nonneg (c4 D Γ R δ)]
    have hs0 : 0 ≤ ∑ p ∈ range (i₀ + l₀), B ^ (p + 2) := sum_nonneg fun _ _ => by positivity
    calc _ ≤ |c4 D Γ R δ| / kap c * (Mx * (4 * kap c / lam * B ^ (i₀ + l₀))) := by
          refine mul_le_mul (div_le_div_of_nonneg_right (le_abs_self _) hκ.le)
            (mul_le_mul_of_nonneg_left hS1 hMx0) (mul_nonneg hMx0 hs0) (by positivity)
      _ = 4 * |c4 D Γ R δ| / lam * (Mx * B ^ (i₀ + l₀)) * (kap c / kap c) := by ring
      _ = 4 * |c4 D Γ R δ| / lam * (Mx * B ^ (i₀ + l₀)) := by rw [div_self hκ.ne', mul_one]
      _ ≤ 1 / 2 * (Mx * B ^ (i₀ + l₀)) := mul_le_mul_of_nonneg_right h5 (by positivity)
  have hfirst : (cF D R + c1 D Γ R δ) * E * ((i₀ : ℝ) / kap c) ^ (1 / 8 : ℝ) ≤ A * E * ρ := by gcongr
  have hMb : Mx ≤ 2 * A * E * ρ := by
    have h1 : Mx * B ^ (i₀ + l₀) ≤ 2 * (A * E * ρ) := by linarith
    have h2 : Mx ≤ Mx * B ^ (i₀ + l₀) := le_mul_of_one_le_right hMx0 (one_le_pow₀ hB1)
    linarith
  -- the value
  rcases le_or_gt l (LL c.S) with hl | hl
  swap
  · rw [hwl i l hl, abs_zero]; positivity
  have hexp : B ^ (i + l) ≤ Real.exp (lam * (R + 1)) := by
    have hsum := (⟨hfar i le_rfl, hL, hiR i le_rfl, hl⟩ : Tgt D Γ R c M σ i l).sum_le
    calc B ^ (i + l) ≤ Real.exp (lam / kap c) ^ (i + l) :=
          pow_le_pow_left₀ (by linarith) (by rw [hBd, add_comm]; exact Real.add_one_le_exp _) _
      _ = Real.exp (((i : ℝ) + l) * (lam / kap c)) := by rw [← Real.exp_nat_mul]; push_cast; rfl
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          calc _ ≤ (R + 1) * kap c * (lam / kap c) := by gcongr
            _ = _ := by field_simp
  calc |w i l| ≤ Mx * B ^ (i + l) := hle i le_rfl l
    _ ≤ 2 * A * E * ρ * Real.exp (lam * (R + 1)) := by gcongr
    _ = _ := by ring

end SquareRootGrowth.Diam
