/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the energy bound above the row `J`.
-/
import SquareRootGrowth.DiamTailBudget

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- The weight of the edges in the row `J`. -/
noncomputable def rwt (K l : ℕ) : ℝ := min (SquareRootGrowth.qq K l) (K - l)

lemma rwt_gb {c : ℝ} {K i l : ℕ} (hc : 1 ≤ c) (hK : 1 ≤ K) (hl : l < K) : (K : ℝ) * (K - l) * gb c K i l ≤ c * rwt K l := by
  have h1 := SquareRootGrowth.qq_gb (c := c) (i := i) (by linarith) hK hl
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hV := VV_pos K i
  have hV1 : (K : ℝ) ≤ VV K i := by unfold VV; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have h2 : gb c K i l ≤ 1 / VV K i := min_le_left _ _
  have h3 : (K : ℝ) * (K - l) * gb c K i l ≤ K - l := by
    have h4 : (K : ℝ) * (1 / VV K i) ≤ 1 := by rw [mul_one_div, div_le_one hV]; exact hV1
    have h5 : (0 : ℝ) ≤ K - l := by linarith
    calc _ ≤ (K : ℝ) * (K - l) * (1 / VV K i) := mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) h5)
      _ = (K - l) * (K * (1 / VV K i)) := by ring
      _ ≤ (K - l) * 1 := mul_le_mul_of_nonneg_left h4 h5
      _ = _ := mul_one _
  unfold rwt
  rcases min_choice (SquareRootGrowth.qq K l) ((K : ℝ) - l) with h | h <;> rw [h]
  · exact h1
  · exact h3.trans (le_mul_of_one_le_left (by linarith) hc)

/-- What is known below: the force from the row `J` on, the edges of the row `J`, and the entries of the row `J`. -/
structure Low (K a J : ℕ) (x : ℕ → ℝ) (y : ℤ → ℝ) (w : ℕ → ℕ → ℝ) (F : ℝ) : Prop where
  force : forceG x y K a J w ≤ a ^ 2 * F
  row : ∑ l ∈ range K, rwt K l * (x (J + l) * w J (l + 1) - y (J - l) * w J l) ^ 2 ≤ a ^ 2 * F
  pt : ∀ l ≤ K, w J l ^ 2 ≤ F

/-- **Lemma 5.1**: the energy above the row `K`. -/
theorem energy_boundG {Γ ε ρ : ℝ} (hΓ : 1 ≤ Γ) (hρ : 1 ≤ ρ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 40) : ∃ c C : ℝ, 4 ≤ c ∧ 0 < C ∧
    ∃ K₀ : ℕ, ∀ (K a J : ℕ) (N : Finset (ℕ × ℕ)) (x : ℕ → ℝ) (y : ℤ → ℝ) (w : ℕ → ℕ → ℝ) (F : ℝ), K₀ ≤ K →
      Lks Γ K a J N x y → (J : ℝ) ≤ ρ * K → OnN N w → Low K a J x y w F →
      ∑ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu J w (i + 1) (l + 1) ^ 2 +
        ∑ i ∈ range a, ∑ l ∈ range K, sqA x y (cu J w) (wα ε J K) i l +
        ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB x y (cu J w) (wβ ε c K) i l ≤ C * (a ^ 2 * F) := by
  classical
  set c : ℝ := 700 * Γ ^ 2 / ε with hc
  have hc4 : 4 ≤ c := by
    rw [hc, le_div_iff₀ h0]; nlinarith [one_le_pow₀ (n := 2) hΓ]
  have hcε : 417792 * Γ ^ 4 ≤ ε * c ^ 2 := by
    have : ε * c ^ 2 = 490000 * Γ ^ 4 / ε := by rw [hc]; field_simp; norm_num
    rw [this, le_div_iff₀ h0]
    have : 0 < Γ ^ 4 := by positivity
    nlinarith
  refine ⟨c, 8 * ((1800 + 8 * c / ε) + 2 * c + 6 * ρ * Γ ^ 2), hc4, by positivity,
    40 + ⌈4 * Γ ^ 2⌉₊, fun K a J N x y w F hK hk hJρ hw hlow => ?_⟩
  have hwin := hk.win
  have hKJ := hk.KJ
  have hK40 : 40 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK40
  have hKΓ' : 4 * Γ ^ 2 ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have hKΓ : 2 * Γ ≤ √K := Real.le_sqrt_of_sq_le (by linarith)
  have hF : 0 ≤ F := (sq_nonneg _).trans (hlow.pt 0 (by omega))
  have hw0 : ∀ i, w i 0 = 0 := fun i => hw i 0 fun h => by have := hk.sub _ _ h; omega
  have hwK : ∀ i, w i (K + 1) = 0 := fun i => hw i _ fun h => by have := hk.sub _ _ h; omega
  have hwa : ∀ l, w a l = 0 := fun l => hw a l fun h => by have := hk.sub _ _ h; omega
  have hhalf := half_energy (x := x) (y := y) (a := a) h0 (by linarith) (show 0 < c by linarith) (by omega) hKJ hw0 hwK hwa
  have hfor := mul_le_mul_of_nonneg_left hlow.force (by positivity : 0 ≤ 1800 + 8 * c / ε)
  have hv0 : ∀ i, cu J w i 0 = 0 := fun i => by unfold cu; rw [hw0]; simp
  have hKa : J ≤ a := hk.Ja
  -- the lowest row of the pairing
  have hR : ∑ i ∈ range a, ∑ l ∈ range (K + 1), rowG x y ε c K J w i l ≤ 2 * c * (a ^ 2 * F) := by
    rw [sum_eq_single (J - 1) (fun i _ hi => sum_eq_zero fun l _ => by
      unfold rowG; rw [ite_eq_right (by omega)]) (fun h => absurd (mem_range.2 (by omega)) h)]
    rw [sum_range_succ]
    have e0 : rowG x y ε c K J w (J - 1) K = 0 := by unfold rowG; rw [wβ_top]; simp
    rw [e0, add_zero]
    have : ∑ l ∈ range K, rowG x y ε c K J w (J - 1) l ≤ ∑ l ∈ range K, 2 * c *
        (rwt K l * (x (J + l) * w J (l + 1) - y (J - l) * w J l) ^ 2) := by
      refine sum_le_sum fun l hl => ?_
      rw [mem_range] at hl
      unfold rowG
      rw [ite_eq_left (by omega)]
      have e1 : Bp x y (cu J w) (J - 1) l = x (J + l) * w J (l + 1) - y (J - l) * w J l := by
        unfold Bp
        rw [show J - 1 + l + 1 = J + l by omega, show J - 1 + 1 = J by omega, cu_ge le_rfl, cu_ge le_rfl]
        congr 3; push_cast [show 1 ≤ J by omega]; ring
      rw [e1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h3 := rwt_gb (c := c) (i := J - 1) (by linarith) hK1 hl
      have h4 := ph_le_one h0.le K (J - 1)
      have h5 := gb_nonneg (c := c) (by linarith) K (J - 1) l
      have hlr : (l : ℝ) ≤ K := by exact_mod_cast hl.le
      have h6 : 0 ≤ (K : ℝ) * (K - l) * gb c K (J - 1) l :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) h5
      have e2 : wβ ε c K (J - 1) l = ph ε K (J - 1) * (2 * (K * (K - l) * gb c K (J - 1) l)) := by unfold wβ; ring
      rw [e2]
      calc _ ≤ 1 * (2 * (K * (K - l) * gb c K (J - 1) l)) := by gcongr
        _ ≤ _ := by linarith
    refine this.trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hlow.row (by linarith)
  -- the diagonal
  have hD : ∑ i ∈ range a, ∑ l ∈ range K, 1 / 2 * (ph ε K (i + 1) * K ^ 2) * cu J w (i + 1) (l + 1) ^ 2 -
      ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB x y (cu J w) (wβ ε c K) i l -
        18 * ρ * Γ ^ 2 * (a ^ 2 * F) ≤
      4 * ∑ i ∈ range a, ∑ l ∈ range K, diagW x y (wα ε J K) (wβ ε c K) i l *
        cu J w (i + 1) (l + 1) ^ 2 := by
    have hcut : ∑ i ∈ range a, ∑ l ∈ range K, (if i + 1 = J then 6 * K ^ 2 * VV K i else 0) *
        cu J w (i + 1) (l + 1) ^ 2 ≤ 18 * ρ * Γ ^ 2 * (a ^ 2 * F) := by
      rw [sum_eq_single (J - 1) (fun i _ hi => sum_eq_zero fun l _ => by
        rw [ite_eq_right (by omega)]; ring) (fun h => absurd (mem_range.2 (by omega)) h)]
      rw [ite_eq_left (by omega), show J - 1 + 1 = J by omega, ← mul_sum]
      have h3 : ∑ l ∈ range K, cu J w J (l + 1) ^ 2 ≤ K * F := by
        refine (sum_le_sum fun l hl => ?_).trans (by rw [sum_const, card_range, nsmul_eq_mul])
        rw [cu_ge le_rfl]; exact hlow.pt (l + 1) (mem_range.1 hl)
      have hV : VV K (J - 1) ≤ 3 * (ρ * K) := by
        unfold VV; push_cast [show 1 ≤ J by omega]
        have : (K : ℝ) ≤ ρ * K := le_mul_of_one_le_left (by linarith) hρ
        linarith
      have hV0 := (VV_pos K (J - 1)).le
      have hK4 : (K : ℝ) ^ 4 ≤ Γ ^ 2 * a ^ 2 := by
        calc (K : ℝ) ^ 4 = (K ^ 2) ^ 2 := by ring
          _ ≤ (Γ * a) ^ 2 := pow_le_pow_left₀ (by positivity) hwin.low 2
          _ = _ := by ring
      calc _ ≤ 6 * (K : ℝ) ^ 2 * (3 * (ρ * K)) * (K * F) := by gcongr
        _ = 18 * ρ * F * K ^ 4 := by ring
        _ ≤ 18 * ρ * F * (Γ ^ 2 * a ^ 2) := by gcongr
        _ = _ := by ring
    have hsite : ∀ i ∈ range a, ∑ l ∈ range K, 1 / 2 * (ph ε K (i + 1) * K ^ 2) * cu J w (i + 1) (l + 1) ^ 2 -
        ∑ l ∈ range (K + 1), sqB x y (cu J w) (wβ ε c K) i l -
          ∑ l ∈ range K, (if i + 1 = J then 6 * K ^ 2 * VV K i else 0) * cu J w (i + 1) (l + 1) ^ 2 ≤
        4 * ∑ l ∈ range K, diagW x y (wα ε J K) (wβ ε c K) i l * cu J w (i + 1) (l + 1) ^ 2 := by
      intro i _
      rcases Nat.lt_or_ge (i + 1) J with hi | hi
      · have hv : ∀ l, cu J w (i + 1) l = 0 := cu_lt hi w
        have : 0 ≤ ∑ l ∈ range (K + 1), sqB x y (cu J w) (wβ ε c K) i l := by
          refine sum_nonneg fun l hl => mul_nonneg ?_ (by positivity)
          rcases (show l ≤ K by rw [mem_range] at hl; omega).lt_or_eq with h | rfl
          · exact (fB_pos h0 (by linarith) (by linarith) hK1 h).le
          · rw [wβ_top, wβ_top]; norm_num
        simp only [hv]; simp; exact this
      · have habs := row_absorbG h0 (by linarith) hK40 hwin hk hc4 hKΓ hcε (cu J w) hv0 hi
        have h3 : ∑ l ∈ range K, (1 / 2 * (ph ε K (i + 1) * K ^ 2) - (if Strip c K i l then 51 * Γ ^ 2 * c * lossT ε K i l else 0) -
            (if i + 1 = J then 6 * K ^ 2 * VV K i else 0)) * cu J w (i + 1) (l + 1) ^ 2 ≤
            ∑ l ∈ range K, 4 * diagW x y (wα ε J K) (wβ ε c K) i l * cu J w (i + 1) (l + 1) ^ 2 := by
          refine sum_le_sum fun l _ => ?_
          by_cases hn : (i + 1, l + 1) ∈ N
          · exact mul_le_mul_of_nonneg_right (diag_lowG h0.le h1 hK40 hΓ hc4 hi (hk.sub _ _ hn).2.2.2 (hk.diag i l hi hn)) (sq_nonneg _)
          · rw [cu_ge hi, hw _ _ hn]; simp
        have e4 : ∑ l ∈ range K, 4 * diagW x y (wα ε J K) (wβ ε c K) i l * cu J w (i + 1) (l + 1) ^ 2 =
            4 * ∑ l ∈ range K, diagW x y (wα ε J K) (wβ ε c K) i l * cu J w (i + 1) (l + 1) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
        rw [e4] at h3
        simp only [sub_mul, sum_sub_distrib] at h3
        linarith
    have h4 := sum_le_sum hsite
    simp only [sum_sub_distrib] at h4
    rw [← mul_sum] at h4
    linarith
  have hA0 : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range K, sqA x y (cu J w) (wα ε J K) i l :=
    sum_nonneg fun i _ => sum_nonneg fun l hl =>
      mul_nonneg (dαG_nonneg hK1 hk.KJ (mem_range.1 hl)) (by positivity)
  have hhM : ∑ i ∈ range a, ∑ l ∈ range K, 1 / 2 * (ph ε K (i + 1) * K ^ 2) * cu J w (i + 1) (l + 1) ^ 2 =
      1 / 2 * ∑ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu J w (i + 1) (l + 1) ^ 2 := by
    simp_rw [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  rw [hhM] at hD
  have hB0 : 0 ≤ (a : ℝ) ^ 2 * F := by positivity
  have hB1 : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB x y (cu J w) (wβ ε c K) i l := by
    refine sum_nonneg fun i _ => sum_nonneg fun l hl => mul_nonneg ?_ (by positivity)
    rcases (show l ≤ K by rw [mem_range] at hl; omega).lt_or_eq with h | rfl
    · exact (fB_pos h0 (by linarith) (by linarith) hK1 h).le
    · rw [wβ_top, wβ_top]; norm_num
  linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ ρ) (sq_nonneg Γ)) hB0]

end SquareRootGrowth.Diam
