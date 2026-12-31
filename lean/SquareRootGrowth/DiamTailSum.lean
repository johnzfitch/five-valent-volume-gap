/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the tail of the dyadic shells is small,
for general links.
-/
import SquareRootGrowth.DiamTailShells
import SquareRootGrowth.GrowthMain

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- The mass of any range of rows. -/
lemma mass_rowsG {ε C q F : ℝ} {K a R J : ℕ} {w : ℕ → ℕ → ℝ} (hK1 : 1 ≤ K) (hR : 1 ≤ R) (hI : J ≤ K * R)
    (hw : ∀ i l, a ≤ i → w i l = 0)
    (hE : ∑ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu J w (i + 1) (l + 1) ^ 2 ≤ C * F)
    (hφ : ∀ i, K * R ≤ i → i < 2 * (K * R) → 1 ≤ q ^ 2 * ph ε K i) :
    ∑ i ∈ Ico (K * R) (2 * (K * R)), ∑ l ∈ range K, w i (l + 1) ^ 2 ≤ C * q ^ 2 * F / K ^ 2 := by
  have hJ1 : 1 ≤ K * R := Nat.mul_pos hK1 hR
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  rw [le_div_iff₀ (by positivity)]
  have nn : ∀ i, 0 ≤ ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu J w (i + 1) (l + 1) ^ 2 := fun i =>
    sum_nonneg fun l _ => by have := ph_pos (ε := ε) hK1 (i + 1); positivity
  have hsh : ∑ i ∈ Ico (K * R) (2 * (K * R)), ∑ l ∈ range K, w i (l + 1) ^ 2 =
      ∑ i ∈ Ico (K * R - 1) (2 * (K * R) - 1), ∑ l ∈ range K, w (i + 1) (l + 1) ^ 2 := by
    rw [sum_Ico_add' (fun i => ∑ l ∈ range K, w i (l + 1) ^ 2) (K * R - 1) (2 * (K * R) - 1) 1]
    rw [show K * R - 1 + 1 = K * R by omega, show 2 * (K * R) - 1 + 1 = 2 * (K * R) by omega]
  rw [hsh, sum_mul]
  have hpt : ∀ i ∈ Ico (K * R - 1) (2 * (K * R) - 1), (∑ l ∈ range K, w (i + 1) (l + 1) ^ 2) * (K : ℝ) ^ 2 ≤
      if i ∈ range a then q ^ 2 * ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu J w (i + 1) (l + 1) ^ 2 else 0 := by
    intro i hi
    rw [mem_Ico] at hi
    split_ifs with h
    · rw [sum_mul, mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [cu_ge (by omega)]
      have := mul_le_mul_of_nonneg_right (hφ (i + 1) (by omega) (by omega))
        (show 0 ≤ (K : ℝ) ^ 2 * w (i + 1) (l + 1) ^ 2 by positivity)
      linarith
    · rw [mem_range] at h
      rw [sum_eq_zero fun l _ => by rw [hw (i + 1) (l + 1) (by omega)]; norm_num, zero_mul]
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (t := range a) (fun i hi => (mem_filter.1 hi).2) fun i _ _ =>
    mul_nonneg (sq_nonneg q) (nn i)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hE (sq_nonneg q)).trans (le_of_eq (by ring))

/-- **One dyadic shell.** -/
theorem shell_tailG {Γ ρ : ℝ} (hΓ : 1 ≤ Γ) (hρ : 1 ≤ ρ) : ∃ A : ℝ, 0 < A ∧ ∃ b₀ K₀ : ℕ, 1 ≤ b₀ ∧
    ∀ (K a J : ℕ) (N : Finset (ℕ × ℕ)) (x : ℕ → ℝ) (y : ℤ → ℝ) (w : ℕ → ℕ → ℝ) (F : ℝ), K₀ ≤ K → Lks Γ K a J N x y →
      (J : ℝ) ≤ ρ * K → OnN N w → Low K a J x y w F → ∀ R : ℕ, b₀ ≤ R →
      ∑ i ∈ Ico (K * R) (2 * (K * R)), Gr K w i ≤ A * (F / (R : ℝ) ^ (1 / 120 : ℝ)) := by
  have hσ : (0 : ℝ) < 1 / 120 := by norm_num
  obtain ⟨C₁, hC₁, K₁, hs⟩ := shell_of_energyG hΓ hρ hσ (by norm_num)
  obtain ⟨c, C₂, hc4, hC₂, K₂, he⟩ := energy_boundG hΓ hρ hσ (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + C₁ + C₂ * Γ ^ 2 := ⟨_, rfl⟩
  have hC2 : 0 ≤ C₂ * Γ ^ 2 := by positivity
  have hC1 : 1 ≤ C := by linarith
  have hΓ4 : 1 ≤ Γ ^ 4 := one_le_pow₀ hΓ
  obtain ⟨b₀, hb1, hb⟩ := root_param (1000 * Γ ^ 4 + C) (by linarith)
  refine ⟨40300 * C * Γ ^ 2, by positivity, b₀ + ⌈ρ⌉₊, K₁ + K₂, by omega, fun K a J N x y w F hK hk hJρ hw hlow R hR => ?_⟩
  have hwin := hk.win
  have hJR : J ≤ K * R := by
    have h1 : ρ ≤ R := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    have h2 : (J : ℝ) ≤ (K * R : ℕ) := by
      push_cast; rw [mul_comm (K : ℝ)]; exact hJρ.trans (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg K))
    exact_mod_cast h2
  replace hR : b₀ ≤ R := by omega
  obtain ⟨hqq, hqR⟩ := hb R hR
  have hR1' : 1 ≤ R := hb1.trans hR
  have hφ := fun i (hi : VV K i ≤ K * (R : ℝ) ^ 2) => ph_param (K := K) (i := i) hR1' hi
  generalize (R : ℝ) ^ (1 / 120 : ℝ) = q at *
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR1'
  have hq1 : 1000 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hK1 := hwin.K1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK2 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hKr
  have ha : (0 : ℝ) < a := by
    refine pos_of_mul_pos_right (a := Γ) ?_ (by linarith)
    linarith [hwin.low]
  have hF0 : 0 ≤ F := (sq_nonneg _).trans (hlow.pt 0 (by omega))
  have hI : K ≤ K * R := Nat.le_mul_of_pos_right K hR1'
  rcases le_or_gt ((R : ℝ) ^ 2) (K * q ^ 8) with hc | hc
  · have hreg : Reg Γ K a R q := ⟨hΓ, hwin, by linarith, hqR, hc⟩
    have hV := hreg.V_up (s := 4 * Sz K R q) le_rfl
    have hVR : VV K (K * R + 4 * Sz K R q) ≤ K * (R : ℝ) ^ 2 := by
      refine hV.trans ?_
      have h1 : 20 * q ^ 30 ≤ (R : ℝ) := by
        calc 20 * q ^ 30 ≤ q * q ^ 30 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = q ^ 31 := by ring
          _ ≤ _ := hreg.qRn (by omega)
      calc _ = K * R * (20 * q ^ 30) := by ring
        _ ≤ K * R * R := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    have hsh := hs K a J N x y w F (by omega) hk hJρ hw hlow (K * R + 4 * Sz K R q) q (hreg.V_a le_rfl) hq0 (hφ _ hVR)
    exact shell_mid hreg hk hJR hC1 (by linarith) hF0 (fun i => hw i 0 fun h => by have := hk.sub _ _ h; omega) hlow.force
      (hsh.mono (by linarith) hF0)
  · have hE := he K a J N x y w F (by omega) hk hJρ hw hlow
    have nA : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range K, sqA x y (cu J w) (wα (1 / 120) J K) i l :=
      sum_nonneg fun i _ => sum_nonneg fun l hl => mul_nonneg (dαG_nonneg hK1 hk.KJ (mem_range.1 hl)) (by positivity)
    have nB : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB x y (cu J w) (wβ (1 / 120) c K) i l := by
      refine sum_nonneg fun i _ => sum_nonneg fun l hl => mul_nonneg ?_ (by positivity)
      rcases (show l ≤ K by rw [mem_range] at hl; omega).lt_or_eq with h | rfl
      · exact (fB_pos hσ (by norm_num) (by linarith) hK1 h).le
      · rw [wβ_top, wβ_top]; norm_num
    have hR6 : (6 : ℝ) ≤ R := by
      have : q ^ 1 ≤ q ^ 120 := pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [pow_one] at this
      linarith only [this, hqR, hq1]
    have hm := mass_rowsG (ε := 1 / 120) (a := a) (C := C₂) (q := q) (F := a ^ 2 * F) hK1 hR1' hJR
      (fun i l hi => hw i l fun h => by have := hk.sub _ _ h; omega) (by linarith) (fun i h1 h2 => hφ i (by
      refine (VV_shell hK1 hR1' h1 h2.le).2.trans ?_
      calc 6 * ((K : ℝ) * R) ≤ R * (K * R) := mul_le_mul_of_nonneg_right hR6 (by positivity)
        _ = _ := by ring))
    have haK : (a : ℝ) ^ 2 ≤ Γ ^ 2 * K ^ 4 := by
      calc (a : ℝ) ^ 2 ≤ (Γ * K ^ 2) ^ 2 := pow_le_pow_left₀ ha.le hwin.up 2
        _ = _ := by ring
    have hm2 : C₂ * q ^ 2 * (a ^ 2 * F) / K ^ 2 ≤ C₂ * Γ ^ 2 * q ^ 2 * K ^ 2 * F := by
      rw [div_le_iff₀ (by positivity)]
      calc C₂ * q ^ 2 * (a ^ 2 * F) ≤ C₂ * q ^ 2 * (Γ ^ 2 * K ^ 4 * F) := by gcongr
        _ = _ := by ring
    refine (shell_far hK1 hR1' (by linarith) hC2 hF0 hc.le (hm.trans hm2)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h5 : C ≤ C * Γ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hΓ)
    linarith

/-- **The tail of the shells.** -/
theorem tail_abs {Γ ρ : ℝ} (hΓ : 1 ≤ Γ) (hρ : 1 ≤ ρ) {ε : ℝ} (hε : 0 < ε) : ∃ b K₀ : ℕ,
    ∀ (K a J : ℕ) (N : Finset (ℕ × ℕ)) (x : ℕ → ℝ) (y : ℤ → ℝ) (w : ℕ → ℕ → ℝ) (F : ℝ), K₀ ≤ K → Lks Γ K a J N x y →
      (J : ℝ) ≤ ρ * K → OnN N w → Low K a J x y w F → ∑ i ∈ Ico (K * b) a, Gr K w i ≤ ε * F := by
  obtain ⟨A, hA, b₀, K₀, hb1, h⟩ := shell_tailG hΓ hρ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((2 : ℝ) ^ (1 / 120 : ℝ))⁻¹ := ⟨_, rfl⟩
  have h2 : 1 < (2 : ℝ) ^ (1 / 120 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr]; exact inv_lt_one_of_one_lt₀ h2
  have h1r : 0 < 1 - r := by linarith
  obtain ⟨b₁, -, hb₁⟩ := root_param (1 + A / (1 - r) / ε) (by have : 0 ≤ A / (1 - r) / ε := by positivity
                                                              linarith)
  refine ⟨b₀ + b₁, K₀, fun K a J N x y w F hK hk hJρ hw hlow => ?_⟩
  set b := b₀ + b₁ with hb
  have hbq := (hb₁ b (by omega)).1
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hK1 := hk.win.K1
  have hF0 : 0 ≤ F := (sq_nonneg _).trans (hlow.pt 0 (by omega))
  set Q := (b : ℝ) ^ (1 / 120 : ℝ) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hb0 _
  have h3 : ∀ j : ℕ, ∑ i ∈ Ico (K * b * 2 ^ j) (2 * (K * b * 2 ^ j)), Gr K w i ≤ A * F / Q * r ^ j := by
    intro j
    have h4 := h K a J N x y w F hK hk hJρ hw hlow (b * 2 ^ j) (le_trans (by omega) (Nat.le_mul_of_pos_right b (by positivity)))
    rw [← mul_assoc] at h4
    refine h4.trans (le_of_eq ?_)
    have e : ((b * 2 ^ j : ℕ) : ℝ) ^ (1 / 120 : ℝ) = Q * (r ^ j)⁻¹ := by
      push_cast
      rw [Real.mul_rpow hb0.le (by positivity), ← hQ, hr, inv_pow, inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [e]
    change A * (F / (Q * (r ^ j)⁻¹)) = _
    field_simp
  have h5 := dyadic_sum hr0.le hr1 (by positivity) h3 a
  have h6 : ∑ i ∈ Ico (K * b) a, Gr K w i ≤ ∑ i ∈ Ico (K * b) (K * b * 2 ^ a), Gr K w i := by
    refine sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl ?_) fun i _ _ => Gr_nonneg i
    have h8 : a < 2 ^ a := Nat.lt_two_pow_self
    have h9 : 2 ^ a ≤ K * b * 2 ^ a := Nat.le_mul_of_pos_left _ (Nat.mul_pos hK1 (by omega))
    omega
  refine h6.trans (h5.trans ?_)
  have h7 : A / (1 - r) ≤ ε * Q := by
    have : A / (1 - r) / ε ≤ Q := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at this
  calc A * F / Q / (1 - r) = A / (1 - r) * (F / Q) := by field_simp
    _ ≤ ε * Q * (F / Q) := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = _ := by field_simp


end SquareRootGrowth.Diam
