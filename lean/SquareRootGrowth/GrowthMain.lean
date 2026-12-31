/-
"Square-root growth on the half-step family": the tail is small, and the theorems on the gap and on the number of
eigenvalues below a multiple of `a`.
-/
import SquareRootGrowth.GrowthDyadic

namespace SquareRootGrowth

open Finset UniformGap VolumeGap

/-- The parameter `q = R^{1/120}`. -/
lemma root_param (q₀ : ℝ) (h1 : 1 ≤ q₀) : ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ R : ℕ, b₀ ≤ R →
    q₀ ≤ (R : ℝ) ^ (1 / 120 : ℝ) ∧ ((R : ℝ) ^ (1 / 120 : ℝ)) ^ 120 ≤ R := by
  have h0 : 0 < q₀ := lt_of_lt_of_le one_pos h1
  refine ⟨⌈q₀ ^ 120⌉₊, Nat.ceil_pos.2 (pow_pos h0 _), fun R hR => ?_⟩
  have h2 : q₀ ^ 120 ≤ R := (Nat.le_ceil _).trans (Nat.cast_le.2 hR)
  have e : ((R : ℝ) ^ (1 / 120 : ℝ)) ^ 120 = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)]; norm_num
  exact ⟨le_of_pow_le_pow_left₀ (n := 120) (by norm_num) (by positivity) (by rw [e]; exact h2), e.le⟩

/-- The weight `(K / U)^{1/120}` costs at most `q²`. -/
lemma ph_param {K i R : ℕ} (hR : 1 ≤ R) (hi : VV K i ≤ K * (R : ℝ) ^ 2) :
    1 ≤ ((R : ℝ) ^ (1 / 120 : ℝ)) ^ 2 * ph (1 / 120) K i := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hV := VV_pos K i
  have h1 : 1 / (R : ℝ) ^ 2 ≤ K / VV K i := by
    rw [div_le_div_iff₀ (by positivity) hV, one_mul]; exact hi
  have h2 : (1 / (R : ℝ) ^ 2) ^ (1 / 120 : ℝ) ≤ ph (1 / 120) K i :=
    Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : (1 / (R : ℝ) ^ 2) ^ (1 / 120 : ℝ) = 1 / ((R : ℝ) ^ (1 / 120 : ℝ)) ^ 2 := by
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hR0.le, ← Real.rpow_mul hR0.le, mul_comm]
  rw [h3] at h2
  have h4 : 0 < ((R : ℝ) ^ (1 / 120 : ℝ)) ^ 2 := by positivity
  rwa [div_le_iff₀ h4, mul_comm] at h2

/-- The mass of any range of rows. -/
lemma mass_rows {ε C q F : ℝ} {K a R : ℕ} {w : ℕ → ℕ → ℝ} (hK1 : 1 ≤ K) (hR : 1 ≤ R) (hw : OnNodes K a w)
    (hE : ∑ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu K w (i + 1) (l + 1) ^ 2 ≤ C * F)
    (hφ : ∀ i, K * R ≤ i → i < 2 * (K * R) → 1 ≤ q ^ 2 * ph ε K i) :
    ∑ i ∈ Ico (K * R) (2 * (K * R)), ∑ l ∈ range K, w i (l + 1) ^ 2 ≤ C * q ^ 2 * F / K ^ 2 := by
  have hI : K ≤ K * R := Nat.le_mul_of_pos_right K hR
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  rw [le_div_iff₀ (by positivity)]
  have nn : ∀ i, 0 ≤ ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu K w (i + 1) (l + 1) ^ 2 := fun i =>
    sum_nonneg fun l _ => by have := ph_pos (ε := ε) hK1 (i + 1); positivity
  have hsh : ∑ i ∈ Ico (K * R) (2 * (K * R)), ∑ l ∈ range K, w i (l + 1) ^ 2 =
      ∑ i ∈ Ico (K * R - 1) (2 * (K * R) - 1), ∑ l ∈ range K, w (i + 1) (l + 1) ^ 2 := by
    rw [sum_Ico_add' (fun i => ∑ l ∈ range K, w i (l + 1) ^ 2) (K * R - 1) (2 * (K * R) - 1) 1]
    rw [show K * R - 1 + 1 = K * R by omega, show 2 * (K * R) - 1 + 1 = 2 * (K * R) by omega]
  rw [hsh, sum_mul]
  have hpt : ∀ i ∈ Ico (K * R - 1) (2 * (K * R) - 1), (∑ l ∈ range K, w (i + 1) (l + 1) ^ 2) * (K : ℝ) ^ 2 ≤
      if i ∈ range a then q ^ 2 * ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu K w (i + 1) (l + 1) ^ 2 else 0 := by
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
      rw [sum_eq_zero fun l _ => by rw [hw (i + 1) (l + 1) (by rw [mem_nodes]; omega)]; norm_num, zero_mul]
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (t := range a) (fun i hi => (mem_filter.1 hi).2) fun i _ _ =>
    mul_nonneg (sq_nonneg q) (nn i)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hE (sq_nonneg q)).trans (le_of_eq (by ring))

/-- **One dyadic shell.** -/
theorem shell_tail {Γ : ℝ} (hΓ : 1 ≤ Γ) : ∃ A : ℝ, 0 < A ∧ ∃ b₀ K₀ : ℕ, 1 ≤ b₀ ∧
    ∀ (K a : ℕ) (w : ℕ → ℕ → ℝ), K₀ ≤ K → Win Γ K a → OnNodes K a w → ∀ R : ℕ, b₀ ≤ R →
      ∑ i ∈ Ico (K * R) (2 * (K * R)), Gr K w i ≤ A * ((forceN K a w / a ^ 2) / (R : ℝ) ^ (1 / 120 : ℝ)) := by
  have hσ : (0 : ℝ) < 1 / 120 := by norm_num
  obtain ⟨C₁, hC₁, K₁, hs⟩ := shell_of_energy hΓ hσ (by norm_num)
  obtain ⟨c, C₂, hc4, hC₂, K₂, he⟩ := energy_bound hΓ hσ (by norm_num)
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + C₁ + C₂ * Γ ^ 2 := ⟨_, rfl⟩
  have hC2 : 0 ≤ C₂ * Γ ^ 2 := by positivity
  have hC1 : 1 ≤ C := by linarith
  have hΓ4 : 1 ≤ Γ ^ 4 := one_le_pow₀ hΓ
  obtain ⟨b₀, hb1, hb⟩ := root_param (1000 * Γ ^ 4 + C) (by linarith)
  refine ⟨40300 * C * Γ ^ 2, by positivity, b₀, K₁ + K₂, hb1, fun K a w hK hwin hw R hR => ?_⟩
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
  obtain ⟨F, hF⟩ : ∃ F, F = forceN K a w / a ^ 2 := ⟨_, rfl⟩
  rw [← hF]
  have hF0 : 0 ≤ F := by rw [hF]; exact div_nonneg (forceN_nonneg K a w) (by positivity)
  have hFa : forceN K a w = a ^ 2 * F := by rw [hF]; field_simp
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
    have hsh := hs K a w (by omega) hwin hw (K * R + 4 * Sz K R q) q (hreg.V_a le_rfl) hq0 (hφ _ hVR)
    rw [← hF] at hsh
    exact shell_mid hreg hC1 (by linarith) hF0 (fun i => hw i 0 (by rw [mem_nodes]; omega)) hFa
      (hsh.mono (by linarith) hF0)
  · have hE := he K a w (by omega) hwin hw
    have nA : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range K, sqA (lX a) (lY K a) (cu K w) (wα (1 / 120) K K) i l :=
      sum_nonneg fun i _ => sum_nonneg fun l hl => mul_nonneg (dα_nonneg hK1 (mem_range.1 hl)) (by positivity)
    have nB : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB (lX a) (lY K a) (cu K w) (wβ (1 / 120) c K) i l := by
      refine sum_nonneg fun i _ => sum_nonneg fun l hl => mul_nonneg ?_ (by positivity)
      rcases (show l ≤ K by rw [mem_range] at hl; omega).lt_or_eq with h | rfl
      · exact (fB_pos hσ (by norm_num) (by linarith) hK1 h).le
      · rw [wβ_top, wβ_top]; norm_num
    have hR6 : (6 : ℝ) ≤ R := by
      have : q ^ 1 ≤ q ^ 120 := pow_le_pow_right₀ (by linarith) (by norm_num)
      rw [pow_one] at this
      linarith only [this, hqR, hq1]
    have hm := mass_rows (ε := 1 / 120) (C := C₂) (q := q) (F := forceN K a w) hK1 hR1' hw (by linarith) (fun i h1 h2 => hφ i (by
      refine (VV_shell hK1 hR1' h1 h2.le).2.trans ?_
      calc 6 * ((K : ℝ) * R) ≤ R * (K * R) := mul_le_mul_of_nonneg_right hR6 (by positivity)
        _ = _ := by ring))
    have haK : (a : ℝ) ^ 2 ≤ Γ ^ 2 * K ^ 4 := by
      calc (a : ℝ) ^ 2 ≤ (Γ * K ^ 2) ^ 2 := pow_le_pow_left₀ ha.le hwin.up 2
        _ = _ := by ring
    have hm2 : C₂ * q ^ 2 * forceN K a w / K ^ 2 ≤ C₂ * Γ ^ 2 * q ^ 2 * K ^ 2 * F := by
      rw [hFa, div_le_iff₀ (by positivity)]
      calc C₂ * q ^ 2 * (a ^ 2 * F) ≤ C₂ * q ^ 2 * (Γ ^ 2 * K ^ 4 * F) := by gcongr
        _ = _ := by ring
    refine (shell_far hK1 hR1' (by linarith) hC2 hF0 hc.le (hm.trans hm2)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h5 : C ≤ C * Γ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hΓ)
    linarith

/-- The shells, summed. -/
lemma dyadic_sum {g : ℕ → ℝ} {A r : ℝ} {I : ℕ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hA : 0 ≤ A)
    (h : ∀ j : ℕ, ∑ i ∈ Ico (I * 2 ^ j) (2 * (I * 2 ^ j)), g i ≤ A * r ^ j) (J : ℕ) :
    ∑ i ∈ Ico I (I * 2 ^ J), g i ≤ A / (1 - r) := by
  have h1 : ∀ J : ℕ, ∑ i ∈ Ico I (I * 2 ^ J), g i ≤ A * ((1 - r ^ J) / (1 - r)) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have e : I * 2 ^ (J + 1) = 2 * (I * 2 ^ J) := by ring
      have p : I ≤ I * 2 ^ J := Nat.le_mul_of_pos_right I (by positivity)
      rw [e, ← sum_Ico_consecutive _ p (by omega)]
      have h2 : (0 : ℝ) < 1 - r := by linarith
      refine (add_le_add ih (h J)).trans (le_of_eq ?_)
      field_simp; ring
  refine (h1 J).trans ?_
  have h2 : (0 : ℝ) < 1 - r := by linarith
  rw [div_eq_mul_one_div A]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ h2.le) hA
  linarith [pow_nonneg hr0 J]

/-- **The tail is small.** -/
theorem tailSmall {Γ : ℝ} (hΓ : 1 ≤ Γ) : TailSmall Γ := by
  intro ε hε
  obtain ⟨A, hA, b₀, K₀, hb1, h⟩ := shell_tail hΓ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ((2 : ℝ) ^ (1 / 120 : ℝ))⁻¹ := ⟨_, rfl⟩
  have h2 : 1 < (2 : ℝ) ^ (1 / 120 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr]; exact inv_lt_one_of_one_lt₀ h2
  have h1r : 0 < 1 - r := by linarith
  obtain ⟨b₁, -, hb₁⟩ := root_param (1 + A / (1 - r) / ε) (by have : 0 ≤ A / (1 - r) / ε := by positivity
                                                              linarith)
  refine ⟨b₀ + b₁, K₀, fun K a w hK hwin hw => ?_⟩
  set b := b₀ + b₁ with hb
  have hbq := (hb₁ b (by omega)).1
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hK1 := hwin.K1
  set F := forceN K a w / (a : ℝ) ^ 2
  have hF0 : 0 ≤ F := div_nonneg (forceN_nonneg K a w) (by positivity)
  set Q := (b : ℝ) ^ (1 / 120 : ℝ) with hQ
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hb0 _
  have h3 : ∀ j : ℕ, ∑ i ∈ Ico (K * b * 2 ^ j) (2 * (K * b * 2 ^ j)), Gr K w i ≤ A * F / Q * r ^ j := by
    intro j
    have h4 := h K a w hK hwin hw (b * 2 ^ j) (le_trans (by omega) (Nat.le_mul_of_pos_right b (by positivity)))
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
  have h6 : ∑ p ∈ (nodes K a).filter (fun p => b * K < p.1), w p.1 p.2 ^ 2 / Dn K p.1 p.2 ≤
      ∑ i ∈ Ico (K * b) (K * b * 2 ^ a), Gr K w i := by
    have h7 : ∑ i ∈ Ico (K * b) (K * b * 2 ^ a), Gr K w i =
        ∑ p ∈ Ico (K * b) (K * b * 2 ^ a) ×ˢ Ico 1 (K + 1), w p.1 p.2 ^ 2 / Dn K p.1 p.2 := by
      rw [sum_product]
      refine sum_congr rfl fun i _ => ?_
      unfold Gr
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
      exact sum_congr rfl fun l _ => by rw [add_comm 1 l]
    rw [h7]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => div_nonneg (sq_nonneg _) (Dn_pos _ _ _).le
    rintro ⟨i, l⟩ hp
    rw [mem_filter, mem_nodes] at hp
    rw [mem_product, mem_Ico, mem_Ico]
    have h8 : a < 2 ^ a := Nat.lt_two_pow_self
    have h9 : 2 ^ a ≤ K * b * 2 ^ a := Nat.le_mul_of_pos_left _ (Nat.mul_pos hK1 (by omega))
    have h10 := hp.2
    rw [mul_comm] at h10
    simp only at h10 ⊢
    omega
  refine h6.trans (h5.trans ?_)
  have h7 : A / (1 - r) ≤ ε * Q := by
    have : A / (1 - r) / ε ≤ Q := by linarith
    rwa [div_le_iff₀ hε, mul_comm] at this
  calc A * F / Q / (1 - r) = A / (1 - r) * (F / Q) := by field_simp
    _ ≤ ε * Q * (F / Q) := mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = _ := by field_simp

/-- **The gap on the family.** -/
theorem family_gap' {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ a₀ : ℕ, ∀ K a : ℕ, a₀ ≤ a → c₀ * √a ≤ K → K ≤ c₁ * √a →
      GapAtLeast (familyMatrix K a) (κ * familyScale K a) :=
  have _ := h1
  family_gap_of_tail (fun _ hΓ => tailSmall hΓ) h0

/-- **The number of eigenvalues below a multiple of `a`.** -/
theorem family_count' {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) (M : ℝ) :
    ∃ n a₀ : ℕ, ∀ K a : ℕ, a₀ ≤ a → c₀ * √a ≤ K → K ≤ c₁ * √a →
      levelCount (familyMatrix K a) (M * a) ≤ n :=
  have _ := h1
  family_count_of_tail (fun _ hΓ => tailSmall hΓ) h0 M

end SquareRootGrowth
