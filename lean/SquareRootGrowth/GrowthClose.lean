/-
"Square-root growth on the half-step family", the deduction of the two lower bounds from the estimate (30) of the tail:
the band `i ≤ b K` is handled by the incoming values and their equicontinuity.
-/
import SquareRootGrowth.GrowthStrips

namespace SquareRootGrowth

open Finset UniformGap VolumeGap

/-- **Estimate (30)**, the tail in the rows `i > b K`. -/
def TailSmall (Γ : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ b K₀ : ℕ, ∀ (K a : ℕ) (w : ℕ → ℕ → ℝ), K₀ ≤ K → Win Γ K a →
  OnNodes K a w → ∑ p ∈ (nodes K a).filter (fun p => b * K < p.1), w p.1 p.2 ^ 2 / Dn K p.1 p.2 ≤
    ε * (forceN K a w / a ^ 2)

lemma inv_Dn_le {K i l : ℕ} (hl : l < K) : 1 / Dn K (i + 1) (l + 1) ≤
    3 / √(K : ℝ) * (1 / √(2 * i + 1 : ℝ)) * (1 / √((2 * l + 1) * (2 * K - 2 * l) : ℝ)) := by
  have hlK : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : 2 / 3 * (√(K : ℝ) * √(2 * i + 1 : ℝ) * √((2 * l + 1) * (2 * K - 2 * l) : ℝ)) ≤ rn K (i + 1) (l + 1) := by
    unfold rn
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : (0 : ℝ) ≤ (2 * l + 1) * (2 * K - 2 * l) := mul_nonneg (by positivity) (by linarith)
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity), Real.sq_sqrt h3]
    push_cast
    have a1 : (K : ℝ) * (2 * i + 1) ≤ (2 * (i + 1)) * (2 * (i + 1) + 2 * K) / 2 := by nlinarith
    have a2 : ((2 * l + 1) * (2 * K - 2 * l) : ℝ) ≤ 2 * ((2 * K - 2 * (l + 1) + 1) * (2 * (l + 1))) := by nlinarith
    have a3 := mul_le_mul a1 a2 h3 (by positivity)
    have a4 : (0 : ℝ) ≤ K * (2 * i + 1) * ((2 * l + 1) * (2 * K - 2 * l)) := mul_nonneg (by positivity) h3
    nlinarith
  have hpos : 0 < √(K : ℝ) * √(2 * i + 1 : ℝ) * √((2 * l + 1) * (2 * K - 2 * l) : ℝ) :=
    mul_pos (mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith)))
      (Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith)))
  have h2 := (Dn_bounds (K := K) (i := i + 1) (l := l + 1) (by omega) (by omega) (by omega)).1
  calc 1 / Dn K (i + 1) (l + 1) ≤
        1 / (√(K : ℝ) * √(2 * i + 1 : ℝ) * √((2 * l + 1) * (2 * K - 2 * l) : ℝ) / 3) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = _ := by field_simp

/-- The sum of `D⁻²` over the sources of a band. -/
lemma band_sum {K : ℕ} (hK : 1 ≤ K) (b : ℕ) :
    ∑ i ∈ range (b * K), ∑ l ∈ range K, 1 / Dn K (i + 1) (l + 1) ≤ 24 * √b := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hs : 0 < √(K : ℝ) := Real.sqrt_pos.2 hKr
  refine (sum_le_sum fun i _ => sum_le_sum fun l hl => inv_Dn_le (i := i) (mem_range.1 hl)).trans ?_
  simp_rw [← mul_sum]
  rw [← sum_mul, ← mul_sum, range_eq_Ico, range_eq_Ico]
  have h1 := sum_inv_sqrt (Nat.zero_le (b * K))
  have h2 := sum_ang hK (Nat.zero_le K) le_rfl
  simp only [Nat.cast_zero, sub_zero] at h1 h2
  calc _ ≤ 3 / √(K : ℝ) * (2 * √((b * K : ℕ) : ℝ)) * (4 * √(K : ℝ) / √K) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (sum_nonneg fun _ _ => by positivity)
          (by positivity)
    _ = _ := by push_cast; rw [Real.sqrt_mul (Nat.cast_nonneg b)]; field_simp; ring

/-- The mass of a band under a bound of the values. -/
lemma band_mass {K a b : ℕ} (hK : 1 ≤ K) {w : ℕ → ℕ → ℝ} {B : ℝ}
    (h : ∀ i l, i ≤ b * K → l ≤ K → w i l ^ 2 ≤ B) (hB : 0 ≤ B) :
    ∑ p ∈ (nodes K a).filter (fun p => ¬ b * K < p.1), w p.1 p.2 ^ 2 / Dn K p.1 p.2 ≤ B * (24 * √b) := by
  have h1 : ∑ p ∈ (nodes K a).filter (fun p => ¬ b * K < p.1), w p.1 p.2 ^ 2 / Dn K p.1 p.2 ≤
      ∑ p ∈ (range (b * K) ×ˢ range K).image (fun p => (p.1 + 1, p.2 + 1)), B * (1 / Dn K p.1 p.2) := by
    refine (sum_le_sum fun p hp => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ =>
      mul_nonneg hB (one_div_nonneg.2 (Dn_pos _ _ _).le))
    · obtain ⟨i, l⟩ := p
      rw [mem_filter, mem_nodes] at hp
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (h i l (by omega) (by omega)) (Dn_pos _ _ _).le
    · obtain ⟨i, l⟩ := p
      rw [mem_filter, mem_nodes] at hp
      simp only [mem_image, mem_product, mem_range, Prod.exists, Prod.mk.injEq]
      exact ⟨i - 1, l - 1, by omega, by omega, by omega⟩
  refine h1.trans ?_
  rw [sum_image (by intro p _ q _ h; simp only [Prod.mk.injEq] at h; ext <;> omega), ← mul_sum, sum_product]
  exact mul_le_mul_of_nonneg_left (band_sum hK b) hB

lemma sq_le_of_abs {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2

lemma mass_split (K a b : ℕ) (w : ℕ → ℕ → ℝ) : massN K a w =
    ∑ p ∈ (nodes K a).filter (fun p => b * K < p.1), w p.1 p.2 ^ 2 / Dn K p.1 p.2 +
      ∑ p ∈ (nodes K a).filter (fun p => ¬ b * K < p.1), w p.1 p.2 ^ 2 / Dn K p.1 p.2 :=
  (sum_filter_add_sum_filter_not _ _ _).symm

/-- From the tail to the total mass. -/
theorem mass_of_tail {Γ : ℝ} (hΓ : 1 ≤ Γ) (ht : TailSmall Γ) : ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, ∀ (K a : ℕ)
    (w : ℕ → ℕ → ℝ), K₀ ≤ K → Win Γ K a → OnNodes K a w → massN K a w ≤ C * (forceN K a w / a ^ 2) := by
  obtain ⟨b, K₁, h1⟩ := ht 1 one_pos
  obtain ⟨C, hC, K₂, h2⟩ := mix_band hΓ b
  refine ⟨1 + C ^ 2 * (24 * √b), by positivity, K₁ + K₂ + ⌈(b + 2 : ℝ) * Γ⌉₊, fun K a w hK hwin hw => ?_⟩
  have ha : (b + 2) * K ≤ a := by
    have h3 : (b + 2 : ℝ) * Γ ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    have h4 := hwin.low
    have h5 : (0 : ℝ) < Γ := by linarith
    have : ((b + 2 : ℕ) * K : ℝ) ≤ a := by
      push_cast
      refine le_of_mul_le_mul_left ?_ h5
      nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    exact_mod_cast this
  have h3 := (h2 K a w (by omega) hwin ha hw).1
  have hF := forceN_nonneg K a w
  have h4 := band_mass (a := a) (b := b) hwin.K1 (w := w) (B := (C * (√(forceN K a w) / a)) ^ 2)
    (fun i l hi hl => sq_le_of_abs ((abs_w_le w i l).trans (h3 i l hi hl))) (sq_nonneg _)
  have h5 := h1 K a w (by omega) hwin hw
  rw [mass_split K a b w]
  have e : (C * (√(forceN K a w) / a)) ^ 2 = C ^ 2 * (forceN K a w / a ^ 2) := by
    rw [mul_pow, div_pow, Real.sq_sqrt hF]
  rw [e] at h4
  linarith

/-- The window of the frozen statements. -/
lemma win_of_sqrt {c₀ c₁ : ℝ} (h0 : 0 < c₀) (K₀ : ℕ) : ∃ a₀ : ℕ, 2 ≤ a₀ ∧ ∀ K a : ℕ, a₀ ≤ a →
    c₀ * √a ≤ K → K ≤ c₁ * √a → K₀ ≤ K ∧ Win (1 + 1 / c₀ ^ 2 + c₁ ^ 2) K a := by
  refine ⟨2 + ⌈((K₀ + 1 : ℝ) / c₀) ^ 2⌉₊, by omega, fun K a ha h1 h2 => ?_⟩
  have har : ((K₀ + 1 : ℝ) / c₀) ^ 2 ≤ a := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have h3 : (K₀ + 1 : ℝ) / c₀ ≤ √a := Real.le_sqrt_of_sq_le har
  rw [div_le_iff₀ h0] at h3
  have h4 : (K₀ + 1 : ℝ) ≤ K := by linarith
  have h5 : K₀ + 1 ≤ K := by exact_mod_cast h4
  have hs := Real.sq_sqrt (Nat.cast_nonneg a : (0 : ℝ) ≤ a)
  have hs0 := Real.sqrt_nonneg (a : ℝ)
  have hc : (0 : ℝ) ≤ 1 / c₀ ^ 2 := by positivity
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  refine ⟨by omega, ⟨by nlinarith [sq_nonneg c₁], by omega, ?_, ?_⟩⟩
  · have h6 : c₀ ^ 2 * a ≤ (K : ℝ) ^ 2 := by
      rw [← hs, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 2
    have h7 : (a : ℝ) ≤ 1 / c₀ ^ 2 * (K : ℝ) ^ 2 := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
    nlinarith [mul_nonneg (sq_nonneg c₁) (sq_nonneg (K : ℝ)), sq_nonneg (K : ℝ)]
  · have h6 : (K : ℝ) ^ 2 ≤ c₁ ^ 2 * a := by
      rw [← hs, ← mul_pow]; exact pow_le_pow_left₀ hK0 h2 2
    nlinarith [mul_nonneg hc (Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]

/-- The gap from the tail. -/
theorem family_gap_of_tail (ht : ∀ Γ : ℝ, 1 ≤ Γ → TailSmall Γ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ a₀ : ℕ, ∀ K a : ℕ, a₀ ≤ a → c₀ * √a ≤ K → K ≤ c₁ * √a →
      GapAtLeast (familyMatrix K a) (κ * familyScale K a) := by
  set Γ : ℝ := 1 + 1 / c₀ ^ 2 + c₁ ^ 2 with hΓd
  have hΓ : 1 ≤ Γ := by rw [hΓd]; have : (0 : ℝ) ≤ 1 / c₀ ^ 2 := by positivity
                        nlinarith [sq_nonneg c₁]
  obtain ⟨C, hC, K₀, h⟩ := mass_of_tail hΓ (ht Γ hΓ)
  obtain ⟨a₀, h2, hwin⟩ := win_of_sqrt (c₁ := c₁) h0 K₀
  refine ⟨1 / √(Γ * C), by positivity, a₀, fun K a ha h3 h4 => ?_⟩
  obtain ⟨hK, hw⟩ := hwin K a ha h3 h4
  have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hw.K1
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hsc : familyScale K a ^ 2 ≤ Γ * a ^ 2 := by
    unfold familyScale
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    have h5 : ((K : ℝ) - 1 / 2) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc _ ≤ (K : ℝ) ^ 2 * a := mul_le_mul h5 (by linarith) (by linarith) (by positivity)
      _ ≤ Γ * a * a := by gcongr; exact hw.low
      _ = _ := by ring
  have hs0 : 0 ≤ familyScale K a := by
    unfold familyScale; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  refine gap_of_arrays hw.K1 (by omega) (by positivity) fun w hon => ?_
  have h5 := h K a w hK hw hon
  have hF := forceN_nonneg K a w
  have hm : 0 ≤ massN K a w := sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Dn_pos _ _ _).le
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  calc 1 / (Γ * C) * familyScale K a ^ 2 * massN K a w ≤
        1 / (Γ * C) * (Γ * a ^ 2) * (C * (forceN K a w / a ^ 2)) := by gcongr
    _ = forceN K a w := by field_simp
    _ ≤ _ := by linarith

/-- The count from the tail. -/
theorem family_count_of_tail (ht : ∀ Γ : ℝ, 1 ≤ Γ → TailSmall Γ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (M : ℝ) :
    ∃ n a₀ : ℕ, ∀ K a : ℕ, a₀ ≤ a → c₀ * √a ≤ K → K ≤ c₁ * √a → levelCount (familyMatrix K a) (M * a) ≤ n := by
  set Γ : ℝ := 1 + 1 / c₀ ^ 2 + c₁ ^ 2 with hΓd
  have hΓ : 1 ≤ Γ := by rw [hΓd]; have : (0 : ℝ) ≤ 1 / c₀ ^ 2 := by positivity
                        nlinarith [sq_nonneg c₁]
  set ε : ℝ := 1 / (M ^ 2 + 1) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨b, K₁, h1⟩ := ht Γ hΓ ε hε0
  obtain ⟨C, hC, K₂, h2⟩ := band_equi hΓ b
  -- the mesh
  obtain ⟨N, hN⟩ := exists_nat_gt ((4 * C ^ 2 * (24 * √b) / ε) ^ 2 * 2 + 1)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN1 : 1 ≤ N := by exact_mod_cast hN0
  have hN2 : 1 < N := by
    have : (1 : ℝ) < N := lt_of_le_of_lt (by linarith [show 0 ≤ (4 * C ^ 2 * (24 * √b) / ε) ^ 2 * 2 by positivity]) hN
    exact_mod_cast this
  obtain ⟨a₀, h3, hwin⟩ := win_of_sqrt (c₁ := c₁) h0 (K₁ + K₂ + N + ⌈(b + 2 : ℝ) * Γ⌉₊)
  refine ⟨(b * N + 1) * (N + 1), a₀, fun K a ha h4 h5 => ?_⟩
  obtain ⟨hK, hw⟩ := hwin K a ha h4 h5
  have har : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hw.K1
  have hba : (b + 2) * K ≤ a := by
    have h3 : (b + 2 : ℝ) * Γ ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    have h4 := hw.low
    have h5 : (0 : ℝ) < Γ := by linarith
    have : ((b + 2 : ℕ) * K : ℝ) ≤ a := by
      push_cast
      refine le_of_mul_le_mul_left ?_ h5
      nlinarith
    exact_mod_cast this
  -- the step `s`, with `K ≤ N s` and `N s ≤ 2 K`
  set s := K / N + 1 with hs
  have hs1 : K ≤ N * s := by
    have := Nat.div_add_mod K N; have := Nat.mod_lt K hN1
    rw [hs]; nlinarith
  have hs2 : N * s ≤ 2 * K := by
    have := Nat.mul_div_le K N
    have h6 : N * s = N * (K / N) + N := by rw [hs]; ring
    omega
  have hsp : 0 < s := Nat.succ_pos _
  let P := (range (b * N + 1) ×ˢ range (N + 1)).image fun p => (s * p.1, s * p.2)
  have hP : P.card ≤ (b * N + 1) * (N + 1) := card_image_le.trans (by rw [card_product, card_range, card_range])
  refine (count_of_arrays hw.K1 (by omega) P fun w hon hz hm => ?_).trans hP
  have hF := forceN_nonneg K a w
  set Θ : ℝ := √(forceN K a w) / a with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  have hΘ2 : Θ ^ 2 = forceN K a w / a ^ 2 := by rw [hΘ, div_pow, Real.sq_sqrt hF]
  obtain ⟨e1, e2⟩ := h2 K a w (by omega) hw hba hon
  set ρ : ℝ := √√(2 / N) with hρ
  have hval : ∀ i l, i ≤ b * K → l ≤ K → w i l ^ 2 ≤ (2 * C * Θ * ρ) ^ 2 := by
    intro i l hi hl
    refine sq_le_of_abs ((abs_w_le w i l).trans ?_)
    have hi1 : s * (i / s) ≤ i := Nat.mul_div_le i s
    have hl1 : s * (l / s) ≤ l := Nat.mul_div_le l s
    have hi2 : i < s * (i / s) + s := by have := Nat.div_add_mod i s; have := Nat.mod_lt i hsp; omega
    have hl2 : l < s * (l / s) + s := by have := Nat.div_add_mod l s; have := Nat.mod_lt l hsp; omega
    have hsK : s ≤ K := by
      have : K / N < K := Nat.div_lt_self hw.K1 hN2
      omega
    have hz0 : tw w (s * (i / s)) (s * (l / s)) = 0 := by
      unfold tw
      rw [hz (s * (i / s), s * (l / s)) ?_, zero_div]
      simp only [P, mem_image, mem_product, mem_range]
      refine ⟨(i / s, l / s), ⟨?_, ?_⟩, rfl⟩
      · rw [Nat.lt_succ_iff, Nat.div_le_iff_le_mul_add_pred hsp]
        have : b * K ≤ b * (N * s) := Nat.mul_le_mul_left b hs1
        calc i ≤ b * (N * s) := hi.trans this
          _ = s * (b * N) := by ring
          _ ≤ _ := Nat.le_add_right _ _
      · rw [Nat.lt_succ_iff, Nat.div_le_iff_le_mul_add_pred hsp]
        calc l ≤ N * s := hl.trans hs1
          _ = s * N := by ring
          _ ≤ _ := Nat.le_add_right _ _
    have hsm : ∀ {x y : ℕ}, y ≤ x → x < y + s → √√(((x : ℝ) - y) / K) ≤ ρ := by
      intro x y h6 h7
      refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_)
      rw [div_le_div_iff₀ hKr hN0]
      have h8 : (x : ℝ) - y ≤ s := by
        have : (x : ℝ) ≤ y + s := by exact_mod_cast h7.le
        linarith
      have h9 : (N : ℝ) * s ≤ 2 * K := by exact_mod_cast hs2
      nlinarith
    have t1 := e1 (s * (i / s)) i l hi1 hi (by omega) hl
    have t2 := e2 (s * (i / s)) (s * (l / s)) l hl1 hl (by omega)
    rw [hz0, sub_zero] at t2
    have q1 := hsm hi1 hi2
    have q2 := hsm hl1 hl2
    have q3 : 0 ≤ C * Θ := by positivity
    have q4 := mul_le_mul_of_nonneg_left q1 q3
    have q5 := mul_le_mul_of_nonneg_left q2 q3
    have q6 := abs_add_le (tw w i l - tw w (s * (i / s)) l) (tw w (s * (i / s)) l)
    rw [sub_add_cancel] at q6
    linarith
  have hb := band_mass (a := a) (b := b) hw.K1 hval (sq_nonneg _)
  have h6 := h1 K a w (by omega) hw hon
  have hρ2 : ρ ^ 2 = √(2 / N) := by rw [hρ, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hsmall : 4 * C ^ 2 * (24 * √b) * √(2 / N) ≤ ε := by
    set A : ℝ := 4 * C ^ 2 * (24 * √b) with hA
    have hA0 : 0 ≤ A := by positivity
    have h7 : A / ε ≤ √(N / 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (by norm_num)]; linarith
    rw [div_le_iff₀ hε0] at h7
    have h8 : √((N : ℝ) / 2) * √(2 / N) = 1 := by
      rw [← Real.sqrt_mul (by positivity), show (N : ℝ) / 2 * (2 / N) = 1 by field_simp, Real.sqrt_one]
    calc A * √(2 / N) ≤ √(N / 2) * ε * √(2 / N) := by gcongr
      _ = ε * (√(N / 2) * √(2 / N)) := by ring
      _ = ε := by rw [h8, mul_one]
  have htot : massN K a w ≤ 2 * ε * (forceN K a w / a ^ 2) := by
    rw [mass_split K a b w]
    have : (2 * C * Θ * ρ) ^ 2 * (24 * √b) = 4 * C ^ 2 * (24 * √b) * √(2 / N) * (forceN K a w / a ^ 2) := by
      rw [← hΘ2, ← hρ2]; ring
    rw [this] at hb
    have := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ forceN K a w / a ^ 2 by positivity)
    linarith
  have hFpos : 0 < forceN K a w := by
    rcases hF.lt_or_eq with h | h
    · exact h
    · rw [← h] at htot; simp at htot; linarith
  have h7 : massN K a w * a ^ 2 ≤ 2 * ε * forceN K a w := by
    calc _ ≤ 2 * ε * (forceN K a w / a ^ 2) * a ^ 2 := by gcongr
      _ = _ := by field_simp
  have h8 : M ^ 2 * ε ≤ 1 := by
    rw [hε, mul_one_div, div_le_one (by positivity)]; linarith
  calc (M * a) ^ 2 * massN K a w = M ^ 2 * (massN K a w * a ^ 2) := by ring
    _ ≤ M ^ 2 * (2 * ε * forceN K a w) := by gcongr
    _ = 2 * (M ^ 2 * ε) * forceN K a w := by ring
    _ ≤ 2 * 1 * forceN K a w := by gcongr
    _ < _ := by linarith

end SquareRootGrowth
