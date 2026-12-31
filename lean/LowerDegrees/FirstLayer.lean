/-
"The Cost of Lower Degrees in the Five-Spin Problem", (1.4): the cost with `L` layers is
`m² / (2L) log(1 + N) + O(1)`, uniformly in `L`.
-/
import LowerDegrees.FirstUpper
import LowerDegrees.FirstMain

namespace LowerDegrees

open Finset ThreeSpin SharpSlope

/-- The rows at the two ends. -/
noncomputable def fsR (b m a r h : ℕ) : ℝ :=
  if h = 0 ∨ r / 2 < h then omega m h * transfer b m a r m h ^ 2 else 0

/-- The majorant of the cost at the row `h` and the layer `l`. -/
noncomputable def fsG (K : ℝ) (b m a r L h l : ℕ) : ℝ :=
  omega m h * transfer b m a r m h ^ 2 / (L : ℝ) ^ 2 + K / (L * ((h : ℝ) + 1) ^ 2) +
    (if l ≤ h then K / ((h : ℝ) + 1) ^ 3 else 0) + if l = 0 then fsR b m a r h else 0

theorem first_omega_nonneg (m i : ℕ) : 0 ≤ omega m i := by unfold omega; positivity

theorem fsR_nonneg (b m a r h : ℕ) : 0 ≤ fsR b m a r h := by
  have := first_omega_nonneg m h
  unfold fsR; split_ifs <;> positivity

theorem fsG_nonneg {K : ℝ} (hK : 0 ≤ K) (b m a r L h l : ℕ) : 0 ≤ fsG K b m a r L h l := by
  have h1 := first_omega_nonneg m h
  have h2 := fsR_nonneg b m a r h
  have h3 : 0 ≤ if l ≤ h then K / ((h : ℝ) + 1) ^ 3 else 0 := by split_ifs <;> positivity
  have h4 : 0 ≤ if l = 0 then fsR b m a r h else 0 := by split_ifs <;> [exact h2; exact le_rfl]
  unfold fsG
  positivity

theorem fsG_low {K : ℝ} (hK : 0 ≤ K) (b m a r L h l : ℕ) : (if l = 0 then fsR b m a r h else 0) ≤ fsG K b m a r L h l := by
  have h1 := first_omega_nonneg m h
  have h3 : 0 ≤ if l ≤ h then K / ((h : ℝ) + 1) ^ 3 else 0 := by split_ifs <;> positivity
  have h5 : 0 ≤ omega m h * transfer b m a r m h ^ 2 / (L : ℝ) ^ 2 + K / (L * ((h : ℝ) + 1) ^ 2) := by positivity
  unfold fsG
  linarith

set_option maxHeartbeats 800000 in
/-- Entry by entry. -/
theorem fsx_term {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ b a r L i l : ℕ, a + 2 ≤ b → r ≤ a → 1 ≤ L → l < L →
    i + 2 * l ≤ r → omega m i * fsx b m a r L i l ^ 2 ≤ fsG K b m a r L (i + l) l := by
  obtain ⟨B, ε, hB, hε, nrm⟩ := first_norm hm
  obtain ⟨F, hF, size⟩ := fsx_size hm
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 4 + 4 * (m : ℝ) ^ 2 := ⟨_, rfl⟩
  have w0 : 0 ≤ w := by rw [hw]; positivity
  refine ⟨8 * w * (2 * B * F + F ^ 2), by positivity, fun b a r L i l hab hr hL hlL hd => ?_⟩
  have K0 : 0 ≤ 8 * w * (2 * B * F + F ^ 2) := by positivity
  by_cases h : i + l < 4 * l ∨ i + l = 0 ∨ r / 2 < i + l
  · refine le_trans ?_ (fsG_low K0 b m a r L (i + l) l)
    rw [fsx_rest hL h]
    split_ifs with hl
    · subst hl
      unfold fsR
      rw [ite_eq_left (by omega), add_zero]
    · simp
  · obtain ⟨h, hh⟩ : ∃ h, h + 1 = i + l := ⟨i + l - 1, by omega⟩
    have S := size b a r L i l h hab hr hL hlL (by omega) hh (by omega) (by omega) hd
    have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have L0 : (0 : ℝ) < L := by linarith
    have p := firstP_pos h
    have psq := firstP_sq h
    have R0 : 0 ≤ if l = 0 then fsR b m a r (h + 1) else 0 := by
      split_ifs <;> [exact fsR_nonneg _ _ _ _ _; exact le_rfl]
    have ω0 := first_omega_nonneg m i
    have ω1 : omega m i ≤ omega m (h + 1) := by
      have : (i : ℝ) ≤ ((h + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ h + 1)
      unfold omega; gcongr
    have ω2 := (first_omega hm (h + 1)).2
    obtain ⟨β, e, -, hβ⟩ := nrm a b r hab hr (h + 1) (by omega)
    have p1 := firstP_pos (h + 1)
    have hβ' : |β| ≤ B := hβ.trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.2 (by
      have := firstScale_pos (m := m) hab r
      have : 0 ≤ ε * ((((h + 1 : ℕ) : ℝ) + 1) / layerScale b m a r) := by positivity
      linarith)))
    have bb : |transfer b m a r m (h + 1)| ≤ B * (firstP h * (1 / ((h : ℝ) + 1))) := by
      rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ firstP (h + 1) * (1 / (((h + 1 : ℕ) : ℝ) + 1)))]
      refine mul_le_mul hβ' (mul_le_mul (firstP_succ h) ?_ (by positivity) p.le) (by positivity) hB
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    rw [← hh]
    unfold fsG
    rw [ite_eq_left (by omega : l ≤ h + 1)]
    push_cast at ω2 ⊢
    obtain ⟨T, hT⟩ : ∃ T, T = (h : ℝ) + 1 := ⟨_, rfl⟩
    have T1 : 1 ≤ T := by rw [hT]; linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    have T0 : 0 < T := by linarith
    rw [← hT] at S psq ω2 bb ⊢
    obtain ⟨β', hb⟩ : ∃ β', β' = transfer b m a r m (h + 1) := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = fsx b m a r L i l := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = omega m (h + 1) := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = if 8 * (L : ℝ) ≤ T then β' / L else 0 := ⟨_, rfl⟩
    rw [← hb] at S bb ⊢
    rw [← hx, ← hv] at S
    rw [← hW] at ω1 ω2 ⊢
    rw [← hx]
    have W0 : 0 ≤ W := ω0.trans ω1
    have W1 : W ≤ w * T ^ 2 := by
      have t1 : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith only [T1]
      have t2 : 2 * (m : ℝ) ^ 2 * (T + 1) ≤ 2 * m ^ 2 * (2 * T ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      rw [hw]; linarith
    have v1 : |v| ≤ |β'| / L := by
      rw [hv]; split_ifs
      · rw [abs_div, abs_of_pos L0]
      · rw [abs_zero]; positivity
    have v2 : v ^ 2 ≤ β' ^ 2 / (L : ℝ) ^ 2 := by
      rw [← sq_abs v, ← sq_abs β', ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) v1 2
    obtain ⟨z, hz⟩ : ∃ z, z = x - v := ⟨_, rfl⟩
    rw [← hz] at S
    have ex : x = v + z := by rw [hz]; ring
    have S2 : z ^ 2 ≤ F ^ 2 * (1 / T ^ 5) := by
      rw [← sq_abs z]
      calc _ ≤ (F * (firstP h * (1 / T ^ 2))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) S 2
        _ = F ^ 2 * (firstP h ^ 2 * (1 / T ^ 4)) := by ring
        _ = _ := by rw [psq]; field_simp
    have S3 : v * z ≤ B * F * (1 / (L * T ^ 4)) := by
      calc _ ≤ |v * z| := le_abs_self _
        _ = |v| * |z| := abs_mul _ _
        _ ≤ B * (firstP h * (1 / T)) / L * (F * (firstP h * (1 / T ^ 2))) :=
          mul_le_mul (v1.trans (div_le_div_of_nonneg_right bb L0.le)) S (abs_nonneg _) (by positivity)
        _ = B * F * (firstP h ^ 2 * (1 / (L * T ^ 3))) := by ring
        _ = _ := by rw [psq]; field_simp
    have c1 : W * (2 * (v * z)) ≤ 2 * w * (B * F) * (1 / (L * T ^ 2)) := by
      calc _ ≤ W * (2 * (B * F * (1 / (L * T ^ 4)))) := mul_le_mul_of_nonneg_left (by linarith) W0
        _ ≤ w * T ^ 2 * (2 * (B * F * (1 / (L * T ^ 4)))) := mul_le_mul_of_nonneg_right W1 (by positivity)
        _ = _ := by field_simp
    have c2 : W * z ^ 2 ≤ w * F ^ 2 * (1 / T ^ 3) := by
      calc _ ≤ W * (F ^ 2 * (1 / T ^ 5)) := mul_le_mul_of_nonneg_left S2 W0
        _ ≤ w * T ^ 2 * (F ^ 2 * (1 / T ^ 5)) := mul_le_mul_of_nonneg_right W1 (by positivity)
        _ = _ := by field_simp
    have c3 : W * v ^ 2 ≤ W * β' ^ 2 / (L : ℝ) ^ 2 := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left v2 W0
    have k0 : 0 ≤ w * (B * F) := by positivity
    have k1 : 0 ≤ w * F ^ 2 := by positivity
    have d1 : 2 * w * (B * F) * (1 / (L * T ^ 2)) ≤ 8 * w * (2 * B * F + F ^ 2) / (L * (T + 1) ^ 2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have t1 : (T + 1) ^ 2 ≤ 4 * T ^ 2 := by nlinarith only [T1]
      calc _ = 2 * (w * (B * F)) * L * (T + 1) ^ 2 := by ring
        _ ≤ 2 * (w * (B * F)) * L * (4 * T ^ 2) := mul_le_mul_of_nonneg_left t1 (by positivity)
        _ = 8 * (w * (B * F)) * (L * T ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have d2 : w * F ^ 2 * (1 / T ^ 3) ≤ 8 * w * (2 * B * F + F ^ 2) / (T + 1) ^ 3 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have t1 : (T + 1) ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      calc _ ≤ w * F ^ 2 * (2 * T) ^ 3 := mul_le_mul_of_nonneg_left t1 k1
        _ = 8 * (w * F ^ 2) * T ^ 3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc omega m i * x ^ 2 ≤ W * x ^ 2 := mul_le_mul_of_nonneg_right ω1 (sq_nonneg x)
      _ = W * v ^ 2 + W * (2 * (v * z)) + W * z ^ 2 := by rw [ex]; ring
      _ ≤ _ := by linarith

/-- The sum over the layers. -/
theorem fsG_sum {K : ℝ} (hK : 0 ≤ K) (b m a r : ℕ) {L : ℕ} (hL : 1 ≤ L) (h : ℕ) :
    ∑ l ∈ range L, fsG K b m a r L h l ≤
      omega m h * transfer b m a r m h ^ 2 / L + 2 * K * (1 / ((h : ℝ) + 1) ^ 2) + fsR b m a r h := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have n0 : (0 : ℝ) < (h : ℝ) + 1 := by positivity
  unfold fsG
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, sum_ite_eq' (range L) 0,
    ite_eq_left (mem_range.2 hL), nsmul_eq_mul]
  have e : ∑ l ∈ range L, (if l ≤ h then K / ((h : ℝ) + 1) ^ 3 else 0) ≤ K * (1 / ((h : ℝ) + 1) ^ 2) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have c : (((range L).filter (fun l => l ≤ h)).card : ℝ) ≤ (h : ℝ) + 1 := by
      have : ((range L).filter (fun l => l ≤ h)).card ≤ (range (h + 1)).card :=
        card_le_card fun l hl => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hl).2)
      rw [card_range] at this
      exact_mod_cast this
    calc _ ≤ ((h : ℝ) + 1) * (K / ((h : ℝ) + 1) ^ 3) := mul_le_mul_of_nonneg_right c (by positivity)
      _ = _ := by field_simp
  have e2 : (L : ℝ) * (omega m h * transfer b m a r m h ^ 2 / (L : ℝ) ^ 2 + K / (L * ((h : ℝ) + 1) ^ 2)) =
      omega m h * transfer b m a r m h ^ 2 / L + K * (1 / ((h : ℝ) + 1) ^ 2) := by field_simp
  rw [e2]
  linarith

theorem fsR_sum {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b r : ℕ, a + 2 ≤ b → r ≤ a →
    ∑ h ∈ range (r + 1), fsR b m a r h ≤ K := by
  obtain ⟨K, hK, H⟩ := first_term hm
  refine ⟨(m : ℝ) ^ 2 / 2 * 4 + 3 * K, by positivity, fun a b r hab hr => ?_⟩
  have N0 := firstScale_pos (m := m) hab r
  have t : ∀ h ∈ range (r + 1), fsR b m a r h ≤ (m : ℝ) ^ 2 / 2 * (2 / ((r : ℝ) + 1) + 1 / ((h : ℝ) + 1) ^ 2) +
      K * (1 / ((h : ℝ) + 1) ^ 2 + firstTail (layerScale b m a r) h) := by
    intro h hh
    have tl := firstTail_nonneg N0 h
    unfold fsR
    split_ifs with hc
    · refine (H a b r hab hr h (Nat.lt_succ_iff.1 (mem_range.1 hh))).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_
        (by positivity)) _)
      have : 1 / ((h : ℝ) + 1) ≤ 2 / ((r : ℝ) + 1) + 1 / ((h : ℝ) + 1) ^ 2 := by
        rcases hc with rfl | hc
        · have : 0 ≤ 2 / ((r : ℝ) + 1) := by positivity
          norm_num; linarith
        · have h1 : (r : ℝ) + 1 ≤ 2 * h := by exact_mod_cast (by omega : r + 1 ≤ 2 * h)
          have : 0 ≤ 1 / ((h : ℝ) + 1) ^ 2 := by positivity
          have : 1 / ((h : ℝ) + 1) ≤ 2 / ((r : ℝ) + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
          linarith
      split_ifs
      · exact this
      · positivity
    · positivity
  refine (sum_le_sum t).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have e : (((r + 1 : ℕ) : ℝ)) * (2 / ((r : ℝ) + 1)) = 2 := by push_cast; field_simp
  rw [e]
  have h1 := first_sum_sq (r + 1)
  have h2 := firstTail_sum N0 (r + 1)
  have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK
  have := mul_le_mul_of_nonneg_left (add_le_add (le_refl (2 : ℝ)) h1) (by positivity : 0 ≤ (m : ℝ) ^ 2 / 2)
  linarith

/-- The upper bound in (1.4). -/
theorem first_upper_bound {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ b a r L : ℕ, a + 2 ≤ b → a % 2 = b % 2 → r ≤ a →
    1 ≤ L → layerMin b m a r L ≤ (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r) + K := by
  obtain ⟨K₁, hK₁, term⟩ := fsx_term hm
  obtain ⟨K₂, hK₂, rest⟩ := fsR_sum hm
  obtain ⟨K₃, hK₃, cost⟩ := first_cost hm
  refine ⟨K₃ + 4 * K₁ + K₂, by positivity, fun b a r L hab hpar hr hL => ?_⟩
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine (first_min_le (fsx_feasible hab hpar hr hL)).trans ?_
  have s1 : layerCost m r L (fsx b m a r L) ≤ ∑ l ∈ range L, ∑ h ∈ range (r + 1), fsG K₁ b m a r L h l := by
    unfold layerCost
    refine le_trans (sum_le_sum fun l hl => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun l _ _ => sum_nonneg fun h _ => fsG_nonneg hK₁ _ _ _ _ _ _ _)
    obtain ⟨h1, h2⟩ := mem_filter.1 hl
    refine (sum_le_sum fun i hi => term b a r L i l hab hr hL (mem_range.1 h1)
      (by have := mem_range.1 hi; omega)).trans ?_
    have e : ∑ i ∈ range (r - 2 * l + 1), fsG K₁ b m a r L (i + l) l =
        ∑ h ∈ Ico l (l + (r - 2 * l + 1)), fsG K₁ b m a r L h l := by
      rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact sum_congr rfl fun i _ => by rw [Nat.add_comm]
    rw [e]
    refine sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ => fsG_nonneg hK₁ _ _ _ _ _ _ _
    have := mem_Ico.1 hh
    exact mem_range.2 (by omega)
  refine s1.trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun h _ => fsG_sum hK₁ b m a r hL h).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum]
  have c := cost a b r hab hr
  have c2 : (∑ h ∈ range (r + 1), omega m h * transfer b m a r m h ^ 2) / L ≤
      (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r) + K₃ := by
    calc _ ≤ ((m : ℝ) ^ 2 / 2 * Real.log (1 + layerScale b m a r) + K₃) / L :=
          div_le_div_of_nonneg_right c (by positivity)
      _ = (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r) + K₃ / L := by field_simp
      _ ≤ _ := by linarith [div_le_self hK₃ L1]
  have d1 := mul_le_mul_of_nonneg_left (first_sum_sq (r + 1)) (by positivity : 0 ≤ 2 * K₁)
  have d2 := rest a b r hab hr
  linarith

/-- **(1.4)** (`layer_cost`). -/
theorem layer_cost' {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, ∀ b a r L : ℕ, Admissible b a r → 1 ≤ L →
    |layerMin b m a r L - (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r)| ≤ K := by
  obtain ⟨K₁, h₁, up⟩ := first_upper_bound hm
  obtain ⟨K₂, h₂, lo⟩ := first_lower_bound hm
  refine ⟨K₁ + K₂, fun b a r L h hL => ?_⟩
  obtain ⟨ha, hab, hp, hr⟩ := h
  have u := up b a r L (by omega) (by omega) hr hL
  have l := lo b a r L (by omega) (by omega) hr hL
  exact abs_le.2 ⟨by linarith, by linarith⟩

end LowerDegrees
