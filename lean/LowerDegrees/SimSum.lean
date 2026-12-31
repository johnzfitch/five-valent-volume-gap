/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4.2: the whole coefficient array is bounded
from `ℓ²` to the weighted `ℓ²`.
-/
import LowerDegrees.SimFirst

namespace LowerDegrees

open Finset SharpSlope ThreeSpin

/-- The coefficients of the extension: the first layer plus the correction. -/
noncomputable def simCoef (ν : ℤ → ℚ) (b m a : ℕ) (g : ℕ → ℝ) (r i l : ℕ) : ℝ :=
  (if l = 0 then transferV ν b m a r m i else 0) + simCorr ν b m a (g r) r i l

theorem sim_tail {a : ℕ} {g : ℕ → ℝ} (g0 : ∀ d, 0 ≤ g d) (ga : ∀ d, a < d → g d = 0) (t : ℕ) :
    ∑ j ∈ range (a + 1), g (t + j) ≤ ∑ d ∈ range (a + 1), g d := by
  have e1 : ∑ j ∈ range (a + 1), g (t + j) = ∑ d ∈ Ico t (t + (a + 1)), g d := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have e2 : ∑ d ∈ range (a + 1), g d = ∑ d ∈ range (t + (a + 1)), g d :=
    sum_subset (range_subset_range.2 (by omega)) fun d _ hd => ga d (by simpa using hd)
  rw [e1, e2]
  exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_range.2 (mem_Ico.1 hd).2) fun d _ _ => g0 d

theorem sim_four (p q r s : ℝ) : (p + q + r + s) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
  nlinarith [sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (p - s), sq_nonneg (q - r), sq_nonneg (q - s),
    sq_nonneg (r - s)]

section
variable {m : ℕ} {K c ε δ : ℝ}

/-- The size of the rest at the input degree `r` and the row `n`. -/
noncomputable def simRest (C₁ : ℝ) (N : ℕ → ℝ) (r n : ℕ) : ℝ :=
  if (n : ℝ) ≤ C₁ * N r then 1 / (n : ℝ) * (1 / n + n / N r) else 0

theorem simRest_sum {C₁ : ℝ} (hC₁ : 0 ≤ C₁) {N : ℕ → ℝ} {r : ℕ} (hN : 0 < N r) (M : ℕ) :
    ∑ n ∈ Icc 1 M, ((n : ℝ) + 2) * simRest C₁ N r n ^ 2 ≤ 6 * (3 + C₁ ^ 2) := by
  have term : ∀ n ∈ Icc 1 M, ((n : ℝ) + 2) * simRest C₁ N r n ^ 2 ≤
      6 * (1 / (n : ℝ) ^ 3) + 6 / N r ^ 2 * (if (n : ℝ) ≤ C₁ * N r then (n : ℝ) else 0) := by
    intro n hn
    have n1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.1 hn).1
    unfold simRest
    split_ifs with h
    · have h1 : (1 / (n : ℝ) + n / N r) ^ 2 ≤ 2 * ((1 / (n : ℝ)) ^ 2 + (n / N r) ^ 2) := by
        nlinarith [sq_nonneg (1 / (n : ℝ) - n / N r)]
      calc _ ≤ (3 * (n : ℝ)) * ((1 / (n : ℝ)) ^ 2 * (2 * ((1 / (n : ℝ)) ^ 2 + (n / N r) ^ 2))) := by
            rw [mul_pow]
            exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
              (by positivity)
        _ = _ := by field_simp; ring
    · have : 0 ≤ 1 / (n : ℝ) ^ 3 := by positivity
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      linarith
  refine (sum_le_sum term).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have s1 := sim_sum_cube M
  have s2 := mul_le_mul_of_nonneg_left (sim_sum_low M (mul_nonneg hC₁ hN.le))
    (by positivity : 0 ≤ 6 / N r ^ 2)
  have e : 6 / N r ^ 2 * (C₁ * N r) ^ 2 = 6 * C₁ ^ 2 := by field_simp
  rw [e] at s2
  linarith

theorem sim_omega_le (hm : 1 ≤ m) (i : ℕ) : omega m i ≤ ((m : ℝ) + 1) ^ 2 * ((i + 1 : ℕ) : ℝ) ^ 2 := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold omega
  rw [← mul_pow, sq]
  push_cast
  have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ m) i0
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)

set_option maxHeartbeats 800000 in
/-- **The array is bounded.** -/
theorem simArray_bound (hm : 1 ≤ m) (hK : 0 < K) (hd : 0 < δ) (hc : 0 < c) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : ℤ → ℚ} {b a : ℕ} {N : ℕ → ℝ}, SimDelta K c δ → Profile ν b m a N K c ε → a < b →
    ∀ X : ℕ → ℝ, (∀ r, a < r → X r = 0) →
    ∑ i ∈ range (a + 1), omega m i * ∑ j ∈ range (a + 1), (∑ l ∈ range (a + 1),
      X (i + j + 2 * l) * simCoef ν b m a (simCutG δ N) (i + j + 2 * l) i l) ^ 2 ≤
        C * ∑ r ∈ range (a + 1), X r ^ 2 := by
  obtain ⟨B, hB, h1⟩ := simFirst_cost (c := c) (ε := ε) hm hK hd hc hε
  obtain ⟨D, C₁, hD, hC₁, h2⟩ := simCorr_lead (c := c) (ε := ε) hm hK hd
  obtain ⟨S, hS, -⟩ := simPsi_kernel hm
  have S0 := hS.pos
  refine ⟨((m : ℝ) + 1) ^ 2 * (4 * (B + 9 * S ^ 2 + 3 * S ^ 2 + 3 * D ^ 2 * (6 * (3 + C₁ ^ 2)))),
    by positivity, fun {ν b a N} hδ h hab X hX => ?_⟩
  set F : ℕ → ℕ → ℝ := fun d i => transferV ν b m a d m i + simCorr ν b m a (simCutG δ N d) d i 0 with hF
  set U : ℕ → ℕ → ℝ := fun n d => ∑ l ∈ range n, simPsi m n l * X (d + 2 * l) with hU
  set ρ : ℕ → ℝ := fun n => 1 / √(n : ℝ) * (1 / n) with hρ
  set Y : ℝ := ∑ r ∈ range (a + 1), X r ^ 2 with hY
  have Y0 : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  have ρ0 : ∀ n, 0 ≤ ρ n := fun n => by simp only [hρ]; positivity
  -- the entry
  have entry : ∀ i ∈ range (a + 1), ∀ j ∈ range (a + 1), ((i + 1 : ℕ) : ℝ) ^ 2 * (∑ l ∈ range (a + 1),
      X (i + j + 2 * l) * simCoef ν b m a (simCutG δ N) (i + j + 2 * l) i l) ^ 2 ≤
      4 * (((i + 1 : ℕ) : ℝ) ^ 2 * (X (i + j) ^ 2 * F (i + j) i ^ 2) +
        1 / ((i + 1 : ℕ) : ℝ) * U (i + 1) (i + j) ^ 2 +
        S ^ 2 * (1 / ((i + 1 : ℕ) : ℝ) ^ 3) * X (i + j) ^ 2 +
        3 * D ^ 2 * ∑ l ∈ range (i + 3), X (i + j + 2 * l) ^ 2 * simRest C₁ N (i + j + 2 * l) (i + 1) ^ 2) := by
    intro i hi j hj
    obtain ⟨n, hn⟩ : ∃ n, n = i + 1 := ⟨_, rfl⟩
    have n1 : 1 ≤ n := by omega
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    have ia := mem_range.1 hi
    obtain ⟨d, hd'⟩ : ∃ d, d = i + j := ⟨_, rfl⟩
    rw [← hn, ← hd']
    set Λ : ℝ := if (n : ℝ) ≤ N d / (8 * K) then 1 else 0 with hΛ
    have Λ0 : 0 ≤ Λ := by rw [hΛ]; split_ifs <;> norm_num
    have Λ1 : Λ ≤ 1 := by rw [hΛ]; split_ifs <;> norm_num
    set R : ℕ → ℝ := fun l => if l = 0 then 0 else
      X (d + 2 * l) * (simCorr ν b m a (simCutG δ N (d + 2 * l)) (d + 2 * l) i l - Λ * simLead m n l) with hR
    have split : ∑ l ∈ range (a + 1), X (d + 2 * l) * simCoef ν b m a (simCutG δ N) (d + 2 * l) i l =
        X d * F d i + Λ * (ρ n * U n d) + -(Λ * (ρ n * simPsi m n 0 * X d)) + ∑ l ∈ range (a + 1), R l := by
      have e1 : ∀ l ∈ range (a + 1), X (d + 2 * l) * simCoef ν b m a (simCutG δ N) (d + 2 * l) i l =
          (if l = 0 then X d * F d i - Λ * (ρ n * simPsi m n 0 * X d) else 0) +
            Λ * (X (d + 2 * l) * simLead m n l) + R l := by
        intro l _
        rcases Nat.eq_zero_or_pos l with rfl | hl
        · simp only [simCoef, ite_true, mul_zero, add_zero, hR, hF, simLead, hρ,
            ite_eq_left (show 0 < n by omega)]
          ring
        · have hl0 : l ≠ 0 := by omega
          simp only [simCoef, ite_eq_right hl0, hR]; ring
      have e2 : ∑ l ∈ range (a + 1), X (d + 2 * l) * simLead m n l = ρ n * U n d := by
        have : ∑ l ∈ range n, X (d + 2 * l) * simLead m n l =
            ∑ l ∈ range (a + 1), X (d + 2 * l) * simLead m n l :=
          sum_subset (range_subset_range.2 (by omega)) fun l _ hl => by
            rw [simLead, ite_eq_right (by simpa using hl), mul_zero]
        rw [← this, hU, mul_sum]
        exact sum_congr rfl fun l hl => by rw [simLead, ite_eq_left (mem_range.1 hl)]; simp only [hρ]; ring
      rw [sum_congr rfl e1, sum_add_distrib, sum_add_distrib, ← mul_sum, e2, sum_ite_eq' (range (a + 1)) 0,
        ite_eq_left (mem_range.2 (by omega))]
      ring
    have rest : ∀ l ∈ range (a + 1), |R l| ≤
        if l < i + 3 then |X (d + 2 * l)| * (D * (ρ n * simRest C₁ N (d + 2 * l) n)) else 0 := by
      intro l _
      have simRest0 : ∀ r, r ≤ a → 0 ≤ simRest C₁ N r n := by
        intro r hr
        have := h.simN_pos hK hr
        unfold simRest; split_ifs <;> positivity
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp only [hR, ite_true, abs_zero]
        rw [ite_eq_left (by omega)]
        by_cases hda : d ≤ a
        · have := simRest0 (d + 2 * 0) (by omega)
          have := ρ0 n
          positivity
        · rw [hX (d + 2 * 0) (by omega), abs_zero, zero_mul]
      · by_cases hda : d + 2 * l ≤ a
        · have := h2 hδ h hab (d + 2 * l) hda i l hl (by omega)
          rw [Nat.add_sub_cancel, ← hn] at this
          have e : Λ * simLead m n l = if (n : ℝ) ≤ N d / (8 * K) then simLead m n l else 0 := by
            rw [hΛ]; split_ifs <;> simp
          simp only [hR, ite_eq_right (show l ≠ 0 by omega)]
          rw [abs_mul, e]
          have t := mul_le_mul_of_nonneg_left this (abs_nonneg (X (d + 2 * l)))
          refine t.trans (le_of_eq ?_)
          by_cases q1 : (n : ℝ) ≤ C₁ * N (d + 2 * l) <;> by_cases q2 : l ≤ i + 2
          · rw [ite_eq_left ⟨q1, q2⟩, ite_eq_left (by omega), simRest, ite_eq_left q1]
          · rw [ite_eq_right (fun hh => q2 hh.2), ite_eq_right (by omega)]; ring
          · rw [ite_eq_right (fun hh => q1 hh.1), ite_eq_left (by omega), simRest, ite_eq_right q1]; ring
          · rw [ite_eq_right (fun hh => q2 hh.2), ite_eq_right (by omega)]; ring
        · simp only [hR, hX (d + 2 * l) (by omega)]; simp
    have hR2 : (∑ l ∈ range (a + 1), R l) ^ 2 ≤ 3 * (n : ℝ) * (D ^ 2 * ρ n ^ 2) *
        ∑ l ∈ range (i + 3), X (d + 2 * l) ^ 2 * simRest C₁ N (d + 2 * l) n ^ 2 := by
      have a1 : |∑ l ∈ range (a + 1), R l| ≤
          |∑ l ∈ range (i + 3), |X (d + 2 * l)| * (D * (ρ n * simRest C₁ N (d + 2 * l) n))| := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum rest).trans ?_)
        rw [← sum_filter]
        have e3 : ∑ l ∈ range (i + 3), |X (d + 2 * l)| * (D * (ρ n * simRest C₁ N (d + 2 * l) n)) =
            ∑ l ∈ (range (a + 1)).filter (fun l => l < i + 3),
              |X (d + 2 * l)| * (D * (ρ n * simRest C₁ N (d + 2 * l) n)) := by
          symm
          refine sum_subset (fun l hl => mem_range.2 (mem_filter.1 hl).2) fun l hl hl2 => ?_
          have : a < d + 2 * l := by
            by_contra hh
            exact hl2 (mem_filter.2 ⟨mem_range.2 (by omega), mem_range.1 hl⟩)
          rw [hX _ this, abs_zero, zero_mul]
        rw [← e3]; exact le_abs_self _
      have a2 := sq_le_sq.2 a1
      refine a2.trans ((sq_sum_le_card_mul_sum_sq).trans ?_)
      rw [card_range, mul_assoc]
      have c3 : ((i + 3 : ℕ) : ℝ) ≤ 3 * n := by exact_mod_cast (by omega : i + 3 ≤ 3 * n)
      have e4 : ∑ l ∈ range (i + 3), (|X (d + 2 * l)| * (D * (ρ n * simRest C₁ N (d + 2 * l) n))) ^ 2 =
          D ^ 2 * ρ n ^ 2 * ∑ l ∈ range (i + 3), X (d + 2 * l) ^ 2 * simRest C₁ N (d + 2 * l) n ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ => by rw [mul_pow, sq_abs]; ring
      rw [e4]
      refine mul_le_mul_of_nonneg_right c3 ?_
      have := sum_nonneg (s := range (i + 3)) fun l _ =>
        mul_nonneg (sq_nonneg (X (d + 2 * l))) (sq_nonneg (simRest C₁ N (d + 2 * l) n))
      positivity
    have hρ2 : (n : ℝ) ^ 2 * ρ n ^ 2 = 1 / n := sim_rho_sq n1
    have hψ : simPsi m n 0 ^ 2 ≤ (S / n) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hS.size n n1 0 (by omega)) 2
    have L2 : Λ ^ 2 ≤ 1 := pow_le_one₀ Λ0 Λ1
    rw [split]
    refine (mul_le_mul_of_nonneg_left (sim_four _ _ _ _) (by positivity)).trans ?_
    set Q := ∑ l ∈ range (i + 3), X (d + 2 * l) ^ 2 * simRest C₁ N (d + 2 * l) n ^ 2
    have b2 : (n : ℝ) ^ 2 * (Λ * (ρ n * U n d)) ^ 2 ≤ 1 / n * U n d ^ 2 := by
      calc _ = Λ ^ 2 * ((n : ℝ) ^ 2 * ρ n ^ 2 * U n d ^ 2) := by ring
        _ ≤ 1 * ((n : ℝ) ^ 2 * ρ n ^ 2 * U n d ^ 2) := mul_le_mul_of_nonneg_right L2 (by positivity)
        _ = _ := by rw [hρ2, one_mul]
    have b3 : (n : ℝ) ^ 2 * (-(Λ * (ρ n * simPsi m n 0 * X d))) ^ 2 ≤ S ^ 2 * (1 / (n : ℝ) ^ 3) * X d ^ 2 := by
      calc _ = Λ ^ 2 * ((n : ℝ) ^ 2 * ρ n ^ 2 * simPsi m n 0 ^ 2 * X d ^ 2) := by ring
        _ ≤ 1 * ((n : ℝ) ^ 2 * ρ n ^ 2 * (S / n) ^ 2 * X d ^ 2) := by gcongr
        _ = _ := by rw [hρ2]; field_simp
    have b4 : (n : ℝ) ^ 2 * (∑ l ∈ range (a + 1), R l) ^ 2 ≤ 3 * D ^ 2 * Q := by
      calc _ ≤ (n : ℝ) ^ 2 * (3 * (n : ℝ) * (D ^ 2 * ρ n ^ 2) * Q) :=
            mul_le_mul_of_nonneg_left hR2 (by positivity)
        _ = 3 * (n : ℝ) * ((n : ℝ) ^ 2 * ρ n ^ 2) * D ^ 2 * Q := by ring
        _ = _ := by rw [hρ2]; field_simp
    have b1 : (n : ℝ) ^ 2 * (X d * F d i) ^ 2 = (n : ℝ) ^ 2 * (X d ^ 2 * F d i ^ 2) := by ring
    linarith
  -- the four sums
  have t1 : ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1),
      ((i + 1 : ℕ) : ℝ) ^ 2 * (X (i + j) ^ 2 * F (i + j) i ^ 2) ≤ B * Y := by
    have s1 : ∀ i ∈ range (a + 1), ∑ j ∈ range (a + 1),
        ((i + 1 : ℕ) : ℝ) ^ 2 * (X (i + j) ^ 2 * F (i + j) i ^ 2) ≤
        ∑ d ∈ range (a + 1), if i ≤ d then ((i + 1 : ℕ) : ℝ) ^ 2 * (X d ^ 2 * F d i ^ 2) else 0 := by
      intro i _
      refine le_trans (le_of_eq ?_) (sim_tail (a := a)
        (g := fun d => if i ≤ d then ((i + 1 : ℕ) : ℝ) ^ 2 * (X d ^ 2 * F d i ^ 2) else 0) ?_ ?_ i)
      · exact sum_congr rfl fun j _ => by rw [ite_eq_left (Nat.le_add_right i j)]
      · intro d; split_ifs <;> positivity
      · intro d hd'; simp only [hX d hd']; split_ifs <;> simp
    refine (sum_le_sum s1).trans ?_
    rw [sum_comm, hY, mul_sum]
    refine sum_le_sum fun d hd' => ?_
    have da : d ≤ a := by have := mem_range.1 hd'; omega
    have e : ∑ i ∈ range (a + 1), (if i ≤ d then ((i + 1 : ℕ) : ℝ) ^ 2 * (X d ^ 2 * F d i ^ 2) else 0) =
        X d ^ 2 * ∑ i ∈ range (d + 1), ((i + 1 : ℕ) : ℝ) ^ 2 * F d i ^ 2 := by
      rw [← sum_filter, mul_sum]
      refine sum_congr ?_ fun i _ => by ring
      ext i; simp only [mem_filter, mem_range]; omega
    rw [e, mul_comm B]
    exact mul_le_mul_of_nonneg_left (h1 hδ h hab d da) (sq_nonneg _)
  have t2 : ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1), 1 / ((i + 1 : ℕ) : ℝ) * U (i + 1) (i + j) ^ 2 ≤
      9 * S ^ 2 * Y := by
    refine le_trans ?_ (sim_square_nat hS a X hX)
    rw [← sim_shift fun n => 1 / (n : ℝ) * ∑ d ∈ range (a + 1), U n d ^ 2]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine sim_tail (a := a) (g := fun d => U (i + 1) d ^ 2) (fun d => sq_nonneg _) (fun d hd' => ?_) i
    have : U (i + 1) d = 0 := sum_eq_zero fun l _ => by rw [hX _ (by omega), mul_zero]
    simp only [this]; ring
  have t3 : ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1), S ^ 2 * (1 / ((i + 1 : ℕ) : ℝ) ^ 3) * X (i + j) ^ 2 ≤
      3 * S ^ 2 * Y := by
    have s1 : ∀ i ∈ range (a + 1), ∑ j ∈ range (a + 1), S ^ 2 * (1 / ((i + 1 : ℕ) : ℝ) ^ 3) * X (i + j) ^ 2 ≤
        1 / ((i + 1 : ℕ) : ℝ) ^ 3 * (S ^ 2 * Y) := by
      intro i _
      rw [← mul_sum]
      have := sim_tail (a := a) (g := fun d => X d ^ 2) (fun d => sq_nonneg _)
        (fun d hd' => by simp only [hX d hd']; ring) i
      calc _ ≤ S ^ 2 * (1 / ((i + 1 : ℕ) : ℝ) ^ 3) * Y := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    refine (sum_le_sum s1).trans ?_
    rw [← sum_mul, sim_shift fun n => 1 / (n : ℝ) ^ 3]
    have := mul_le_mul_of_nonneg_right (sim_sum_cube (a + 1)) (by positivity : 0 ≤ S ^ 2 * Y)
    linarith
  have t4 : ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1), 3 * D ^ 2 *
      ∑ l ∈ range (i + 3), X (i + j + 2 * l) ^ 2 * simRest C₁ N (i + j + 2 * l) (i + 1) ^ 2 ≤
      3 * D ^ 2 * (6 * (3 + C₁ ^ 2)) * Y := by
    simp only [← mul_sum]
    rw [mul_assoc (3 * D ^ 2) (6 * (3 + C₁ ^ 2)) Y]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have s1 : ∀ i ∈ range (a + 1), ∑ j ∈ range (a + 1),
        ∑ l ∈ range (i + 3), X (i + j + 2 * l) ^ 2 * simRest C₁ N (i + j + 2 * l) (i + 1) ^ 2 ≤
        ∑ r ∈ range (a + 1), X r ^ 2 * ((((i + 1 : ℕ) : ℝ) + 2) * simRest C₁ N r (i + 1) ^ 2) := by
      intro i _
      rw [sum_comm]
      refine (sum_le_card_nsmul _ _ (∑ r ∈ range (a + 1), X r ^ 2 * simRest C₁ N r (i + 1) ^ 2)
        fun l _ => ?_).trans (le_of_eq ?_)
      · refine le_trans (le_of_eq ?_) (sim_tail (a := a) (g := fun r => X r ^ 2 * simRest C₁ N r (i + 1) ^ 2)
          (fun d => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun d hd' => by simp only [hX d hd']; ring) (i + 2 * l))
        exact sum_congr rfl fun j _ => by simp only [show i + j + 2 * l = i + 2 * l + j by ring]
      · rw [card_range, nsmul_eq_mul, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        push_cast; ring
    refine (sum_le_sum s1).trans ?_
    rw [sum_comm, hY, mul_sum]
    refine sum_le_sum fun r hr => ?_
    have ra : r ≤ a := by have := mem_range.1 hr; omega
    rw [← mul_sum, mul_comm (6 * (3 + C₁ ^ 2))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [sim_shift fun n => ((n : ℝ) + 2) * simRest C₁ N r n ^ 2]
    exact simRest_sum hC₁ (h.simN_pos hK ra) (a + 1)
  have total : ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1), ((i + 1 : ℕ) : ℝ) ^ 2 * (∑ l ∈ range (a + 1),
      X (i + j + 2 * l) * simCoef ν b m a (simCutG δ N) (i + j + 2 * l) i l) ^ 2 ≤
      4 * (B * Y + 9 * S ^ 2 * Y + 3 * S ^ 2 * Y + 3 * D ^ 2 * (6 * (3 + C₁ ^ 2)) * Y) := by
    refine (sum_le_sum fun i hi => sum_le_sum fun j hj => entry i hi j hj).trans ?_
    simp only [← mul_sum, sum_add_distrib] at t1 t2 t3 t4 ⊢
    linarith
  have last : ∑ i ∈ range (a + 1), omega m i * ∑ j ∈ range (a + 1), (∑ l ∈ range (a + 1),
      X (i + j + 2 * l) * simCoef ν b m a (simCutG δ N) (i + j + 2 * l) i l) ^ 2 ≤
      ((m : ℝ) + 1) ^ 2 * ∑ i ∈ range (a + 1), ∑ j ∈ range (a + 1), ((i + 1 : ℕ) : ℝ) ^ 2 *
        (∑ l ∈ range (a + 1),
          X (i + j + 2 * l) * simCoef ν b m a (simCutG δ N) (i + j + 2 * l) i l) ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (sim_omega_le hm i) (sum_nonneg fun _ _ => sq_nonneg _)
  refine last.trans ((mul_le_mul_of_nonneg_left total (by positivity)).trans (le_of_eq ?_))
  ring

end

end LowerDegrees
