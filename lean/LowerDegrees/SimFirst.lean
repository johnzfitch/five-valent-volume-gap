/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4: the bounded cost of the corrected first
layer, and the leading part of the other layers with the cutoff in the output degree.
-/
import LowerDegrees.SimZero

namespace LowerDegrees

open Finset Polynomial SharpSlope ThreeSpin

theorem sim_shift (f : ℕ → ℝ) (M : ℕ) : ∑ i ∈ range M, f (i + 1) = ∑ n ∈ Icc 1 M, f n := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]

theorem sim_rho_sq {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 * (1 / √(n : ℝ) * (1 / n)) ^ 2 = 1 / n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt n0.le]
  field_simp

section
variable {ν : ℤ → ℚ} {b m a : ℕ} {N : ℕ → ℝ} {K c ε δ : ℝ}

/-- An entry of the correction occurs only for `n ≤ (δ + K) N`. -/
theorem simCorr_range (hδ : SimDelta K c δ) (h : Profile ν b m a N K c ε) {r i l : ℕ} (hr : r ≤ a)
    (h0 : simCorr ν b m a (simCutG δ N r) r i l ≠ 0) : ((i + 1 : ℕ) : ℝ) ≤ (δ + K) * N r := by
  have g0 : 0 ≤ simCutG δ N r := by unfold simCutG; positivity
  have := simCutG_lt hδ h hr (fun hh => h0 (simCorr_cut g0 r i l hh))
  push_cast; linarith [h.one_le r hr]

theorem simCutG_mul (hδ : SimDelta K c δ) (h : Profile ν b m a N K c ε) {r n : ℕ} (hr : r ≤ a) {A : ℝ}
    (hn : (n : ℝ) ≤ A * N r) : simCutG δ N r * (n : ℝ) ^ 2 ≤ A / δ ^ 2 * (n / N r) := by
  have Np := h.simN_pos hδ.K0 hr
  have hd := hδ.pos
  have e : simCutG δ N r * (n : ℝ) ^ 2 = 1 / δ ^ 2 * (n / N r) * (n / N r) := by
    unfold simCutG; field_simp
  have h1 : (n : ℝ) / N r ≤ A := (div_le_iff₀ Np).2 hn
  rw [e]
  calc _ ≤ 1 / δ ^ 2 * (n / N r) * A := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **(4.7)**: the corrected first layer has bounded cost. -/
theorem simFirst_cost (hm : 1 ≤ m) (hK : 0 < K) (hd : 0 < δ) (hc : 0 < c) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ν : ℤ → ℚ} {b a : ℕ} {N : ℕ → ℝ}, SimDelta K c δ → Profile ν b m a N K c ε → a < b → ∀ r ≤ a,
    ∑ i ∈ range (r + 1), ((i + 1 : ℕ) : ℝ) ^ 2 *
      (transferV ν b m a r m i + simCorr ν b m a (simCutG δ N r) r i 0) ^ 2 ≤ C := by
  obtain ⟨C₀, hC₀, h0⟩ := simCorr_zero (c := c) (ε := ε) hm hK hd
  have γ0 : 0 ≤ simGamma m := by unfold simGamma; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = K + C₀ * (1 + c / δ ^ 2) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (δ + K) / δ ^ 2 * (δ + K) := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃, C₃ = K + (simGamma m + C₀ * (1 + G)) * (δ + K) ^ ε := ⟨_, rfl⟩
  have c10 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have G0 : 0 ≤ G := by rw [hG]; positivity
  have c30 : 0 ≤ C₃ := by rw [hC₃]; positivity
  refine ⟨2 * C₁ ^ 2 * (c ^ 2 + 3) + C₃ ^ 2 * ((1 + 1 / (2 * ε)) * c ^ (-(2 * ε))), by positivity,
    fun {ν b a N} hδ h hab r hr => ?_⟩
  have Np := h.simN_pos hK hr
  set x : ℕ → ℝ := fun n => transferV ν b m a r m (n - 1) + simCorr ν b m a (simCutG δ N r) r (n - 1) 0
  have e : ∑ i ∈ range (r + 1), ((i + 1 : ℕ) : ℝ) ^ 2 *
      (transferV ν b m a r m i + simCorr ν b m a (simCutG δ N r) r i 0) ^ 2 =
      ∑ n ∈ Icc 1 (r + 1), (n : ℝ) ^ 2 * x n ^ 2 := by
    rw [← sim_shift fun n => (n : ℝ) ^ 2 * x n ^ 2]
    exact sum_congr rfl fun i _ => by simp only [x, Nat.add_sub_cancel]
  rw [e]
  have term : ∀ n ∈ Icc 1 (r + 1), (n : ℝ) ^ 2 * x n ^ 2 ≤
      2 * C₁ ^ 2 / N r ^ 2 * (if (n : ℝ) ≤ c * N r then (n : ℝ) else 0) + 2 * C₁ ^ 2 * (1 / (n : ℝ) ^ 3) +
        C₃ ^ 2 * N r ^ (2 * ε) * (if (n : ℝ) ≤ c * N r then 0 else (n : ℝ) ^ (-1 - 2 * ε)) := by
    intro n hn
    obtain ⟨n1, nr⟩ := mem_Icc.1 hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast n1
    have en : n - 1 + 1 = n := by omega
    have enR : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast en
    have a0 := h0 hδ h hab r hr (n - 1) (by omega)
    have rg := simCorr_range (i := n - 1) (l := 0) hδ h hr
    rw [en] at a0 rg
    have anear := h.near r hr (n - 1) (by omega)
    have afar := h.far r hr (n - 1) (by omega)
    rw [enR, sim_rpow_half n1] at anear afar
    have hρ := sim_rho_sq n1
    obtain ⟨ρ, hρ'⟩ : ∃ ρ, ρ = 1 / √(n : ℝ) * (1 / (n : ℝ)) := ⟨_, rfl⟩
    have ρ0 : 0 < ρ := by rw [hρ']; positivity
    have e2 : 1 / √(n : ℝ) * ((1 / (n : ℝ)) ^ 2 + simCutG δ N r * n) =
        ρ * (1 / n + simCutG δ N r * (n : ℝ) ^ 2) := by rw [hρ']; field_simp
    rw [e2] at a0
    rw [← hρ'] at anear afar a0 hρ
    change (n : ℝ) ≤ c * N r → |transferV ν b m a r m (n - 1) - simGamma m * ρ| ≤
      K * ρ * (n / N r + 1 / n) at anear
    have v0 : 0 < 1 / (n : ℝ) := by positivity
    have v1 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one n0]; exact_mod_cast n1
    have nN : 0 < (n : ℝ) / N r := by positivity
    have sq_le : ∀ A : ℝ, 0 ≤ A → |x n| ≤ ρ * A → (n : ℝ) ^ 2 * x n ^ 2 ≤ 1 / n * A ^ 2 := by
      intro A hA hx
      have := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at this
      calc (n : ℝ) ^ 2 * x n ^ 2 ≤ (n : ℝ) ^ 2 * (ρ * A) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = (n : ℝ) ^ 2 * ρ ^ 2 * A ^ 2 := by ring
        _ = _ := by rw [hρ]
    by_cases hcn : (n : ℝ) ≤ c * N r
    · rw [ite_eq_left hcn, ite_eq_left hcn, mul_zero, add_zero]
      have b1 := anear hcn
      have b2 := simCutG_mul hδ h hr hcn
      have hx : |x n| ≤ ρ * (C₁ * (n / N r + 1 / n)) := by
        have e3 : x n = (transferV ν b m a r m (n - 1) - simGamma m * ρ) +
            (simCorr ν b m a (simCutG δ N r) r (n - 1) 0 - ρ * -simGamma m) := by simp only [x]; ring
        rw [e3]
        refine (abs_add_le _ _).trans ((add_le_add b1 a0).trans ?_)
        have b3 : C₀ * (ρ * (1 / n + simCutG δ N r * (n : ℝ) ^ 2)) ≤
            C₀ * (ρ * (1 / n + c / δ ^ 2 * (n / N r))) := by gcongr
        have b4 : 0 ≤ C₀ * ρ * (n / N r) + C₀ * ρ * (c / δ ^ 2) * (1 / n) := by positivity
        calc _ ≤ K * ρ * (n / N r + 1 / n) + C₀ * (ρ * (1 / n + c / δ ^ 2 * (n / N r))) := by gcongr
          _ ≤ _ := by rw [hC₁]; linarith
      refine (sq_le _ (by positivity) hx).trans ?_
      have b5 : (C₁ * (n / N r + 1 / n)) ^ 2 ≤ 2 * C₁ ^ 2 * ((n / N r) ^ 2 + (1 / (n : ℝ)) ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg C₁) (sq_nonneg ((n : ℝ) / N r - 1 / n))]
      refine (mul_le_mul_of_nonneg_left b5 v0.le).trans (le_of_eq ?_)
      field_simp
    · rw [ite_eq_right hcn, ite_eq_right hcn, mul_zero, zero_add]
      have pw : 0 < ((n : ℝ) / N r) ^ (-ε) := Real.rpow_pos_of_pos nN _
      have c1 : |transferV ν b m a r m (n - 1)| ≤ ρ * (K * ((n : ℝ) / N r) ^ (-ε)) := by
        refine afar.trans ?_
        have : (1 + (n : ℝ) / N r) ^ (-ε) ≤ ((n : ℝ) / N r) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos nN (by linarith) (by linarith)
        calc _ ≤ K * ρ * ((n : ℝ) / N r) ^ (-ε) := mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      have c2 : |simCorr ν b m a (simCutG δ N r) r (n - 1) 0| ≤
          ρ * ((simGamma m + C₀ * (1 + G)) * (δ + K) ^ ε * ((n : ℝ) / N r) ^ (-ε)) := by
        by_cases hz : simCorr ν b m a (simCutG δ N r) r (n - 1) 0 = 0
        · rw [hz, abs_zero]; positivity
        · have d1 := rg hz
          have d2 := simCutG_mul hδ h hr d1
          have d3 : (n : ℝ) / N r ≤ δ + K := (div_le_iff₀ Np).2 d1
          have d4 : simCutG δ N r * (n : ℝ) ^ 2 ≤ G := by
            rw [hG]; exact d2.trans (mul_le_mul_of_nonneg_left d3 (by positivity))
          have d5 : 1 ≤ (δ + K) ^ ε * ((n : ℝ) / N r) ^ (-ε) := by
            rw [Real.rpow_neg nN.le, ← div_eq_mul_inv, one_le_div (by positivity)]
            exact Real.rpow_le_rpow nN.le d3 hε.le
          have d6 := abs_add_le (simCorr ν b m a (simCutG δ N r) r (n - 1) 0 - ρ * -simGamma m)
            (ρ * -simGamma m)
          rw [sub_add_cancel, mul_neg, abs_neg, abs_of_nonneg (by positivity : 0 ≤ ρ * simGamma m),
            ← mul_neg] at d6
          have d7 : |simCorr ν b m a (simCutG δ N r) r (n - 1) 0| ≤ ρ * (simGamma m + C₀ * (1 + G)) := by
            have : C₀ * (ρ * (1 / n + simCutG δ N r * (n : ℝ) ^ 2)) ≤ C₀ * (ρ * (1 + G)) := by gcongr
            linarith
          refine d7.trans (mul_le_mul_of_nonneg_left ?_ ρ0.le)
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity) d5
      have hx : |x n| ≤ ρ * (C₃ * ((n : ℝ) / N r) ^ (-ε)) := by
        refine (abs_add_le _ _).trans ((add_le_add c1 c2).trans (le_of_eq ?_))
        rw [hC₃]; ring
      refine (sq_le _ (by positivity) hx).trans ?_
      have e4 : 1 / (n : ℝ) * (C₃ * ((n : ℝ) / N r) ^ (-ε)) ^ 2 =
          C₃ ^ 2 * N r ^ (2 * ε) * (n : ℝ) ^ (-1 - 2 * ε) := by
        rw [mul_pow, ← Real.rpow_natCast (((n : ℝ) / N r) ^ (-ε)), ← Real.rpow_mul nN.le,
          Real.div_rpow n0.le Np.le, show (-1 - 2 * ε : ℝ) = -(2 * ε) + -1 by ring, Real.rpow_add n0,
          Real.rpow_neg_one, show -ε * ((2 : ℕ) : ℝ) = -(2 * ε) by push_cast; ring, Real.rpow_neg Np.le]
        field_simp
      rw [e4]
      have : 0 ≤ 2 * C₁ ^ 2 * (1 / (n : ℝ) ^ 3) := by positivity
      linarith
  refine (sum_le_sum term).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  have s1 := mul_le_mul_of_nonneg_left (sim_sum_low (r + 1) (mul_pos hc Np).le)
    (by positivity : 0 ≤ 2 * C₁ ^ 2 / N r ^ 2)
  have s2 := mul_le_mul_of_nonneg_left (sim_sum_cube (r + 1)) (by positivity : 0 ≤ 2 * C₁ ^ 2)
  have s3 := mul_le_mul_of_nonneg_left (sim_sum_high (by positivity : 0 < 2 * ε) (mul_pos hc Np) (r + 1))
    (by positivity : 0 ≤ C₃ ^ 2 * N r ^ (2 * ε))
  have f1 : 2 * C₁ ^ 2 / N r ^ 2 * (c * N r) ^ 2 = 2 * C₁ ^ 2 * c ^ 2 := by field_simp
  have f3 : C₃ ^ 2 * N r ^ (2 * ε) * ((1 + 1 / (2 * ε)) * (c * N r) ^ (-(2 * ε))) =
      C₃ ^ 2 * ((1 + 1 / (2 * ε)) * c ^ (-(2 * ε))) := by
    rw [Real.mul_rpow hc.le Np.le, Real.rpow_neg Np.le]
    have := (Real.rpow_pos_of_pos Np (2 * ε)).ne'
    field_simp
  rw [f1] at s1
  rw [f3] at s3
  linarith

/-- The layers `l ≥ 1`: the leading part with the cutoff in the output degree `d = r - 2l`, and the rest. -/
theorem simCorr_lead (hm : 1 ≤ m) (hK : 0 < K) (hd : 0 < δ) : ∃ C C₁ : ℝ, 0 ≤ C ∧ 0 ≤ C₁ ∧
    ∀ {ν : ℤ → ℚ} {b a : ℕ} {N : ℕ → ℝ}, SimDelta K c δ → Profile ν b m a N K c ε → a < b →
    ∀ r ≤ a, ∀ i l : ℕ, 1 ≤ l → i + 2 * l ≤ r →
    |simCorr ν b m a (simCutG δ N r) r i l -
      (if ((i + 1 : ℕ) : ℝ) ≤ N (r - 2 * l) / (8 * K) then simLead m (i + 1) l else 0)| ≤
      C * (if ((i + 1 : ℕ) : ℝ) ≤ C₁ * N r ∧ l ≤ i + 2 then 1 / √((i + 1 : ℕ) : ℝ) * (1 / (i + 1 : ℕ)) *
        (1 / ((i + 1 : ℕ) : ℝ) * (1 / ((i + 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) / N r)) else 0) := by
  obtain ⟨C₀, hC₀, h0⟩ := simCorr_pos (c := c) (ε := ε) hm hK hd
  obtain ⟨S, hS, -⟩ := simPsi_kernel hm
  have S0 := hS.pos
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = δ + K + 1 / (4 * K) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = C₁ / δ ^ 2 := ⟨_, rfl⟩
  have k4 : 0 < 1 / (4 * K) := by positivity
  have c10 : 0 < C₁ := by rw [hC₁]; positivity
  have D0 : 0 ≤ D := by rw [hD]; positivity
  refine ⟨C₀ * (1 + D) + S * (12 * K), C₁, by positivity, c10.le,
    fun {ν b a N} hδ h hab r hr i l hl hir => ?_⟩
  have Np := h.simN_pos hK hr
  have a0 := h0 hδ h hab r hr i l hl hir
  have rg := simCorr_range (i := i) (l := l) hδ h hr
  have lip := abs_le.1 (h.lipschitz (r - 2 * l) (by omega) r hr)
  have zl : i + 2 < l → simCorr ν b m a (simCutG δ N r) r i l = 0 := by
    intro hln
    rw [simCorr, simA_ge m _ (by omega : i ≤ l), simA_ge m _ (by omega : i + 1 ≤ l),
      simA_ge m _ (by omega : i + 2 ≤ l - 1), simA_ge m _ (by omega : i + 1 ≤ l - 1)]
    simp
  obtain ⟨n, hn⟩ : ∃ n, n = i + 1 := ⟨_, rfl⟩
  have n1 : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  rw [← hn] at a0 rg ⊢
  rcases lt_or_ge (i + 2) l with hln | hln
  · rw [zl hln, simLead, ite_eq_right (by omega : ¬ l < n), ite_self, sub_zero, abs_zero,
      ite_eq_right (by omega), mul_zero]
  have hrl : |((r - 2 * l : ℕ) : ℝ) - r| = 2 * l := by
    rw [Nat.cast_sub (by omega), sub_sub_cancel_left, abs_neg, Nat.abs_cast]; push_cast; ring
  rw [hrl] at lip
  have ln : (l : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : l ≤ 2 * n)
  have lip2 : K * (2 * (l : ℝ)) ≤ 4 * K * n := by nlinarith
  have hS1 : |simLead m n l| ≤ 1 / √(n : ℝ) * (1 / n) * (1 / n * S) := by
    unfold simLead
    split_ifs with hh
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / √(n : ℝ) * (1 / n))]
      refine mul_le_mul_of_nonneg_left ((hS.size n n1 l hh).trans (le_of_eq (by ring))) (by positivity)
    · rw [abs_zero]; positivity
  have e2 : 1 / √(n : ℝ) * ((1 / (n : ℝ)) ^ 3 + simCutG δ N r) =
      1 / √(n : ℝ) * (1 / n) * (1 / n * (1 / n + simCutG δ N r * (n : ℝ) ^ 2)) := by field_simp
  rw [e2] at a0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 / √(n : ℝ) * (1 / (n : ℝ)) := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  rw [← hρ] at a0 hS1 ⊢
  have v0 : 0 < 1 / (n : ℝ) := by positivity
  have nN : 0 < (n : ℝ) / N r := by positivity
  have good : (n : ℝ) ≤ C₁ * N r → C₀ * (ρ * (1 / n * (1 / n + simCutG δ N r * (n : ℝ) ^ 2))) ≤
      C₀ * (1 + D) * (ρ * (1 / n * (1 / n + n / N r))) := by
    intro hh
    have b1 := simCutG_mul hδ h hr hh
    rw [← hD] at b1
    have b2 : 0 ≤ C₀ * (ρ * (1 / n * (D * (1 / n) + n / N r))) := by positivity
    calc _ ≤ C₀ * (ρ * (1 / n * (1 / n + D * (n / N r)))) := by gcongr
      _ ≤ _ := by linarith
  have bd : 0 ≤ ρ * (1 / n * (1 / n + n / N r)) := by positivity
  by_cases hnd : (n : ℝ) ≤ N (r - 2 * l) / (8 * K)
  · rw [ite_eq_left hnd]
    rw [le_div_iff₀ (by positivity)] at hnd
    have hh : (n : ℝ) ≤ 1 / (4 * K) * N r := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith [lip.2]
    have hh2 : (n : ℝ) ≤ C₁ * N r := hh.trans (mul_le_mul_of_nonneg_right (by rw [hC₁]; linarith) Np.le)
    rw [ite_eq_left ⟨hh2, by omega⟩]
    refine a0.trans ((good hh2).trans (mul_le_mul_of_nonneg_right ?_ bd))
    have : 0 ≤ S * (12 * K) := by positivity
    linarith
  · rw [ite_eq_right hnd, sub_zero]
    by_cases hz : simCorr ν b m a (simCutG δ N r) r i l = 0
    · rw [hz, abs_zero]
      split_ifs <;> positivity
    · have hh2 : (n : ℝ) ≤ C₁ * N r :=
        (rg hz).trans (mul_le_mul_of_nonneg_right (by rw [hC₁]; linarith) Np.le)
      rw [ite_eq_left ⟨hh2, by omega⟩]
      rw [not_le, div_lt_iff₀ (by positivity)] at hnd
      have h12 : 1 ≤ 12 * K * (n / N r) := by
        rw [mul_div_assoc', one_le_div Np]; linarith [lip.1]
      have t1 := abs_add_le (simCorr ν b m a (simCutG δ N r) r i l - simLead m n l) (simLead m n l)
      rw [sub_add_cancel] at t1
      have t2 : ρ * (1 / n * S) ≤ S * (12 * K) * (ρ * (1 / n * (1 / n + n / N r))) := by
        calc ρ * (1 / n * S) = ρ * (1 / n) * S * 1 := by ring
          _ ≤ ρ * (1 / n) * S * (12 * K * (n / N r)) := mul_le_mul_of_nonneg_left h12 (by positivity)
          _ ≤ ρ * (1 / n) * S * (12 * K * (1 / n + n / N r)) := by gcongr; linarith
          _ = _ := by ring
      have := good hh2
      linarith

end

end LowerDegrees
