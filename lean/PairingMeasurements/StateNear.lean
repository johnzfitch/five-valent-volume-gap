/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: from a bound of the coordinates to a bound in the bands (`band_coef`).
-/
import PairingMeasurements.StateCoefB
import PairingMeasurements.StateSum
import PairingMeasurements.StateFrame

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity PairingMeasurements.State Form SectorRow Radial

variable {a : Fin 5 → ℕ} {y : ℕ} {D : Dat} {e : ℕ → SpinIndex a → ℂ} {Y : Op a}

/-- **Bands.** -/
theorem band_coef (al C₀ : ℝ) (hal : 0 ≤ al) (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin 5 → ℕ) (y : ℕ) (D : Dat) (e : ℕ → SpinIndex a → ℂ) (Y : Op a) (I K : Fin 5), Frame a y (pairCas a I K) Y D e → D.al = al →
    ∀ X δ N : ℝ, 0 ≤ X → 0 ≤ δ → Real.exp X ≤ C₀ * N → 0 < N → ∀ (z : ℕ → ℂ) (ρ : ℕ → ℝ), (∀ i < D.n, ‖z i‖ ≤ δ * er N i + ρ i) → (∀ i < D.n, 0 ≤ ρ i) →
      ∑ i ∈ range D.n, ρ i ^ 2 ≤ (δ * Real.exp (-X * (1 / 16))) ^ 2 → ∀ k : ℕ, (k : ℝ) ≤ X + 4 → ‖op a I K (hat k) (SectorRow.vec D e z)‖ ≤ C * δ * ep (1 / 4) X k := by
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = Real.exp 1 * ((1 + al) * Real.exp 1) ^ 2 + Real.exp 1 * C₀ * Real.exp 2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨√(8 * Q * Real.exp 2) + 2, by positivity, fun a y D e Y I K h hD X δ N hX hδ hN hN0 z ρ hz hρ hs k hk => ?_⟩
  have hv : op a I K (hat k) (SectorRow.vec D e z) = SectorRow.vec D e fun i => (hat k (D.ell i) : ℂ) * z i := by
    rw [← opc_real]; exact opA_vec h _ z
  have hsqN : 0 < √N := Real.sqrt_pos.2 hN0
  -- one label
  have hone : ∀ i ∈ range D.n, ‖(hat k (D.ell i) : ℂ) * z i‖ ^ 2 ≤ 2 * (δ ^ 2 * (if (i : ℝ) < Real.exp (k + 1) then 2 * (((1 + al) * Real.exp 1) ^ 2 * Real.exp (-(2 * (k : ℝ))) + 1 / N) else 0)) + 2 * ρ i ^ 2 := fun i hi => by
    have hi' := mem_range.1 hi
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hat_nonneg _ _)]
    by_cases h0 : hat k (D.ell i) = 0
    · rw [h0, zero_mul]
      have hh : 0 ≤ (if (i : ℝ) < Real.exp (k + 1) then 2 * (((1 + al) * Real.exp 1) ^ 2 * Real.exp (-(2 * (k : ℝ))) + 1 / N) else 0) := by split_ifs <;> positivity
      have h1 := sq_nonneg (ρ i)
      rw [zero_pow two_ne_zero]
      exact add_nonneg (mul_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hh)) (by linarith)
    · have h1 := abs_lt.1 (hat_supp h0)
      have he : D.ell i = al + i := by unfold Dat.ell; rw [hD]
      have hp : (0 : ℝ) < 1 + D.ell i := by rw [he]; positivity
      have h2 : 1 + D.ell i < Real.exp (k + 1) := (Real.log_lt_iff_lt_exp hp).1 (by linarith)
      have h3 : Real.exp (k - 1) < 1 + D.ell i := (Real.lt_log_iff_exp_lt hp).1 (by linarith)
      rw [he] at h2 h3
      rw [ite_eq_left (by linarith)]
      have h4 : 1 / (1 + (i : ℝ)) ≤ (1 + al) * Real.exp 1 * Real.exp (-(k : ℝ)) := by
        rw [div_le_iff₀ (by positivity)]
        have h5 : Real.exp (k - 1) ≤ (1 + al) * (1 + i) := by nlinarith
        have h6 : Real.exp 1 * Real.exp (-(k : ℝ)) * Real.exp (k - 1) = 1 := by rw [← Real.exp_add, ← Real.exp_add, show 1 + -(k : ℝ) + (k - 1) = 0 by ring, Real.exp_zero]
        calc (1 : ℝ) = Real.exp 1 * Real.exp (-(k : ℝ)) * Real.exp (k - 1) := h6.symm
          _ ≤ Real.exp 1 * Real.exp (-(k : ℝ)) * ((1 + al) * (1 + i)) := by gcongr
          _ = _ := by ring
      have h7 : er N i ^ 2 ≤ 2 * (((1 + al) * Real.exp 1) ^ 2 * Real.exp (-(2 * (k : ℝ))) + 1 / N) := by
        have e1 : (1 / √N) ^ 2 = 1 / N := by rw [div_pow, one_pow, Real.sq_sqrt hN0.le]
        have e2 : ((1 + al) * Real.exp 1 * Real.exp (-(k : ℝ))) ^ 2 = ((1 + al) * Real.exp 1) ^ 2 * Real.exp (-(2 * (k : ℝ))) := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
        have e3 : (1 / (1 + (i : ℝ))) ^ 2 ≤ ((1 + al) * Real.exp 1 * Real.exp (-(k : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
        rw [e2] at e3
        unfold er
        nlinarith [sq_nonneg (1 / (1 + (i : ℝ)) - 1 / √N)]
      have h8 : hat k (D.ell i) * ‖z i‖ ≤ δ * er N i + ρ i := by
        calc _ ≤ 1 * ‖z i‖ := mul_le_mul_of_nonneg_right (hat_le_one _ _) (norm_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact hz i hi'
      calc _ ≤ (δ * er N i + ρ i) ^ 2 := pow_le_pow_left₀ (mul_nonneg (hat_nonneg _ _) (norm_nonneg _)) h8 2
        _ ≤ 2 * (δ ^ 2 * er N i ^ 2) + 2 * ρ i ^ 2 := by nlinarith [sq_nonneg (δ * er N i - ρ i)]
        _ ≤ _ := by gcongr
  have hcard : ∑ i ∈ range D.n, (if (i : ℝ) < Real.exp (k + 1) then 2 * (((1 + al) * Real.exp 1) ^ 2 * Real.exp (-(2 * (k : ℝ))) + 1 / N) else 0) ≤
      (Real.exp (k + 1) + 1) * (2 * (((1 + al) * Real.exp 1) ^ 2 * Real.exp (-(2 * (k : ℝ))) + 1 / N)) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : ((range D.n).filter fun i : ℕ => (i : ℝ) < Real.exp (k + 1)) ⊆ range ⌈Real.exp ((k : ℝ) + 1)⌉₊ := fun i hi => mem_range.2 (Nat.lt_ceil.2 (mem_filter.1 hi).2)
    have h2 := card_le_card h1
    rw [card_range] at h2
    have h3 : (((range D.n).filter fun i : ℕ => (i : ℝ) < Real.exp (k + 1)).card : ℝ) ≤ ⌈Real.exp ((k : ℝ) + 1)⌉₊ := by exact_mod_cast h2
    exact h3.trans (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hN' : 1 / N ≤ C₀ * Real.exp (-X) := by
    rw [div_le_iff₀ hN0, Real.exp_neg]
    have hp := Real.exp_pos X
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]; exact hN
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hexp : (Real.exp (k + 1) + 1) * (2 * (((1 + al) * Real.exp 1) ^ 2 * Real.exp (-(2 * (k : ℝ))) + 1 / N)) ≤ 4 * Q * (Real.exp (-(k : ℝ)) + Real.exp (k - X)) := by
    have h1 : Real.exp ((k : ℝ) + 1) + 1 ≤ 2 * (Real.exp 1 * Real.exp k) := by
      rw [← Real.exp_add, add_comm (1 : ℝ)]; linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ k + 1)]
    have h2 : Real.exp k * Real.exp (-(2 * (k : ℝ))) = Real.exp (-(k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp k * Real.exp (-X) = Real.exp (k - X) := by rw [← Real.exp_add]; congr 1
    have h4 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    calc _ ≤ 2 * (Real.exp 1 * Real.exp k) * (2 * (((1 + al) * Real.exp 1) ^ 2 * Real.exp (-(2 * (k : ℝ))) + C₀ * Real.exp (-X))) := by gcongr
      _ = 4 * (Real.exp 1 * ((1 + al) * Real.exp 1) ^ 2 * (Real.exp k * Real.exp (-(2 * (k : ℝ)))) + Real.exp 1 * C₀ * (Real.exp k * Real.exp (-X))) := by ring
      _ ≤ 4 * (Q * Real.exp (-(k : ℝ)) + Q * Real.exp (k - X)) := by
        rw [h2, h3]
        have q1 : Real.exp 1 * ((1 + al) * Real.exp 1) ^ 2 ≤ Q := by rw [hQ]; exact le_add_of_nonneg_right (by positivity)
        have q2 : Real.exp 1 * C₀ ≤ Q := by
          rw [hQ]; refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
          exact le_mul_of_one_le_right (by positivity) h4
        gcongr
      _ = _ := by ring
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.exp (-(k : ℝ) * (1 / 4)) := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v : ℝ, v = Real.exp ((k - X) * (1 / 4)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.exp (-X * (1 / 16)) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.exp_pos _
  have hv0 : 0 < v := by rw [hv']; exact Real.exp_pos _
  have ht0 : 0 < t := by rw [ht]; exact Real.exp_pos _
  have h1 : Real.exp (-(k : ℝ)) ≤ Real.exp 2 * u ^ 2 := by
    rw [hu, ← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_; push_cast; linarith
  have h2 : Real.exp (k - X) ≤ Real.exp 2 * v ^ 2 := by
    rw [hv', ← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.2 ?_; push_cast; linarith
  have hep : ep (1 / 4) X k = u + v + t := by unfold ep; rw [hu, hv', ht]; congr 2; ring
  rw [← ht] at hs
  have hsum : ‖op a I K (hat k) (SectorRow.vec D e z)‖ ^ 2 ≤ 8 * Q * Real.exp 2 * (δ ^ 2 * (u ^ 2 + v ^ 2)) + 2 * (δ * t) ^ 2 := by
    rw [hv, norm_vec h]
    refine (sum_le_sum hone).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    have g1 := hcard.trans hexp
    have g2 : 4 * Q * (Real.exp (-(k : ℝ)) + Real.exp (k - X)) ≤ 4 * Q * (Real.exp 2 * u ^ 2 + Real.exp 2 * v ^ 2) := by gcongr
    have g3 := mul_le_mul_of_nonneg_left (g1.trans g2) (by positivity : 0 ≤ 2 * δ ^ 2)
    linarith
  rw [hep]
  refine le_of_sq_le_sq (hsum.trans ?_) (by positivity)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = √(8 * Q * Real.exp 2) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact Real.sqrt_nonneg _
  have hm2 : 8 * Q * Real.exp 2 = m ^ 2 := by rw [hm, Real.sq_sqrt (by positivity)]
  rw [← hm, hm2]
  have e1 : ((m + 2) * δ * (u + v + t)) ^ 2 - (m ^ 2 * (δ ^ 2 * (u ^ 2 + v ^ 2)) + 2 * (δ * t) ^ 2) =
      δ ^ 2 * (m ^ 2 * (t ^ 2 + 2 * u * v + 2 * u * t + 2 * v * t) + 4 * m * (u + v + t) ^ 2 + 2 * t ^ 2 + 4 * (u ^ 2 + v ^ 2 + 2 * u * v + 2 * u * t + 2 * v * t)) := by ring
  have e2 : 0 ≤ δ ^ 2 * (m ^ 2 * (t ^ 2 + 2 * u * v + 2 * u * t + 2 * v * t) + 4 * m * (u + v + t) ^ 2 + 2 * t ^ 2 + 4 * (u ^ 2 + v ^ 2 + 2 * u * v + 2 * u * t + 2 * v * t)) := by positivity
  linarith

end PairingMeasurements.StateSite
