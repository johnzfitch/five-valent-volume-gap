/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.2: the lower bound in (1.4), for every number
of layers, and Corollary 3.3.
-/
import LowerDegrees.FirstLower

namespace LowerDegrees

open Finset ThreeSpin SharpSlope

set_option maxHeartbeats 800000 in
/-- The two sums of the duality, term by term. -/
theorem fst_terms (μ : ℕ) : ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ b a r i : ℕ, a + 2 ≤ b → r ≤ a →
    C ≤ layerScale b (μ + 1) a r → 2 ≤ layerScale b (μ + 1) a r → i ≤ r →
    fstT μ b a r i 0 ^ 2 / omega (μ + 1) i ≤ (if (i : ℝ) + 1 ≤ layerScale b (μ + 1) a r then 1 / ((i : ℝ) + 1) else 0) +
        K * (firstP i * (1 / ((i : ℝ) + 1)) + firstTail (layerScale b (μ + 1) a r) i) ∧
      ((μ + 1 : ℕ) : ℝ) / √2 * (if (i : ℝ) + 1 ≤ layerScale b (μ + 1) a r then 1 / ((i : ℝ) + 1) else 0) -
        K * (firstP i * (1 / ((i : ℝ) + 1)) + firstTail (layerScale b (μ + 1) a r) i) ≤
        transfer b (μ + 1) a r (μ + 1) i * fstT μ b a r i 0 := by
  have hm : 1 ≤ μ + 1 := by omega
  obtain ⟨C, hC, size⟩ := fstT_size μ
  obtain ⟨B, ε, hB, hε, nrm⟩ := first_norm hm
  refine ⟨C, 8 * (C + C ^ 2) + 4 * B * (C + 1) + 4 * (B * C / ε), hC, by positivity, fun b a r i hab hr hN hN2 hi => ?_⟩
  have N0 := firstScale_pos (m := μ + 1) hab r
  have eρ : firstDen b (μ + 1) a r / b = 1 / layerScale b (μ + 1) a r := by rw [firstScale_eq, one_div_div]
  obtain ⟨near, far⟩ := size b a r i hab hr (by rw [eρ, mul_one_div, div_le_one N0]; exact hN)
    (by rw [eρ]; exact one_div_le_one_div_of_le (by norm_num) hN2) hi
  have T0 := (fstT_bounds (μ := μ) (i := i) (l := 0) hab hr
    (by rw [eρ]; exact one_div_le_one_div_of_le (by norm_num) hN2) (by omega)).1
  obtain ⟨β, hβ, β1, β2⟩ := nrm a b r hab hr i hi
  rw [eρ] at near far
  rw [hβ]
  obtain ⟨N, hNe⟩ : ∃ N, N = layerScale b (μ + 1) a r := ⟨_, rfl⟩
  rw [← hNe] at near far N0 β1 β2 ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = fstT μ b a r i 0 := ⟨_, rfl⟩
  rw [← ht] at near far T0 ⊢
  have ω1 := (first_omega hm i).1
  have tl := firstTail_nonneg N0 i
  have tlo := fun h => firstTail_low N0 (i := i) h
  have thi := fun h => firstTail_high N0 (i := i) h
  have p0 := firstP_pos i
  have p1 := firstP_le_one i
  have psq := firstP_sq i
  have pq : firstP i * √((i : ℝ) + 1) = 1 := by unfold firstP; field_simp
  have qsq := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 1)
  have q0 : 0 < √((i : ℝ) + 1) := by positivity
  have n1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  obtain ⟨n, hn⟩ : ∃ n, n = (i : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = √((i : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = firstP i := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = firstTail N i := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ((μ + 1 : ℕ) : ℝ) / √2 := ⟨_, rfl⟩
  rw [← hq] at near pq qsq q0
  rw [← hn] at near ω1 tlo thi psq qsq n1 β1 β2 ⊢
  rw [← hT] at tl tlo thi ⊢
  rw [← hp] at p0 p1 psq pq ⊢
  rw [← hγ] at β1 ⊢
  have npos : 0 < n := by linarith
  have ωp : 0 < omega (μ + 1) i := lt_of_lt_of_le (by positivity) ω1
  have w1 : t ^ 2 / omega (μ + 1) i ≤ t ^ 2 / n ^ 2 := div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) ω1
  have hq' : q = p * n := by
    have : p * n = p * q ^ 2 := by rw [qsq]
    rw [this, pow_two, ← mul_assoc, pq, one_mul]
  have E0 : 0 ≤ p * (1 / n) + T := by positivity
  have k1 : 0 ≤ (C + C ^ 2) * (p * (1 / n) + T) := by positivity
  have k2 : 0 ≤ B * (C + 1) * (p * (1 / n) + T) := by positivity
  have k3 : 0 ≤ B * C / ε * (p * (1 / n) + T) := by positivity
  split_ifs with hc
  · have nr := near (by rw [one_div_mul_eq_div, div_le_one N0]; exact hc)
    have tlo := tlo hc
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 / N := ⟨_, rfl⟩
    have ρ0 : 0 < ρ := by rw [hρ]; positivity
    have ρn : ρ * n ≤ 1 := by rw [hρ, one_div_mul_eq_div, div_le_one N0]; exact hc
    rw [div_eq_mul_one_div n N] at β1
    rw [← hρ] at nr tlo β1
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = t - q := ⟨_, rfl⟩
    rw [← hδ] at nr
    have et : t = q + δ := by rw [hδ]; ring
    have pn : p ^ 2 * n = 1 := by rw [psq]; field_simp
    have in2 : 1 / n = p ^ 2 := psq.symm
    have p2 : p ^ 4 ≤ p ^ 3 := pow_le_pow_of_le_one p0.le p1 (by norm_num)
    have dp : |δ| * p ≤ C * (p + ρ * n) := by
      calc _ ≤ C * (1 + ρ * n * q) * p := mul_le_mul_of_nonneg_right nr p0.le
        _ = C * (p + ρ * n * (p * q)) := by ring
        _ = _ := by rw [pq, mul_one]
    rw [in2]
    rw [in2] at E0 k1 k2 k3 β1
    have F : p ^ 3 + ρ ≤ 4 * (p * p ^ 2 + T) := by
      have := pow_pos p0 3
      have e : p * p ^ 2 = p ^ 3 := by ring
      rw [e]; linarith
    constructor
    · refine w1.trans ?_
      have a1 : t ^ 2 / n ^ 2 = p ^ 2 + 2 * (δ * p) * p ^ 2 + (δ * p) ^ 2 * p ^ 2 := by
        have : t ^ 2 / n ^ 2 = t ^ 2 * (p ^ 2) ^ 2 := by rw [← in2]; field_simp
        rw [this, et]
        linear_combination (p ^ 2 * (p * q + 1) + 2 * δ * p ^ 3) * pq
      have a2 : δ * p ≤ C * (p + ρ * n) := (mul_le_mul_of_nonneg_right (le_abs_self δ) p0.le).trans dp
      have a3 : (δ * p) ^ 2 ≤ (C * (p + ρ * n)) ^ 2 := by
        rw [← sq_abs (δ * p), abs_mul, abs_of_pos p0]; exact pow_le_pow_left₀ (by positivity) dp 2
      have a4 : (C * (p + ρ * n)) ^ 2 * p ^ 2 ≤ C ^ 2 * (2 * p ^ 3 + 2 * ρ) := by
        have b1 : (p + ρ * n) ^ 2 ≤ 2 * p ^ 2 + 2 * (ρ * n) := by nlinarith [sq_nonneg (p - ρ * n), mul_pos ρ0 npos]
        calc _ = C ^ 2 * ((p + ρ * n) ^ 2 * p ^ 2) := by ring
          _ ≤ C ^ 2 * ((2 * p ^ 2 + 2 * (ρ * n)) * p ^ 2) := by gcongr
          _ = C ^ 2 * (2 * p ^ 4 + 2 * ρ * (p ^ 2 * n)) := by ring
          _ ≤ _ := by rw [pn]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg C)
      have a5 : 2 * (δ * p) * p ^ 2 ≤ 2 * C * (p ^ 3 + ρ) := by
        calc _ ≤ 2 * (C * (p + ρ * n)) * p ^ 2 := by gcongr
          _ = 2 * C * (p ^ 3 + ρ * (p ^ 2 * n)) := by ring
          _ = _ := by rw [pn, mul_one]
      have a6 := mul_le_mul_of_nonneg_right a3 (sq_nonneg p)
      have a7 : C ^ 2 * (2 * p ^ 3 + 2 * ρ) ≤ C ^ 2 * (8 * (p * p ^ 2 + T)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg C)
      have a8 : 2 * C * (p ^ 3 + ρ) ≤ C * (8 * (p * p ^ 2 + T)) := by
        rw [mul_comm 2 C, mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hC
      rw [a1]; linarith
    · have e : β * (p * p ^ 2) * t = β * p ^ 2 + β * (δ * p) * p ^ 2 := by
        rw [et]; linear_combination β * p ^ 2 * pq
      have βB : |β| ≤ B := β2.trans (mul_le_of_le_one_right hB (Real.exp_le_one_iff.2 (by
        have : 0 ≤ ε * (n / N) := by positivity
        linarith)))
      have a1 : |β * (δ * p) * p ^ 2| ≤ B * C * (p ^ 3 + ρ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos p0, abs_of_pos (pow_pos p0 2)]
        calc _ ≤ B * (C * (p + ρ * n)) * p ^ 2 := by gcongr
          _ = B * C * (p ^ 3 + ρ * (p ^ 2 * n)) := by ring
          _ = _ := by rw [pn, mul_one]
      have a2 : γ * p ^ 2 - B * (ρ + p ^ 3) ≤ β * p ^ 2 := by
        have := (abs_le.1 β1).1
        have h := mul_le_mul_of_nonneg_right this (sq_nonneg p)
        have h2 : B * (n * ρ + p ^ 2) * p ^ 2 ≤ B * (ρ + p ^ 3) := by
          calc _ = B * (ρ * (p ^ 2 * n) + p ^ 4) := by ring
            _ ≤ _ := by rw [pn, mul_one]; gcongr
        linarith
      have a3 := (abs_le.1 a1).1
      have a4 : B * C * (p ^ 3 + ρ) ≤ B * C * (4 * (p * p ^ 2 + T)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have a5 : B * (ρ + p ^ 3) ≤ B * (4 * (p * p ^ 2 + T)) :=
        mul_le_mul_of_nonneg_left (by linarith) hB
      rw [e]; linarith
  · have thi := thi (not_le.1 hc)
    have Nn := (not_le.1 hc).le
    rw [one_div_one_div] at far
    have sN := Real.sq_sqrt N0.le
    have sN0 := Real.sqrt_nonneg N
    have pT : 0 ≤ p * (1 / n) := by positivity
    constructor
    · refine w1.trans ?_
      have a1 : t ^ 2 ≤ C ^ 2 * N := by
        calc _ ≤ (C * √N) ^ 2 := pow_le_pow_left₀ T0 far 2
          _ = _ := by rw [mul_pow, sN]
      have a2 : t ^ 2 / n ^ 2 ≤ C ^ 2 * (N / n ^ 2) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right a1 (by positivity)
      have a3 := mul_le_mul_of_nonneg_left thi (sq_nonneg C)
      have a4 : 0 ≤ C * (p * (1 / n) + T) := by positivity
      have a5 : 0 ≤ C ^ 2 * (p * (1 / n)) := by positivity
      have a6 : 0 ≤ C ^ 2 * T := by positivity
      linarith
    · have ex := first_exp_le hε (by positivity : 0 < n / N)
      have pN : p * √N ≤ 1 := by
        rw [← pq]; refine mul_le_mul_of_nonneg_left ?_ p0.le
        rw [hq, ← hn]; exact Real.sqrt_le_sqrt Nn
      have a1 : |β * (p * (1 / n)) * t| ≤ B * C / ε * (N / n ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg T0, abs_of_nonneg pT]
        calc _ ≤ B * (1 / (ε * (n / N))) * (p * (1 / n)) * (C * √N) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (β2.trans (mul_le_mul_of_nonneg_left ex hB)) pT) far T0
                (by positivity)
          _ = B * C / ε * (N / n ^ 2) * (p * √N) := by field_simp
          _ ≤ _ := mul_le_of_le_one_right (by positivity) pN
      have a2 := mul_le_mul_of_nonneg_left thi (by positivity : 0 ≤ B * C / ε)
      have a3 := (abs_le.1 a1).1
      have a5 : 0 ≤ B * C / ε * (p * (1 / n)) := by positivity
      rw [mul_zero]; linarith

/-- **(3.1)**: the lower bound, for every number of layers. -/
theorem first_lower_bound {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ b a r L : ℕ, a + 2 ≤ b → a % 2 = b % 2 → r ≤ a →
    1 ≤ L → (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r) - K ≤ layerMin b m a r L := by
  obtain ⟨μ, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨C, K, hC, hK, terms⟩ := fst_terms μ
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ((μ + 1 : ℕ) : ℝ) / √2 := ⟨_, rfl⟩
  have γ0 : 0 ≤ γ := by rw [hγ]; positivity
  have γ2 : γ ^ 2 = ((μ + 1 : ℕ) : ℝ) ^ 2 / 2 := by rw [hγ, div_pow, Real.sq_sqrt (by norm_num)]
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have lC : 0 ≤ Real.log (1 + (C + 2)) := Real.log_nonneg (by linarith)
  refine ⟨γ ^ 2 * Real.log (1 + (C + 2)) + (2 * γ * (γ * (1 + Real.log 2) + 4 * K) + γ ^ 2 * (1 + 4 * K)),
    by positivity, fun b a r L hab hpar hr hL => ?_⟩
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have N0 := firstScale_pos (m := μ + 1) hab r
  have eL : ((μ + 1 : ℕ) : ℝ) ^ 2 / (2 * L) = γ ^ 2 / L := by rw [γ2, div_div]
  rw [eL]
  refine first_le_min hab hpar hr hL fun x hx => ?_
  have cst : 0 ≤ 2 * γ * (γ * (1 + Real.log 2) + 4 * K) + γ ^ 2 * (1 + 4 * K) := by positivity
  rcases lt_or_ge (layerScale b (μ + 1) a r) (C + 2) with h | h
  · have a1 : Real.log (1 + layerScale b (μ + 1) a r) ≤ Real.log (1 + (C + 2)) :=
      Real.log_le_log (by linarith) (by linarith)
    have a2 : γ ^ 2 / L * Real.log (1 + layerScale b (μ + 1) a r) ≤ γ ^ 2 * Real.log (1 + (C + 2)) :=
      mul_le_mul (div_le_self (sq_nonneg γ) L1) a1 (Real.log_nonneg (by linarith)) (sq_nonneg γ)
    have := first_layerCost_nonneg (m := μ + 1) (r := r) (L := L) x
    linarith
  · have T := fun i (hi : i ∈ range (r + 1)) =>
      terms b a r i hab hr (by linarith) (by linarith) (Nat.lt_succ_iff.1 (mem_range.1 hi))
    have hρ : firstDen b (μ + 1) a r / b ≤ 1 / 2 := by
      have eρ : firstDen b (μ + 1) a r / b = 1 / layerScale b (μ + 1) a r := by rw [firstScale_eq, one_div_div]
      rw [eρ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have N2 := firstScale_succ (m := μ + 1) hab r
    obtain ⟨N, hN⟩ : ∃ N, N = layerScale b (μ + 1) a r := ⟨_, rfl⟩
    rw [← hγ, ← hN] at T
    rw [← hN] at N0 N2 ⊢
    have E : K * ∑ i ∈ range (r + 1), (firstP i * (1 / ((i : ℝ) + 1)) + firstTail N i) ≤ 4 * K := by
      rw [sum_add_distrib]
      have := mul_le_mul_of_nonneg_left (add_le_add (firstP_sum_three (r + 1)) (firstTail_sum N0 (r + 1))) hK
      linarith
    have W := sum_le_sum fun i hi => (T i hi).1
    have S := sum_le_sum fun i hi => (T i hi).2
    rw [sum_add_distrib, ← mul_sum] at W
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at S
    have up := first_harmonic_le N0 (r + 1)
    have lo : Real.log (1 + N) - (1 + Real.log 2) ≤
        ∑ i ∈ range (r + 1), (if (i : ℝ) + 1 ≤ N then 1 / ((i : ℝ) + 1) else 0) := by
      have h1 := first_harmonic_ge (N := N / 2) (by positivity) (M := r + 1) (by push_cast; linarith)
      have h2 : Real.log (1 + N) ≤ Real.log (1 + N / 2) + Real.log 2 := by
        rw [← Real.log_mul (by positivity) (by norm_num)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h3 : ∑ i ∈ range (r + 1), (if (i : ℝ) + 1 ≤ N / 2 then 1 / ((i : ℝ) + 1) else 0) ≤
          ∑ i ∈ range (r + 1), (if (i : ℝ) + 1 ≤ N then 1 / ((i : ℝ) + 1) else 0) := by
        refine sum_le_sum fun i _ => ?_
        split_ifs with h4 h5 h5
        · exact le_rfl
        · exact absurd (h4.trans (by linarith)) h5
        · positivity
        · exact le_rfl
      linarith
    have D := first_dual (r := r) (x := x) (T := fun i l => fstT μ b a r i l) (t := fun i => fstT μ b a r i 0)
      (γ := γ) (ℓ := Real.log (1 + N)) (C₁ := γ * (1 + Real.log 2) + 4 * K) (C₂ := 1 + 4 * K) hm hL γ0
      (by positivity) (by positivity)
      (fun i l hi => by
        obtain ⟨h1, h2⟩ := fstT_bounds (μ := μ) hab hr hρ hi
        rw [abs_of_nonneg h1]; exact h2)
      (by
        rw [fstT_pair hab hpar hr hρ hL hx]
        have := mul_le_mul_of_nonneg_left lo γ0
        linarith) (by linarith)
    have : 0 ≤ γ ^ 2 * Real.log (1 + (C + 2)) := by positivity
    linarith

/-- **Corollary 3.3** (`transfer_excess`). -/
theorem transfer_excess' {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, ∀ b a r : ℕ, Admissible b a r →
    LayerFeasible b m a r 1 (fun i _ => transfer b m a r m i) ∧
      shellCost m r (transfer b m a r m) ≤ layerMin b m a r 1 + K := by
  obtain ⟨K₁, -, h1⟩ := first_cost hm
  obtain ⟨K₂, -, h2⟩ := first_lower_bound hm
  refine ⟨K₁ + K₂, fun b a r h => ?_⟩
  obtain ⟨ha, hab, hp, hr⟩ := h
  have hab' : a + 2 ≤ b := by omega
  have hpar : a % 2 = b % 2 := by omega
  constructor
  · intro y hy
    rw [first_feasible hab' hpar hr le_rfl y hy]
    refine sum_congr rfl fun l hl => sum_congr rfl fun i _ => ?_
    have : l = 0 := by have := mem_range.1 (mem_filter.1 hl).1; omega
    simp only [this, ite_true]
  · have a1 := h1 a b r hab' hr
    have a2 := h2 b a r 1 hab' hpar hr le_rfl
    rw [Nat.cast_one, mul_one] at a2
    linarith

end LowerDegrees
