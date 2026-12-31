/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5: the reference array with `L` layers splits into
`U = b_h / L` for `h ≥ 8L`, of energy at most `a_L + O(1/L)`, and a remainder with a fixed square-summable majorant.
-/
import LowerDegrees.LimitLower
import LowerDegrees.FirstUpper

namespace LowerDegrees

open Finset Filter Topology ThreeSpin

/-- `(k + 1)^{-3/2}`. -/
noncomputable def limitg (k : ℕ) : ℝ := firstP k * (1 / ((k : ℝ) + 1))

theorem limitg_pos (k : ℕ) : 0 < limitg k := by have := firstP_pos k; unfold limitg; positivity

theorem limitg_sq (k : ℕ) : limitg k ^ 2 = 1 / ((k : ℝ) + 1) ^ 3 := by
  unfold limitg; rw [mul_pow, firstP_sq]; field_simp

theorem limitg_anti {i k : ℕ} (h : i ≤ k) : limitg k ≤ limitg i := by
  refine (sq_le_sq₀ (limitg_pos k).le (limitg_pos i).le).1 ?_
  have : (i : ℝ) ≤ k := by exact_mod_cast h
  rw [limitg_sq, limitg_sq]; gcongr

theorem limitg_summable : Summable limitg :=
  summable_of_sum_range_le (c := 3) (fun k => (limitg_pos k).le) firstP_sum_three

theorem limitg_two (C : ℝ) : Summable fun p : ℕ × ℕ => (C * limitg (p.1 + p.2)) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
    ((limitg_summable.mul_of_nonneg limitg_summable (fun k => (limitg_pos k).le) fun k => (limitg_pos k).le).mul_left (C ^ 2))
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg C)
  have g1 := limitg_pos p.1
  have g2 := limitg_pos p.2
  refine (sq_le_sq₀ (sq_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, limitg_sq, limitg_sq, limitg_sq, div_pow, div_mul_div_comm, one_pow, one_mul]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← mul_pow, ← pow_mul, mul_comm 3 2, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  push_cast
  have : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
  have : (0 : ℝ) ≤ p.2 := Nat.cast_nonneg _
  nlinarith [mul_nonneg ‹(0 : ℝ) ≤ p.1› ‹(0 : ℝ) ≤ p.2›, sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]

/-- `r ≍ B` once `N ≥ 4`. -/
theorem limit_r_big {b m a r : ℕ} (hab : a + 2 ≤ b) (hN : 4 ≤ layerScale b m a r) : (b : ℝ) ≤ 4 * r := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have ab : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold layerScale at hN
  obtain ⟨D, hD⟩ : ∃ D, D = √(((b : ℝ) / 2 + m) ^ 2 - ((a + 1 : ℝ) / 2) ^ 2) := ⟨_, rfl⟩
  have rad : 0 < ((b : ℝ) / 2 + m) ^ 2 - ((a + 1 : ℝ) / 2) ^ 2 := by nlinarith
  have D0 : 0 < D := by rw [hD]; exact Real.sqrt_pos.2 rad
  have D2 : D ^ 2 = ((b : ℝ) / 2 + m) ^ 2 - ((a + 1 : ℝ) / 2) ^ 2 := by rw [hD, Real.sq_sqrt rad.le]
  rw [← hD] at hN
  have A0 := abs_nonneg ((r : ℝ) - (a + 1) / 2)
  rw [le_div_iff₀ (by positivity)] at hN
  have h1 : D ≤ b / 8 := by linarith
  have h2 : |(r : ℝ) - (a + 1) / 2| ≤ b / 8 := by linarith
  have h3 := (abs_le.1 h2).1
  have h4 : D ^ 2 ≤ (b / 8 : ℝ) ^ 2 := pow_le_pow_left₀ D0.le h1 2
  have h5 : 3 * (b : ℝ) / 8 ≤ (a + 1) / 2 := by
    by_contra hc
    have hc := not_le.1 hc
    nlinarith [mul_nonneg b0.le m0]
  linarith

theorem limit_omega_sqrt {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : √(omega m i) ≤ (1 + (m : ℝ) ^ 2) * (i + 1) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (first_omega hm i).2.trans ?_⟩
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have m2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := by positivity
  have n1 : (i : ℝ) + 1 ≤ (i + 1) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left n1 (by positivity : 0 ≤ 2 * (m : ℝ) ^ 2)
  have : 0 ≤ ((m : ℝ) ^ 2) ^ 2 * (i + 1) ^ 2 := by positivity
  nlinarith

theorem limit_omega_mono (m : ℕ) {i k : ℕ} (h : i ≤ k) : omega m i ≤ omega m k := by
  have : (i : ℝ) ≤ k := by exact_mod_cast h
  unfold omega; gcongr

/-- The spread part. -/
noncomputable def limitU (b m a r L : ℕ) (p : ℕ × ℕ) : ℝ :=
  if 1 ≤ p.1 ∧ 4 * p.2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r / 2 ∧ p.2 < L ∧ 8 * L ≤ p.1 + p.2 then
    √(omega m p.1) * (SharpSlope.transfer b m a r m (p.1 + p.2) / L) else 0

theorem limitU_size {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b a r L : ℕ, a + 2 ≤ b → r ≤ a → 1 ≤ L → ∀ p,
    |limitU b m a r L p| ≤ C / L * (√(omega m p.1) * limitg (p.1 + p.2)) := by
  obtain ⟨M, ε, hM, hε, -, H⟩ := first_transfer m m le_rfl
  refine ⟨M, hM, fun b a r L hab hr hL p => ?_⟩
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have g := limitg_pos (p.1 + p.2)
  unfold limitU
  split_ifs with h
  · have t := (H a b r hab hr).1 (p.1 + p.2) (by omega)
    have D0 := firstDen_pos (m := m) hab r
    have ex : Real.exp (-(ε * (firstDen b m a r / b) * ((p.1 + p.2 : ℕ) + 1))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have t2 : |SharpSlope.transfer b m a r m (p.1 + p.2)| ≤ M * limitg (p.1 + p.2) :=
      t.trans (mul_le_of_le_one_right (mul_nonneg hM g.le) ex)
    rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos L0]
    calc _ ≤ √(omega m p.1) * (M * limitg (p.1 + p.2) / L) := by gcongr
      _ = _ := by ring
  · rw [abs_zero]; positivity

theorem limitU_energy {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b a r L : ℕ, a + 2 ≤ b → r ≤ a → 1 ≤ L →
    Summable (fun p => limitU b m a r L p ^ 2) ∧ ∑' p, limitU b m a r L p ^ 2 ≤
      (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r) + C / L := by
  obtain ⟨K, hK, H⟩ := first_cost hm
  refine ⟨K, hK, fun b a r L hab hr hL => ?_⟩
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun k => omega m k * SharpSlope.transfer b m a r m k ^ 2 := ⟨_, rfl⟩
  have f0 : ∀ k, 0 ≤ f k := fun k => by rw [hf]; exact mul_nonneg (Disk.omega_pos hm k).le (sq_nonneg _)
  have hs := hasSum_sum_of_ne_finset_zero (s := range (r + 1) ×ˢ range L) (f := fun p => limitU b m a r L p ^ 2)
    (L := .unconditional _) fun p hp => by
      unfold limitU
      rw [ite_eq_right fun h => hp (mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 h.2.2.2.1⟩)]; ring
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, sum_product_right]
  have row : ∀ l ∈ range L, ∑ i ∈ range (r + 1), limitU b m a r L (i, l) ^ 2 ≤
      1 / (L : ℝ) ^ 2 * SharpSlope.shellCost m r (SharpSlope.transfer b m a r m) := by
    intro l _
    have e : SharpSlope.shellCost m r (SharpSlope.transfer b m a r m) = ∑ k ∈ range (r + 1), f k := by
      rw [hf]; rfl
    rw [e]
    calc _ ≤ ∑ i ∈ range (r + 1), (if i + l ≤ r then 1 / (L : ℝ) ^ 2 * f (i + l) else 0) := by
          refine sum_le_sum fun i _ => ?_
          unfold limitU
          simp only
          split_ifs with h1 h2 h2
          · rw [mul_pow, Real.sq_sqrt (Disk.omega_pos hm i).le, div_pow, hf]
            have := limit_omega_mono m (by omega : i ≤ i + l)
            calc _ ≤ omega m (i + l) * (SharpSlope.transfer b m a r m (i + l) ^ 2 / (L : ℝ) ^ 2) := by gcongr
              _ = _ := by ring
          · omega
          · rw [zero_pow two_ne_zero]; exact mul_nonneg (by positivity) (f0 (i + l))
          · simp
      _ = ∑ k ∈ ((range (r + 1)).filter fun i => i + l ≤ r).map (addRightEmbedding l), 1 / (L : ℝ) ^ 2 * f k := by
          rw [← sum_filter, sum_map]; rfl
      _ ≤ ∑ k ∈ range (r + 1), 1 / (L : ℝ) ^ 2 * f k := by
          refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => mul_nonneg (by positivity) (f0 k)
          obtain ⟨i, hi, rfl⟩ := mem_map.1 hk
          have := (mem_filter.1 hi).2
          exact mem_range.2 (by simp only [addRightEmbedding_apply]; omega)
      _ = _ := by rw [mul_sum]
  refine (sum_le_card_nsmul _ _ _ row).trans ?_
  rw [card_range, nsmul_eq_mul]
  have c := H a b r hab hr
  calc _ = 1 / (L : ℝ) * SharpSlope.shellCost m r (SharpSlope.transfer b m a r m) := by field_simp
    _ ≤ 1 / (L : ℝ) * ((m : ℝ) ^ 2 / 2 * Real.log (1 + layerScale b m a r) + K) := by gcongr
    _ = _ := by field_simp

/-- The remainder has a fixed majorant in `ℓ²`. -/
theorem limit_remainder {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b a r L : ℕ, a + 2 ≤ b → r ≤ a → 1 ≤ L →
    4 ≤ layerScale b m a r → ∀ p, |limitWt m r L (fsx b m a r L) p - limitU b m a r L p| ≤ C * limitg (p.1 + p.2) := by
  obtain ⟨M, ε, hM, hε, -, H⟩ := first_transfer m m le_rfl
  obtain ⟨K, hK, main⟩ := fsx_size hm
  obtain ⟨E, hE, ab⟩ := first_absorb hε
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 + (m : ℝ) ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  refine ⟨S * M + S * M * (8 * E) + 8 * (S * K), by positivity, fun b a r L hab hr hL hN p => ?_⟩
  obtain ⟨i, l⟩ := p
  have g := limitg_pos (i + l)
  have k1 : 0 ≤ S * M * limitg (i + l) := by positivity
  have k2 : 0 ≤ S * M * (8 * E) * limitg (i + l) := by positivity
  have k3 : 0 ≤ 8 * (S * K) * limitg (i + l) := by positivity
  have tot : (S * M + S * M * (8 * E) + 8 * (S * K)) * limitg (i + l) = S * M * limitg (i + l) +
    S * M * (8 * E) * limitg (i + l) + 8 * (S * K) * limitg (i + l) := by ring
  have w0 := Real.sqrt_nonneg (omega m i)
  have wS : √(omega m i) ≤ S * (i + 1) := by rw [hS]; exact limit_omega_sqrt hm i
  have N0 := firstScale_pos (m := m) hab r
  simp only
  rw [tot]
  by_cases reg : i + 2 * l ≤ r ∧ l < L
  swap
  · have u0 : limitU b m a r L (i, l) = 0 := ite_eq_right fun h => reg ⟨by simp only at h; omega, h.2.2.2.1⟩
    have x0 : limitWt m r L (fsx b m a r L) (i, l) = 0 := ite_eq_right reg
    rw [u0, x0, sub_zero, abs_zero]; positivity
  have x0 : limitWt m r L (fsx b m a r L) (i, l) = √(omega m i) * fsx b m a r L i l := ite_eq_left reg
  rw [x0]
  by_cases rest : i + l < 4 * l ∨ i + l = 0 ∨ r / 2 < i + l
  · have u0 : limitU b m a r L (i, l) = 0 := ite_eq_right fun h => by simp only at h; omega
    rw [u0, sub_zero, fsx_rest hL rest]
    split_ifs with hl
    · subst hl
      rw [add_zero] at g k1 k2 k3 rest ⊢
      have t := (H a b r hab hr).1 i (by omega)
      have x : firstDen b m a r / b = 1 / layerScale b m a r := by rw [firstScale_eq, one_div_div]
      rw [x] at t
      obtain ⟨y, hy⟩ : ∃ y, y = ((i : ℝ) + 1) / layerScale b m a r := ⟨_, rfl⟩
      have y0 : 0 ≤ y := by rw [hy]; positivity
      rw [show ε * (1 / layerScale b m a r) * ((i : ℝ) + 1) = ε * y by rw [hy]; ring] at t
      have e0 := Real.exp_pos (-(ε * y))
      have ex : ((i : ℝ) + 1) * Real.exp (-(ε * y)) ≤ 1 + 8 * E := by
        rcases rest with h | h | h
        · omega
        · subst h
          have : Real.exp (-(ε * y)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
          push_cast; linarith
        · have b4 := limit_r_big hab hN
          have N2 := firstScale_sq (m := m) hab r
          have ri : (r : ℝ) ≤ 2 * (i + 1) := by exact_mod_cast (by omega : r ≤ 2 * (i + 1))
          have yN : y * layerScale b m a r = i + 1 := by rw [hy]; field_simp
          have q : ((i : ℝ) + 1) ^ 2 ≤ y ^ 2 * (8 * (i + 1)) := by
            rw [← yN, mul_pow, yN]
            exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg y)
          have q2 : (i : ℝ) + 1 ≤ 8 * y ^ 2 := by
            have : (0 : ℝ) < i + 1 := by positivity
            nlinarith
          have A := ab y y0
          have : y ^ 2 * Real.exp (-(ε * y)) ≤ E := by
            refine le_trans (mul_le_mul_of_nonneg_right ?_ e0.le) A
            nlinarith [sq_nonneg (y ^ 2)]
          calc _ ≤ 8 * y ^ 2 * Real.exp (-(ε * y)) := by gcongr
            _ ≤ _ := by linarith
      rw [abs_mul, abs_of_nonneg w0]
      calc _ ≤ S * (i + 1) * (M * limitg i * Real.exp (-(ε * y))) := mul_le_mul wS t (abs_nonneg _) (by positivity)
        _ = S * M * limitg i * (((i : ℝ) + 1) * Real.exp (-(ε * y))) := by ring
        _ ≤ S * M * limitg i * (1 + 8 * E) := by gcongr
        _ ≤ _ := by linarith
    · rw [mul_zero, abs_zero]; positivity
  · have hi : 1 ≤ i := by omega
    obtain ⟨h, hh⟩ : ∃ h, h + 1 = i + l := ⟨i + l - 1, by omega⟩
    have mn := main b a r L i l h hab hr hL reg.2 hi hh (by omega) (by omega) reg.1
    have u0 : limitU b m a r L (i, l) = √(omega m i) *
        (if 8 * (L : ℝ) ≤ (h : ℝ) + 1 then SharpSlope.transfer b m a r m (h + 1) / L else 0) := by
      unfold limitU
      simp only
      by_cases c : 8 * L ≤ i + l
      · rw [ite_eq_left ⟨hi, by omega, by omega, reg.2, c⟩, ite_eq_left (by exact_mod_cast (by omega : 8 * L ≤ h + 1)), hh]
      · rw [ite_eq_right fun h => c h.2.2.2.2, ite_eq_right fun h2 => c (by rw [← hh]; exact_mod_cast h2), mul_zero]
    rw [u0, ← mul_sub, abs_mul, abs_of_nonneg w0]
    have p0 := firstP_pos h
    have p1 := firstP_pred h
    have hik : (i : ℝ) ≤ h + 1 := by exact_mod_cast (by omega : i ≤ h + 1)
    have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have G : ((i : ℝ) + 1) * (firstP h * (1 / ((h : ℝ) + 1) ^ 2)) ≤ 8 * limitg (i + l) := by
      rw [← hh]; unfold limitg
      push_cast
      have pp := firstP_pos (h + 1)
      calc _ ≤ (2 * ((h : ℝ) + 1)) * (2 * firstP (h + 1) * (1 / ((h : ℝ) + 1) ^ 2)) := by gcongr; linarith
        _ = 4 * firstP (h + 1) * (1 / ((h : ℝ) + 1)) := by field_simp; ring
        _ ≤ 4 * firstP (h + 1) * (2 * (1 / ((h : ℝ) + 1 + 1))) := by
          gcongr
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        _ = _ := by ring
    calc _ ≤ S * (i + 1) * (K * (firstP h * (1 / ((h : ℝ) + 1) ^ 2))) := mul_le_mul wS mn (abs_nonneg _) (by positivity)
      _ = S * K * (((i : ℝ) + 1) * (firstP h * (1 / ((h : ℝ) + 1) ^ 2))) := by ring
      _ ≤ S * K * (8 * limitg (i + l)) := by gcongr
      _ ≤ _ := by linarith

/-- The mixed term. -/
theorem limit_mixed {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b a r L : ℕ, a + 2 ≤ b → r ≤ a → 1 ≤ L →
    4 ≤ layerScale b m a r →
    |∑' p, limitU b m a r L p * (limitWt m r L (fsx b m a r L) p - limitU b m a r L p)| ≤ C / √(L : ℝ) := by
  obtain ⟨C₁, h1, H1⟩ := limitU_size hm
  obtain ⟨C₂, h2, H2⟩ := limit_remainder hm
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 1 + (m : ℝ) ^ 2 := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have G0 : 0 ≤ ∑' k, limitg k := tsum_nonneg fun k => (limitg_pos k).le
  refine ⟨C₁ * S * C₂ * ∑' k, limitg k, by positivity, fun b a r L hab hr hL hN => ?_⟩
  have L0 : (0 : ℝ) < L := by exact_mod_cast hL
  have sL := Real.sqrt_pos.2 L0
  have B : HasSum (fun l : ℕ => if l < L then (1 : ℝ) else 0) L := by
    have := hasSum_sum_of_ne_finset_zero (s := range L) (f := fun l : ℕ => if l < L then (1 : ℝ) else 0)
      (L := .unconditional _) fun l hl => ite_eq_right (by simpa using hl)
    convert this using 1
    rw [sum_congr rfl fun l hl => ite_eq_left (mem_range.1 hl)]; simp
  have P := (limitg_summable.hasSum.mul B (limitg_summable.mul_of_nonneg B.summable (fun k => (limitg_pos k).le) fun l => by
    simp only [Pi.zero_apply]; split_ifs <;> norm_num)).mul_left (C₁ * S * C₂ / (L * √L))
  have := tsum_of_norm_bounded (f := fun p => limitU b m a r L p * (limitWt m r L (fsx b m a r L) p - limitU b m a r L p)) P
    fun p => ?_
  · refine this.trans (le_of_eq ?_)
    field_simp
  · have g := limitg_pos (p.1 + p.2)
    have g1 := limitg_pos p.1
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h : 1 ≤ p.1 ∧ 4 * p.2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r / 2 ∧ p.2 < L ∧ 8 * L ≤ p.1 + p.2
    · rw [ite_eq_left h.2.2.2.1, mul_one]
      have u := H1 b a r L hab hr hL p
      have w := H2 b a r L hab hr hL hN p
      have ws : √(omega m p.1) ≤ S * ((p.1 + p.2 : ℕ) + 1) := by
        rw [hS]; refine (limit_omega_sqrt hm p.1).trans ?_
        push_cast; gcongr; linarith [(Nat.cast_nonneg p.2 : (0 : ℝ) ≤ p.2)]
      have q : ((p.1 + p.2 : ℕ) + 1 : ℝ) * limitg (p.1 + p.2) ≤ 1 / √L := by
        have : ((p.1 + p.2 : ℕ) + 1 : ℝ) * limitg (p.1 + p.2) = firstP (p.1 + p.2) := by unfold limitg; field_simp
        rw [this]; unfold firstP
        refine one_div_le_one_div_of_le sL (Real.sqrt_le_sqrt ?_)
        have : (L : ℝ) ≤ (p.1 + p.2 : ℕ) := by exact_mod_cast (by omega : L ≤ p.1 + p.2)
        linarith
      calc _ ≤ C₁ / L * (S * ((p.1 + p.2 : ℕ) + 1) * limitg (p.1 + p.2)) * (C₂ * limitg (p.1 + p.2)) := by
            refine mul_le_mul (u.trans ?_) w (abs_nonneg _) (by positivity)
            gcongr
        _ = C₁ / L * S * C₂ * (((p.1 + p.2 : ℕ) + 1 : ℝ) * limitg (p.1 + p.2)) * limitg (p.1 + p.2) := by ring
        _ ≤ C₁ / L * S * C₂ * (1 / √L) * limitg p.1 := by
          have := limitg_anti (by omega : p.1 ≤ p.1 + p.2)
          gcongr
        _ = _ := by field_simp
    · have : limitU b m a r L p = 0 := ite_eq_right h
      rw [this, abs_zero, zero_mul]
      split_ifs <;> positivity

end LowerDegrees
