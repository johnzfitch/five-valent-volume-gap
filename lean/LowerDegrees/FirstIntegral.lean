/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.2: the integral of the frozen test over
`1/2 ≤ s ≤ 1 - 1/N`.
-/
import LowerDegrees.FirstConst

namespace LowerDegrees

open Finset intervalIntegral

/-- `∫₀¹ s^{2j} (1 - s²)^μ ds`. -/
noncomputable def fstJ (μ j : ℕ) : ℝ := ∫ s in (0 : ℝ)..1, s ^ (2 * j) * (1 - s ^ 2) ^ μ

theorem fstJ_succ (μ j : ℕ) : fstJ μ (j + 1) * (2 * j + 2 * μ + 3) = fstJ μ j * (2 * j + 1) := by
  have h : ∫ s in (0 : ℝ)..1, ((2 * j + 1) * (s ^ (2 * j) * (1 - s ^ 2) ^ μ) -
      (2 * j + 2 * μ + 3) * (s ^ (2 * (j + 1)) * (1 - s ^ 2) ^ μ)) =
      1 ^ (2 * j + 1) * (1 - 1 ^ 2) ^ (μ + 1) - 0 ^ (2 * j + 1) * (1 - 0 ^ 2) ^ (μ + 1) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => s ^ (2 * j + 1) * (1 - s ^ 2) ^ (μ + 1))
      (fun s _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have d1 := hasDerivAt_pow (2 * j + 1) s
    have d2 := ((hasDerivAt_pow 2 s).const_sub 1).pow (μ + 1)
    refine (d1.mul d2).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Pi.pow_apply]
    push_cast; ring
  rw [integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), integral_const_mul, integral_const_mul] at h
  unfold fstJ
  simp at h
  linarith

theorem fstJ_pos (μ : ℕ) : 0 < fstJ μ 0 := by
  refine intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _) (fun s hs => ?_) one_pos
  have : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  exact mul_pos (pow_pos hs.1 _) (pow_pos this _)

theorem fstJ_d (μ j : ℕ) : fstd (μ + 1) j * fstJ μ j = fstJ μ 0 * fstd 0 j := by
  induction j with
  | zero => rw [fstd_zero, fstd_zero]; ring
  | succ j ih =>
    have h1 := fstJ_succ μ j
    have h2 := fstd_succ (μ + 1) j
    have h3 := fstd_succ 0 j
    push_cast at h2 h3
    have a : (0 : ℝ) < ((j : ℝ) + 1) * (2 * j + 2 * μ + 3) := by positivity
    refine mul_right_cancel₀ a.ne' ?_
    linear_combination (fstJ μ (j + 1) * (2 * j + 2 * μ + 3)) * h2 +
      fstd (μ + 1) j * (j + (μ + 1) + 1 / 2) * h1 + (2 * j + 1) * (j + μ + 3 / 2) * ih -
      fstJ μ 0 * (2 * j + 2 * μ + 3) * h3

theorem fstJ_next (μ j : ℕ) : fstJ (μ + 1) j * (2 * j + 2 * μ + 3) = fstJ μ j * (2 * μ + 2) := by
  have e : fstJ (μ + 1) j = fstJ μ j - fstJ μ (j + 1) := by
    unfold fstJ
    rw [← integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    congr 1; funext s; ring
  have := fstJ_succ μ j
  rw [e]; linear_combination -this

/-- The frozen test function, a polynomial in `s`. -/
noncomputable def fstg0 (m i : ℕ) (s : ℝ) : ℝ := fstζ m i / fstd m i * fstG m s i

theorem fstg0_cont (m i : ℕ) : Continuous (fstg0 m i) := by unfold fstg0 fstG; fun_prop

theorem fstg0_nonneg {m : ℕ} (hm : 1 ≤ m) (i : ℕ) (s : ℝ) : 0 ≤ fstg0 m i s :=
  mul_nonneg (div_pos (fstζ_pos hm i) (fstd_pos m i)).le
    (sum_nonneg fun j _ => mul_nonneg (mul_pos (fstd_pos m _) (fstd_pos m _)).le ((even_two_mul j).pow_nonneg s))

theorem fstg0_le {m : ℕ} (hm : 1 ≤ m) (i : ℕ) (s : ℝ) :
    fstg0 m i s ≤ Real.exp (2 * m ^ 2) * ∑ j ∈ range (i + 1), fstd m j * s ^ (2 * j) := by
  have p := fstd_pos m i
  have z := fstζ_pos hm i
  unfold fstg0 fstG
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have d := fstd_mono hm (Nat.sub_le i j)
  have q := (even_two_mul j).pow_nonneg s
  have dj := fstd_pos m j
  calc _ = fstζ m i * (fstd m j * s ^ (2 * j)) * (fstd m (i - j) / fstd m i) := by ring
    _ ≤ fstζ m i * (fstd m j * s ^ (2 * j)) * 1 :=
        mul_le_mul_of_nonneg_left ((div_le_one p).2 d) (by positivity)
    _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (fstζ_le hm i) (by positivity)

section
variable {μ : ℕ}

/-- The full integral is exact. -/
theorem fst_full (μ i : ℕ) : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s = fstJ μ 0 * fstA (μ + 1) i := by
  have e : ∀ s : ℝ, (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s = ∑ j ∈ range (i + 1),
      (fstζ (μ + 1) i / fstd (μ + 1) i * (fstd (μ + 1) j * fstd (μ + 1) (i - j))) *
        (s ^ (2 * j) * (1 - s ^ 2) ^ μ) := by
    intro s; unfold fstg0 fstG; rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  simp only [integral_const_mul]
  unfold fstA fstS
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have := fstJ_d μ j
  unfold fstJ at this ⊢
  linear_combination (fstζ (μ + 1) i / fstd (μ + 1) i * fstd (μ + 1) (i - j)) * this

theorem fst_int {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ s ∈ Set.Icc x y, f s ≤ g s) : ∫ s in x..y, f s ≤ ∫ s in x..y, g s :=
  integral_mono_on hxy (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

/-- The part `s ≤ 1/2`. -/
theorem fst_left (μ i : ℕ) : ∫ s in (0 : ℝ)..(1 / 2), (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s ≤
    Real.exp (2 * ((μ + 1 : ℕ) : ℝ) ^ 2) * fstd (μ + 1) (μ + 1) := by
  have hm : 1 ≤ μ + 1 := by omega
  have p := fstd_pos (μ + 1) (μ + 1)
  have h : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s ≤
      2 * (Real.exp (2 * ((μ + 1 : ℕ) : ℝ) ^ 2) * fstd (μ + 1) (μ + 1)) := by
    intro s hs
    have g := fstg0_le hm i s
    have a0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have a1 : (1 - s ^ 2) ^ μ ≤ 1 := pow_le_one₀ a0 (by nlinarith [sq_nonneg s])
    have b : ∑ j ∈ range (i + 1), fstd (μ + 1) j * s ^ (2 * j) ≤ 2 * fstd (μ + 1) (μ + 1) := by
      calc _ ≤ ∑ j ∈ range (i + 1), fstd (μ + 1) (μ + 1) * (1 / 2) ^ j := by
            refine sum_le_sum fun j _ => ?_
            have s2 : s ^ 2 ≤ 1 / 4 := by nlinarith [hs.1, hs.2]
            calc _ ≤ fstd (μ + 1) (μ + 1) * 2 ^ j * (1 / 4) ^ j := by
                  rw [pow_mul]
                  exact mul_le_mul (fstd_geom hm j) (pow_le_pow_left₀ (sq_nonneg s) s2 j) (by positivity)
                    (by positivity)
              _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
        _ = fstd (μ + 1) (μ + 1) * ∑ j ∈ range (i + 1), (1 / 2 : ℝ) ^ j := by rw [mul_sum]
        _ ≤ fstd (μ + 1) (μ + 1) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) p.le
        _ = _ := by ring
    calc _ ≤ 1 * fstg0 (μ + 1) i s := mul_le_mul_of_nonneg_right a1 (fstg0_nonneg hm i s)
      _ ≤ _ := by
          rw [one_mul]; refine g.trans ((mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans (le_of_eq (by ring)))
  have c := fstg0_cont (μ + 1) i
  refine (fst_int (by fun_prop) continuous_const (by norm_num) h).trans (le_of_eq ?_)
  rw [integral_const, smul_eq_mul]; ring

/-- The part `s ≥ 1 - ρ`. -/
theorem fst_right (μ : ℕ) {i : ℕ} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) (hi : ρ * (i + 1) ≤ 2) :
    ∫ s in (1 - ρ)..1, (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s ≤
      Real.exp (2 * ((μ + 1 : ℕ) : ℝ) ^ 2) * (2 * 8 ^ (μ + 1)) * (ρ * (i + 1) * √((i : ℝ) + 1)) := by
  have hm : 1 ≤ μ + 1 := by omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp (2 * ((μ + 1 : ℕ) : ℝ) ^ 2) := ⟨_, rfl⟩
  have Z0 : 0 < Z := hZ ▸ Real.exp_pos _
  have n0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have D : ∑ j ∈ range (i + 1), fstd (μ + 1) j ≤ (2 * ((i : ℝ) + 1)) ^ (μ + 1) * (2 * √((i : ℝ) + 1)) := by
    have ps := firstP_sum (i + 1)
    push_cast at ps
    calc _ ≤ ∑ j ∈ range (i + 1), (2 * ((i : ℝ) + 1)) ^ (μ + 1) * firstP j := by
          refine sum_le_sum fun j hj => (fstd_le _ j).trans ?_
          have : (j : ℝ) ≤ i := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
          exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) (fstd_half j) (fstd_pos 0 j).le
            (by positivity)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ps (by positivity)
  have h : ∀ s ∈ Set.Icc (1 - ρ) 1, (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s ≤
      (2 * ρ) ^ μ * (Z * ((2 * ((i : ℝ) + 1)) ^ (μ + 1) * (2 * √((i : ℝ) + 1)))) := by
    intro s hs
    have g := fstg0_le hm i s
    rw [← hZ] at g
    have s0 : 0 ≤ s := by linarith [hs.1]
    have a0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.2]
    have a1 : 1 - s ^ 2 ≤ 2 * ρ := by nlinarith [hs.1, hs.2]
    have b : ∑ j ∈ range (i + 1), fstd (μ + 1) j * s ^ (2 * j) ≤ ∑ j ∈ range (i + 1), fstd (μ + 1) j :=
      sum_le_sum fun j _ => mul_le_of_le_one_right (fstd_pos _ j).le (pow_le_one₀ s0 hs.2)
    exact mul_le_mul (pow_le_pow_left₀ a0 a1 μ) (g.trans (mul_le_mul_of_nonneg_left (b.trans D) Z0.le))
      (fstg0_nonneg hm i s) (by positivity)
  have c := fstg0_cont (μ + 1) i
  refine (fst_int (by fun_prop) continuous_const (by linarith) h).trans ?_
  rw [integral_const, smul_eq_mul, ← hZ]
  have e : (1 - (1 - ρ)) * ((2 * ρ) ^ μ * (Z * ((2 * ((i : ℝ) + 1)) ^ (μ + 1) * (2 * √((i : ℝ) + 1))))) =
      Z * (2 * √((i : ℝ) + 1)) * (2 * (ρ * (i + 1))) * ((4 * (ρ * (i + 1))) ^ μ) := by
    rw [show 4 * (ρ * ((i : ℝ) + 1)) = 2 * ρ * (2 * (i + 1)) by ring, mul_pow (2 * ρ), pow_succ]; ring
  rw [e]
  have x0 : 0 ≤ ρ * ((i : ℝ) + 1) := by positivity
  have q : (4 * (ρ * ((i : ℝ) + 1))) ^ μ ≤ 8 ^ μ := pow_le_pow_left₀ (by positivity) (by linarith) μ
  refine (mul_le_mul_of_nonneg_left q (by positivity)).trans ?_
  have : 0 ≤ Z * (ρ * (i + 1) * √((i : ℝ) + 1)) * 8 ^ μ := by positivity
  rw [pow_succ]; linarith

/-- The cut integral. -/
noncomputable def fstCut (μ i : ℕ) (ρ : ℝ) : ℝ := ∫ s in (1 / 2 : ℝ)..(1 - ρ), (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s

theorem fstCut_nonneg (μ i : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) : 0 ≤ fstCut μ i ρ := by
  refine integral_nonneg (by linarith) fun s hs => mul_nonneg (pow_nonneg ?_ μ) (fstg0_nonneg (by omega) i s)
  nlinarith [hs.1, hs.2]

theorem fstCut_split (μ i : ℕ) (ρ : ℝ) : fstCut μ i ρ = fstJ μ 0 * fstA (μ + 1) i -
    (∫ s in (0 : ℝ)..(1 / 2), (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s) -
      ∫ s in (1 - ρ)..1, (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s := by
  have c := fstg0_cont (μ + 1) i
  have I : ∀ x y : ℝ, IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s) MeasureTheory.volume x y :=
    fun x y => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← fst_full, ← integral_add_adjacent_intervals (I 0 (1 / 2)) (I (1 / 2) 1),
    ← integral_add_adjacent_intervals (I (1 / 2) (1 - ρ)) (I (1 - ρ) 1)]
  unfold fstCut; ring

/-- For every `i` the cut integral is `O(√N)`. -/
theorem fstCut_far (μ i : ℕ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1 / 2) : fstCut μ i ρ ≤
    Real.exp (2 * ((μ + 1 : ℕ) : ℝ) ^ 2) * (fstJ μ 0 * (μ + 1)) * (8 * √(1 / ρ)) := by
  have hm : 1 ≤ μ + 1 := by omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp (2 * ((μ + 1 : ℕ) : ℝ) ^ 2) := ⟨_, rfl⟩
  have Z0 : 0 < Z := hZ ▸ Real.exp_pos _
  have J0 := fstJ_pos μ
  have c := fstg0_cont (μ + 1) i
  have step1 : fstCut μ i ρ ≤ ∑ j ∈ range (i + 1), Z * fstd (μ + 1) j *
      ∫ s in (1 / 2 : ℝ)..(1 - ρ), s ^ (2 * j) * (1 - s ^ 2) ^ μ := by
    have : fstCut μ i ρ ≤ ∫ s in (1 / 2 : ℝ)..(1 - ρ), ∑ j ∈ range (i + 1),
        Z * fstd (μ + 1) j * (s ^ (2 * j) * (1 - s ^ 2) ^ μ) := by
      refine fst_int (by fun_prop) (by fun_prop) (by linarith) fun s hs => ?_
      have a0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have g := fstg0_le hm i s
      rw [← hZ] at g
      refine (mul_le_mul_of_nonneg_left g (pow_nonneg a0 μ)).trans (le_of_eq ?_)
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
    refine this.trans (le_of_eq ?_)
    rw [integral_finsetSum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    simp only [integral_const_mul]
  have sub : ∀ ν j : ℕ, ∫ s in (1 / 2 : ℝ)..(1 - ρ), s ^ (2 * j) * (1 - s ^ 2) ^ ν ≤ fstJ ν j := by
    intro ν j
    refine integral_mono_interval (by norm_num) (by linarith) (by linarith) ?_
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have a0 : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    exact mul_nonneg ((even_two_mul j).pow_nonneg s) (pow_nonneg a0 ν)
  have step2 : ∀ j ∈ range (i + 1), Z * fstd (μ + 1) j *
      (∫ s in (1 / 2 : ℝ)..(1 - ρ), s ^ (2 * j) * (1 - s ^ 2) ^ μ) ≤
        Z * (fstJ μ 0 * (μ + 1)) * firstQ (1 / ρ) j := by
    intro j _
    have dp := fstd_pos (μ + 1) j
    have d0 := fstd_half j
    have pj := firstP_pos j
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have μ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
    unfold firstQ
    split_ifs with hc
    · have t := mul_le_mul_of_nonneg_left (sub μ j) (by positivity : 0 ≤ Z * fstd (μ + 1) j)
      refine t.trans ?_
      calc _ = Z * (fstJ μ 0 * fstd 0 j) := by rw [← fstJ_d]; ring
        _ ≤ Z * (fstJ μ 0 * firstP j) := by gcongr
        _ ≤ Z * (fstJ μ 0 * firstP j) * (μ + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
        _ = _ := by ring
    · have t1 : ∫ s in (1 / 2 : ℝ)..(1 - ρ), s ^ (2 * j) * (1 - s ^ 2) ^ μ ≤ 1 / ρ * fstJ (μ + 1) j := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub (μ + 1) j) (by positivity))
        rw [← integral_const_mul]
        refine fst_int (by fun_prop) (by fun_prop) (by linarith) fun s hs => ?_
        have a0 : ρ ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        have a1 : 0 ≤ s ^ (2 * j) * (1 - s ^ 2) ^ μ :=
          mul_nonneg ((even_two_mul j).pow_nonneg s) (pow_nonneg (by linarith) μ)
        have a2 : 1 ≤ 1 / ρ * (1 - s ^ 2) := by rw [one_div, ← div_eq_inv_mul, one_le_div h0]; exact a0
        calc _ ≤ s ^ (2 * j) * (1 - s ^ 2) ^ μ * (1 / ρ * (1 - s ^ 2)) := le_mul_of_one_le_right a1 a2
          _ = _ := by rw [pow_succ]; ring
      have n := fstJ_next μ j
      have t2 : fstJ (μ + 1) j ≤ fstJ μ j * ((μ + 1) * (1 / ((j : ℝ) + 1))) := by
        have Jp : 0 ≤ fstJ μ j := by
          have := fstJ_d μ j
          have q : 0 < fstJ μ 0 * fstd 0 j := mul_pos J0 (fstd_pos 0 j)
          rw [← this] at q
          exact (pos_of_mul_pos_right q dp.le).le
        have e : fstJ (μ + 1) j = fstJ μ j * ((2 * μ + 2) / (2 * j + 2 * μ + 3)) := by
          rw [← mul_div_assoc, ← n]; field_simp
        rw [e]
        refine mul_le_mul_of_nonneg_left ?_ Jp
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg μ0 j0, mul_nonneg μ0 μ0]
      calc _ ≤ Z * fstd (μ + 1) j * (1 / ρ * (fstJ μ j * ((μ + 1) * (1 / ((j : ℝ) + 1))))) := by
            refine mul_le_mul_of_nonneg_left (t1.trans ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left t2 (by positivity)
        _ = Z * (fstJ μ 0 * fstd 0 j) * (1 / ρ * ((μ + 1) * (1 / ((j : ℝ) + 1)))) := by rw [← fstJ_d]; ring
        _ ≤ Z * (fstJ μ 0 * firstP j) * (1 / ρ * ((μ + 1) * (1 / ((j : ℝ) + 1)))) := by gcongr
        _ = _ := by ring
  rw [← hZ]
  refine step1.trans ((sum_le_sum step2).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (firstQ_sum (by positivity) _) (by positivity)

/-- **(3.8)** for the frozen model. -/
theorem fstCut_near (μ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 / 2 → ρ * (i + 1) ≤ 2 →
    |fstCut μ i ρ / (fstJ μ 0 * fstκ (μ + 1)) - √((i : ℝ) + 1)| ≤ C * (1 + ρ * (i + 1) * √((i : ℝ) + 1)) := by
  have J0 := fstJ_pos μ
  have κ0 := fstκ_pos (μ + 1)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp (2 * ((μ + 1 : ℕ) : ℝ) ^ 2) := ⟨_, rfl⟩
  have Z0 : 0 < Z := hZ ▸ Real.exp_pos _
  have dp := fstd_pos (μ + 1) (μ + 1)
  have q0 : 0 < fstJ μ 0 * fstκ (μ + 1) := by positivity
  refine ⟨((μ + 1 : ℕ) : ℝ) ^ 2 + Z * fstd (μ + 1) (μ + 1) / (fstJ μ 0 * fstκ (μ + 1)) +
    Z * (2 * 8 ^ (μ + 1)) / (fstJ μ 0 * fstκ (μ + 1)), by positivity, fun i ρ h0 h1 hi => ?_⟩
  have A := fstA_near (m := μ + 1) (by omega) i
  have L := fst_left μ i
  have R := fst_right μ h0 h1 hi
  rw [← hZ] at L R
  have hint : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → 0 ≤ ∫ s in x..y, (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s :=
    fun x y hx hxy hy => integral_nonneg hxy fun s hs =>
      mul_nonneg (pow_nonneg (by nlinarith [hs.1, hs.2]) μ) (fstg0_nonneg (by omega) i s)
  have L0 := hint 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
  have R0 := hint (1 - ρ) 1 (by linarith) (by linarith) le_rfl
  rw [fstCut_split]
  obtain ⟨l, hl⟩ : ∃ l, l = ∫ s in (0 : ℝ)..(1 / 2), (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = ∫ s in (1 - ρ)..1, (1 - s ^ 2) ^ μ * fstg0 (μ + 1) i s := ⟨_, rfl⟩
  rw [← hl] at L L0 ⊢
  rw [← ht] at R R0 ⊢
  have e : (fstJ μ 0 * fstA (μ + 1) i - l - t) / (fstJ μ 0 * fstκ (μ + 1)) - √((i : ℝ) + 1) =
      (fstA (μ + 1) i / fstκ (μ + 1) - √((i : ℝ) + 1)) - l / (fstJ μ 0 * fstκ (μ + 1)) -
        t / (fstJ μ 0 * fstκ (μ + 1)) := by field_simp; ring
  rw [e]
  have x0 : 0 ≤ ρ * ((i : ℝ) + 1) * √((i : ℝ) + 1) := by positivity
  obtain ⟨x, hx⟩ : ∃ x, x = ρ * ((i : ℝ) + 1) * √((i : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hx] at R x0 ⊢
  have L' : l / (fstJ μ 0 * fstκ (μ + 1)) ≤ Z * fstd (μ + 1) (μ + 1) / (fstJ μ 0 * fstκ (μ + 1)) :=
    div_le_div_of_nonneg_right L q0.le
  have R' : t / (fstJ μ 0 * fstκ (μ + 1)) ≤ Z * (2 * 8 ^ (μ + 1)) / (fstJ μ 0 * fstκ (μ + 1)) * x :=
    (div_le_div_of_nonneg_right R q0.le).trans (le_of_eq (by ring))
  have L0' : 0 ≤ l / (fstJ μ 0 * fstκ (μ + 1)) := by positivity
  have R0' : 0 ≤ t / (fstJ μ 0 * fstκ (μ + 1)) := by positivity
  have A' : ((μ + 1 : ℕ) : ℝ) ^ 2 * firstP i ≤ ((μ + 1 : ℕ) : ℝ) ^ 2 :=
    mul_le_of_le_one_right (by positivity) (firstP_le_one i)
  obtain ⟨a1, a2⟩ := abs_le.1 (A.trans A')
  have y1 : 0 ≤ ((μ + 1 : ℕ) : ℝ) ^ 2 * x := by positivity
  have y2 : 0 ≤ Z * fstd (μ + 1) (μ + 1) / (fstJ μ 0 * fstκ (μ + 1)) * x := by positivity
  have y3 : 0 ≤ Z * (2 * 8 ^ (μ + 1)) / (fstJ μ 0 * fstκ (μ + 1)) := by positivity
  have y4 : 0 ≤ Z * fstd (μ + 1) (μ + 1) / (fstJ μ 0 * fstκ (μ + 1)) := by positivity
  have y5 : 0 ≤ Z * (2 * 8 ^ (μ + 1)) / (fstJ μ 0 * fstκ (μ + 1)) * x := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

end LowerDegrees
