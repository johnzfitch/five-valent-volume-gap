/-
"Square-root growth for four outer spins of bounded diameter", Section 5, Lemma (wave): the entries of the Chebyshev
polynomials of the chain as integrals, their recurrence, their support, and Bessel's inequality on an interval.
-/
import SquareRootGrowth.DiamBaseOrth

namespace SquareRootGrowth.Diam.Wave

open MeasureTheory (volume)
open intervalIntegral Finset Polynomial

variable {M : ℕ}

/-- `U_t(cos θ)`. -/
noncomputable def ch (t : ℤ) (θ : ℝ) : ℝ := (Chebyshev.U ℝ t).eval (Real.cos θ)

lemma ch_cont (t : ℤ) : Continuous (ch t) := (Chebyshev.U ℝ t).continuous.comp Real.continuous_cos
lemma ch_rec (t : ℤ) (θ : ℝ) : ch (t + 1) θ + ch (t - 1) θ = 2 * Real.cos θ * ch t θ := by
  unfold ch; rw [Chebyshev.U_add_one]; simp
lemma ch_zero (θ : ℝ) : ch 0 θ = 1 := by simp [ch]
lemma ch_neg_one (θ : ℝ) : ch (-1) θ = 0 := by simp [ch]

lemma ch_le (t : ℕ) (θ : ℝ) : |ch t θ| ≤ t + 1 := by
  induction t with
  | zero => simp [ch_zero]
  | succ t ih =>
    have h := congrArg (eval (Real.cos θ)) (Chebyshev.U_eq_X_mul_U_add_T (R := ℝ) (t : ℤ))
    have e : ch ((t + 1 : ℕ) : ℤ) θ = Real.cos θ * ch t θ + Real.cos (((t + 1 : ℕ) : ℤ) * θ) := by
      unfold ch; push_cast; rw [h]
      have := Chebyshev.T_real_cos θ ((t : ℤ) + 1)
      push_cast at this
      simp [this]
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := Real.abs_cos_le_one θ
    have h2 := Real.abs_cos_le_one (((t + 1 : ℕ) : ℤ) * θ)
    have h3 : |Real.cos θ| * |ch t θ| ≤ 1 * (t + 1) := by gcongr
    push_cast at *; linarith

lemma ch_sin (t : ℤ) (θ : ℝ) : |ch t θ| * |Real.sin θ| ≤ 1 := by
  rw [← abs_mul]; unfold ch; rw [Chebyshev.U_real_cos]; exact Real.abs_sin_le_one _

/-- The entries of `U_t` of the chain. -/
noncomputable def ker (M : ℕ) (t z y : ℤ) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, ph M z θ * ph M y θ * ch t θ) / kM M

lemma ker_int (t z y : ℤ) (a b : ℝ) : IntervalIntegrable (fun θ => ph M z θ * ph M y θ * ch t θ) volume a b :=
  (((ph_cont z).mul (ph_cont y)).mul (ch_cont t)).intervalIntegrable _ _

lemma ker_symm (t z y : ℤ) : ker M t z y = ker M t y z := by
  unfold ker; congr 2; funext θ; ring

/-- The recurrence in the second index. -/
lemma ker_rec (t z y : ℤ) : ker M (t + 1) z y + ker M (t - 1) z y =
    2 * al M (y + 1) * ker M t z (y + 1) + 2 * al M y * ker M t z (y - 1) := by
  unfold ker
  rw [← add_div, mul_div_assoc', mul_div_assoc', ← add_div]
  congr 1
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (ker_int _ _ _ _ _) (ker_int _ _ _ _ _),
    ← intervalIntegral.integral_add ((ker_int _ _ _ _ _).const_mul _) ((ker_int _ _ _ _ _).const_mul _)]
  congr 1; funext θ
  linear_combination ph M z θ * ph M y θ * ch_rec t θ - 2 * ph M z θ * ch t θ * ph_rec (M := M) y θ

/-- The recurrence in the first index. -/
lemma ker_rec' (t z y : ℤ) : ker M (t + 1) z y + ker M (t - 1) z y =
    2 * al M (z + 1) * ker M t (z + 1) y + 2 * al M z * ker M t (z - 1) y := by
  rw [ker_symm, ker_symm _ z, ker_rec, ker_symm _ y, ker_symm _ y]

lemma ker_neg_one (z y : ℤ) : ker M (-1) z y = 0 := by unfold ker; simp [ch_neg_one]

lemma ip_all (z y : ℤ) : ip M z y = if z = y ∧ 0 ≤ y then kM M else 0 := by
  by_cases hy : y < 0
  · rw [ite_eq_right (by omega)]; unfold ip; simp [ph_neg hy]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = n := ⟨y.toNat, by omega⟩
    rw [ip_eq]; simp

lemma ker_zero (z y : ℤ) : ker M 0 z y = if z = y ∧ 0 ≤ y then 1 else 0 := by
  have h := ip_all (M := M) z y
  unfold ker; simp only [ch_zero, mul_one]
  unfold ip at h; rw [h]
  split_ifs
  · exact div_self (kM_pos M).ne'
  · exact zero_div _

/-- **The cone.** -/
lemma ker_cone (t : ℕ) (z y : ℤ) (h : (t : ℤ) - 1 < |z - y|) : ker M (t - 1) z y = 0 := by
  induction t using Nat.strong_induction_on generalizing y with
  | _ t ih =>
    match t with
    | 0 => simpa using ker_neg_one z y
    | 1 =>
      have : z ≠ y := by rintro rfl; simp at h
      simp only [Nat.cast_one, sub_self]; rw [ker_zero, ite_eq_right (by tauto)]
    | t + 2 =>
      have r := ker_rec (M := M) t z y
      push_cast at h ⊢
      have h0 := ih t (by omega) y (by omega)
      have h1 := ih (t + 1) (by omega) (y + 1) (by
        push_cast; rcases abs_cases (z - y) with g | g <;> rcases abs_cases (z - (y + 1)) with g' | g' <;> omega)
      have h2 := ih (t + 1) (by omega) (y - 1) (by
        push_cast; rcases abs_cases (z - y) with g | g <;> rcases abs_cases (z - (y - 1)) with g' | g' <;> omega)
      push_cast at h1 h2
      rw [add_sub_cancel_right] at h1 h2
      rw [h0, h1, h2] at r
      rw [show (t : ℤ) + 2 - 1 = t + 1 by ring]; linarith

/-! ### Bessel's inequality -/

lemma ph_sq_le (z : ℤ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 Real.pi) : ph M z θ ^ 2 ≤ cM M := by
  have hc := cM_pos M
  by_cases hz : z < 0
  · rw [ph_neg hz]; simpa using hc.le
  have hs := Real.sin_nonneg_of_mem_Icc hθ
  unfold ph; rw [ite_eq_right hz, mul_pow, ← pow_mul, mul_comm (M + 1) 2, pow_mul, Real.sq_sqrt hs]
  rcases hs.eq_or_lt with h | h
  · rw [← h]; simpa using hc.le
  · exact sup_bound h (by have := Real.sin_sq_add_cos_sq θ; linarith) _

lemma bessel {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) {g : ℝ → ℝ} (hg : Continuous g) (A : Finset ℤ) :
    ∑ y ∈ A, (∫ θ in a..b, g θ * ph M y θ) ^ 2 ≤ kM M * ∫ θ in a..b, g θ ^ 2 := by
  have hκ := kM_pos M
  set I : ℤ → ℝ := fun y => ∫ θ in a..b, g θ * ph M y θ with hI
  let S : ℝ → ℝ := fun θ => ∑ y ∈ A, I y * ph M y θ
  have hS : Continuous S := continuous_finsetSum _ fun y _ => (ph_cont y).const_mul _
  have ig : ∀ {f : ℝ → ℝ} (_ : Continuous f) (u v : ℝ), IntervalIntegrable f volume u v :=
    fun hf u v => hf.intervalIntegrable u v
  have h1 : ∫ θ in a..b, g θ * S θ = ∑ y ∈ A, I y ^ 2 := by
    have : ∀ θ, g θ * S θ = ∑ y ∈ A, I y * (g θ * ph M y θ) := fun θ => by
      simp only [S]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    simp only [this]
    have i1 : ∀ y ∈ A, IntervalIntegrable (fun θ => I y * (g θ * ph M y θ)) volume a b :=
      fun y _ => ig ((hg.mul (ph_cont y)).const_mul _) _ _
    rw [intervalIntegral.integral_finsetSum i1]
    exact sum_congr rfl fun y _ => by rw [intervalIntegral.integral_const_mul, sq]
  have h2 : ∫ θ in (0 : ℝ)..Real.pi, S θ ^ 2 ≤ kM M * ∑ y ∈ A, I y ^ 2 := by
    have : ∀ θ, S θ ^ 2 = ∑ y ∈ A, ∑ z ∈ A, I y * I z * (ph M y θ * ph M z θ) := fun θ => by
      simp only [S]; rw [sq, sum_mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp only [this]
    have i2 : ∀ y z, Continuous fun θ => I y * I z * (ph M y θ * ph M z θ) :=
      fun y z => ((ph_cont y).mul (ph_cont z)).const_mul _
    have i1 : ∀ y ∈ A, IntervalIntegrable (fun θ => ∑ z ∈ A, I y * I z * (ph M y θ * ph M z θ)) volume 0 Real.pi :=
      fun y _ => ig (continuous_finsetSum _ fun z _ => i2 y z) _ _
    rw [intervalIntegral.integral_finsetSum i1, mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [intervalIntegral.integral_finsetSum fun z _ => ig (i2 y z) _ _]
    have e : ∀ z ∈ A, ∫ θ in (0 : ℝ)..Real.pi, I y * I z * (ph M y θ * ph M z θ) =
        if y = z then (if 0 ≤ z then kM M * I y ^ 2 else 0) else 0 := fun z _ => by
      rw [intervalIntegral.integral_const_mul]
      have := ip_all (M := M) y z
      unfold ip at this; rw [this]
      by_cases h : y = z
      · subst h; by_cases h' : 0 ≤ y <;> simp [h']; ring
      · simp [h]
    rw [sum_congr rfl e, sum_ite_eq, ite_eq_left hy]
    split_ifs
    · exact le_rfl
    · positivity
  have h3 : ∫ θ in a..b, S θ ^ 2 ≤ ∫ θ in (0 : ℝ)..Real.pi, S θ ^ 2 :=
    intervalIntegral.integral_mono_interval ha hab hb (Filter.Eventually.of_forall fun θ => sq_nonneg (S θ)) (ig (hS.pow 2) _ _)
  have h4 : 0 ≤ ∫ θ in a..b, (kM M * g θ - S θ) ^ 2 := intervalIntegral.integral_nonneg hab fun θ _ => sq_nonneg _
  have h5 : ∫ θ in a..b, (kM M * g θ - S θ) ^ 2 =
      kM M ^ 2 * (∫ θ in a..b, g θ ^ 2) - 2 * kM M * (∫ θ in a..b, g θ * S θ) + ∫ θ in a..b, S θ ^ 2 := by
    have i1 : IntervalIntegrable (fun θ => kM M ^ 2 * g θ ^ 2) volume a b := ig ((hg.pow 2).const_mul _) _ _
    have i2 : IntervalIntegrable (fun θ => 2 * kM M * (g θ * S θ)) volume a b := ig ((hg.mul hS).const_mul _) _ _
    have i3 : IntervalIntegrable (fun θ => S θ ^ 2) volume a b := ig (hS.pow 2) _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_add (i1.sub i2) i3]
    congr 1; funext θ; ring
  rw [h1] at h5
  have h6 : kM M * ∑ y ∈ A, I y ^ 2 ≤ kM M * (kM M * ∫ θ in a..b, g θ ^ 2) := by
    have : 0 ≤ kM M ^ 2 * (∫ θ in a..b, g θ ^ 2) - 2 * kM M * ∑ y ∈ A, I y ^ 2 + kM M * ∑ y ∈ A, I y ^ 2 := by linarith
    linarith
  exact le_of_mul_le_mul_left h6 hκ

/-- One piece of the integral: the sup bound and the square sum. -/
lemma piece {a b H : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi) (t z : ℤ) (_hH : 0 ≤ H)
    (h : ∀ θ ∈ Set.Icc a b, |ch t θ| ≤ H) (A : Finset ℤ) :
    (∀ y, |∫ θ in a..b, ph M z θ * ph M y θ * ch t θ| ≤ cM M * H * (b - a)) ∧
      ∑ y ∈ A, (∫ θ in a..b, ph M z θ * ph M y θ * ch t θ) ^ 2 ≤ kM M * (cM M * H ^ 2 * (b - a)) := by
  have hc := cM_pos M
  have hsub : ∀ θ ∈ Set.Icc a b, θ ∈ Set.Icc (0 : ℝ) Real.pi := fun θ hθ => ⟨ha.trans hθ.1, hθ.2.trans hb⟩
  constructor
  · intro y
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun θ => ph M z θ * ph M y θ * ch t θ) (C := cM M * H) (fun θ hθ => by
        rw [Set.uIoc_of_le hab] at hθ
        have hθ' : θ ∈ Set.Icc a b := ⟨hθ.1.le, hθ.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := ph_sq_le (M := M) z (hsub θ hθ')
        have h2 := ph_sq_le (M := M) y (hsub θ hθ')
        have h3 : |ph M z θ * ph M y θ| ≤ cM M := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg (ph M z θ - ph M y θ), sq_nonneg (ph M z θ + ph M y θ)]
        exact mul_le_mul h3 (h θ hθ') (abs_nonneg _) hc.le)
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at this
  · have h1 := bessel (M := M) ha hab hb (g := fun θ => ph M z θ * ch t θ) ((ph_cont z).mul (ch_cont t)) A
    have e : ∀ y, ∫ θ in a..b, ph M z θ * ph M y θ * ch t θ = ∫ θ in a..b, ph M z θ * ch t θ * ph M y θ := fun y => by
      congr 1; funext θ; ring
    simp only [e]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (kM_pos M).le)
    have h2 := intervalIntegral.integral_mono_on (μ := volume) hab (f := fun θ => (ph M z θ * ch t θ) ^ 2) (g := fun _ => cM M * H ^ 2)
      ((((ph_cont z).mul (ch_cont t)).pow 2).intervalIntegrable _ _) intervalIntegrable_const (fun θ hθ => by
        have h3 := ph_sq_le (M := M) z (hsub θ hθ)
        have h4 : ch t θ ^ 2 ≤ H ^ 2 := sq_le_sq' (abs_le.1 (h θ hθ)).1 (abs_le.1 (h θ hθ)).2
        simp only [mul_pow]
        exact mul_le_mul h3 h4 (sq_nonneg _) hc.le)
    refine h2.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end SquareRootGrowth.Diam.Wave
