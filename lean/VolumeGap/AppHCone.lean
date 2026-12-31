/-
Appendix H: Lemma H.4 (cone).
-/
import VolumeGap.AppHStep

namespace VolumeGap.AppH

open Matrix Finset

variable {n : ℕ} {s : Signs}

/-! ### The hypothesis -/

/-- `y_j ≥ 3x` for `3 ≤ j ≤ n - 1`, for every `n`. -/
theorem three_x_le {j : ℕ} (h3 : 3 ≤ j) (hj : j ≤ n - 1) : 3 * xh n ≤ yh n j := by
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 3 := ⟨j - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b + 4 := ⟨n - a - 4, by omega⟩
  rw [← sq_le_sq₀ (by unfold xh; positivity) (yh_nonneg _), mul_pow, xh_sq, yh_sq (by omega)]
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb : (0 : ℝ) ≤ b := by positivity
  push_cast
  rw [← sub_nonneg]
  have : 0 ≤ ((a : ℝ) ^ 3 * (2 * b + 4) + a ^ 2 * (b ^ 2 + 25 * b + 37) + a * (7 * b ^ 2 + 83 * b + 84) +
      (3 * b ^ 2 + 42 * b)) / 16 := by positivity
  refine this.trans (le_of_eq ?_)
  ring

/-- `t_j = x²/y_j²`. -/
noncomputable def tt (n j : ℕ) : ℝ := xh n ^ 2 / yh n j ^ 2

lemma tt_nonneg (j : ℕ) : 0 ≤ tt n j := by unfold tt; positivity

lemma tt_le {j : ℕ} (h3 : 3 ≤ j) (hj : j ≤ n - 1) : tt n j ≤ 1 / 9 := by
  have hy := yh_pos (n := n) (h := j) (by omega) (by omega)
  have hx : 0 < xh n := xh_pos (by omega)
  have := three_x_le h3 hj
  rw [tt, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- `ε₁, ε₂ ≤ 1/9` on the factors of `𝖳_rest`. -/
theorem eps_le_ninth {i : ℕ} (h2 : 2 ≤ i) (hi : i + 3 ≤ n) : eps1 n s i ≤ 1 / 9 ∧ eps2 n s i ≤ 1 / 9 := by
  obtain ⟨h, h'⟩ := eps_le (n := n) (s := s) (i := i) (by omega)
  exact ⟨h.trans (tt_le (by omega) (by omega)), h'.trans (tt_le (by omega) (by omega))⟩

/-! ### One factor -/

lemma NN_mulVec (i : ℕ) (w : Fin 2 → ℝ) :
    (NN n s i *ᵥ w) 0 = a2 n s (i + 1) * (b1 n s i * w 0 + c1 n s i * w 1) ∧
    (NN n s i *ᵥ w) 1 = b2 n s (i + 1) * (a1 n s i * w 1) + c2 n s (i + 1) * (b1 n s i * w 0 + c1 n s i * w 1) := by
  rw [NN, ← mulVec_mulVec]
  constructor <;> simp [M1, M2, mulVec, dotProduct, Fin.sum_univ_two]

/-- The estimate of one factor on the cone. -/
lemma NN_cone_aux {i : ℕ} (hi : i + 3 ≤ n) {w : Fin 2 → ℝ} (hw : |w 0| ≤ 2 * |w 1|) :
    |(NN n s i *ᵥ w) 0| ≤ |a2 n s (i + 1) * c1 n s i| * (1 + 2 * eps1 n s i) * |w 1| ∧
    |c2 n s (i + 1) * c1 n s i| * (1 - eps2 n s i - 2 * eps1 n s i) * |w 1| ≤ |(NN n s i *ᵥ w) 1| := by
  have hn : 1 ≤ n := by omega
  have hc1 : 0 < |c1 n s i| := by
    rw [abs_pos, c1, a1]
    exact div_ne_zero (neg_ne_zero.2 (div_ne_zero (dY_ne (by omega) (by omega)) (mul_ne_zero (xh_pos hn).ne'
      (uA_ne hn (by omega) (Or.inl rfl))))) (uB_ne (Or.inr (by omega)))
  have hc2 : 0 < |c2 n s (i + 1)| := by
    rw [abs_pos, c2, a2]
    exact div_ne_zero (div_ne_zero (dY_ne (by omega) (by omega)) (mul_ne_zero (xh_pos hn).ne'
      (uA_ne hn (by omega) (Or.inr (by omega))))) (uB_ne (Or.inl rfl))
  have e1 : |b1 n s i| = eps1 n s i * |c1 n s i| := by rw [eps1]; field_simp
  have e2 : |b2 n s (i + 1) * a1 n s i| = eps2 n s i * (|c2 n s (i + 1)| * |c1 n s i|) := by
    rw [eps2, abs_mul (c2 n s (i + 1))]; field_simp
  have e0 : 0 ≤ eps1 n s i := by unfold eps1; positivity
  have hb : |b1 n s i * w 0| ≤ eps1 n s i * |c1 n s i| * (2 * |w 1|) := by
    rw [abs_mul, e1]; gcongr
  obtain ⟨h1, h2⟩ := NN_mulVec (n := n) (s := s) i w
  rw [h1, h2]
  constructor
  · rw [abs_mul, abs_mul]
    calc |a2 n s (i + 1)| * |b1 n s i * w 0 + c1 n s i * w 1|
        ≤ |a2 n s (i + 1)| * (eps1 n s i * |c1 n s i| * (2 * |w 1|) + |c1 n s i| * |w 1|) := by
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul (c1 n s i)]
          gcongr
      _ = _ := by ring
  · have t1 : |c2 n s (i + 1) * c1 n s i * w 1| - |c2 n s (i + 1) * (b1 n s i * w 0)| -
        |b2 n s (i + 1) * a1 n s i * w 1| ≤
        |b2 n s (i + 1) * (a1 n s i * w 1) + c2 n s (i + 1) * (b1 n s i * w 0 + c1 n s i * w 1)| := by
      rw [show b2 n s (i + 1) * (a1 n s i * w 1) + c2 n s (i + 1) * (b1 n s i * w 0 + c1 n s i * w 1) =
        c2 n s (i + 1) * c1 n s i * w 1 - (-(c2 n s (i + 1) * (b1 n s i * w 0))) -
          (-(b2 n s (i + 1) * a1 n s i * w 1)) by ring]
      have k1 := abs_sub_abs_le_abs_sub (c2 n s (i + 1) * c1 n s i * w 1 - (-(c2 n s (i + 1) * (b1 n s i * w 0))))
        (-(b2 n s (i + 1) * a1 n s i * w 1))
      have k2 := abs_sub_abs_le_abs_sub (c2 n s (i + 1) * c1 n s i * w 1) (-(c2 n s (i + 1) * (b1 n s i * w 0)))
      rw [abs_neg] at k1 k2
      linarith
    refine le_trans ?_ t1
    have t2 : |c2 n s (i + 1) * (b1 n s i * w 0)| ≤ |c2 n s (i + 1)| * (eps1 n s i * |c1 n s i| * (2 * |w 1|)) := by
      rw [abs_mul]; gcongr
    rw [abs_mul (b2 n s (i + 1) * a1 n s i), e2, abs_mul (c2 n s (i + 1) * c1 n s i), abs_mul (c2 n s (i + 1)) (c1 n s i)]
    linarith

lemma abs_a2_le {i : ℕ} (hn : 1 ≤ n) (hi : i + 1 ≤ n) : |a2 n s i| ≤ |c2 n s i| := by
  obtain ⟨-, -, -, -, -, h⟩ := step_moduli (n := n) (s := s) i
  rw [h, le_div_iff₀ (beta_true_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (beta_le_one hn _ hi)

/-- **Lemma H.4, the cone**: `|P| ≤ 2|r|` is invariant under each factor `N(i)` of `𝖳_rest`. -/
theorem cone_invariant {i : ℕ} (h2 : 2 ≤ i) (hi : i + 3 ≤ n) {w : Fin 2 → ℝ} (hw : |w 0| ≤ 2 * |w 1|) :
    |(NN n s i *ᵥ w) 0| ≤ 2 * |(NN n s i *ᵥ w) 1| := by
  obtain ⟨h1, h3⟩ := NN_cone_aux (s := s) hi hw
  obtain ⟨e1, e2⟩ := eps_le_ninth (s := s) h2 hi
  have e0 : 0 ≤ eps1 n s i := by unfold eps1; positivity
  refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h3 zero_le_two))
  have h4 : |a2 n s (i + 1) * c1 n s i| ≤ |c2 n s (i + 1) * c1 n s i| := by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (abs_a2_le (by omega) (by omega)) (abs_nonneg _)
  calc |a2 n s (i + 1) * c1 n s i| * (1 + 2 * eps1 n s i) * |w 1|
      ≤ |c2 n s (i + 1) * c1 n s i| * (2 * (1 - eps2 n s i - 2 * eps1 n s i)) * |w 1| := by
        gcongr; linarith
    _ = _ := by ring

/-! ### The growth -/

/-- `|𝖼₁ 𝖼₂| ≥ y_{i+1} y_{i+2}/x²`. -/
lemma cc_ge {i : ℕ} (hi : i + 3 ≤ n) :
    yh n (i + 1) / xh n * (yh n (i + 2) / xh n) ≤ |c2 n s (i + 1) * c1 n s i| := by
  have hn : 1 ≤ n := by omega
  have hx := xh_pos hn
  obtain ⟨m1, -, m3, -, -, -⟩ := step_moduli (n := n) (s := s) i
  obtain ⟨-, -, -, m4, -, m6⟩ := step_moduli (n := n) (s := s) (i + 1)
  have key : ∀ {y a b : ℝ}, 0 ≤ y → 0 < a → 0 < b → a ≤ 1 → b ≤ 1 → y / xh n ≤ y / (xh n * a) / b := by
    intro y a b hy ha hb ha' hb'
    rw [div_div, mul_assoc]
    refine div_le_div_of_nonneg_left hy (by positivity) (mul_le_of_le_one_right hx.le ?_)
    exact mul_le_one_aux ha' hb.le hb'
  rw [abs_mul, m6, m4, m3, m1, mul_comm (_ / _ / _)]
  have y1 := yh_nonneg (n := n) (i + 1)
  have y2 := yh_nonneg (n := n) (i + 2)
  exact mul_le_mul
    (key y1 (alpha_true_pos (by omega)) (beta_false_pos (by omega)) (alpha_le_one hn _ (by omega))
      (beta_le_one hn _ (by omega)))
    (key y2 (alpha_false_pos hn (by omega)) (beta_true_pos _) (alpha_le_one hn _ (by omega))
      (beta_le_one hn _ (by omega))) (by positivity)
    (div_nonneg (div_nonneg y1 (mul_nonneg hx.le (alpha_nonneg _ _))) (beta_nonneg _ _))

lemma exp_le_one_sub {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 3) : Real.exp (-(3 / 2 * t)) ≤ 1 - t := by
  have h2 := Real.add_one_le_exp (3 / 2 * t)
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith

/-- One factor of the lower bound. -/
noncomputable def gr (n j : ℕ) : ℝ := yh n j / xh n * Real.exp (-(3 * tt n j))

lemma gr_nonneg (j : ℕ) : 0 ≤ gr n j :=
  mul_nonneg (div_nonneg (yh_nonneg _) (by unfold xh; positivity)) (Real.exp_pos _).le

lemma factor_growth {i : ℕ} (h2 : 2 ≤ i) (hi : i + 3 ≤ n) {w : Fin 2 → ℝ} (hw : |w 0| ≤ 2 * |w 1|) :
    gr n (i + 1) * gr n (i + 2) * |w 1| ≤ |(NN n s i *ᵥ w) 1| := by
  refine le_trans ?_ (NN_cone_aux (s := s) hi hw).2
  obtain ⟨e1, e2⟩ := eps_le (n := n) (s := s) (i := i) (by omega)
  change eps1 n s i ≤ tt n (i + 1) at e1
  change eps2 n s i ≤ tt n (i + 2) at e2
  have t1 := tt_le (n := n) (j := i + 1) (by omega) (by omega)
  have t2 := tt_le (n := n) (j := i + 2) (by omega) (by omega)
  have t3 := tt_nonneg (n := n) (i + 1)
  have t4 := tt_nonneg (n := n) (i + 2)
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  calc gr n (i + 1) * gr n (i + 2) = yh n (i + 1) / xh n * (yh n (i + 2) / xh n) *
        Real.exp (-(3 * tt n (i + 1)) + -(3 * tt n (i + 2))) := by rw [gr, gr, Real.exp_add]; ring
    _ ≤ |c2 n s (i + 1) * c1 n s i| * (1 - eps2 n s i - 2 * eps1 n s i) := by
      have k := exp_le_one_sub (t := tt n (i + 2) + 2 * tt n (i + 1)) (by positivity) (by linarith)
      refine mul_le_mul (cc_ge hi) ?_ (Real.exp_pos _).le (abs_nonneg _)
      refine le_trans (Real.exp_le_exp.2 ?_) (k.trans (by linarith))
      linarith

lemma pairs_growth {k : ℕ} (hk : 2 * k + 3 ≤ n) :
    |(pairs n s k *ᵥ ![0, 1]) 0| ≤ 2 * |(pairs n s k *ᵥ ![0, 1]) 1| ∧
      ∏ j ∈ Icc 3 (2 * k + 2), gr n j ≤ |(pairs n s k *ᵥ ![0, 1]) 1| := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [pairs, ← mulVec_mulVec]
    refine ⟨cone_invariant (by omega) (by omega) h1, le_trans ?_ (factor_growth (by omega) (by omega) h1)⟩
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring, prod_Icc_succ_top (by omega), prod_Icc_succ_top (by omega),
      mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (gr_nonneg _) (gr_nonneg _))

/-! ### The sum `S` -/

lemma tt_bound {j : ℕ} (h3 : 3 ≤ j) (hj : j ≤ n - 1) :
    tt n j ≤ (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) + 1 / ((n : ℝ) - 3) := by
  obtain ⟨a, rfl⟩ : ∃ a, j = a + 3 := ⟨j - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b + 4 := ⟨n - a - 4, by omega⟩
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb : (0 : ℝ) ≤ b := by positivity
  rw [tt, xh_sq, yh_sq (by omega)]
  push_cast
  have p1 : (0 : ℝ) < a + b + 1 := by positivity
  have s1 : ((a : ℝ) + b + 4) * (a + b + 4 + 2) / 16 /
      ((a + b + 4 + 1 - (a + 3)) * (a + b + 4 + 2 + (a + 3)) * (a + 3) * (a + 3 + 1) / 16) ≤
      (a + b + 5) / ((b + 2) * (a + 3) * (a + 4)) := by
    rw [show (a : ℝ) + b + 4 + 1 - (a + 3) = b + 2 by ring, show (a : ℝ) + 3 + 1 = a + 4 by ring,
      div_div_div_cancel_right₀ (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ ((b : ℝ) + 2) * (a + 3) * (a + 4) * ((a + b + 5) * (a + b + 4 + 2 + (a + 3)) -
        (a + b + 4) * (a + b + 4 + 2)) := by
      refine mul_nonneg (by positivity) ?_
      nlinarith [mul_nonneg ha hb, mul_nonneg ha ha]
    linarith
  have s2 : ((a : ℝ) + b + 5) / ((b + 2) * (a + 3) * (a + 4)) =
      (1 / (a + 3) - 1 / (a + 3 + 1)) + 1 / ((a + 4) * (b + 2)) := by
    rw [show (a : ℝ) + 3 + 1 = a + 4 by ring]; field_simp; ring
  refine s1.trans ?_
  rw [s2, show (a : ℝ) + b + 4 - 3 = a + b + 1 by ring]
  gcongr
  nlinarith [mul_nonneg ha hb]

lemma sum_tt_le (hn : 5 ≤ n) : ∑ j ∈ Icc 3 (n - 1), tt n j ≤ 4 / 3 := by
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have tel : ∀ m : ℕ, ∑ j ∈ Icc 3 (m + 2), (1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) = 1 / 3 - 1 / ((m : ℝ) + 3) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show m + 1 + 2 = m + 2 + 1 by ring, sum_Icc_succ_top (by omega), ih]; push_cast; ring
  calc ∑ j ∈ Icc 3 (n - 1), tt n j
      ≤ ∑ j ∈ Icc 3 (n - 1), ((1 / (j : ℝ) - 1 / ((j : ℝ) + 1)) + 1 / ((n : ℝ) - 3)) :=
        sum_le_sum fun j hj => tt_bound (mem_Icc.1 hj).1 (mem_Icc.1 hj).2
    _ ≤ 4 / 3 := by
      have t := tel (n - 3)
      rw [show n - 3 + 2 = n - 1 by omega] at t
      rw [sum_add_distrib, t, sum_const, Nat.card_Icc, show n - 1 + 1 - 3 = n - 3 by omega, nsmul_eq_mul,
        Nat.cast_sub (by omega)]
      have : (0 : ℝ) < (n : ℝ) - 3 := by linarith
      have h1 : ((n : ℝ) - (3 : ℕ)) * (1 / ((n : ℝ) - 3)) = 1 := by push_cast; field_simp
      have h2 : 0 ≤ 1 / ((n : ℝ) - (3 : ℕ) + 3) := by push_cast; positivity
      rw [h1]; linarith

/-! ### The operator norm -/

section Norm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma vnorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vnorm v := norm_nonneg _

lemma vnorm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : vnorm v ^ 2 = ∑ i, v i ^ 2 := by
  rw [vnorm, EuclideanSpace.real_norm_sq_eq]

lemma abs_le_vnorm {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) : |v i| ≤ vnorm v := by
  refine abs_le_of_sq_le_sq ?_ (vnorm_nonneg v)
  rw [vnorm_sq]
  exact single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

lemma opNorm_nonneg (M : Matrix ι ι ℝ) : 0 ≤ opNorm M := norm_nonneg _

lemma vnorm_mulVec_le (M : Matrix ι ι ℝ) (v : ι → ℝ) : vnorm (M *ᵥ v) ≤ opNorm M * vnorm v :=
  (toEuclideanLin M).toContinuousLinearMap.le_opNorm (WithLp.toLp 2 v)

end Norm

/-- **Lemma H.4, the growth.** -/
theorem Trest_norm_ge (hn : 5 ≤ n) (ho : Odd n) (s : Signs) :
    Real.exp (-4) * ∏ j ∈ Icc 3 (n - 1), yh n j / xh n ≤ opNorm (Trest n s) := by
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 3 := by obtain ⟨m, rfl⟩ := ho; exact ⟨m - 1, by omega⟩
  have hk' : (n - 3) / 2 = k := by omega
  have h1 := (pairs_growth (n := n) (s := s) (k := k) (by omega)).2
  rw [show 2 * k + 2 = n - 1 by omega] at h1
  have h0 : vnorm ![(0 : ℝ), 1] = 1 := by
    rw [← sq_eq_sq₀ (vnorm_nonneg _) zero_le_one, vnorm_sq]; simp
  have h2 : |(pairs n s k *ᵥ ![0, 1]) 1| ≤ opNorm (Trest n s) := by
    have := vnorm_mulVec_le (Trest n s) ![0, 1]
    rw [h0, mul_one] at this
    refine le_trans ?_ this
    rw [Trest, hk']
    exact abs_le_vnorm _ _
  refine le_trans ?_ (h1.trans h2)
  have h3 : ∏ j ∈ Icc 3 (n - 1), gr n j =
      (∏ j ∈ Icc 3 (n - 1), yh n j / xh n) * Real.exp (-(3 * ∑ j ∈ Icc 3 (n - 1), tt n j)) := by
    simp only [gr]
    rw [prod_mul_distrib, ← Real.exp_sum, mul_sum, ← sum_neg_distrib]
  have h4 : 0 ≤ ∏ j ∈ Icc 3 (n - 1), yh n j / xh n :=
    prod_nonneg fun j _ => div_nonneg (yh_nonneg _) (by unfold xh; positivity)
  rw [h3, mul_comm]
  gcongr
  linarith [sum_tt_le hn]

end VolumeGap.AppH
