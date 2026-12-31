/-
"The Cost of Lower Degrees in the Five-Spin Problem", Lemma 2.1, one step of the transfer against the frozen
model, from the hypotheses of the lemma only: `|Z_j| ≤ C ρ` on the range `j ≤ n`, with either sign.
-/
import LowerDegrees.FirstNear

namespace LowerDegrees

open SharpSlope

/-- `(1 + A_j°)/2`. -/
noncomputable def frz0 (k i : ℕ) : ℝ := ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1))

/-- The arguments `(1 + A_i)/2`, `(1 + Z_i)/2` of one step on the range `i ≤ n`. -/
structure FrzLoc (k n : ℕ) (ρ C : ℝ) (A B : ℕ → ℝ) : Prop where
  A_half : ∀ i ≤ n, 1 / 2 ≤ A i ∧ A i ≤ 1
  B_half : ∀ i ≤ n, 1 / 4 ≤ B i ∧ B i ≤ 3 / 4
  A_near : ∀ i ≤ n, |A i - frz0 k i| ≤ C * ρ
  B_near : ∀ i ≤ n, |B i - 1 / 2| ≤ C * ρ
  small : ρ * ((n : ℝ) + 1) ≤ 1

/-- `V_{i+1} z_i / D_{i+1} - t_{i+1} o_{i+1}`. -/
noncomputable def frzOut (A B o : ℕ → ℝ) (i : ℕ) : ℝ :=
  ((A (i + 1) + B (i + 1) - 1) * stepZ (fstD A B) (fstE A B) o i - fstE A B (i + 1) * o (i + 1)) /
    fstD A B (i + 1)

namespace FrzLoc

variable {k n : ℕ} {ρ C : ℝ} {A B : ℕ → ℝ}

theorem D_low (h : FrzLoc k n ρ C A B) {i : ℕ} (hi : i ≤ n) : 1 / 3 ≤ fstD A B i :=
  Real.le_sqrt_of_sq_le (by nlinarith [(h.A_half i hi).1, (h.B_half i hi).1])

theorem D_sq (h : FrzLoc k n ρ C A B) {i : ℕ} (hi : i ≤ n) : fstD A B i ^ 2 = A i * B i :=
  Real.sq_sqrt (mul_nonneg (by linarith [(h.A_half i hi).1]) (by linarith [(h.B_half i hi).1]))

theorem E_sq (h : FrzLoc k n ρ C A B) {i : ℕ} (hi : i ≤ n) : fstE A B i ^ 2 = (1 - A i) * (1 - B i) :=
  Real.sq_sqrt (mul_nonneg (by linarith [(h.A_half i hi).2]) (by linarith [(h.B_half i hi).2]))

theorem E_le (h : FrzLoc k n ρ C A B) {i : ℕ} (hi : i ≤ n) : fstE A B i ≤ 1 := by
  obtain ⟨a1, a2⟩ := h.A_half i hi
  obtain ⟨b1, b2⟩ := h.B_half i hi
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩

/-- `t_i ≤ 1 + 8 C ρ`. -/
theorem ratio (h : FrzLoc k n ρ C A B) (hρ : 0 < ρ) (hC : 0 ≤ C) {i : ℕ} (hi : i ≤ n) :
    fstE A B i ≤ (1 + 8 * C * ρ) * fstD A B i := by
  obtain ⟨a1, a2⟩ := h.A_half i hi
  obtain ⟨b1, b2⟩ := h.B_half i hi
  have b := abs_le.1 (h.B_near i hi)
  have d := h.D_low hi
  have c0 : 0 ≤ C * ρ := by positivity
  refine abs_le_of_sq_le_sq' ?_ (by nlinarith) |>.2
  rw [mul_pow, h.E_sq hi, h.D_sq hi]
  have h1 : 1 - B i ≤ (1 + 8 * C * ρ) * B i := by nlinarith
  have h2 : (1 + 8 * C * ρ) * B i ≤ (1 + 8 * C * ρ) ^ 2 * B i := by
    have : 1 + 8 * C * ρ ≤ (1 + 8 * C * ρ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  calc (1 - A i) * (1 - B i) ≤ A i * ((1 + 8 * C * ρ) ^ 2 * B i) :=
        mul_le_mul (by linarith) (h1.trans h2) (by linarith) (by linarith)
    _ = _ := by ring

theorem dev_D (h : FrzLoc k n ρ C A B) {i : ℕ} (hi : i ≤ n) : |fstD A B i - firstD k i| ≤ 4 * C * ρ := by
  have a := h.A_near i hi
  have b := h.B_near i hi
  have a1 := h.A_half i hi
  have b1 := h.B_half i hi
  have a0 := firstA_half k i
  change 1 / 2 ≤ frz0 k i ∧ frz0 k i ≤ 1 at a0
  have d := h.D_low hi
  have d0 := firstD_half k i
  have e : (fstD A B i - firstD k i) * (fstD A B i + firstD k i) =
      (A i - frz0 k i) * B i + frz0 k i * (B i - 1 / 2) := by
    have := firstD_sq k i
    change _ = frz0 k i * (1 / 2) at this
    linear_combination h.D_sq hi - this
  have e2 : |(fstD A B i - firstD k i)| * (fstD A B i + firstD k i) ≤ 2 * (C * ρ) := by
    rw [← abs_of_pos (by linarith : 0 < fstD A B i + firstD k i), ← abs_mul, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ B i), abs_of_nonneg (by linarith : 0 ≤ frz0 k i)]
    have t1 := mul_le_mul a (by linarith : B i ≤ 1) (by linarith) ((abs_nonneg _).trans a)
    have t2 := mul_le_mul a0.2 b (abs_nonneg _) zero_le_one
    linarith
  nlinarith [abs_nonneg (fstD A B i - firstD k i)]

theorem dev_E (h : FrzLoc k n ρ C A B) {i : ℕ} (hi : i + 1 ≤ n) :
    |fstE A B (i + 1) - firstE k (i + 1)| ≤ 4 * (2 * k + 3) * C * ρ := by
  have a := h.A_near _ hi
  have b := h.B_near _ hi
  have a1 := h.A_half _ hi
  have b1 := h.B_half _ hi
  have a0 := firstA_half k (i + 1)
  change 1 / 2 ≤ frz0 k (i + 1) ∧ frz0 k (i + 1) ≤ 1 at a0
  have d := FirstStep.E_nonneg A B (i + 1)
  obtain ⟨d0, -⟩ := firstE_bounds k i
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (fstE A B (i + 1) - firstE k (i + 1)) * (fstE A B (i + 1) + firstE k (i + 1)) =
      -((A (i + 1) - frz0 k (i + 1)) * (1 - B (i + 1)) + (1 - frz0 k (i + 1)) * (B (i + 1) - 1 / 2)) := by
    have := firstE_sq k (i + 1)
    change _ = (1 - frz0 k (i + 1)) * (1 / 2) at this
    linear_combination h.E_sq hi - this
  have k0 : 0 < 2 * (2 * (k : ℝ) + 3) := by positivity
  have k1 : 0 < 1 / (2 * (2 * (k : ℝ) + 3)) := by positivity
  have e2 : |fstE A B (i + 1) - firstE k (i + 1)| * (1 / (2 * (2 * k + 3))) ≤ 2 * (C * ρ) := by
    refine (mul_le_mul_of_nonneg_left (by linarith : _ ≤ fstE A B (i + 1) + firstE k (i + 1))
      (abs_nonneg _)).trans ?_
    rw [← abs_of_pos (by linarith : 0 < fstE A B (i + 1) + firstE k (i + 1)), ← abs_mul, e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - B (i + 1)), abs_of_nonneg (by linarith :
      (0 : ℝ) ≤ 1 - frz0 k (i + 1))]
    have t1 := mul_le_mul a (by linarith : 1 - B (i + 1) ≤ 1) (by linarith) ((abs_nonneg _).trans a)
    have t2 := mul_le_mul (by linarith : 1 - frz0 k (i + 1) ≤ 1) b (abs_nonneg _) zero_le_one
    linarith
  rw [mul_one_div, div_le_iff₀ k0] at e2
  linarith

/-- The auxiliary variables `u`. -/
theorem z_near (h : FrzLoc k n ρ C A B) (hρ : 0 < ρ) (hC : 0 ≤ C) {M : ℝ} (hM : 0 ≤ M)
    {o : ℕ → ℝ} (ho : ∀ i ≤ n, |o i - firstO k i| ≤ M * firstP i * ρ) :
    ∀ i ≤ n, |stepZ (fstD A B) (fstE A B) o i - FirstStep.fstW k i| ≤
      6 * (M + 8 * C + 16 * (2 * k + 3) * C) * Real.exp (8 * C) * √((i : ℝ) + 1) * ρ := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨c, hc⟩ : ∃ c, c = M + 8 * C + 16 * (2 * k + 3) * C := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have c1 : M + 8 * C ≤ c := by rw [hc]; have : 0 ≤ 16 * (2 * k + 3) * C := by positivity
                                linarith
  obtain ⟨x, hx⟩ : ∃ x, x = 1 + 8 * C * ρ := ⟨_, rfl⟩
  have x1 : 1 ≤ x := by rw [hx]; have : 0 ≤ 8 * C * ρ := by positivity
                        linarith
  rw [← hc]
  have key : ∀ i ≤ n, |stepZ (fstD A B) (fstE A B) o i - FirstStep.fstW k i| ≤
      6 * c * ρ * x ^ i * √((i : ℝ) + 1) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have d := h.D_low hi
      have dd := h.dev_D hi
      have o0 := ho 0 hi
      obtain ⟨w0, w1⟩ := FirstStep.fstW_bounds k 0
      have e1 : firstP 0 = 1 := by simp [firstP]
      have e2 : firstD k 0 * FirstStep.fstW k 0 = firstO k 0 := by
        have := first_in_zero k
        unfold FirstStep.fstW; rwa [Nat.cast_zero, zero_add]
      rw [e1] at o0 w1
      have kk : fstD A B 0 * (stepZ (fstD A B) (fstE A B) o 0 - FirstStep.fstW k 0) =
          (o 0 - firstO k 0) - (fstD A B 0 - firstD k 0) * FirstStep.fstW k 0 := by
        rw [stepZ, mul_sub, mul_div_cancel₀ _ (by linarith : fstD A B 0 ≠ 0)]
        linear_combination -e2
      have b : fstD A B 0 * |stepZ (fstD A B) (fstE A B) o 0 - FirstStep.fstW k 0| ≤ c * ρ := by
        rw [← abs_of_pos (by linarith : 0 < fstD A B 0), ← abs_mul, kk]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_nonneg w0]
        have t := mul_le_mul dd w1 w0 (by positivity)
        have := mul_le_mul_of_nonneg_right c1 hρ.le
        linarith
      have := mul_le_mul_of_nonneg_right d (abs_nonneg (stepZ (fstD A B) (fstE A B) o 0 - FirstStep.fstW k 0))
      rw [Nat.cast_zero, zero_add, Real.sqrt_one, pow_zero]
      have : 0 ≤ c * ρ := by positivity
      linarith
    | succ i ih =>
      intro hi
      have i1 := ih (by omega)
      have d := h.D_low hi
      have hE0 := FirstStep.E_nonneg A B (i + 1)
      have hr := h.ratio hρ hC hi
      rw [← hx] at hr
      have dd := h.dev_D hi
      have de := h.dev_E hi
      have o1 := ho (i + 1) hi
      obtain ⟨w0, w1⟩ := FirstStep.fstW_bounds k (i + 1)
      obtain ⟨u0, u1⟩ := FirstStep.fstW_bounds k i
      have pp := firstP_pos (i + 1)
      have p2 := firstP_pred i
      have ps := firstP_sqrt i
      have e3 := FirstStep.fstW_in k i
      obtain ⟨D, hD⟩ : ∃ D, D = fstD A B (i + 1) := ⟨_, rfl⟩
      obtain ⟨E, hE⟩ : ∃ E, E = fstE A B (i + 1) := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ : ∃ z, z = stepZ (fstD A B) (fstE A B) o i := ⟨_, rfl⟩
      have ez : stepZ (fstD A B) (fstE A B) o (i + 1) = (o (i + 1) + E * z) / D := by rw [hD, hE, hz]; rfl
      rw [ez]
      rw [← hD] at d hr dd; rw [← hE] at hE0 hr de; rw [← hz] at i1
      have kk : (o (i + 1) + E * z) / D - FirstStep.fstW k (i + 1) =
          ((o (i + 1) - firstO k (i + 1)) - (D - firstD k (i + 1)) * FirstStep.fstW k (i + 1) +
            (E - firstE k (i + 1)) * FirstStep.fstW k i + E * (z - FirstStep.fstW k i)) / D := by
        rw [eq_div_iff (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith)]
        linear_combination -e3
      rw [kk, abs_div, abs_of_pos (by linarith : 0 < D), div_le_iff₀ (by linarith)]
      have t1 : |(D - firstD k (i + 1)) * FirstStep.fstW k (i + 1)| ≤ 4 * C * ρ * (2 * firstP (i + 1)) := by
        rw [abs_mul, abs_of_nonneg w0]; exact mul_le_mul dd w1 w0 (by positivity)
      have t2 : |(E - firstE k (i + 1)) * FirstStep.fstW k i| ≤
          4 * (2 * k + 3) * C * ρ * (4 * firstP (i + 1)) := by
        rw [abs_mul, abs_of_nonneg u0]; exact mul_le_mul de (by linarith) u0 (by positivity)
      have t3 : |E * (z - FirstStep.fstW k i)| ≤ x * D * (6 * c * ρ * x ^ i * √((i : ℝ) + 1)) := by
        rw [abs_mul, abs_of_nonneg hE0]; exact mul_le_mul hr i1 (abs_nonneg _) (by positivity)
      have s1 := abs_add_le (o (i + 1) - firstO k (i + 1) - (D - firstD k (i + 1)) * FirstStep.fstW k (i + 1) +
        (E - firstE k (i + 1)) * FirstStep.fstW k i) (E * (z - FirstStep.fstW k i))
      have s2 := abs_add_le (o (i + 1) - firstO k (i + 1) - (D - firstD k (i + 1)) * FirstStep.fstW k (i + 1))
        ((E - firstE k (i + 1)) * FirstStep.fstW k i)
      have s3 := abs_sub (o (i + 1) - firstO k (i + 1)) ((D - firstD k (i + 1)) * FirstStep.fstW k (i + 1))
      have n1 : M * firstP (i + 1) * ρ + 4 * C * ρ * (2 * firstP (i + 1)) +
          4 * (2 * k + 3) * C * ρ * (4 * firstP (i + 1)) = c * ρ * firstP (i + 1) := by rw [hc]; ring
      have xp : 1 ≤ x ^ (i + 1) := one_le_pow₀ x1
      have n2 : c * ρ * firstP (i + 1) ≤ 6 * c * ρ * x ^ (i + 1) * (firstP (i + 1) / 2) * D := by
        have q0 : 0 ≤ c * ρ * firstP (i + 1) := by positivity
        have q1 : 1 ≤ x ^ (i + 1) * (3 * D) := by nlinarith
        calc _ ≤ c * ρ * firstP (i + 1) * (x ^ (i + 1) * (3 * D)) := le_mul_of_one_le_right q0 q1
          _ = _ := by ring
      have n3 : 6 * c * ρ * x ^ (i + 1) * (√((i : ℝ) + 1) + firstP (i + 1) / 2) * D ≤
          6 * c * ρ * x ^ (i + 1) * √((i : ℝ) + 2) * D := by gcongr
      have e4 : (((i + 1 : ℕ) : ℝ) + 1) = i + 2 := by push_cast; ring
      rw [e4]
      have e5 : x * D * (6 * c * ρ * x ^ i * √((i : ℝ) + 1)) = 6 * c * ρ * x ^ (i + 1) * √((i : ℝ) + 1) * D := by
        rw [pow_succ]; ring
      rw [e5] at t3
      linarith
  intro i hi
  refine (key i hi).trans ?_
  have hxi : x ^ i ≤ Real.exp (8 * C) := by
    have h1 : x ≤ Real.exp (8 * C * ρ) := by rw [hx]; linarith [Real.add_one_le_exp (8 * C * ρ)]
    refine (pow_le_pow_left₀ (by linarith) h1 i).trans ?_
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have hi' : (i : ℝ) ≤ n + 1 := by exact_mod_cast (by omega : i ≤ n + 1)
    have h2 : (i : ℝ) * ρ ≤ 1 := by have := h.small; nlinarith
    calc (i : ℝ) * (8 * C * ρ) = 8 * C * (i * ρ) := by ring
      _ ≤ 8 * C * 1 := by gcongr
      _ = _ := by ring
  calc 6 * c * ρ * x ^ i * √((i : ℝ) + 1) ≤ 6 * c * ρ * Real.exp (8 * C) * √((i : ℝ) + 1) := by gcongr
    _ = _ := by ring

/-- The output. -/
theorem out_near (h : FrzLoc k n ρ C A B) (hρ : 0 < ρ) (hC : 0 ≤ C) {M : ℝ} (hM : 0 ≤ M)
    {o : ℕ → ℝ} (ho : ∀ i ≤ n, |o i - firstO k i| ≤ M * firstP i * ρ) {i : ℕ} (hi : i + 1 ≤ n) :
    |frzOut A B o i - firstO (k + 1) i| ≤
      3 * ((2 * k + 1 + 2 * C) * (6 * (M + 8 * C + 16 * (2 * k + 3) * C) * Real.exp (8 * C)) + 4 * C +
        4 * C * (k + 2) + 4 * (2 * k + 3) * C * (k + 1) + M) * firstP i * ρ := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 6 * (M + 8 * C + 16 * (2 * k + 3) * C) * Real.exp (8 * C) := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  have hz := h.z_near hρ hC hM ho i (by omega)
  rw [← hQ] at hz ⊢
  have d := h.D_low hi
  have hE0 := FirstStep.E_nonneg A B (i + 1)
  have hE1 := h.E_le hi
  have dd := h.dev_D hi
  have de := h.dev_E hi
  have o1 := ho (i + 1) hi
  have an := h.A_near _ hi
  have bn := h.B_near _ hi
  obtain ⟨u0, u1⟩ := FirstStep.fstW_bounds k i
  have hm := FirstStep.fstW_out k i
  change firstD k (i + 1) * firstO (k + 1) i = (frz0 k (i + 1) + 1 / 2 - 1) * FirstStep.fstW k i -
    firstE k (i + 1) * firstO k (i + 1) at hm
  have P0 := firstP_pos i
  have P1 := firstP_succ i
  -- the sizes of the model
  have q1 : firstO (k + 1) i ≤ (k + 2) * firstP i := by
    have := firstO_le (k + 1) i
    push_cast at this
    have h1 : 1 / ((i : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    refine this.trans ?_
    unfold firstP
    calc ((k : ℝ) + 1 + 1) * (1 / √((i : ℝ) + 1) * (1 / (i + 1))) ≤ (k + 1 + 1) * (1 / √((i : ℝ) + 1) * 1) := by gcongr
      _ = _ := by ring
  have q0 := firstO_nonneg (k + 1) i
  have r1 : firstO k (i + 1) ≤ (k + 1) * firstP i := by
    have := firstO_le k (i + 1)
    have h1 : 1 / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; push_cast; linarith
    refine this.trans ?_
    change ((k : ℝ) + 1) * (firstP (i + 1) * (1 / (((i + 1 : ℕ) : ℝ) + 1))) ≤ _
    have pp := firstP_pos (i + 1)
    calc _ ≤ ((k : ℝ) + 1) * (firstP (i + 1) * 1) := by gcongr
      _ ≤ _ := by rw [mul_one]; gcongr
  have r0 := firstO_nonneg k (i + 1)
  -- the coefficient `V`
  have hs : √((i : ℝ) + 1) = firstP i * (i + 1) := by
    unfold firstP
    rw [one_div, inv_mul_eq_div, eq_div_iff (by positivity)]; exact Real.mul_self_sqrt (by positivity)
  have hiρ : ρ * ((i : ℝ) + 1) ≤ 1 := by
    have : ((i : ℝ) + 1) ≤ n + 1 := by have : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
                                       push_cast at this; linarith
    exact (mul_le_mul_of_nonneg_left this hρ.le).trans h.small
  have v1 : |A (i + 1) + B (i + 1) - 1| * ((i : ℝ) + 1) ≤ 2 * k + 1 + 2 * C := by
    have f1 : 0 ≤ frz0 k (i + 1) - 1 / 2 := by have := (firstA_half k (i + 1)).1; unfold frz0; linarith
    have f2 : (frz0 k (i + 1) - 1 / 2) * ((i : ℝ) + 1) ≤ 2 * k + 1 := by
      unfold frz0; push_cast
      rw [show ((i : ℝ) + 1 + (2 * k + 1)) / (2 * (i + 1) + (2 * k + 1)) - 1 / 2 =
        (2 * k + 1) / (2 * (2 * (i + 1) + (2 * k + 1))) by field_simp; ring, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hk i0, mul_nonneg hk hk]
    have f3 : |A (i + 1) + B (i + 1) - 1| ≤ 2 * (C * ρ) + (frz0 k (i + 1) - 1 / 2) := by
      rw [show A (i + 1) + B (i + 1) - 1 = (A (i + 1) - frz0 k (i + 1)) + (B (i + 1) - 1 / 2) +
        (frz0 k (i + 1) - 1 / 2) by ring]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_of_nonneg f1]; linarith
    have f4 := mul_le_mul_of_nonneg_right f3 (show 0 ≤ (i : ℝ) + 1 by linarith)
    have f5 := mul_le_mul_of_nonneg_left hiρ hC
    nlinarith
  unfold frzOut
  obtain ⟨D, hD⟩ : ∃ D, D = fstD A B (i + 1) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = fstE A B (i + 1) := ⟨_, rfl⟩
  obtain ⟨z, hz'⟩ : ∃ z, z = stepZ (fstD A B) (fstE A B) o i := ⟨_, rfl⟩
  rw [← hD] at d dd ⊢; rw [← hE] at hE0 hE1 de ⊢; rw [← hz'] at hz ⊢
  have kk : ((A (i + 1) + B (i + 1) - 1) * z - E * o (i + 1)) / D - firstO (k + 1) i =
      ((A (i + 1) + B (i + 1) - 1) * (z - FirstStep.fstW k i) +
        ((A (i + 1) - frz0 k (i + 1)) + (B (i + 1) - 1 / 2)) * FirstStep.fstW k i -
        (D - firstD k (i + 1)) * firstO (k + 1) i - (E - firstE k (i + 1)) * firstO k (i + 1) -
        E * (o (i + 1) - firstO k (i + 1))) / D := by
    rw [eq_div_iff (by linarith), sub_mul, div_mul_cancel₀ _ (by linarith)]
    linear_combination -hm
  rw [kk, abs_div, abs_of_pos (by linarith : 0 < D), div_le_iff₀ (by linarith)]
  have t1 : |(A (i + 1) + B (i + 1) - 1) * (z - FirstStep.fstW k i)| ≤ (2 * k + 1 + 2 * C) * Q * (firstP i * ρ) := by
    rw [abs_mul]
    calc _ ≤ |A (i + 1) + B (i + 1) - 1| * (Q * √((i : ℝ) + 1) * ρ) := by gcongr
      _ = |A (i + 1) + B (i + 1) - 1| * ((i : ℝ) + 1) * (Q * firstP i * ρ) := by rw [hs]; ring
      _ ≤ (2 * k + 1 + 2 * C) * (Q * firstP i * ρ) := by gcongr
      _ = _ := by ring
  have t2 : |((A (i + 1) - frz0 k (i + 1)) + (B (i + 1) - 1 / 2)) * FirstStep.fstW k i| ≤
      4 * C * (firstP i * ρ) := by
    rw [abs_mul, abs_of_nonneg u0]
    have : |(A (i + 1) - frz0 k (i + 1)) + (B (i + 1) - 1 / 2)| ≤ 2 * (C * ρ) := (abs_add_le _ _).trans (by linarith)
    calc _ ≤ 2 * (C * ρ) * (2 * firstP i) := mul_le_mul this u1 u0 (by positivity)
      _ = _ := by ring
  have t3 : |(D - firstD k (i + 1)) * firstO (k + 1) i| ≤ 4 * C * (k + 2) * (firstP i * ρ) := by
    rw [abs_mul, abs_of_nonneg q0]
    calc _ ≤ 4 * C * ρ * ((k + 2) * firstP i) := mul_le_mul dd q1 q0 (by positivity)
      _ = _ := by ring
  have t4 : |(E - firstE k (i + 1)) * firstO k (i + 1)| ≤ 4 * (2 * k + 3) * C * (k + 1) * (firstP i * ρ) := by
    rw [abs_mul, abs_of_nonneg r0]
    calc _ ≤ 4 * (2 * k + 3) * C * ρ * ((k + 1) * firstP i) := mul_le_mul de r1 r0 (by positivity)
      _ = _ := by ring
  have t5 : |E * (o (i + 1) - firstO k (i + 1))| ≤ M * (firstP i * ρ) := by
    rw [abs_mul, abs_of_nonneg hE0]
    calc _ ≤ 1 * (M * firstP (i + 1) * ρ) := mul_le_mul hE1 o1 (abs_nonneg _) zero_le_one
      _ ≤ 1 * (M * firstP i * ρ) := by gcongr
      _ = _ := by ring
  generalize (A (i + 1) + B (i + 1) - 1) * (z - FirstStep.fstW k i) = x1 at *
  generalize ((A (i + 1) - frz0 k (i + 1)) + (B (i + 1) - 1 / 2)) * FirstStep.fstW k i = x2 at *
  generalize (D - firstD k (i + 1)) * firstO (k + 1) i = x3 at *
  generalize (E - firstE k (i + 1)) * firstO k (i + 1) = x4 at *
  generalize E * (o (i + 1) - firstO k (i + 1)) = x5 at *
  have s : |x1 + x2 - x3 - x4 - x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := by
    have s1 := abs_sub (x1 + x2 - x3 - x4) x5
    have s2 := abs_sub (x1 + x2 - x3) x4
    have s3 := abs_sub (x1 + x2) x3
    have s4 := abs_add_le x1 x2
    linarith
  obtain ⟨T, hT⟩ : ∃ T, T = (2 * k + 1 + 2 * C) * Q + 4 * C + 4 * C * (k + 2) + 4 * (2 * k + 3) * C * (k + 1) + M :=
    ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; positivity
  rw [← hT]
  have f1 : |x1 + x2 - x3 - x4 - x5| ≤ T * (firstP i * ρ) := by rw [hT]; linarith
  have f2 : T * (firstP i * ρ) * 1 ≤ T * (firstP i * ρ) * (3 * D) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end FrzLoc

end LowerDegrees
