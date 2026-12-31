/-
"The Cost of Lower Degrees in the Five-Spin Problem", Lemma 2.1: one step of the transfer against the frozen
model.
-/
import LowerDegrees.FirstStep

namespace LowerDegrees

open SharpSlope

theorem firstA_half (k i : ℕ) : 1 / 2 ≤ ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1)) ∧
    ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1)) ≤ 1 := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_le_div_iff₀ (by norm_num) (by positivity), div_le_one (by positivity)]
  constructor <;> linarith

theorem firstD_sq (k i : ℕ) :
    firstD k i ^ 2 = ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1)) * (1 / 2) := Real.sq_sqrt (by positivity)

theorem firstE_sq (k i : ℕ) :
    firstE k i ^ 2 = (1 - ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1))) * (1 / 2) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold firstE
  rw [Real.sq_sqrt (by positivity)]
  congr 1; field_simp; ring

theorem firstD_half (k i : ℕ) : 1 / 2 ≤ firstD k i :=
  Real.le_sqrt_of_sq_le (by have := (firstA_half k i).1; linarith)

theorem firstE_bounds (k i : ℕ) : 1 / (2 * (2 * (k : ℝ) + 3)) ≤ firstE k (i + 1) ∧ firstE k (i + 1) ≤ 1 := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : firstE k (i + 1) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := (firstA_half k (i + 1)).1
    have e := firstE_sq k (i + 1)
    unfold firstE at e
    rw [Real.sq_sqrt (by positivity)] at e
    rw [e]; linarith
  refine ⟨?_, h1⟩
  have h0 : 0 ≤ firstE k (i + 1) := Real.sqrt_nonneg _
  have h2 : 1 / (2 * (2 * (k : ℝ) + 3)) ≤ firstE k (i + 1) ^ 2 := by
    unfold firstE
    rw [Real.sq_sqrt (by positivity), mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith [mul_nonneg hi hk]
  nlinarith

namespace FirstStep
variable {k r : ℕ} {ρ C δ : ℝ} {A B : ℕ → ℝ}

/-- The deviation of the squares for `n ≤ 2N`. -/
theorem dev (h : FirstStep k r ρ C δ A B) (hρ : 0 < ρ) (hC : 0 ≤ C) {i : ℕ} (hi : i ≤ r + 1)
    (hs : ρ * (i + 1) ≤ 2) :
    |A i - (i + (2 * k + 1)) / (2 * i + (2 * k + 1))| ≤ 2 * C * ρ ∧ |B i - 1 / 2| ≤ 3 * C * ρ := by
  have a := h.A_near i hi
  have b := h.B_near i hi
  have b1 := (h.B_half i hi).1
  have e : C * ((i + 1) * ρ ^ 2) ≤ 2 * C * ρ := by
    have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C * ρ)
    linarith
  refine ⟨a.trans e, ?_⟩
  rw [abs_of_nonneg (by linarith)]; linarith

theorem dev_D (h : FirstStep k r ρ C δ A B) (hρ : 0 < ρ) (hC : 0 ≤ C) {i : ℕ} (hi : i ≤ r + 1)
    (hs : ρ * (i + 1) ≤ 2) : |fstD A B i - firstD k i| ≤ 5 * C * ρ := by
  obtain ⟨a, b⟩ := h.dev hρ hC hi hs
  have a1 := h.A_half i hi
  have b1 := h.B_half i hi
  have a0 := firstA_half k i
  have d := h.D_half hi
  have d0 := firstD_half k i
  have e : (fstD A B i - firstD k i) * (fstD A B i + firstD k i) =
      (A i - (i + (2 * k + 1)) / (2 * i + (2 * k + 1))) * B i +
        (i + (2 * k + 1)) / (2 * i + (2 * k + 1)) * (B i - 1 / 2) := by
    linear_combination h.D_sq hi - firstD_sq k i
  have e2 : |(fstD A B i - firstD k i)| * (fstD A B i + firstD k i) ≤ 5 * C * ρ := by
    rw [← abs_of_pos (by linarith : 0 < fstD A B i + firstD k i), ← abs_mul, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ B i), abs_of_nonneg (by linarith [a0.1] :
      (0 : ℝ) ≤ (i + (2 * k + 1)) / (2 * i + (2 * k + 1)))]
    have t1 := mul_le_mul a b1.2 (by linarith) (by positivity)
    have t2 := mul_le_mul a0.2 b (abs_nonneg _) zero_le_one
    linarith
  nlinarith [abs_nonneg (fstD A B i - firstD k i)]

theorem dev_E (h : FirstStep k r ρ C δ A B) (hρ : 0 < ρ) (hC : 0 ≤ C) {i : ℕ} (hi : i + 1 ≤ r + 1)
    (hs : ρ * (((i + 1 : ℕ) : ℝ) + 1) ≤ 2) :
    |fstE A B (i + 1) - firstE k (i + 1)| ≤ 10 * (2 * k + 3) * C * ρ := by
  obtain ⟨a, b⟩ := h.dev hρ hC hi hs
  have a1 := h.A_half _ hi
  have b1 := h.B_half _ hi
  have a0 := firstA_half k (i + 1)
  have d := E_nonneg A B (i + 1)
  obtain ⟨d0, -⟩ := firstE_bounds k i
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = (((i + 1 : ℕ) : ℝ) + (2 * k + 1)) / (2 * (i + 1 : ℕ) + (2 * k + 1)) := ⟨_, rfl⟩
  have e0 := firstE_sq k (i + 1)
  rw [← hA0] at a a0 e0
  have e : (fstE A B (i + 1) - firstE k (i + 1)) * (fstE A B (i + 1) + firstE k (i + 1)) =
      -((A (i + 1) - A0) * (1 - B (i + 1)) + (1 - A0) * (B (i + 1) - 1 / 2)) := by
    linear_combination h.E_sq hi - e0
  have k0 : 0 < 2 * (2 * (k : ℝ) + 3) := by positivity
  have k1 : 0 < 1 / (2 * (2 * (k : ℝ) + 3)) := by positivity
  have e2 : |fstE A B (i + 1) - firstE k (i + 1)| * (1 / (2 * (2 * k + 3))) ≤ 5 * C * ρ := by
    refine (mul_le_mul_of_nonneg_left (by linarith : _ ≤ fstE A B (i + 1) + firstE k (i + 1))
      (abs_nonneg _)).trans ?_
    rw [← abs_of_pos (by linarith : 0 < fstE A B (i + 1) + firstE k (i + 1)), ← abs_mul, e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - B (i + 1)), abs_of_nonneg (by linarith :
      (0 : ℝ) ≤ 1 - A0)]
    have t1 := mul_le_mul a (by linarith : 1 - B (i + 1) ≤ 1) (by linarith) (by positivity)
    have t2 := mul_le_mul (by linarith : 1 - A0 ≤ 1) b (abs_nonneg _) zero_le_one
    linarith
  rw [mul_one_div, div_le_iff₀ k0] at e2
  linarith

/-- The auxiliary variables of the frozen model. -/
noncomputable def fstW (k i : ℕ) : ℝ := √2 * firstG k ((i : ℝ) + 1)

theorem fstW_bounds (k i : ℕ) : 0 ≤ fstW k i ∧ fstW k i ≤ 2 * firstP i := by
  obtain ⟨g0, g1⟩ := firstG_bounds k (n := (i : ℝ) + 1) (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have s : √(2 : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) g0.le, mul_le_mul s g1 g0.le (by norm_num)⟩

theorem fstW_in (k i : ℕ) :
    firstD k (i + 1) * fstW k (i + 1) = firstO k (i + 1) + firstE k (i + 1) * fstW k i := by
  have := first_in k i
  unfold fstW; push_cast
  rwa [show (i : ℝ) + 1 + 1 = i + 2 by ring]

theorem fstW_out (k i : ℕ) : firstD k (i + 1) * firstO (k + 1) i =
    (((i + 1 : ℕ) + (2 * k + 1)) / (2 * (i + 1 : ℕ) + (2 * k + 1)) + 1 / 2 - 1) * fstW k i -
      firstE k (i + 1) * firstO k (i + 1) := by
  have h1 := first_out k i
  have h2 := fstW_in k i
  have e : fstW k (i + 1) = √2 * firstG k ((i : ℝ) + 2) := by
    unfold fstW; push_cast; rw [show (i : ℝ) + 1 + 1 = i + 2 by ring]
  rw [← e] at h1
  have e' : √2 * firstG k ((i : ℝ) + 1) = fstW k i := rfl
  rw [e'] at h1
  have d := firstD_sq k (i + 1)
  have ee := firstE_sq k (i + 1)
  rw [← h1]
  linear_combination (fstW k i) * (d - ee) - firstE k (i + 1) * h2

theorem z_near (h : FirstStep k r ρ C δ A B) (hρ : 0 < ρ) (hC : 0 ≤ C) {M : ℝ} (hM : 0 ≤ M)
    {o : ℕ → ℝ} (ho : ∀ i ≤ r, |o i - firstO k i| ≤ M * firstP i * ρ) :
    ∀ i ≤ r, ρ * (i + 1) ≤ 2 → |stepZ (fstD A B) (fstE A B) o i - fstW k i| ≤
      4 * (M + 40 * (2 * k + 3) * C + 10 * C) * √((i : ℝ) + 1) * ρ := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨c, hc⟩ : ∃ c, c = M + 40 * (2 * k + 3) * C + 10 * C := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have c1 : M + 10 * C ≤ c := by rw [hc]; have : 0 ≤ 40 * (2 * k + 3) * C := by positivity
                                 linarith
  rw [← hc]
  intro i
  induction i with
  | zero =>
    intro hi hs
    have d := h.D_half (Nat.zero_le (r + 1))
    have dd := h.dev_D hρ hC (Nat.zero_le (r + 1)) hs
    have o0 := ho 0 hi
    obtain ⟨w0, w1⟩ := fstW_bounds k 0
    have e1 : firstP 0 = 1 := by simp [firstP]
    have e2 : firstD k 0 * fstW k 0 = firstO k 0 := by
      have := first_in_zero k
      unfold fstW; rwa [Nat.cast_zero, zero_add]
    rw [e1] at o0 w1
    have key : fstD A B 0 * (stepZ (fstD A B) (fstE A B) o 0 - fstW k 0) =
        (o 0 - firstO k 0) - (fstD A B 0 - firstD k 0) * fstW k 0 := by
      rw [stepZ, mul_sub, mul_div_cancel₀ _ (by linarith : fstD A B 0 ≠ 0)]
      linear_combination -e2
    have b : fstD A B 0 * |stepZ (fstD A B) (fstE A B) o 0 - fstW k 0| ≤ c * ρ := by
      rw [← abs_of_pos (by linarith : 0 < fstD A B 0), ← abs_mul, key]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg w0]
      have t := mul_le_mul dd w1 w0 (by positivity)
      have := mul_le_mul_of_nonneg_right c1 hρ.le
      linarith
    have := mul_le_mul_of_nonneg_right d (abs_nonneg (stepZ (fstD A B) (fstE A B) o 0 - fstW k 0))
    rw [Nat.cast_zero, zero_add, Real.sqrt_one]
    have : 0 ≤ c * ρ := by positivity
    linarith
  | succ i ih =>
    intro hi hs
    have hs' : ρ * ((i : ℝ) + 1) ≤ 2 := by push_cast at hs; nlinarith
    have i1 := ih (by omega) hs'
    have d := h.D_half (by omega : i + 1 ≤ r + 1)
    have hE := h.E_le (by omega : i + 1 ≤ r + 1)
    have hE0 := E_nonneg A B (i + 1)
    have dd := h.dev_D hρ hC (by omega : i + 1 ≤ r + 1) hs
    have de := h.dev_E hρ hC (by omega : i + 1 ≤ r + 1) hs
    have o1 := ho (i + 1) hi
    obtain ⟨w0, w1⟩ := fstW_bounds k (i + 1)
    obtain ⟨u0, u1⟩ := fstW_bounds k i
    have pp := firstP_pos (i + 1)
    have p2 := firstP_pred i
    have ps := firstP_sqrt i
    have e2 := fstW_in k i
    obtain ⟨z, hz⟩ : ∃ z, z = stepZ (fstD A B) (fstE A B) o i := ⟨_, rfl⟩
    rw [← hz] at i1
    have key : fstD A B (i + 1) * (stepZ (fstD A B) (fstE A B) o (i + 1) - fstW k (i + 1)) =
        (o (i + 1) - firstO k (i + 1)) + fstE A B (i + 1) * (z - fstW k i) +
          (fstE A B (i + 1) - firstE k (i + 1)) * fstW k i -
          (fstD A B (i + 1) - firstD k (i + 1)) * fstW k (i + 1) := by
      rw [stepZ, mul_sub, mul_div_cancel₀ _ (by linarith : fstD A B (i + 1) ≠ 0), ← hz]
      linear_combination -e2
    have t1 := mul_le_mul dd w1 w0 (by positivity)
    have t2 := mul_le_mul de (u1.trans (by linarith : 2 * firstP i ≤ 4 * firstP (i + 1))) u0 (by positivity)
    have t3 := mul_le_mul_of_nonneg_right (hE.trans d) (abs_nonneg (z - fstW k i))
    have b : fstD A B (i + 1) * |stepZ (fstD A B) (fstE A B) o (i + 1) - fstW k (i + 1)| ≤
        c * firstP (i + 1) * ρ + fstD A B (i + 1) * |z - fstW k i| := by
      rw [← abs_of_pos (by linarith : 0 < fstD A B (i + 1)), ← abs_mul,
        abs_of_pos (by linarith : 0 < fstD A B (i + 1)), key]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add_left (abs_add_three _ _ _) _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg u0, abs_of_nonneg hE0, hc]
      linarith
    have b2 : |stepZ (fstD A B) (fstE A B) o (i + 1) - fstW k (i + 1)| ≤
        2 * (c * firstP (i + 1) * ρ) + |z - fstW k i| := by
      have q : 0 ≤ c * firstP (i + 1) * ρ := by positivity
      by_contra hcon
      push Not at hcon
      nlinarith
    have t4 := mul_le_mul_of_nonneg_left ps (by positivity : 0 ≤ 4 * c * ρ)
    push_cast
    rw [show (i : ℝ) + 1 + 1 = i + 2 by ring]
    linarith

theorem out_near (h : FirstStep k r ρ C δ A B) (hρ : 0 < ρ) (hC : 0 ≤ C) {M : ℝ} (hM : 0 ≤ M)
    {o : ℕ → ℝ} (ho : ∀ i ≤ r, |o i - firstO k i| ≤ M * firstP i * ρ) {i : ℕ} (hi : i ≤ r)
    (hs : ρ * (i + 1) ≤ 1) : |fstOut A B r o i - firstO (k + 1) i| ≤
      2 * (((2 * k + 1) + 5 * C) * (4 * (M + 40 * (2 * k + 3) * C + 10 * C)) + 10 * C + M / 2 +
        10 * (2 * k + 3) * C * (k + 1) + 5 * C * (k + 2)) * firstP i * ρ := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hs2 : ρ * (((i + 1 : ℕ) : ℝ) + 1) ≤ 2 := by push_cast; nlinarith
  have d := h.D_half (by omega : i + 1 ≤ r + 1)
  have hE := h.E_le (by omega : i + 1 ≤ r + 1)
  have hE0 := E_nonneg A B (i + 1)
  have dd := h.dev_D hρ hC (by omega : i + 1 ≤ r + 1) hs2
  have de := h.dev_E hρ hC (by omega : i + 1 ≤ r + 1) hs2
  obtain ⟨da, db⟩ := h.dev hρ hC (by omega : i + 1 ≤ r + 1) hs2
  obtain ⟨w0, w1⟩ := fstW_bounds k i
  have zn := h.z_near hρ hC hM ho i hi (by linarith)
  obtain ⟨v0, v1⟩ := h.V_le hC hi
  have o1 := h.out_eq o hi
  have o2 := fstW_out k i
  have pp := firstP_pos i
  have n0 := firstO_nonneg k (i + 1)
  have n1 := firstO_nonneg (k + 1) i
  have l0 := firstO_le k (i + 1)
  have l1 := firstO_le (k + 1) i
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = (((i + 1 : ℕ) : ℝ) + (2 * k + 1)) / (2 * (i + 1 : ℕ) + (2 * k + 1)) := ⟨_, rfl⟩
  rw [← hA0] at o2 da
  obtain ⟨z, hz⟩ : ∃ z, z = stepZ (fstD A B) (fstE A B) o i := ⟨_, rfl⟩
  rw [← hz] at o1 zn
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * (M + 40 * (2 * k + 3) * C + 10 * C) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  rw [← hc] at zn ⊢
  have inv1 : 1 / ((i : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have l0' : firstO k (i + 1) ≤ (k + 1) * firstP i := by
    refine l0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 1 / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; push_cast; linarith
    have p1 : 1 / √(((i + 1 : ℕ) : ℝ) + 1) ≤ firstP i := firstP_succ i
    calc _ ≤ firstP i * 1 := mul_le_mul p1 this (by positivity) pp.le
      _ = _ := mul_one _
  have l1' : firstO (k + 1) i ≤ (k + 2) * firstP i := by
    refine l1.trans ?_
    calc _ ≤ ((k + 1 : ℕ) + 1 : ℝ) * (firstP i * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inv1 pp.le) (by positivity)
      _ = _ := by push_cast; ring
  -- the five differences
  have t1 : (A (i + 1) + B (i + 1) - 1) * |z - fstW k i| ≤ ((2 * k + 1) + 5 * C) * c * firstP i * ρ := by
    have x0 : 0 ≤ ρ * ((i : ℝ) + 1) := by positivity
    have v2 : A (i + 1) + B (i + 1) - 1 ≤ ((2 * k + 1) + 5 * C) * (1 / ((i : ℝ) + 1)) := by
      refine v1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have := mul_le_mul_of_nonneg_left hs hC
      have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) x0 hs) hC
      linarith
    refine (mul_le_mul v2 zn (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have s1 := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 1)
    have s2 := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 1)
    unfold firstP
    obtain ⟨s, hs⟩ : ∃ s, s = √((i : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hs] at s1 s2 ⊢
    rw [← s2]; field_simp
  have t2 : |A (i + 1) - A0 + (B (i + 1) - 1 / 2)| * fstW k i ≤ 5 * C * ρ * (2 * firstP i) :=
    mul_le_mul ((abs_add_le _ _).trans (by linarith)) w1 w0 (by positivity)
  have t3 : fstE A B (i + 1) * |o (i + 1) - firstO k (i + 1)| ≤ 1 / 2 * (M * firstP i * ρ) := by
    rcases Nat.lt_or_ge i r with hr | hr
    · refine mul_le_mul hE ((ho (i + 1) hr).trans ?_) (abs_nonneg _) (by norm_num)
      have := firstP_succ i
      gcongr
    · obtain rfl : i = r := by omega
      rw [h.E_last, zero_mul]; positivity
  have t4 := mul_le_mul de l0' n0 (by positivity)
  have t5 := mul_le_mul dd l1' n1 (by positivity)
  have key : fstD A B (i + 1) * (fstOut A B r o i - firstO (k + 1) i) =
      (A (i + 1) + B (i + 1) - 1) * (z - fstW k i) + (A (i + 1) - A0 + (B (i + 1) - 1 / 2)) * fstW k i -
        fstE A B (i + 1) * (o (i + 1) - firstO k (i + 1)) -
        (fstE A B (i + 1) - firstE k (i + 1)) * firstO k (i + 1) -
        (fstD A B (i + 1) - firstD k (i + 1)) * firstO (k + 1) i := by
    linear_combination o1 - o2
  have b : fstD A B (i + 1) * |fstOut A B r o i - firstO (k + 1) i| ≤
      (((2 * k + 1) + 5 * C) * c + 10 * C + M / 2 + 10 * (2 * k + 3) * C * (k + 1) + 5 * C * (k + 2)) *
        firstP i * ρ := by
    rw [← abs_of_pos (by linarith : 0 < fstD A B (i + 1)), ← abs_mul, key]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add_left (abs_sub _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul (fstE A B (i + 1) - firstE k (i + 1)),
      abs_mul (fstD A B (i + 1) - firstD k (i + 1)), abs_of_nonneg w0, abs_of_nonneg v0, abs_of_nonneg hE0,
      abs_of_nonneg n0, abs_of_nonneg n1]
    linarith
  have := mul_le_mul_of_nonneg_right d (abs_nonneg (fstOut A B r o i - firstO (k + 1) i))
  linarith

end FirstStep

/-- One step: decay with half the rate, and the comparison with the frozen model. -/
theorem first_step (k : ℕ) {C δ M ε : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hε0 : 0 < ε) (hε : ε ≤ δ) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ (r : ℕ) (ρ : ℝ) (A B o : ℕ → ℝ), 0 < ρ → FirstStep k r ρ C δ A B →
      (∀ i ≤ r, |o i| ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) * Real.exp (-(ε * ρ * (i + 1)))) →
      (∀ i ≤ r, |o i - firstO k i| ≤ M * firstP i * ρ) → (k = 0 → ∀ i, 1 ≤ i → o i = 0) →
      (∀ i ≤ r, |fstOut A B r o i| ≤
        M' * (firstP i * (1 / ((i : ℝ) + 1))) * Real.exp (-(ε / 2 * ρ * (i + 1)))) ∧
      ∀ i ≤ r, |fstOut A B r o i - firstO (k + 1) i| ≤ M' * firstP i * ρ := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨M₁, h1⟩ : ∃ M₁, M₁ = 12 * M * ((2 * k + 1) + 2 * C / ε + 32 * C / ε ^ 2) + M := ⟨_, rfl⟩
  obtain ⟨M₂, h2⟩ : ∃ M₂, M₂ = 2 * (((2 * k + 1) + 5 * C) * (4 * (M + 40 * (2 * k + 3) * C + 10 * C)) + 10 * C +
    M / 2 + 10 * (2 * k + 3) * C * (k + 1) + 5 * C * (k + 2)) := ⟨_, rfl⟩
  have m1 : 0 ≤ M₁ := by rw [h1]; positivity
  have m2 : 0 ≤ M₂ := by rw [h2]; positivity
  refine ⟨M₁ + M₂ + (k + 2), by positivity, fun r ρ A B o hρ h ho hn h0 => ?_⟩
  have far : ∀ i ≤ r, |fstOut A B r o i| ≤
      M₁ * (firstP i * (1 / ((i : ℝ) + 1))) * Real.exp (-(ε / 2 * ρ * (i + 1))) := fun i hi => by
    rw [h1]; exact h.out_far hρ hC hM hε0 hε ho h0 hi
  constructor
  · intro i hi
    refine (far i hi).trans ?_
    have := firstP_pos i
    gcongr
    linarith
  · intro i hi
    have pp := firstP_pos i
    rcases le_or_gt (ρ * ((i : ℝ) + 1)) 1 with hs | hs
    · refine (h.out_near hρ hC hM hn hi hs).trans ?_
      rw [← h2]
      gcongr
      linarith
    · have f := far i hi
      have ex : Real.exp (-(ε / 2 * ρ * (i + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ ε / 2 * ρ * ((i : ℝ) + 1) := by positivity
        linarith)
      have iv : 1 / ((i : ℝ) + 1) ≤ ρ := by rw [div_le_iff₀ (by positivity)]; linarith
      have q : 0 ≤ firstP i * (1 / ((i : ℝ) + 1)) := by positivity
      have q2 : firstP i * (1 / ((i : ℝ) + 1)) ≤ firstP i * ρ := mul_le_mul_of_nonneg_left iv pp.le
      have n0 := firstO_nonneg (k + 1) i
      have l := firstO_le (k + 1) i
      have f2 : |fstOut A B r o i| ≤ M₁ * (firstP i * (1 / ((i : ℝ) + 1))) :=
        f.trans (mul_le_of_le_one_right (mul_nonneg m1 q) ex)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg n0]
      have l' : firstO (k + 1) i ≤ (k + 2) * (firstP i * (1 / ((i : ℝ) + 1))) := by
        refine l.trans (le_of_eq ?_); unfold firstP; push_cast; ring
      have a1 := mul_le_mul_of_nonneg_left q2 m1
      have a2 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ (k : ℝ) + 2)
      have a3 : 0 ≤ M₂ * (firstP i * ρ) := by positivity
      linarith

end LowerDegrees
