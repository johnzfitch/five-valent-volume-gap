/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 2: one step of the transfer. The decay (7) and
the comparison with the frozen model (6), from bounds for the two arguments.
-/
import SharpSlope.Defs
import LowerDegrees.FirstModel

namespace LowerDegrees

open SharpSlope

noncomputable def firstP (i : ℕ) : ℝ := 1 / √((i : ℝ) + 1)

theorem firstP_pos (i : ℕ) : 0 < firstP i := by unfold firstP; positivity

theorem firstP_succ (i : ℕ) : firstP (i + 1) ≤ firstP i := by
  unfold firstP; push_cast; gcongr; linarith

theorem firstP_pred (i : ℕ) : firstP i ≤ 2 * firstP (i + 1) := by
  unfold firstP
  have h1 := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 1)
  have h2 := Real.sqrt_pos.2 (by positivity : 0 < ((i + 1 : ℕ) : ℝ) + 1)
  rw [mul_one_div, div_le_div_iff₀ h1 h2, one_mul]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

theorem firstP_le_one (i : ℕ) : firstP i ≤ 1 := by
  unfold firstP
  rw [div_le_one (by positivity)]
  exact Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])

/-- `√(i+2) - √(i+1) ≥ 1/(2√(i+2))`. -/
theorem firstP_sqrt (i : ℕ) : √((i : ℝ) + 1) + firstP (i + 1) / 2 ≤ √((i : ℝ) + 2) := by
  unfold firstP
  have e : ((i + 1 : ℕ) : ℝ) + 1 = i + 2 := by push_cast; ring
  rw [e]
  have h2 := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 2)
  have s1 := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 1)
  have s2 := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 2)
  rw [← le_sub_iff_add_le', div_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (√((i : ℝ) + 2) - √((i : ℝ) + 1))]

/-- `6/√(i+4) + 2 (i+2)^{-3/2} ≤ 6/√(i+2)`. -/
theorem firstP_three (i : ℕ) : 6 * (1 / √((i : ℝ) + 4)) + 2 * (firstP (i + 1) * (1 / ((i : ℝ) + 2))) ≤
    6 * firstP (i + 1) := by
  unfold firstP
  have e : ((i + 1 : ℕ) : ℝ) + 1 = i + 2 := by push_cast; ring
  rw [e]
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h2 := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 2)
  have h4 := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 4)
  have s2 := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 2)
  have s4 := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 4)
  -- `√(i+2)/√(i+4) ≤ 1 - 1/(i+4)`
  have k : √((i : ℝ) + 2) / √((i : ℝ) + 4) ≤ 1 - 1 / (i + 4) := by
    rw [← Real.sqrt_div' _ (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨?_, ?_⟩
    · rw [sub_nonneg, div_le_one (by positivity)]; linarith
    · have : ((i : ℝ) + 2) / (i + 4) = 1 - 2 * (1 / (i + 4)) := by field_simp; ring
      rw [this]; nlinarith [sq_nonneg (1 / ((i : ℝ) + 4))]
  have k2 : 1 / (3 * ((i : ℝ) + 2)) ≤ 1 / (i + 4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have e3 : 1 / √((i : ℝ) + 4) = 1 / √((i : ℝ) + 2) * (√((i : ℝ) + 2) / √((i : ℝ) + 4)) := by field_simp
  have k3 : 1 / (3 * ((i : ℝ) + 2)) = 1 / (i + 2) / 3 := by field_simp
  rw [e3]
  have := mul_le_mul_of_nonneg_left (k.trans (by linarith : 1 - 1 / ((i : ℝ) + 4) ≤ 1 - 1 / (i + 2) / 3))
    (by positivity : 0 ≤ 1 / √((i : ℝ) + 2))
  linarith

/-- The bounds for the two arguments `α_i = (1 + A_i)/2`, `β_{r+1-i} = (1 + Z_i)/2` at the step `k + 1`. -/
structure FirstStep (k r : ℕ) (ρ C δ : ℝ) (A B : ℕ → ℝ) : Prop where
  A_half : ∀ i ≤ r + 1, 1 / 2 ≤ A i ∧ A i ≤ 1
  B_half : ∀ i ≤ r + 1, 1 / 2 ≤ B i ∧ B i ≤ 1
  A_near : ∀ i ≤ r + 1, |A i - (i + (2 * k + 1)) / (2 * i + (2 * k + 1))| ≤ C * ((i + 1) * ρ ^ 2)
  B_near : ∀ i ≤ r + 1, B i - 1 / 2 ≤ C * (ρ + (i + 1) * ρ ^ 2)
  ratio : ∀ i, 1 ≤ i → i ≤ r + 1 → (1 - A i) * (1 - B i) ≤
    i / (i + (2 * k + 1)) * Real.exp (-(2 * (δ * ρ))) * (A i * B i)
  last : B (r + 1) = 1

noncomputable def fstD (A B : ℕ → ℝ) (i : ℕ) : ℝ := √(A i * B i)
noncomputable def fstE (A B : ℕ → ℝ) (i : ℕ) : ℝ := √((1 - A i) * (1 - B i))

/-- One transfer, `n_i = D_{i+1} z_i - E_{i+1} z_{i+1}`. -/
noncomputable def fstOut (A B : ℕ → ℝ) (r : ℕ) (o : ℕ → ℝ) (i : ℕ) : ℝ :=
  fstD A B (i + 1) * stepZ (fstD A B) (fstE A B) o i -
    if i + 1 ≤ r then fstE A B (i + 1) * stepZ (fstD A B) (fstE A B) o (i + 1) else 0

namespace FirstStep
variable {k r : ℕ} {ρ C δ : ℝ} {A B : ℕ → ℝ}

theorem D_sq (h : FirstStep k r ρ C δ A B) {i : ℕ} (hi : i ≤ r + 1) : fstD A B i ^ 2 = A i * B i :=
  Real.sq_sqrt (mul_nonneg (by linarith [(h.A_half i hi).1]) (by linarith [(h.B_half i hi).1]))

theorem E_sq (h : FirstStep k r ρ C δ A B) {i : ℕ} (hi : i ≤ r + 1) :
    fstE A B i ^ 2 = (1 - A i) * (1 - B i) :=
  Real.sq_sqrt (mul_nonneg (by linarith [(h.A_half i hi).2]) (by linarith [(h.B_half i hi).2]))

theorem D_half (h : FirstStep k r ρ C δ A B) {i : ℕ} (hi : i ≤ r + 1) : 1 / 2 ≤ fstD A B i :=
  Real.le_sqrt_of_sq_le (by nlinarith [(h.A_half i hi).1, (h.B_half i hi).1])

theorem E_nonneg (A B : ℕ → ℝ) (i : ℕ) : 0 ≤ fstE A B i := Real.sqrt_nonneg _

theorem E_le (h : FirstStep k r ρ C δ A B) {i : ℕ} (hi : i ≤ r + 1) : fstE A B i ≤ 1 / 2 := by
  obtain ⟨a1, a2⟩ := h.A_half i hi
  obtain ⟨b1, b2⟩ := h.B_half i hi
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have := mul_le_mul (by linarith : 1 - A i ≤ 1 / 2) (by linarith : 1 - B i ≤ 1 / 2) (by linarith) (by norm_num)
  linarith

theorem E_last (h : FirstStep k r ρ C δ A B) : fstE A B (r + 1) = 0 := by
  unfold fstE; rw [h.last]; simp

theorem E_ratio (h : FirstStep k r ρ C δ A B) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ r + 1) :
    fstE A B i ≤ √(i / (i + (2 * k + 1))) * Real.exp (-(δ * ρ)) * fstD A B i := by
  have e : Real.exp (-(δ * ρ)) = √(Real.exp (-(2 * (δ * ρ)))) := by
    rw [show -(2 * (δ * ρ)) = -(δ * ρ) + -(δ * ρ) by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [e, fstD, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (h.ratio i h1 hi)

theorem out_eq (h : FirstStep k r ρ C δ A B) (o : ℕ → ℝ) {i : ℕ} (hi : i ≤ r) :
    fstD A B (i + 1) * fstOut A B r o i =
      (A (i + 1) + B (i + 1) - 1) * stepZ (fstD A B) (fstE A B) o i - fstE A B (i + 1) * o (i + 1) := by
  have hD := h.D_sq (by omega : i + 1 ≤ r + 1)
  have hE := h.E_sq (by omega : i + 1 ≤ r + 1)
  have d0 : fstD A B (i + 1) ≠ 0 := by linarith [h.D_half (by omega : i + 1 ≤ r + 1)]
  unfold fstOut
  split_ifs with hr
  · rw [stepZ]
    field_simp
    linear_combination (stepZ (fstD A B) (fstE A B) o i) * (hD - hE)
  · obtain rfl : i = r := by omega
    have := h.E_last
    rw [h.last] at hD ⊢
    rw [this]
    linear_combination (stepZ (fstD A B) (fstE A B) o i) * hD

/-- Decay of the auxiliary variables. -/
theorem z_far (h : FirstStep k r ρ C δ A B) (hρ : 0 < ρ) {M ε : ℝ} (hM : 0 ≤ M) (hε : ε ≤ δ)
    {o : ℕ → ℝ} (ho : ∀ i ≤ r, |o i| ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) * Real.exp (-(ε * ρ * (i + 1))))
    (hk : k = 0 → ∀ i, 1 ≤ i → o i = 0) : ∀ i ≤ r, |stepZ (fstD A B) (fstE A B) o i| ≤
      6 * M * firstP i * Real.exp (-(ε * ρ * (i + 1))) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have d := h.D_half (Nat.zero_le (r + 1))
    have := ho 0 hi
    rw [stepZ, abs_div, abs_of_pos (by linarith : 0 < fstD A B 0), div_le_iff₀ (by linarith)]
    refine this.trans ?_
    have e : firstP 0 = 1 := by simp [firstP]
    rw [e, Nat.cast_zero]
    norm_num
    have q : 0 ≤ M * Real.exp (-(ε * ρ)) := by positivity
    nlinarith
  | succ i ih =>
    intro hi
    have i1 := ih (by omega)
    have d := h.D_half (by omega : i + 1 ≤ r + 1)
    have hE := h.E_ratio (by omega) (by omega : i + 1 ≤ r + 1)
    have hE0 := E_nonneg A B (i + 1)
    have o1 := ho (i + 1) hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    obtain ⟨D, hD⟩ : ∃ D, D = fstD A B (i + 1) := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = stepZ (fstD A B) (fstE A B) o i := ⟨_, rfl⟩
    obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(ε * ρ * (((i + 1 : ℕ) : ℝ) + 1))) := ⟨_, rfl⟩
    have X0 : 0 < X := hX ▸ Real.exp_pos _
    rw [← hX] at o1 ⊢
    rw [← hz] at i1
    rw [← hD] at d hE
    rw [stepZ, ← hD, ← hz, abs_div, abs_of_pos (by linarith : 0 < D), div_le_iff₀ (by linarith)]
    have ex : Real.exp (-(δ * ρ)) * Real.exp (-(ε * ρ * (i + 1))) ≤ X := by
      rw [hX, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      push_cast; nlinarith
    have pp := firstP_pos i
    -- the propagated term
    have t1 : fstE A B (i + 1) * |z| ≤ D * (6 * M * (√(((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) + (2 * k + 1))) * firstP i)) * X := by
      calc _ ≤ (√(((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) + (2 * k + 1))) * Real.exp (-(δ * ρ)) * D) *
            (6 * M * firstP i * Real.exp (-(ε * ρ * (i + 1)))) :=
            mul_le_mul hE i1 (abs_nonneg _) (hE0.trans hE)
        _ = D * (6 * M * (√(((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) + (2 * k + 1))) * firstP i)) *
            (Real.exp (-(δ * ρ)) * Real.exp (-(ε * ρ * (i + 1)))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ex (by positivity)
    have sq : √(((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) + (2 * k + 1))) * firstP i = 1 / √((i : ℝ) + 2 + 2 * k) := by
      unfold firstP
      rw [Real.sqrt_div (by positivity)]
      push_cast
      rw [show (i : ℝ) + 1 + (2 * k + 1) = i + 2 + 2 * k by ring]
      have := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 1)
      field_simp
    rw [sq] at t1
    have tri : |o (i + 1) + fstE A B (i + 1) * z| ≤ |o (i + 1)| + fstE A B (i + 1) * |z| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hE0]
    refine tri.trans ?_
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · rw [hk rfl (i + 1) (by omega), abs_zero, zero_add]
      refine t1.trans (le_of_eq ?_)
      unfold firstP; push_cast
      rw [show (i : ℝ) + 2 + 2 * 0 = i + 1 + 1 by ring]; ring
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkp
      have s4 : 1 / √((i : ℝ) + 2 + 2 * k) ≤ 1 / √((i : ℝ) + 4) := by
        have := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 4)
        exact one_div_le_one_div_of_le this (Real.sqrt_le_sqrt (by linarith))
      have p3 := firstP_three i
      have e : ((i + 1 : ℕ) : ℝ) + 1 = i + 2 := by push_cast; ring
      rw [e] at o1
      have q1 : 0 ≤ firstP (i + 1) * (1 / ((i : ℝ) + 2)) := mul_nonneg (firstP_pos _).le (by positivity)
      have MX : 0 ≤ M * X := by positivity
      have t2 : D * (6 * M * (1 / √((i : ℝ) + 2 + 2 * k))) * X ≤ D * (M * X) * (6 * (1 / √((i : ℝ) + 4))) := by
        have := mul_le_mul_of_nonneg_left s4 (by positivity : 0 ≤ D * (M * X) * 6)
        linarith
      have t3 : M * (firstP (i + 1) * (1 / ((i : ℝ) + 2))) * X ≤
          D * (M * X) * (2 * (firstP (i + 1) * (1 / ((i : ℝ) + 2)))) := by
        have := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 2 * D) (mul_nonneg MX q1)
        linarith
      have t4 := mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ D * (M * X))
      linarith

/-- `V_n ≤ (const + n/N + (n/N)²)/n`. -/
theorem V_le (h : FirstStep k r ρ C δ A B) (hC : 0 ≤ C) {i : ℕ} (hi : i ≤ r) :
    0 ≤ A (i + 1) + B (i + 1) - 1 ∧ A (i + 1) + B (i + 1) - 1 ≤
      ((2 * k + 1) + C * (ρ * (i + 1)) + 4 * C * (ρ * (i + 1)) ^ 2) * (1 / ((i : ℝ) + 1)) := by
  have a1 := h.A_half (i + 1) (by omega)
  have b1 := h.B_half (i + 1) (by omega)
  have a2 := (abs_le.1 (h.A_near (i + 1) (by omega))).2
  have b2 := h.B_near (i + 1) (by omega)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨by linarith, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = i + 1 := ⟨_, rfl⟩
  have n1 : 1 ≤ n := by linarith
  push_cast at a2 b2
  rw [← hn] at a2 b2 ⊢
  have a3 : (n + (2 * k + 1)) / (2 * n + (2 * k + 1)) - 1 / 2 ≤ (2 * k + 1) / n := by
    rw [div_sub_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hk0 hk0, mul_nonneg hk0 (by linarith : 0 ≤ n)]
  have q : C * ((n + 1) * ρ ^ 2) ≤ 2 * C * (n * ρ ^ 2) := by
    have : (n + 1) * ρ ^ 2 ≤ 2 * n * ρ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hC]
  have e : ((2 * k + 1) + C * (ρ * n) + 4 * C * (ρ * n) ^ 2) * (1 / n) =
      (2 * k + 1) / n + C * ρ + 4 * C * (n * ρ ^ 2) := by field_simp
  rw [e]
  linarith

theorem out_far (h : FirstStep k r ρ C δ A B) (hρ : 0 < ρ) (hC : 0 ≤ C) {M ε : ℝ} (hM : 0 ≤ M) (hε0 : 0 < ε)
    (hε : ε ≤ δ) {o : ℕ → ℝ}
    (ho : ∀ i ≤ r, |o i| ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) * Real.exp (-(ε * ρ * (i + 1))))
    (hk : k = 0 → ∀ i, 1 ≤ i → o i = 0) {i : ℕ} (hi : i ≤ r) :
    |fstOut A B r o i| ≤ (12 * M * ((2 * k + 1) + 2 * C / ε + 32 * C / ε ^ 2) + M) *
      (firstP i * (1 / ((i : ℝ) + 1))) * Real.exp (-(ε / 2 * ρ * (i + 1))) := by
  have d := h.D_half (by omega : i + 1 ≤ r + 1)
  have eq := h.out_eq o hi
  obtain ⟨v0, v1⟩ := h.V_le hC hi
  have z := h.z_far hρ hM hε ho hk i hi
  have hE0 := E_nonneg A B (i + 1)
  have hE1 := h.E_le (by omega : i + 1 ≤ r + 1)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have pp := firstP_pos i
  obtain ⟨y, hy⟩ : ∃ y, y = ε / 2 * ρ * ((i : ℝ) + 1) := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-y) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Real.exp_pos _
  have X1 : X ≤ 1 := by rw [hX]; exact Real.exp_le_one_iff.2 (by linarith)
  have eX : Real.exp (-(ε * ρ * ((i : ℝ) + 1))) = X * X := by
    rw [hX, ← Real.exp_add]; congr 1; rw [hy]; ring
  have ex1 : (1 + y + y ^ 2 / 2) * X ≤ 1 := by
    have := Real.quadratic_le_exp_of_nonneg y0.le
    calc _ ≤ Real.exp y * X := mul_le_mul_of_nonneg_right this X0.le
      _ = 1 := by rw [hX, ← Real.exp_add]; simp
  rw [← hy, ← hX]
  rw [eX] at z
  obtain ⟨K, hK⟩ : ∃ K, K = (2 * k + 1) + 2 * C / ε + 32 * C / ε ^ 2 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have vX : (A (i + 1) + B (i + 1) - 1) * X ≤ K * (1 / ((i : ℝ) + 1)) := by
    have ey : ρ * ((i : ℝ) + 1) = 2 * y / ε := by rw [hy]; field_simp
    rw [ey] at v1
    have : ((2 * k + 1) + C * (2 * y / ε) + 4 * C * (2 * y / ε) ^ 2) * X ≤ K := by
      have w1 : y * X ≤ 1 := by nlinarith [mul_pos y0 X0, mul_nonneg (sq_nonneg y) X0.le]
      have w2 : y ^ 2 * X ≤ 2 := by nlinarith [mul_pos y0 X0, mul_nonneg (sq_nonneg y) X0.le]
      calc _ = (2 * k + 1) * X + 2 * C / ε * (y * X) + 16 * C / ε ^ 2 * (y ^ 2 * X) := by
            field_simp; ring
        _ ≤ (2 * k + 1) * 1 + 2 * C / ε * 1 + 16 * C / ε ^ 2 * 2 := by gcongr
        _ = K := by rw [hK]; ring
    calc _ ≤ _ := mul_le_mul_of_nonneg_right v1 X0.le
      _ = ((2 * k + 1) + C * (2 * y / ε) + 4 * C * (2 * y / ε) ^ 2) * X * (1 / ((i : ℝ) + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  have t1 : (A (i + 1) + B (i + 1) - 1) * |stepZ (fstD A B) (fstE A B) o i| ≤
      6 * M * K * (firstP i * (1 / ((i : ℝ) + 1))) * X := by
    calc _ ≤ (A (i + 1) + B (i + 1) - 1) * (6 * M * firstP i * (X * X)) := mul_le_mul_of_nonneg_left z v0
      _ = 6 * M * firstP i * X * ((A (i + 1) + B (i + 1) - 1) * X) := by ring
      _ ≤ 6 * M * firstP i * X * (K * (1 / ((i : ℝ) + 1))) := mul_le_mul_of_nonneg_left vX (by positivity)
      _ = _ := by ring
  have t2 : fstE A B (i + 1) * |o (i + 1)| ≤ 1 / 2 * (M * (firstP i * (1 / ((i : ℝ) + 1))) * X) := by
    rcases Nat.lt_or_ge i r with hr | hr
    · refine mul_le_mul hE1 ((ho (i + 1) hr).trans ?_) (abs_nonneg _) (by norm_num)
      have := firstP_succ i
      have p1 := (firstP_pos (i + 1)).le
      push_cast
      gcongr
      · linarith
      · rw [hX]; refine Real.exp_le_exp.2 ?_
        have : 0 < ε * ρ := by positivity
        rw [hy]; nlinarith
    · obtain rfl : i = r := by omega
      rw [h.E_last, zero_mul]; positivity
  have t3 : fstD A B (i + 1) * |fstOut A B r o i| ≤ 6 * M * K * (firstP i * (1 / ((i : ℝ) + 1))) * X +
      1 / 2 * (M * (firstP i * (1 / ((i : ℝ) + 1))) * X) := by
    rw [← abs_of_pos (by linarith : 0 < fstD A B (i + 1)), ← abs_mul, eq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg v0]; exact t1
    · rw [abs_mul, abs_of_nonneg hE0]; exact t2
  have t4 := mul_le_mul_of_nonneg_right d (abs_nonneg (fstOut A B r o i))
  rw [← hK]
  linarith

end FirstStep

end LowerDegrees
