/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 6: one step of the transfer when the scale varies
along the chain; the decay (7). `y i = ρ_{r-i}`. The products `endsUp`, `endsDn` of the upward and of the downward
steps of the scale take the place of the comparison of `ρ_{r-i}` with `ρ_r`.
-/
import LowerDegrees.FirstStep

namespace LowerDegrees

open SharpSlope

noncomputable def endsUp (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => endsUp y i * max 1 (y (i + 1) / y i)

noncomputable def endsDn (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => endsDn y i * max 1 (y i / y (i + 1))

noncomputable def endsSum (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => endsSum y i + y i

section
variable {y : ℕ → ℝ} {r : ℕ}

theorem endsUp_one (y : ℕ → ℝ) (i : ℕ) : 1 ≤ endsUp y i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact one_le_mul_of_one_le_of_one_le ih (le_max_left _ _)

theorem endsDn_one (y : ℕ → ℝ) (i : ℕ) : 1 ≤ endsDn y i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact one_le_mul_of_one_le_of_one_le ih (le_max_left _ _)

theorem endsUp_succ (y : ℕ → ℝ) (i : ℕ) : endsUp y i ≤ endsUp y (i + 1) :=
  le_mul_of_one_le_right (by linarith [endsUp_one y i]) (le_max_left _ _)

theorem endsDn_succ (y : ℕ → ℝ) (i : ℕ) : endsDn y i ≤ endsDn y (i + 1) :=
  le_mul_of_one_le_right (by linarith [endsDn_one y i]) (le_max_left _ _)

theorem ends_max {x z : ℝ} (hx : 0 < x) (hz : 0 < z) : x * max 1 (z / x) = z * max 1 (x / z) := by
  rcases le_total x z with h | h
  · rw [max_eq_right ((one_le_div hx).2 h), max_eq_left ((div_le_one hz).2 h)]; field_simp
  · rw [max_eq_left ((div_le_one hx).2 h), max_eq_right ((one_le_div hz).2 h)]; field_simp

/-- `ρ_{r-i} = ρ_r W⁺/W⁻`. -/
theorem ends_updn (hy : ∀ i ≤ r, 0 < y i) : ∀ i ≤ r, y i * endsDn y i = y 0 * endsUp y i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have := ih (by omega)
    have m := ends_max (hy i (by omega)) (hy (i + 1) hi)
    simp only [endsUp, endsDn]
    linear_combination (max 1 (y (i + 1) / y i)) * this - (endsDn y i) * m

theorem endsSum_nonneg (hy : ∀ i ≤ r, 0 < y i) : ∀ i ≤ r + 1, 0 ≤ endsSum y i := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih => intro hi; exact add_nonneg (ih (by omega)) (hy i (by omega)).le

theorem ends_sum_up (hy : ∀ i ≤ r, 0 < y i) : ∀ i ≤ r, (i : ℝ) * y i ≤ endsUp y i * endsSum y i := by
  intro i
  induction i with
  | zero => intro _; simp [endsSum]
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    have p := hy i (by omega)
    have x1 : y (i + 1) ≤ max 1 (y (i + 1) / y i) * y i := by
      rw [← div_le_iff₀ p]; exact le_max_right _ _
    have x0 : 0 ≤ max 1 (y (i + 1) / y i) := zero_le_one.trans (le_max_left _ _)
    have w := endsUp_one y i
    simp only [endsUp, endsSum]
    push_cast
    have a1 := mul_le_mul_of_nonneg_left x1 (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
    have a2 := mul_le_mul_of_nonneg_left h x0
    have a3 := mul_le_mul_of_nonneg_right w (mul_nonneg x0 p.le)
    linarith

theorem ends_sum_dn (hy : ∀ i ≤ r, 0 < y i) : ∀ i ≤ r, (i : ℝ) * y 0 ≤ endsDn y i * endsSum y i := by
  intro i
  induction i with
  | zero => intro _; simp [endsSum]
  | succ i ih =>
    intro hi
    have h := ih (by omega)
    have p := hy i (by omega)
    have e := ends_updn hy i (by omega)
    have w := mul_le_mul_of_nonneg_left (endsUp_one y i) (hy 0 (by omega)).le
    have s := mul_le_mul_of_nonneg_right (endsDn_succ y i) (add_nonneg (endsSum_nonneg hy i (by omega)) p.le)
    simp only [endsSum]
    push_cast
    linarith

end

/-- The bounds for the arguments at the step `k + 1 = m - e`, `y i = ρ_{r-i}`, `B i = β_{r+1-i}`. -/
structure EndsStep (m k e r : ℕ) (C c σ : ℝ) (y A B Q Φ : ℕ → ℝ) : Prop where
  C1 : 1 ≤ C
  hm : m = k + 1 + e
  y_pos : ∀ i ≤ r, 0 < y i
  y_le : ∀ i ≤ r, y i ≤ C
  A_lo : ∀ i ≤ r + 1, ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1)) ≤ A i ∧ A i ≤ 1
  A_up : ∀ i ≤ r + 1, A i ≤ ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1)) + i * σ
  σ0 : 0 ≤ σ
  σ1 : σ ≤ 1
  σy : ∀ i ≤ r, σ ≤ (C * y i) ^ 2
  B_lo : ∀ i ≤ r + 1, 1 / C ≤ B i ∧ B i ≤ 1
  B_near : ∀ i ≤ r, |2 * B (i + 1) - 1| ≤ C * y i
  last : B (r + 1) = 1
  quot : ∀ i < r, (1 - B (i + 1)) / B (i + 1) = Q i * (Φ i / Φ (i + 1))
  Φ_b : ∀ i ≤ r, (y i ^ e / C) ^ 2 ≤ Φ i ∧ Φ i ≤ (C * y i ^ e) ^ 2
  rate : ∀ i < r, 0 ≤ Q i ∧ Q i ≤
    (Real.exp (-(c * y i)) / (max 1 (y i / y (i + 1)) * max 1 (y (i + 1) / y i)) ^ m) ^ 2

/-- The weight in the bound for the output at the exponent `e`. -/
noncomputable def endsH (y : ℕ → ℝ) (e : ℕ) (c : ℝ) (i : ℕ) : ℝ :=
  1 / (endsDn y i * endsUp y i ^ e) * Real.exp (-(c * endsSum y i))

theorem endsH_pos (y : ℕ → ℝ) (e : ℕ) (c : ℝ) (i : ℕ) : 0 < endsH y e c i := by
  have := endsDn_one y i
  have := endsUp_one y i
  unfold endsH; positivity

namespace EndsStep
variable {m k e r : ℕ} {C c σ : ℝ} {y A B Q Φ : ℕ → ℝ}

theorem A_half (h : EndsStep m k e r C c σ y A B Q Φ) {i : ℕ} (hi : i ≤ r + 1) : 1 / 2 ≤ A i := by
  refine le_trans ?_ (h.A_lo i hi).1
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith

theorem B_pos (h : EndsStep m k e r C c σ y A B Q Φ) {i : ℕ} (hi : i ≤ r + 1) : 0 < B i :=
  lt_of_lt_of_le (by have := h.C1; positivity) (h.B_lo i hi).1

theorem D_sq (h : EndsStep m k e r C c σ y A B Q Φ) {i : ℕ} (hi : i ≤ r + 1) : fstD A B i ^ 2 = A i * B i :=
  Real.sq_sqrt (mul_nonneg (by linarith [h.A_half hi]) (h.B_pos hi).le)

theorem E_sq (h : EndsStep m k e r C c σ y A B Q Φ) {i : ℕ} (hi : i ≤ r + 1) :
    fstE A B i ^ 2 = (1 - A i) * (1 - B i) :=
  Real.sq_sqrt (mul_nonneg (by linarith [(h.A_lo i hi).2]) (by linarith [(h.B_lo i hi).2]))

theorem D_lo (h : EndsStep m k e r C c σ y A B Q Φ) {i : ℕ} (hi : i ≤ r + 1) : 1 / (2 * C) ≤ fstD A B i := by
  have c1 := h.C1
  refine Real.le_sqrt_of_sq_le ?_
  have a := h.A_half hi
  have b := (h.B_lo i hi).1
  have e1 : (1 / (2 * C)) ^ 2 = 1 / 2 * (1 / C) * (1 / (2 * C)) := by field_simp
  have : 1 / (2 * C) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [e1]
  calc _ ≤ 1 / 2 * (1 / C) * 1 := by gcongr
    _ ≤ A i * B i := by rw [mul_one]; exact mul_le_mul a b (by positivity) (by linarith)

theorem D_pos (h : EndsStep m k e r C c σ y A B Q Φ) {i : ℕ} (hi : i ≤ r + 1) : 0 < fstD A B i :=
  lt_of_lt_of_le (by have := h.C1; positivity) (h.D_lo hi)

theorem E_one (h : EndsStep m k e r C c σ y A B Q Φ) {i : ℕ} (hi : i ≤ r + 1) : fstE A B i ≤ 1 := by
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  have a := h.A_half hi
  have a1 := (h.A_lo i hi).2
  have b := (h.B_pos hi).le
  have b1 := (h.B_lo i hi).2
  nlinarith

theorem E_last (h : EndsStep m k e r C c σ y A B Q Φ) : fstE A B (r + 1) = 0 := by
  unfold fstE; rw [h.last]; simp

theorem out_eq (h : EndsStep m k e r C c σ y A B Q Φ) (o : ℕ → ℝ) {i : ℕ} (hi : i ≤ r) :
    fstD A B (i + 1) * fstOut A B r o i =
      (A (i + 1) + B (i + 1) - 1) * stepZ (fstD A B) (fstE A B) o i - fstE A B (i + 1) * o (i + 1) := by
  have hD := h.D_sq (by omega : i + 1 ≤ r + 1)
  have hE := h.E_sq (by omega : i + 1 ≤ r + 1)
  have d0 : fstD A B (i + 1) ≠ 0 := (h.D_pos (by omega : i + 1 ≤ r + 1)).ne'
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

theorem Φ_root (h : EndsStep m k e r C c σ y A B Q Φ) {i : ℕ} (hi : i ≤ r) :
    0 < Φ i ∧ y i ^ e / C ≤ √(Φ i) ∧ √(Φ i) ≤ C * y i ^ e := by
  have c1 := h.C1
  have p := h.y_pos i hi
  obtain ⟨b1, b2⟩ := h.Φ_b i hi
  exact ⟨lt_of_lt_of_le (by positivity) b1, Real.le_sqrt_of_sq_le b1, Real.sqrt_le_iff.2 ⟨by positivity, b2⟩⟩

theorem E_ratio (h : EndsStep m k e r C c σ y A B Q Φ) {i : ℕ} (hi : i < r) :
    √(Φ (i + 1)) * fstE A B (i + 1) ≤ √(((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) + (2 * k + 1))) *
      (Real.exp (-(c * y i)) / (max 1 (y i / y (i + 1)) * max 1 (y (i + 1) / y i)) ^ m) *
        √(Φ i) * fstD A B (i + 1) := by
  have a := h.A_lo (i + 1) (by omega)
  have a2 := h.A_half (by omega : i + 1 ≤ r + 1)
  have b := h.B_pos (by omega : i + 1 ≤ r + 1)
  have b1 := (h.B_lo (i + 1) (by omega)).2
  have q := h.quot i hi
  obtain ⟨r0, r1⟩ := h.rate i hi
  have f0 := (h.Φ_root hi.le).1
  have f1 := (h.Φ_root (by omega : i + 1 ≤ r)).1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp (-(c * y i)) / (max 1 (y i / y (i + 1)) * max 1 (y (i + 1) / y i)) ^ m := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  rw [← hZ] at r1 ⊢
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((i + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have n0 : 0 < n := by rw [hn]; positivity
  rw [← hn] at a ⊢
  have e2 : 1 - A (i + 1) ≤ n / (n + (2 * k + 1)) * A (i + 1) := by
    have a1 := a.1
    rw [div_le_iff₀ (by positivity)] at a1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have e3 : 1 - B (i + 1) = Q i * (Φ i / Φ (i + 1)) * B (i + 1) := by rw [← q]; field_simp
  unfold fstE fstD
  rw [← Real.sqrt_sq Z0, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc Φ (i + 1) * ((1 - A (i + 1)) * (1 - B (i + 1))) ≤
        Φ (i + 1) * ((n / (n + (2 * k + 1)) * A (i + 1)) * (Z ^ 2 * (Φ i / Φ (i + 1)) * B (i + 1))) := by
        rw [e3]
        have := a.2
        gcongr
    _ = _ := by field_simp

/-- Decay of the auxiliary variables. -/
theorem z_far (h : EndsStep m k e r C c σ y A B Q Φ) {M ε : ℝ} (hM : 0 ≤ M) (hε : ε ≤ c)
    {o : ℕ → ℝ} (ho : ∀ i ≤ r, |o i| ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) * endsH y (e + 1) ε i)
    (hk : k = 0 → ∀ i, 1 ≤ i → o i = 0) : ∀ i ≤ r, |stepZ (fstD A B) (fstE A B) o i| ≤
      6 * C ^ 3 * M * firstP i * endsH y (e + 1) ε i := by
  have c1 := h.C1
  have c0 : 0 < C := by linarith
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, G = fun i => 1 / (endsDn y i ^ (e + 1) * endsUp y i) * Real.exp (-(ε * endsSum y i)) :=
    ⟨_, rfl⟩
  have wd := endsDn_one y
  have wu := endsUp_one y
  have wd0 : ∀ i, 0 < endsDn y i := fun i => by linarith [wd i]
  have wu0 : ∀ i, 0 < endsUp y i := fun i => by linarith [wu i]
  have G0 : ∀ i, 0 < G i := fun i => by
    have := wd0 i; have := wu0 i
    rw [hG]; positivity
  have y00 := h.y_pos 0 (Nat.zero_le r)
  have GH : ∀ i ≤ r, y i ^ e * endsH y (e + 1) ε i = y 0 ^ e * G i := fun i hi => by
    have := (wd0 i).ne'; have := (wu0 i).ne'
    have e1 : y i ^ e * endsDn y i ^ e = y 0 ^ e * endsUp y i ^ e := by
      rw [← mul_pow, ends_updn h.y_pos i hi, mul_pow]
    rw [hG]; unfold endsH
    field_simp
    linear_combination e1 * endsDn y i * endsUp y i
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * C ^ 2 * M * y 0 ^ e := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; positivity
  -- the source
  have src : ∀ i ≤ r, √(Φ i) * |o i| / fstD A B i ≤ N * (firstP i * (1 / ((i : ℝ) + 1))) * G i := fun i hi => by
    have d := h.D_lo (by omega : i ≤ r + 1)
    obtain ⟨-, -, f⟩ := h.Φ_root hi
    have p := firstP_pos i
    have H0 := endsH_pos y (e + 1) ε i
    have yp := h.y_pos i hi
    calc _ ≤ C * y i ^ e * (M * (firstP i * (1 / ((i : ℝ) + 1))) * endsH y (e + 1) ε i) / (1 / (2 * C)) :=
          div_le_div₀ (by positivity) (mul_le_mul f (ho i hi) (abs_nonneg _) (by positivity)) (by positivity) d
      _ = 2 * C ^ 2 * M * (firstP i * (1 / ((i : ℝ) + 1))) * (y i ^ e * endsH y (e + 1) ε i) := by field_simp
      _ = _ := by rw [GH i hi, hN]; ring
  have key : ∀ i ≤ r, √(Φ i) * |stepZ (fstD A B) (fstE A B) o i| ≤ 3 * N * firstP i * G i := by
    intro i
    induction i with
    | zero =>
      intro hi
      have s := src 0 hi
      have d := h.D_pos (Nat.zero_le (r + 1))
      rw [stepZ, abs_div, abs_of_pos d, ← mul_div_assoc]
      refine s.trans ?_
      have : firstP 0 = 1 := by simp [firstP]
      rw [this, Nat.cast_zero]
      have := mul_nonneg N0 (G0 0).le
      norm_num; linarith
    | succ i ih =>
      intro hi
      have i1 := ih (by omega)
      have s := src (i + 1) hi
      have d := h.D_pos (by omega : i + 1 ≤ r + 1)
      have hE := h.E_ratio (by omega : i < r)
      have hE0 : 0 ≤ fstE A B (i + 1) := Real.sqrt_nonneg _
      have pp := firstP_pos i
      have pp1 := firstP_pos (i + 1)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have yp := h.y_pos i (by omega)
      have g0 := G0 i
      have g1 := G0 (i + 1)
      -- the step of `G`
      have gs : Real.exp (-(c * y i)) / (max 1 (y i / y (i + 1)) * max 1 (y (i + 1) / y i)) ^ m * G i ≤ G (i + 1) := by
        obtain ⟨p, hp⟩ : ∃ p, p = max 1 (y i / y (i + 1)) := ⟨_, rfl⟩
        obtain ⟨q, hq⟩ : ∃ q, q = max 1 (y (i + 1) / y i) := ⟨_, rfl⟩
        have p1 : 1 ≤ p := hp ▸ le_max_left _ _
        have q1 : 1 ≤ q := hq ▸ le_max_left _ _
        have := wd0 i; have := wu0 i
        have e1 : G (i + 1) = Real.exp (-(ε * y i)) / (p ^ (e + 1) * q) * G i := by
          rw [hG]; simp only [endsUp, endsDn, endsSum]
          rw [← hp, ← hq, show -(ε * (endsSum y i + y i)) = -(ε * endsSum y i) + -(ε * y i) by ring, Real.exp_add,
            mul_pow]
          field_simp
        rw [e1, ← hp, ← hq]
        refine mul_le_mul_of_nonneg_right ?_ g0.le
        refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) (by positivity) ?_
        · have := mul_le_mul_of_nonneg_right hε yp.le; linarith
        · rw [mul_pow]
          have hm := h.hm
          exact mul_le_mul (pow_le_pow_right₀ p1 (by omega)) (le_self_pow₀ q1 (by omega)) (by positivity) (by positivity)
      -- the propagated term
      have t1 : √(Φ (i + 1)) * (fstE A B (i + 1) * |stepZ (fstD A B) (fstE A B) o i|) / fstD A B (i + 1) ≤
          3 * N * (√(((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) + (2 * k + 1))) * firstP i) * G (i + 1) := by
        rw [div_le_iff₀ d]
        obtain ⟨Z, hZ⟩ : ∃ Z, Z = Real.exp (-(c * y i)) / (max 1 (y i / y (i + 1)) * max 1 (y (i + 1) / y i)) ^ m := ⟨_, rfl⟩
        have Z0 : 0 ≤ Z := by rw [hZ]; positivity
        rw [← hZ] at gs hE
        obtain ⟨z, hz⟩ : ∃ z, z = |stepZ (fstD A B) (fstE A B) o i| := ⟨_, rfl⟩
        have z0 : 0 ≤ z := hz ▸ abs_nonneg _
        rw [← hz] at i1 ⊢
        obtain ⟨S, hS⟩ : ∃ S, S = √(((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) + (2 * k + 1))) := ⟨_, rfl⟩
        have S0 : 0 ≤ S := hS ▸ Real.sqrt_nonneg _
        rw [← hS] at hE ⊢
        calc _ = √(Φ (i + 1)) * fstE A B (i + 1) * z := by ring
          _ ≤ S * Z * √(Φ i) * fstD A B (i + 1) * z := mul_le_mul_of_nonneg_right hE z0
          _ = S * Z * fstD A B (i + 1) * (√(Φ i) * z) := by ring
          _ ≤ S * Z * fstD A B (i + 1) * (3 * N * firstP i * G i) := by gcongr
          _ = S * fstD A B (i + 1) * (3 * N * firstP i) * (Z * G i) := by ring
          _ ≤ S * fstD A B (i + 1) * (3 * N * firstP i) * G (i + 1) := by gcongr
          _ = _ := by ring
      have sq : √(((i + 1 : ℕ) : ℝ) / ((i + 1 : ℕ) + (2 * k + 1))) * firstP i = 1 / √((i : ℝ) + 2 + 2 * k) := by
        unfold firstP
        rw [Real.sqrt_div (by positivity)]
        push_cast
        rw [show (i : ℝ) + 1 + (2 * k + 1) = i + 2 + 2 * k by ring]
        have := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 1)
        field_simp
      rw [sq] at t1
      have tri : √(Φ (i + 1)) * |stepZ (fstD A B) (fstE A B) o (i + 1)| ≤ √(Φ (i + 1)) * |o (i + 1)| / fstD A B (i + 1) +
          √(Φ (i + 1)) * (fstE A B (i + 1) * |stepZ (fstD A B) (fstE A B) o i|) / fstD A B (i + 1) := by
        rw [stepZ, abs_div, abs_of_pos d, ← mul_div_assoc, ← add_div, ← mul_add]
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) d.le
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hE0]
      refine tri.trans ?_
      rcases Nat.eq_zero_or_pos k with hk1 | hkp
      · rw [hk hk1 (i + 1) (by omega), abs_zero, mul_zero, zero_div, zero_add]
        refine t1.trans (le_of_eq ?_)
        unfold firstP; push_cast
        rw [hk1, Nat.cast_zero, show (i : ℝ) + 2 + 2 * 0 = i + 1 + 1 by ring]
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkp
        have s4 : 1 / √((i : ℝ) + 2 + 2 * k) ≤ 1 / √((i : ℝ) + 4) := by
          have := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 4)
          exact one_div_le_one_div_of_le this (Real.sqrt_le_sqrt (by linarith))
        have p3 := firstP_three i
        have e' : ((i + 1 : ℕ) : ℝ) + 1 = i + 2 := by push_cast; ring
        rw [e'] at s
        have t2 := mul_le_mul_of_nonneg_left s4 (by positivity : 0 ≤ 3 * N * G (i + 1))
        have t3 := mul_le_mul_of_nonneg_left p3 (by positivity : 0 ≤ N * G (i + 1) / 2)
        linarith
  intro i hi
  have k1 := key i hi
  obtain ⟨-, f, -⟩ := h.Φ_root hi
  have yp := h.y_pos i hi
  have ye : 0 < y i ^ e := by positivity
  have k2 : y i ^ e / C * |stepZ (fstD A B) (fstE A B) o i| ≤ 3 * N * firstP i * G i :=
    (mul_le_mul_of_nonneg_right f (abs_nonneg _)).trans k1
  have e2 : 3 * N * firstP i * G i = y i ^ e / C * (6 * C ^ 3 * M * firstP i * endsH y (e + 1) ε i) := by
    have := GH i hi
    rw [hN]; field_simp
    linear_combination (-6 * M * firstP i) * this
  rw [e2] at k2
  exact le_of_mul_le_mul_left k2 (by positivity)

/-- `(i+1)|V| ≤ W⁺ (const + S + S²)`. -/
theorem V_le (h : EndsStep m k e r C c σ y A B Q Φ) {i : ℕ} (hi : i ≤ r) :
    ((i : ℝ) + 1) * |A (i + 1) + B (i + 1) - 1| ≤
      endsUp y i * ((2 * k + 3) + 2 * C ^ 2 * endsSum y i ^ 2 + C * endsSum y i + C ^ 2) := by
  have c1 := h.C1
  have a0 := h.A_half (by omega : i + 1 ≤ r + 1)
  have a1 := h.A_up (i + 1) (by omega)
  have b := abs_le.1 (h.B_near i hi)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have yp := h.y_pos i hi
  have w := endsUp_one y i
  have S0 := endsSum_nonneg h.y_pos i (by omega)
  have s0 := h.σ0
  have s1 := h.σ1
  have su := ends_sum_up h.y_pos i hi
  push_cast at a1
  have a3 : ((i : ℝ) + 1 + (2 * k + 1)) / (2 * (i + 1) + (2 * k + 1)) - 1 / 2 ≤ (2 * k + 1) / (i + 1) := by
    rw [div_sub_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hk0 hk0, mul_nonneg hk0 hi0]
  have v : |A (i + 1) + B (i + 1) - 1| ≤ (2 * k + 1) / (i + 1) + (i + 1) * σ + C * y i := by
    have : 0 ≤ (2 * (k : ℝ) + 1) / (i + 1) := by positivity
    have : 0 ≤ ((i : ℝ) + 1) * σ := by positivity
    have : 0 ≤ C * y i := by positivity
    rw [abs_le]; constructor <;> linarith
  -- `i² σ ≤ C² S²`
  have sσ : ∀ j ≤ i, (j : ℝ) * √σ ≤ C * endsSum y j := by
    intro j
    induction j with
    | zero => intro _; simp [endsSum]
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have q : √σ ≤ C * y j := Real.sqrt_le_iff.2 ⟨by have := h.y_pos j (by omega); positivity, h.σy j (by omega)⟩
      simp only [endsSum]; push_cast; linarith
  have q2 : (i : ℝ) ^ 2 * σ ≤ C ^ 2 * endsSum y i ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (sσ i le_rfl) 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt s0] at this
  have q3 : ((i : ℝ) + 1) ^ 2 * σ ≤ 2 * C ^ 2 * endsSum y i ^ 2 + 2 := by
    nlinarith [mul_nonneg (sq_nonneg ((i : ℝ) - 1)) s0]
  have yC := h.y_le i hi
  have q4 : C * (((i : ℝ) + 1) * y i) ≤ endsUp y i * (C * endsSum y i + C ^ 2) := by
    have x1 : y i ≤ endsUp y i * C := by nlinarith
    have := mul_le_mul_of_nonneg_left (add_le_add su x1) (by linarith : 0 ≤ C)
    linarith
  have q5 : (2 * (k : ℝ) + 3) + 2 * C ^ 2 * endsSum y i ^ 2 ≤ endsUp y i * ((2 * k + 3) + 2 * C ^ 2 * endsSum y i ^ 2) :=
    le_mul_of_one_le_left (by positivity) w
  have := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (i : ℝ) + 1)
  have e1 : ((i : ℝ) + 1) * ((2 * k + 1) / (i + 1) + (i + 1) * σ + C * y i) =
      (2 * k + 1) + (i + 1) ^ 2 * σ + C * ((i + 1) * y i) := by field_simp
  rw [e1] at this
  linarith

theorem out_far (h : EndsStep m k e r C c σ y A B Q Φ) {M ε : ℝ} (hM : 0 ≤ M) (hε0 : 0 < ε) (hε : ε ≤ c)
    {o : ℕ → ℝ} (ho : ∀ i ≤ r, |o i| ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) * endsH y (e + 1) ε i)
    (hk : k = 0 → ∀ i, 1 ≤ i → o i = 0) {i : ℕ} (hi : i ≤ r) :
    |fstOut A B r o i| ≤ 2 * C * (6 * C ^ 3 * M * ((2 * k + 3) + 16 * C ^ 2 / ε ^ 2 + 2 * C / ε + C ^ 2) + M) *
      (firstP i * (1 / ((i : ℝ) + 1))) * endsH y e (ε / 2) i := by
  have c1 := h.C1
  have d := h.D_lo (by omega : i + 1 ≤ r + 1)
  have dp := h.D_pos (by omega : i + 1 ≤ r + 1)
  have eq := h.out_eq o hi
  have v := h.V_le hi
  have z := h.z_far hM hε ho hk i hi
  have hE0 : 0 ≤ fstE A B (i + 1) := Real.sqrt_nonneg _
  have hE1 := h.E_one (by omega : i + 1 ≤ r + 1)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have pp := firstP_pos i
  have S0 := endsSum_nonneg h.y_pos i (by omega)
  have w := endsUp_one y i
  have w' := endsDn_one y i
  have w0 : 0 < endsUp y i := by linarith
  have w0' : 0 < endsDn y i := by linarith
  have H0 := endsH_pos y e (ε / 2) i
  obtain ⟨S, hS⟩ : ∃ S, S = endsSum y i := ⟨_, rfl⟩
  rw [← hS] at S0 v
  obtain ⟨X, hX⟩ : ∃ X, X = Real.exp (-(ε / 2 * S)) := ⟨_, rfl⟩
  have X0 : 0 < X := hX ▸ Real.exp_pos _
  have X1 : X ≤ 1 := by rw [hX]; exact Real.exp_le_one_iff.2 (by have : 0 ≤ ε / 2 * S := by positivity
                                                                 linarith)
  have HH : endsUp y i * endsH y (e + 1) ε i = endsH y e (ε / 2) i * X := by
    unfold endsH
    rw [← hS, hX, show -(ε * S) = -(ε / 2 * S) + -(ε / 2 * S) by ring, Real.exp_add]
    field_simp; ring
  have ex1 : (1 + ε / 2 * S + (ε / 2 * S) ^ 2 / 2) * X ≤ 1 := by
    have := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ ε / 2 * S)
    calc _ ≤ Real.exp (ε / 2 * S) * X := mul_le_mul_of_nonneg_right this X0.le
      _ = 1 := by rw [hX, ← Real.exp_add]; simp
  obtain ⟨K, hK⟩ : ∃ K, K = (2 * k + 3) + 16 * C ^ 2 / ε ^ 2 + 2 * C / ε + C ^ 2 := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have vX : ((2 * k + 3) + 2 * C ^ 2 * S ^ 2 + C * S + C ^ 2) * X ≤ K := by
    have g1 : 0 ≤ (ε / 2 * S) * X := by positivity
    have g2 : 0 ≤ (ε / 2 * S) ^ 2 * X := by positivity
    have w1 : S * X ≤ 2 / ε := by
      rw [le_div_iff₀ hε0]; linarith
    have w2 : S ^ 2 * X ≤ 8 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc _ = (2 * k + 3) * X + 2 * C ^ 2 * (S ^ 2 * X) + C * (S * X) + C ^ 2 * X := by ring
      _ ≤ (2 * k + 3) * 1 + 2 * C ^ 2 * (8 / ε ^ 2) + C * (2 / ε) + C ^ 2 * 1 := by gcongr
      _ = K := by rw [hK]; ring
  have t1 : |A (i + 1) + B (i + 1) - 1| * |stepZ (fstD A B) (fstE A B) o i| ≤
      6 * C ^ 3 * M * K * (firstP i * (1 / ((i : ℝ) + 1))) * endsH y e (ε / 2) i := by
    have v2 : |A (i + 1) + B (i + 1) - 1| ≤
        endsUp y i * ((2 * k + 3) + 2 * C ^ 2 * S ^ 2 + C * S + C ^ 2) * (1 / ((i : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity), mul_comm]; exact v
    have HP := endsH_pos y (e + 1) ε i
    calc _ ≤ (endsUp y i * ((2 * k + 3) + 2 * C ^ 2 * S ^ 2 + C * S + C ^ 2) * (1 / ((i : ℝ) + 1))) *
          (6 * C ^ 3 * M * firstP i * endsH y (e + 1) ε i) := mul_le_mul v2 z (abs_nonneg _) (by positivity)
      _ = ((2 * k + 3) + 2 * C ^ 2 * S ^ 2 + C * S + C ^ 2) * (1 / ((i : ℝ) + 1)) * (6 * C ^ 3 * M * firstP i) *
          (endsUp y i * endsH y (e + 1) ε i) := by ring
      _ = (((2 * k + 3) + 2 * C ^ 2 * S ^ 2 + C * S + C ^ 2) * X) *
          ((1 / ((i : ℝ) + 1)) * (6 * C ^ 3 * M * firstP i) * endsH y e (ε / 2) i) := by rw [HH]; ring
      _ ≤ K * ((1 / ((i : ℝ) + 1)) * (6 * C ^ 3 * M * firstP i) * endsH y e (ε / 2) i) :=
          mul_le_mul_of_nonneg_right vX (by positivity)
      _ = _ := by ring
  have t2 : fstE A B (i + 1) * |o (i + 1)| ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) * endsH y e (ε / 2) i := by
    rcases Nat.lt_or_ge i r with hr | hr
    · refine (mul_le_of_le_one_left (abs_nonneg _) hE1).trans ((ho (i + 1) hr).trans ?_)
      have := firstP_succ i
      have p1 := (firstP_pos (i + 1)).le
      have yp := h.y_pos i hi
      have hh : endsH y (e + 1) ε (i + 1) ≤ endsH y e (ε / 2) i := by
        unfold endsH
        refine mul_le_mul (one_div_le_one_div_of_le (by positivity) ?_) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        · refine mul_le_mul (endsDn_succ y i) ?_ (by positivity) (by linarith [endsDn_one y (i + 1)])
          calc _ ≤ endsUp y i ^ (e + 1) := pow_le_pow_right₀ w (by omega)
            _ ≤ _ := pow_le_pow_left₀ w0.le (endsUp_succ y i) _
        · simp only [endsSum]; rw [← hS]
          have := mul_nonneg hε0.le S0
          have := mul_pos hε0 yp
          linarith
      have H1 := (endsH_pos y (e + 1) ε (i + 1)).le
      push_cast
      gcongr
      linarith
    · obtain rfl : i = r := by omega
      rw [h.E_last, zero_mul]; positivity
  have t3 : fstD A B (i + 1) * |fstOut A B r o i| ≤
      6 * C ^ 3 * M * K * (firstP i * (1 / ((i : ℝ) + 1))) * endsH y e (ε / 2) i +
        M * (firstP i * (1 / ((i : ℝ) + 1))) * endsH y e (ε / 2) i := by
    rw [← abs_of_pos dp, ← abs_mul, eq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact t1
    · rw [abs_mul, abs_of_nonneg hE0]; exact t2
  have t4 := (mul_le_mul_of_nonneg_right d (abs_nonneg (fstOut A B r o i))).trans t3
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)] at t4
  rw [← hK]
  linarith

end EndsStep

end LowerDegrees
