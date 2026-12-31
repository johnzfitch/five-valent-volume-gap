/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 6: barriers for the ratios of the two endpoint
measures. With `v_j = 2β_j - 1` the recursion is `(1 + v_{j-1})(1 - v_j) = U(κ_j)`. Three explicit lower
barriers, `±φ(X)/s + σ/(2X)` at the middle point `X` of `κ_j` and `κ_{j+1}`, and a constant.
Real variables, in the units of the paper.
-/
import Mathlib

namespace LowerDegrees

theorem ends_sign {σ : ℝ} (h : σ ^ 2 = 1) : σ = 1 ∨ σ = -1 := by
  have : (σ - 1) * (σ + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

/-- `4 u_j/s²` at `κ_j = K`, (7.1). -/
noncomputable def endsU (s n T K : ℝ) : ℝ := (T ^ 2 - K ^ 2) * (K ^ 2 - n ^ 2) / (4 * (K ^ 2 - 1 / 4) * s ^ 2)

/-- `ε φ(X)/s + σ/(2X)`. -/
noncomputable def endsW (s n T σ ε X : ℝ) : ℝ := ε * (X / (2 * s) - n * T / (2 * s * X)) + σ / (2 * X)

/-- The parameters: `s = B + k`, `n = D - A`, `T = D + A + 1`, `T - n = 2A + 1 = a + 1`. -/
structure EndsPar (m B s n T : ℝ) (a : ℕ) : Prop where
  m1 : 1 ≤ m
  a1 : (1 : ℝ) ≤ a
  T_eq : T = n + a + 1
  aB : (a : ℝ) + 2 ≤ 2 * B
  s_ge : B + 1 ≤ s
  s_le : s ≤ B + m
  n_ge : m + 1 ≤ n
  nT : (m + 1) * (2 * B + m) ≤ n * T

section
variable {m B s n T : ℝ} {a : ℕ}

namespace EndsPar

theorem s2 (h : EndsPar m B s n T a) : 5 / 2 ≤ s := by linarith [h.a1, h.aB, h.s_ge]

theorem q_ge (h : EndsPar m B s n T a) : 4 * s - 2 ≤ n * T := by
  have := h.nT; have := h.m1; have := h.s_le; have := h.a1; have := h.aB
  nlinarith [mul_nonneg (by linarith : 0 ≤ m - 1) (by linarith : 0 ≤ B - 3 / 2), sq_nonneg (m - 1)]

theorem g_ge (h : EndsPar m B s n T a) : 3 / 2 * s ≤ s ^ 2 - ((T - n) / 2) ^ 2 := by
  have e : (T - n) / 2 = (a + 1) / 2 := by rw [h.T_eq]; ring
  have := h.a1; have := h.aB; have := h.s_ge
  rw [e]
  have : ((a : ℝ) + 1) / 2 ≤ s - 3 / 2 := by linarith
  nlinarith

end EndsPar

theorem ends_barrier_alg {σ ε X : ℝ} (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1) (hX : 0 < X) (hX' : 0 < X + σ)
    (hs : 0 < s) (hq : 0 ≤ n * T) (hg : s ≤ s ^ 2 - ((T - n) / 2) ^ 2) :
    endsU s n T (X + σ / 2) ≤ (1 + endsW s n T σ ε X) * (1 - endsW s n T σ ε (X + σ)) := by
  have hP : (X + σ / 2) ^ 2 - 1 / 4 = X * (X + σ) := by linear_combination hσ / 4
  have se : (σ * ε) ^ 2 = 1 := by rw [mul_pow, hσ, hε, one_mul]
  have se1 : -1 ≤ -(σ * ε) := by nlinarith [sq_nonneg (σ * ε - 1)]
  have hs1 : 1 ≤ s := by nlinarith [sq_nonneg ((T - n) / 2)]
  have key : (1 + endsW s n T σ ε X) * (1 - endsW s n T σ ε (X + σ)) - endsU s n T (X + σ / 2) =
      ((s ^ 2 - ((T - n) / 2) ^ 2) - σ * ε * s + 1 / 8) / s ^ 2 +
      (1 / 4 * (s ^ 2 - ((T - n) / 2) ^ 2 - σ * ε * s) + n * T / 8 + 1 / 64) / (s ^ 2 * (X * (X + σ))) := by
    unfold endsU endsW
    rw [hP]
    have a1 := hX.ne'
    have a2 := hX'.ne'
    have a3 := hs.ne'
    rcases ends_sign hσ with rfl | rfl <;> rcases ends_sign hε with rfl | rfl <;>
      (field_simp; ring)
  have p1 : 0 ≤ (s ^ 2 - ((T - n) / 2) ^ 2) - σ * ε * s := by nlinarith
  have : 0 ≤ ((s ^ 2 - ((T - n) / 2) ^ 2) - σ * ε * s + 1 / 8) / s ^ 2 +
      (1 / 4 * (s ^ 2 - ((T - n) / 2) ^ 2 - σ * ε * s) + n * T / 8 + 1 / 64) / (s ^ 2 * (X * (X + σ))) := by
    have := mul_pos hX hX'
    positivity
  linarith

/-- A barrier cannot jump from below `-1` to above `1`. -/
theorem ends_no_jump {σ ε X : ℝ} (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1) (hX : 0 < X) (hX' : 0 < X + σ)
    (hs : 1 ≤ s) (hq : s ≤ n * T) (h1 : endsW s n T σ ε X ≤ -1) : endsW s n T σ ε (X + σ) < 1 := by
  by_contra h2
  rw [not_lt] at h2
  unfold endsW at h1 h2
  have s0 : 0 < s := by linarith
  have e1 : (ε * (X / (2 * s) - n * T / (2 * s * X)) + σ / (2 * X)) * (2 * s * X) =
      ε * (X ^ 2 - n * T) + σ * s := by field_simp
  have e2 : (ε * ((X + σ) / (2 * s) - n * T / (2 * s * (X + σ))) + σ / (2 * (X + σ))) * (2 * s * (X + σ)) =
      ε * ((X + σ) ^ 2 - n * T) + σ * s := by field_simp
  have m1 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * s * X)
  have m2 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 * s * (X + σ))
  rw [e1] at m1
  rw [e2] at m2
  rcases ends_sign hσ with rfl | rfl <;> rcases ends_sign hε with rfl | rfl <;>
    nlinarith

/-- The constant barrier. -/
theorem ends_U_mid (h : EndsPar m B s n T a) {K : ℝ} (hK : 1 ≤ K) :
    endsU s n T K ≤ 1 - (s ^ 2 - ((T - n) / 2) ^ 2) / (2 * s ^ 2) := by
  have s2 := h.s2
  have q := h.q_ge
  have g := h.g_ge
  have hP : 0 < K ^ 2 - 1 / 4 := by nlinarith
  obtain ⟨P, eP⟩ : ∃ P, P = K ^ 2 - 1 / 4 := ⟨_, rfl⟩
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = n * T := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = ((T - n) / 2) ^ 2 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [eA]; positivity
  unfold endsU
  rw [← eA] at g ⊢
  rw [← eP] at hP ⊢
  rw [← eQ] at q
  rw [div_le_iff₀ (by positivity)]
  have key : (1 - (s ^ 2 - A) / (2 * s ^ 2)) * (4 * P * s ^ 2) - (T ^ 2 - K ^ 2) * (K ^ 2 - n ^ 2) =
      (P - Q) ^ 2 + P * (2 * (s ^ 2 - A) + 1 / 2) - A - Q / 2 + 1 / 16 := by
    have k2 : K ^ 2 = P + 1 / 4 := by rw [eP]; ring
    rw [k2, eQ, eA]; field_simp; ring
  have : 0 ≤ (P - Q) ^ 2 + P * (2 * (s ^ 2 - A) + 1 / 2) - A - Q / 2 + 1 / 16 := by
    have As : A ≤ s ^ 2 := by nlinarith
    rcases le_or_gt P (Q / 2) with hc | hc
    · have x1 : (Q / 2) ^ 2 ≤ (P - Q) ^ 2 := by nlinarith
      have x2 : 0 ≤ P * (2 * (s ^ 2 - A) + 1 / 2) := by positivity
      nlinarith
    · have x1 : Q / 2 * (2 * (3 / 2 * s) + 1 / 2) ≤ P * (2 * (s ^ 2 - A) + 1 / 2) :=
        mul_le_mul hc.le (by linarith) (by positivity) (by positivity)
      nlinarith [sq_nonneg (P - Q)]
  linarith

theorem ends_U_nonneg {K : ℝ} (hn : 1 ≤ n) (h1 : n ≤ K) (h2 : K ≤ T) : 0 ≤ endsU s n T K := by
  unfold endsU
  have : 0 ≤ T ^ 2 - K ^ 2 := by nlinarith
  have : 0 ≤ K ^ 2 - n ^ 2 := by nlinarith
  have : 0 ≤ K ^ 2 - 1 / 4 := by nlinarith
  positivity

/-- `1 - U ≤ (s² - a² + φ²)/s²`. -/
theorem ends_U_low {K : ℝ} (hs : 0 < s) (hn : 1 ≤ n) (h1 : n ≤ K) (h2 : K ≤ T) :
    1 - endsU s n T K ≤ (s ^ 2 - ((T - n) / 2) ^ 2 + ((K ^ 2 - n * T) / (2 * K)) ^ 2) / s ^ 2 := by
  have K0 : 0 < K := by linarith
  have a1 : 0 ≤ T ^ 2 - K ^ 2 := by nlinarith
  have a2 : 0 ≤ K ^ 2 - n ^ 2 := by nlinarith
  have a3 : 0 < K ^ 2 - 1 / 4 := by nlinarith
  have : (T ^ 2 - K ^ 2) * (K ^ 2 - n ^ 2) / (4 * K ^ 2 * s ^ 2) ≤ endsU s n T K := by
    unfold endsU
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; linarith)
  have e : 1 - (T ^ 2 - K ^ 2) * (K ^ 2 - n ^ 2) / (4 * K ^ 2 * s ^ 2) =
      (s ^ 2 - ((T - n) / 2) ^ 2 + ((K ^ 2 - n * T) / (2 * K)) ^ 2) / s ^ 2 := by
    field_simp; ring
  linarith

/-- One step of a lower barrier. -/
theorem ends_barrier_step {v v' w w' U : ℝ} (hv : 0 ≤ v) (hU : 0 ≤ U) (h : (1 + v) * (1 - v') = U)
    (hw : w ≤ v) (hww : U ≤ (1 + w) * (1 - w')) (hj : w ≤ -1 → w' < 1) : w' ≤ v' := by
  rcases le_or_gt w (-1) with h1 | h1
  · have h2 := hj h1
    have : (1 + w) * (1 - w') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have h3 : 1 - v' ≤ 1 - w' ∨ w' ≤ v' := by
      right
      have hU0 : U = 0 := le_antisymm (hww.trans this) hU
      have : v' = 1 := by
        rw [hU0] at h
        rcases mul_eq_zero.1 h with h | h <;> linarith
      linarith
    rcases h3 with h3 | h3 <;> linarith
  · by_contra hc
    rw [not_le] at hc
    have x0 : 0 < 1 + w := by linarith
    rcases le_or_gt v' 1 with hv1 | hv1
    · have a1 : (1 + w) * (1 - v') ≤ (1 + v) * (1 - v') := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith
    · nlinarith

/-- **The lower barriers** along the chain, `X_j = x₀ + σ j`. -/
theorem ends_barriers (h : EndsPar m B s n T a) {σ x₀ : ℝ} (hσ : σ ^ 2 = 1) {v : ℕ → ℝ} (h0 : v 0 = 1)
    (hX : ∀ j ≤ a + 1, 0 < x₀ + σ * j) (hK : ∀ j < a + 1, n ≤ x₀ + σ * j + σ / 2 ∧ x₀ + σ * j + σ / 2 ≤ T)
    (hv : ∀ j < a + 1, (1 + v j) * (1 - v (j + 1)) = endsU s n T (x₀ + σ * j + σ / 2))
    (hst : ∀ ε : ℝ, ε ^ 2 = 1 → endsW s n T σ ε x₀ ≤ 1) : ∀ j ≤ a + 1,
      √((s ^ 2 - ((T - n) / 2) ^ 2) / (2 * s ^ 2)) ≤ v j ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → endsW s n T σ ε (x₀ + σ * j) ≤ v j := by
  have s2 := h.s2
  have g := h.g_ge
  have q := h.q_ge
  have n2 := h.n_ge
  have m1 := h.m1
  obtain ⟨e, he⟩ : ∃ e, e = √((s ^ 2 - ((T - n) / 2) ^ 2) / (2 * s ^ 2)) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ Real.sqrt_nonneg _
  have e2 : e ^ 2 = (s ^ 2 - ((T - n) / 2) ^ 2) / (2 * s ^ 2) := by
    rw [he]; exact Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have e1 : e ≤ 1 := by
    have : e ^ 2 ≤ 1 := by
      rw [e2, div_le_one (by positivity)]; nlinarith [sq_nonneg ((T - n) / 2), sq_nonneg s]
    nlinarith
  rw [← he]
  intro j
  induction j with
  | zero =>
    intro _
    rw [h0, Nat.cast_zero, mul_zero, add_zero]
    exact ⟨e1, hst⟩
  | succ j ih =>
    intro hj
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨k1, k2⟩ := hK j (by omega)
    have r := hv j (by omega)
    have U0 : 0 ≤ endsU s n T (x₀ + σ * j + σ / 2) := ends_U_nonneg (by linarith) k1 k2
    have U1 := ends_U_mid h (K := x₀ + σ * j + σ / 2) (by linarith)
    rw [← e2] at U1
    have v1 : e ≤ v (j + 1) := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_le_mul_of_nonneg_right i1 (by linarith : 0 ≤ 1 - v (j + 1))]
    refine ⟨v1, fun ε hε => ?_⟩
    have x1 := hX j (by omega)
    have x2 := hX (j + 1) hj
    have ex : x₀ + σ * ((j + 1 : ℕ) : ℝ) = x₀ + σ * j + σ := by push_cast; ring
    rw [ex] at x2 ⊢
    exact ends_barrier_step (e0.trans i1) U0 r (i2 ε hε)
      (ends_barrier_alg hσ hε x1 x2 (by linarith) (by linarith) (by linarith))
      (ends_no_jump hσ hε x1 x2 (by linarith) (by linarith))

/-- The starting values, at the bottom and at the top. -/
theorem ends_start_bot (h : EndsPar m B s n T a) {ε : ℝ} (hε : ε ^ 2 = 1) :
    endsW s n T 1 ε (n + 1 / 2) ≤ 1 := by
  have := h.s2; have := h.n_ge; have := h.m1; have := h.a1; have := h.aB; have := h.s_ge
  have e : endsW s n T 1 ε (n + 1 / 2) = (ε * ((n + 1 / 2) ^ 2 - n * T) + s) / (2 * s * (n + 1 / 2)) := by
    unfold endsW; field_simp
  have n0 : 0 < n := by linarith
  have s0 : 0 < s := by linarith
  rw [e, div_le_one (by positivity), h.T_eq]
  rcases ends_sign hε with rfl | rfl <;> nlinarith

theorem ends_start_top (h : EndsPar m B s n T a) {ε : ℝ} (hε : ε ^ 2 = 1) :
    endsW s n T (-1) ε (T - 1 / 2) ≤ 1 := by
  have := h.s2; have := h.n_ge; have := h.m1; have := h.a1; have := h.aB; have := h.s_ge
  have T0 : 0 < T - 1 / 2 := by rw [h.T_eq]; linarith
  have e : endsW s n T (-1) ε (T - 1 / 2) = (ε * ((T - 1 / 2) ^ 2 - n * T) - s) / (2 * s * (T - 1 / 2)) := by
    unfold endsW; field_simp; ring
  have s0 : 0 < s := by linarith
  rw [e, div_le_one (by positivity)]
  have hn : n = T - a - 1 := by rw [h.T_eq]; ring
  have T1 : 3 ≤ T := by rw [h.T_eq]; linarith
  rw [hn]
  rcases ends_sign hε with rfl | rfl <;> nlinarith

end

end LowerDegrees
