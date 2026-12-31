/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 6: the scale `ρ = √(φ² + E²)/B` along the chain and
the ratios of the two original measures against it. Real variables, in the units of the paper.
-/
import LowerDegrees.EndsRate
import LowerDegrees.EndsStage

namespace LowerDegrees

noncomputable def endsRho (m B n T K : ℝ) : ℝ := endsP (endsM m) B n T K / B

/-- The two chains: `κ_j = n + j` at the bottom and `κ_j = T - j` at the top. -/
def EndsCase (n T σ κ₀ : ℝ) : Prop := σ = 1 ∧ κ₀ = n ∨ σ = -1 ∧ κ₀ = T

section
variable {m B s n T σ κ₀ : ℝ} {a : ℕ}

theorem EndsPar.pos (h : EndsPar m B s n T a) : 1 ≤ B ∧ 2 ≤ n ∧ 1 ≤ endsM m ∧ 0 ≤ T - n := by
  have := h.a1; have := h.aB; have hm := h.m1; have := h.n_ge; have := h.T_eq
  refine ⟨by linarith, by linarith, ?_, by linarith⟩
  have h4 := one_le_pow₀ (n := 4) hm
  unfold endsM; nlinarith

theorem EndsPar.E_ge (h : EndsPar m B s n T a) : endsM m * B ≤ endsE (endsM m) B n T := by
  have := h.aB2; unfold endsE; linarith

theorem EndsPar.P_sq (h : EndsPar m B s n T a) (K : ℝ) :
    endsP (endsM m) B n T K ^ 2 = endsPhi n T K ^ 2 + endsE (endsM m) B n T := by
  obtain ⟨b, -, M, -⟩ := h.pos
  have := h.E_ge
  have : 0 ≤ endsM m * B := by positivity
  have : 0 ≤ endsE (endsM m) B n T := by linarith
  exact Real.sq_sqrt (by positivity)

theorem EndsPar.P_pos (h : EndsPar m B s n T a) (K : ℝ) : 0 < endsP (endsM m) B n T K := by
  obtain ⟨b, -, M, -⟩ := h.pos
  have := h.E_ge
  have : 0 < endsM m * B := by positivity
  exact Real.sqrt_pos.2 (by nlinarith [sq_nonneg (endsPhi n T K)])

theorem EndsPar.rho_pos (h : EndsPar m B s n T a) (K : ℝ) : 0 < endsRho m B n T K :=
  div_pos (h.P_pos K) (by linarith [h.pos.1])

theorem EndsPar.rho_sq (h : EndsPar m B s n T a) (K : ℝ) : endsM m / B ≤ endsRho m B n T K ^ 2 := by
  have b := h.pos.1
  unfold endsRho
  rw [div_pow, h.P_sq, div_le_div_iff₀ (by linarith) (by positivity)]
  have := h.E_ge
  have := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (endsPhi n T K)] :
    endsM m * B ≤ endsPhi n T K ^ 2 + endsE (endsM m) B n T) (by linarith : 0 ≤ B)
  linarith

theorem ends_phi_abs (hn : 0 < n) {K : ℝ} (h1 : n ≤ K) (h2 : K ≤ T) : |endsPhi n T K| ≤ (T - n) / 2 := by
  unfold endsPhi
  have K0 : 0 < K := by linarith
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg (by linarith : 0 ≤ K + T) (by linarith : 0 ≤ K - n)]
  · rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg (by linarith : 0 ≤ K + n) (by linarith : 0 ≤ T - K)]

theorem EndsPar.rho_le (h : EndsPar m B s n T a) {K : ℝ} (h1 : n ≤ K) (h2 : K ≤ T) :
    endsRho m B n T K ≤ 1 + endsM m := by
  obtain ⟨b, hn, M, -⟩ := h.pos
  unfold endsRho
  rw [div_le_iff₀ (by linarith)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have p := pow_le_pow_left₀ (abs_nonneg _) (ends_phi_abs (by linarith) h1 h2) 2
  rw [sq_abs] at p
  unfold endsE
  have : endsM m * B ≤ endsM m * B ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith); nlinarith
  have : 0 ≤ (endsM m) ^ 2 * B ^ 2 + endsM m * B ^ 2 := by positivity
  nlinarith

theorem EndsPar.rho_one (h : EndsPar m B s n T a) {K : ℝ} (hK : K = n ∨ K = T) : 1 ≤ endsRho m B n T K := by
  obtain ⟨b, hn, M, hT⟩ := h.pos
  unfold endsRho
  rw [le_div_iff₀ (by linarith), one_mul]
  refine Real.le_sqrt_of_sq_le ?_
  have e : endsPhi n T K ^ 2 = ((T - n) / 2) ^ 2 := by
    unfold endsPhi
    rcases hK with rfl | rfl
    · field_simp; ring
    · have : K ≠ 0 := by linarith
      field_simp
  unfold endsE
  have : 0 ≤ endsM m * B := by positivity
  rw [e]; linarith

theorem ends_cauchy (x y : ℝ) {E : ℝ} (hE : 0 ≤ E) : x * y + E ≤ √(x ^ 2 + E) * √(y ^ 2 + E) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [mul_nonneg hE (sq_nonneg (x - y))]

theorem EndsPar.P_subM (h : EndsPar m B s n T a) {M₀ : ℝ} (M : 1 ≤ M₀) {K K' : ℝ} (h1 : n ≤ K) (h1' : n ≤ K') (hd : (K - K') ^ 2 = 1) :
    endsP M₀ B n T K ≤ endsP M₀ B n T K' + (1 / 2 + n * T / (2 * K * K')) := by
  obtain ⟨b, hn, -, hT⟩ := h.pos
  have : M₀ * B ≤ endsE M₀ B n T := by have := h.aB2; unfold endsE; linarith
  have : 0 ≤ M₀ * B := by positivity
  have l := ends_sqrt_lip (endsPhi n T K) (endsPhi n T K') (endsE M₀ B n T) (by linarith)
  have T0 : 0 < T := by linarith
  have k0 : 0 < K := by linarith
  have k0' : 0 < K' := by linarith
  have e : |K - K'| = 1 := by
    rcases ends_sign hd with h | h <;> rw [h] <;> simp
  rwa [ends_phi_sub n T k0 k0', abs_mul, e, one_mul, abs_of_pos (by positivity)] at l

theorem EndsPar.P_sub (h : EndsPar m B s n T a) {K K' : ℝ} (h1 : n ≤ K) (h1' : n ≤ K') (hd : (K - K') ^ 2 = 1) :
    endsP (endsM m) B n T K ≤ endsP (endsM m) B n T K' + (1 / 2 + n * T / (2 * K * K')) :=
  h.P_subM h.pos.2.2.1 h1 h1' hd

theorem EndsPar.lipM (h : EndsPar m B s n T a) {M₀ : ℝ} (M : 1 ≤ M₀) {K K' : ℝ} (h1 : n ≤ K) (h1' : n ≤ K') (hd : (K - K') ^ 2 = 1) :
    |1 / (endsP M₀ B n T K / B) - 1 / (endsP M₀ B n T K' / B)| ≤ 6 := by
  obtain ⟨b, hn, -, hT⟩ := h.pos
  have E0 : M₀ * B ≤ endsE M₀ B n T := by have := h.aB2; unfold endsE; linarith
  have MB : B ≤ M₀ * B := by nlinarith
  have T0 : 0 < T := by linarith
  have k0 : 0 < K := by linarith
  have k0' : 0 < K' := by linarith
  have pos : ∀ K, 0 < endsP M₀ B n T K := fun K => Real.sqrt_pos.2 (by nlinarith [sq_nonneg (endsPhi n T K)])
  have p0 := pos K
  have p0' := pos K'
  have l1 := h.P_subM M h1 h1' hd
  have l2 := h.P_subM M h1' h1 (by linarith [hd] : (K' - K) ^ 2 = 1)
  rw [show 2 * K' * K = 2 * K * K' by ring] at l2
  have c := ends_cauchy (endsPhi n T K) (endsPhi n T K') (by linarith : 0 ≤ endsE M₀ B n T)
  change _ ≤ endsP M₀ B n T K * endsP M₀ B n T K' at c
  obtain ⟨P, hP⟩ : ∃ P, P = endsP M₀ B n T K := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = endsP M₀ B n T K' := ⟨_, rfl⟩
  rw [← hP, ← hP'] at l1 l2 c
  rw [← hP] at p0 ⊢
  rw [← hP'] at p0' ⊢
  have e : 1 / (P / B) - 1 / (P' / B) = B * (P' - P) / (P * P') := by
    have : B ≠ 0 := by linarith
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos p0 p0'), div_le_iff₀ (mul_pos p0 p0'), abs_mul, abs_of_pos (by linarith : 0 < B)]
  have d : |P' - P| ≤ 1 / 2 + n * T / (2 * K * K') := abs_le.2 ⟨by linarith, by linarith⟩
  refine (mul_le_mul_of_nonneg_left d (by linarith)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left c (by norm_num)))
  have q1 := h.q_ge
  have q2 := h.nT
  have s2 := h.s2
  have m1 := h.m1
  obtain ⟨q, hq⟩ : ∃ q, q = n * T := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = K * K' := ⟨_, rfl⟩
  have pp : 0 < p := by rw [hp]; positivity
  have ef : endsPhi n T K * endsPhi n T K' = ((p - q) ^ 2 - q) / (4 * p) := by
    unfold endsPhi
    rw [← hq, div_mul_div_comm, show 2 * K * (2 * K') = 4 * p by rw [hp]; ring]
    congr 1
    rw [hp]; linear_combination (-q) * hd
  rw [ef, ← hq, show 2 * K * K' = 2 * p by rw [hp]; ring]
  rw [← hq] at q1 q2
  have q4 : 4 * B ≤ q := by nlinarith
  rcases le_or_gt q (2 * p) with hc | hc
  · have a1 : q / (2 * p) ≤ 1 := by rw [div_le_one (by positivity)]; exact hc
    have a2 : -(1 / 2) ≤ ((p - q) ^ 2 - q) / (4 * p) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (p - q)]
    nlinarith
  · have a1 : q * B / (8 * p) ≤ ((p - q) ^ 2 - q) / (4 * p) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : q * B / 2 ≤ (p - q) ^ 2 - q := by nlinarith
      nlinarith
    have a2 : B * (q / (2 * p)) = 4 * (q * B / (8 * p)) := by field_simp; ring
    have a3 : 0 ≤ q * B / (8 * p) := by
      have : 0 ≤ q := by linarith
      positivity
    rw [mul_add, a2]; linarith

theorem EndsPar.rho_lip (h : EndsPar m B s n T a) {K K' : ℝ} (h1 : n ≤ K) (h1' : n ≤ K') (hd : (K - K') ^ 2 = 1) :
    |1 / endsRho m B n T K - 1 / endsRho m B n T K'| ≤ 6 :=
  h.lipM h.pos.2.2.1 h1 h1' hd

/-! ### The chain -/

theorem EndsCase.sq (hc : EndsCase n T σ κ₀) : σ ^ 2 = 1 := by
  rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num

theorem EndsPar.mem (h : EndsPar m B s n T a) (hc : EndsCase n T σ κ₀) {j : ℕ} (hj : j ≤ a + 1) :
    n ≤ κ₀ + σ * j ∧ κ₀ + σ * j ≤ T := by
  have e := h.T_eq
  have j1 : (j : ℝ) ≤ a + 1 := by exact_mod_cast hj
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith

theorem EndsPar.mem' (h : EndsPar m B s n T a) (hc : EndsCase n T σ κ₀) {j : ℕ} (hj : j < a) :
    n + 1 ≤ κ₀ + σ * ((j + 1 : ℕ) : ℝ) := by
  have e := h.T_eq
  have j1 : (j : ℝ) + 1 ≤ a := by exact_mod_cast hj
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

theorem EndsPar.scale (h : EndsPar m B s n T a) (hc : EndsCase n T σ κ₀) :
    EndsScale a (fun j => endsRho m B n T (κ₀ + σ * j)) 6 (1 + endsM m) := by
  have e := h.T_eq
  refine ⟨fun j _ => h.rho_pos _, fun j hj => h.rho_le (h.mem hc hj).1 (h.mem hc hj).2, fun j hj => ?_, ?_, ?_⟩
  · refine h.rho_lip (h.mem hc (by omega)).1 (h.mem hc (by omega)).1 ?_
    push_cast
    have := hc.sq
    linear_combination this
  · refine h.rho_one ?_
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · refine h.rho_one ?_
    push_cast
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; rw [e]; ring
    · left; rw [e]; ring

/-- `1 - U ≤ ρ²`. -/
theorem EndsPar.U_rho (h : EndsPar m B s n T a) {K : ℝ} (h1 : n ≤ K) (h2 : K ≤ T) :
    1 - endsU s n T K ≤ endsRho m B n T K ^ 2 := by
  obtain ⟨b, hn, M, hT⟩ := h.pos
  have s0 : 0 < s := by linarith [h.s2]
  refine (ends_U_low s0 (by linarith) h1 h2).trans ?_
  unfold endsRho
  rw [div_pow (endsP (endsM m) B n T K), h.P_sq]
  have num : s ^ 2 - ((T - n) / 2) ^ 2 + ((K ^ 2 - n * T) / (2 * K)) ^ 2 ≤ endsPhi n T K ^ 2 + endsE (endsM m) B n T := by
    unfold endsE endsPhi
    have m1 := h.m1
    have : s ^ 2 ≤ (B + m) ^ 2 := pow_le_pow_left₀ s0.le h.s_le 2
    have m3 : 2 * m + m ^ 2 ≤ endsM m := by
      unfold endsM
      have h4 := one_le_pow₀ (n := 2) m1
      have h5 : m ^ 2 ≤ m ^ 4 := pow_le_pow_right₀ m1 (by norm_num)
      have h6 : m ≤ m ^ 2 := by nlinarith
      nlinarith [mul_nonneg (by positivity : 0 ≤ m ^ 4) (by linarith : 0 ≤ m)]
    have : (2 * m + m ^ 2) * B ≤ endsM m * B := mul_le_mul_of_nonneg_right m3 (by linarith)
    nlinarith
  have den : B ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [h.s_ge]) 2
  have := h.aB2
  exact div_le_div₀ (by rw [← h.P_sq]; positivity) num (by positivity) den

/-- **The original ratios**, `v = 2β - 1`. -/
theorem EndsPar.chain (h : EndsPar m B s n T a) (hc : EndsCase n T σ κ₀) {v : ℕ → ℝ} (h0 : v 0 = 1)
    (hv1 : ∀ j ≤ a + 1, v j ≤ 1)
    (hv : ∀ j < a + 1, (1 + v j) * (1 - v (j + 1)) = endsU s n T (κ₀ + σ * ((j + 1 : ℕ) : ℝ))) :
    (∀ j ≤ a + 1, 0 ≤ v j ∧ v j ≤ (8 + 6 * (1 + endsM m)) * endsRho m B n T (κ₀ + σ * j)) ∧
    ∀ j < a, (1 - v (j + 1)) / (1 + v (j + 1)) *
      (max 1 (endsRho m B n T (κ₀ + σ * ((j + 1 : ℕ) : ℝ)) / endsRho m B n T (κ₀ + σ * j)) *
        max 1 (endsRho m B n T (κ₀ + σ * j) / endsRho m B n T (κ₀ + σ * ((j + 1 : ℕ) : ℝ)))) ^ (2 * m) ≤
      Real.exp (-(2 * (1 / (10 * m ^ 2) / ((1 + m) * (10 + 2 * √(1 + endsM m))) *
        endsRho m B n T (κ₀ + σ * ((j + 1 : ℕ) : ℝ))))) := by
  obtain ⟨b, hn, M, hT⟩ := h.pos
  have m1 := h.m1
  have σ2 := hc.sq
  have hS := h.scale hc
  have bar := ends_barriers h (x₀ := κ₀ + σ / 2) σ2 h0
    (fun j hj => by
      have := h.mem hc hj
      rcases ends_sign σ2 with r | r <;> rw [r] at this ⊢ <;> linarith)
    (fun j hj => by
      have := h.mem hc (by omega : j + 1 ≤ a + 1)
      push_cast at this
      constructor <;> linarith)
    (fun j hj => by rw [hv j hj]; congr 1; push_cast; ring)
    (fun ε hε => by
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ends_start_bot h hε
      · have := ends_start_top h hε
        rwa [show κ₀ - 1 / 2 = κ₀ + -1 / 2 by ring] at this)
  have v0 : ∀ j ≤ a + 1, 0 ≤ v j := fun j hj => (Real.sqrt_nonneg _).trans (bar j hj).1
  constructor
  · intro j hj
    refine ⟨v0 j hj, ?_⟩
    obtain ⟨L, hL⟩ : ∃ L, L = 8 + 6 * (1 + endsM m) := ⟨_, rfl⟩
    rw [← hL]
    have L8 : 8 ≤ L := by rw [hL]; linarith
    induction j with
    | zero =>
      have := hS.first
      rw [h0]; nlinarith
    | succ j ih =>
      have i1 := ih (by omega)
      obtain ⟨k1, k2⟩ := h.mem hc hj
      have r := hv j (by omega)
      have u := h.U_rho k1 k2
      have a1 := (hS.adj (by omega : j ≤ a)).1
      have l := (abs_le.1 (hS.lip j (by omega))).2
      have p0 := hS.pos j (by omega)
      have p1 := hS.pos (j + 1) (by omega)
      obtain ⟨x, hx⟩ : ∃ x, x = endsRho m B n T (κ₀ + σ * j) := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = endsRho m B n T (κ₀ + σ * ((j + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
      rw [← hx] at i1 a1 l p0
      rw [← hy] at a1 l p1 u ⊢
      have vj := v0 j (by omega)
      rcases le_or_gt 1 (L * y) with hy1 | hy1
      · exact (hv1 _ hj).trans hy1
      · -- `x - y ≤ 6xy`, `y ≤ (L - 8 + 1) x`
        have d : x - y ≤ 6 * (x * y) := by
          have e : 1 / y - 1 / x = (x - y) / (x * y) := by field_simp
          rw [e, div_le_iff₀ (mul_pos p0 p1)] at l; exact l
        have a2 : y ≤ L * x := a1.trans (mul_le_mul_of_nonneg_right (by rw [hL]; linarith) p0.le)
        by_contra hcon
        rw [not_le] at hcon
        have z1 : (1 + v j) * (1 - v (j + 1)) < (1 + L * x) * (1 - L * y) := by
          refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : 1 + v j ≤ 1 + L * x)
            (by linarith [hv1 _ hj])) ?_
          exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
        rw [r] at z1
        -- `(1 + Lx)(1 - Ly) ≤ 1 - y²`
        have z2 : y ^ 2 ≤ L * (x * y) := by nlinarith
        have z3 : 0 < x * y := mul_pos p0 p1
        nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ L) (by linarith : 0 ≤ L - 8)) z3.le]
  · intro j hj
    obtain ⟨K, hK⟩ : ∃ K, K = κ₀ + σ * ((j + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hK' : κ₀ + σ * j = K - σ := by rw [hK]; push_cast; ring
    have n1 : n + 1 ≤ K := by rw [hK]; exact h.mem' hc hj
    obtain ⟨b1, b2⟩ := bar (j + 1) (by omega)
    have eX : κ₀ + σ / 2 + σ * ((j + 1 : ℕ) : ℝ) = K + σ / 2 := by rw [hK]; ring
    rw [eX] at b2
    have w0 := v0 (j + 1) (by omega)
    have w1 := hv1 (j + 1) (by omega)
    have nK' : n ≤ K - σ := by rw [← hK']; exact (h.mem hc (by omega)).1
    rw [← hK, hK']
    obtain ⟨w, hw⟩ : ∃ w, w = v (j + 1) := ⟨_, rfl⟩
    rw [← hw] at b1 b2 w0 w1 ⊢
    have hB0 : 0 < B := by linarith
    -- the ratio of the scales
    have rt : ∀ {Y Y' : ℝ}, (Y = K ∧ Y' = K - σ ∨ Y = K - σ ∧ Y' = K) →
        endsRho m B n T Y' / endsRho m B n T Y ≤ Real.exp ((1 - 1 / (10 * m ^ 2)) * w / m) := by
      intro Y Y' hY
      have rr := ends_rate h σ2 n1 rfl (b2 (-1) (by norm_num)) b1 hY
      have nY : n ≤ Y := by rcases hY with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> linarith
      have nY' : n ≤ Y' := by rcases hY with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith
      have dY : (Y' - Y) ^ 2 = 1 := by rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linear_combination σ2
      have eY : 2 * Y' * Y = 2 * K * (K - σ) := by rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
      have s1 := h.P_sub nY' nY dY
      rw [eY] at s1
      have p := h.P_pos Y
      have e1 : endsRho m B n T Y' / endsRho m B n T Y = endsP (endsM m) B n T Y' / endsP (endsM m) B n T Y := by
        unfold endsRho; field_simp
      rw [e1]
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [div_le_iff₀ p, add_mul, one_mul]
      have : 1 / 2 + n * T / (2 * K * (K - σ)) ≤ (1 - 1 / (10 * m ^ 2)) * w / m * endsP (endsM m) B n T Y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
      linarith
    have t1 := rt (Or.inr ⟨rfl, rfl⟩)
    have t2 := rt (Or.inl ⟨rfl, rfl⟩)
    have r0 := h.rho_pos K
    have r0' := h.rho_pos (K - σ)
    have c1 : 0 ≤ 1 - 1 / (10 * m ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    have X1 : 1 ≤ Real.exp ((1 - 1 / (10 * m ^ 2)) * w / m) := Real.one_le_exp (by positivity)
    have mx : max 1 (endsRho m B n T K / endsRho m B n T (K - σ)) * max 1 (endsRho m B n T (K - σ) / endsRho m B n T K) ≤
        Real.exp ((1 - 1 / (10 * m ^ 2)) * w / m) := by
      rcases le_total (endsRho m B n T K) (endsRho m B n T (K - σ)) with hh | hh
      · rw [max_eq_left ((div_le_one r0').2 hh), one_mul]; exact max_le X1 t2
      · rw [max_eq_left ((div_le_one r0).2 hh), mul_one]; exact max_le X1 t1
    have mp : (max 1 (endsRho m B n T K / endsRho m B n T (K - σ)) *
        max 1 (endsRho m B n T (K - σ) / endsRho m B n T K)) ^ (2 * m) ≤ Real.exp (2 * ((1 - 1 / (10 * m ^ 2)) * w)) := by
      refine (Real.rpow_le_rpow (by positivity) mx (by linarith)).trans (le_of_eq ?_)
      rw [← Real.exp_mul]; congr 1; field_simp
    have ro := ends_rho_le h σ2 n1 b2 b1
    change endsRho m B n T K ≤ _ at ro
    obtain ⟨G, hG⟩ : ∃ G, G = (1 + m) * (10 + 2 * √(1 + endsM m)) := ⟨_, rfl⟩
    have G0 : 0 < G := by rw [hG]; positivity
    rw [← hG] at ro ⊢
    calc _ ≤ Real.exp (-(2 * w)) * Real.exp (2 * ((1 - 1 / (10 * m ^ 2)) * w)) :=
          mul_le_mul (ends_artanh w0) mp (by positivity) (Real.exp_pos _).le
      _ = Real.exp (-(2 * (1 / (10 * m ^ 2) * w))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
          refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ two_pos.le))
          have : 0 ≤ 1 / (10 * m ^ 2) := by positivity
          calc _ ≤ 1 / (10 * m ^ 2) / G * (G * w) := by gcongr
            _ = _ := by field_simp

end

end LowerDegrees
