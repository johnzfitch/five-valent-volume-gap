/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 6: the rate of decay of the original
measures. For `v = 2β_j - 1` above the three barriers, `(1 - v)/(1 + v)` pays for the `2m`-th power of the ratio
of two neighbouring scales and leaves `e^{-cρ}`. The scale is `ρ = √(φ² + E²)/B` with
`E² = B² - a² + M B`, `M` large in terms of `m`. This holds for all `n = D - A ≥ m + 1`; the division of the
paper into bounded and large `n` is not needed.
-/
import LowerDegrees.EndsBarrier

namespace LowerDegrees

noncomputable def endsPhi (n T K : ℝ) : ℝ := (K ^ 2 - n * T) / (2 * K)
noncomputable def endsE (M B n T : ℝ) : ℝ := B ^ 2 - ((T - n) / 2) ^ 2 + M * B
noncomputable def endsP (M B n T K : ℝ) : ℝ := √(endsPhi n T K ^ 2 + endsE M B n T)

/-- `(1 - v)/(1 + v) ≤ e^{-2v}`. -/
theorem ends_artanh {v : ℝ} (h0 : 0 ≤ v) : (1 - v) / (1 + v) ≤ Real.exp (-(2 * v)) := by
  rw [div_le_iff₀ (by linarith)]
  have key : MonotoneOn (fun x : ℝ => Real.exp (-(2 * x)) * (1 + x) - (1 - x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx => ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hd : HasDerivAt (fun x : ℝ => Real.exp (-(2 * x)) * (1 + x) - (1 - x))
        (Real.exp (-(2 * x)) * (-(2 * 1)) * (1 + x) + Real.exp (-(2 * x)) * 1 - (-1)) x :=
      ((((hasDerivAt_id x).const_mul 2).neg.exp).mul ((hasDerivAt_id x).const_add 1)).sub
        ((hasDerivAt_id x).const_sub 1)
    rw [hd.deriv]
    have e : Real.exp (-(2 * x)) * (1 + 2 * x) ≤ 1 := by
      have := Real.add_one_le_exp (2 * x)
      calc _ ≤ Real.exp (-(2 * x)) * Real.exp (2 * x) := by gcongr; linarith
        _ = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have := key (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h0) h0
  simp only [mul_zero, neg_zero, Real.exp_zero, add_zero, sub_zero, mul_one, sub_self] at this
  linarith

theorem ends_sqrt_lip (x y E : ℝ) (hE : 0 ≤ E) : √(x ^ 2 + E) ≤ √(y ^ 2 + E) + |x - y| := by
  have h := Real.sqrt_nonneg (y ^ 2 + E)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt (by positivity : 0 ≤ y ^ 2 + E)
  have h2 : |y| ≤ √(y ^ 2 + E) := Real.abs_le_sqrt (by linarith)
  have h3 : x ^ 2 ≤ (|y| + |x - y|) ^ 2 := by
    rw [← sq_abs x]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have := abs_add_le y (x - y); rwa [add_sub_cancel] at this
  have h4 := sq_abs y
  nlinarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg (x - y))]

theorem ends_phi_sub (n T : ℝ) {K K' : ℝ} (h : 0 < K) (h' : 0 < K') :
    endsPhi n T K - endsPhi n T K' = (K - K') * (1 / 2 + n * T / (2 * K * K')) := by
  unfold endsPhi; field_simp; ring

section
variable {m B s n T : ℝ} {a : ℕ}

theorem EndsPar.s_B (h : EndsPar m B s n T a) : 0 < B ∧ s ≤ (1 + m) * B := by
  have := h.a1; have := h.aB; have := h.m1; have := h.s_le
  exact ⟨by linarith, by nlinarith⟩

theorem EndsPar.aB2 (h : EndsPar m B s n T a) : 0 ≤ B ^ 2 - ((T - n) / 2) ^ 2 := by
  have := h.a1; have := h.aB
  rw [show (T - n) / 2 = (a + 1) / 2 by rw [h.T_eq]; ring]; nlinarith

/-- Two numbers against the first barrier: the region `K² ≤ ζ s`. -/
theorem ends_num {K Y X σ : ℝ} (hm : 1 ≤ m) (hK : m + 2 ≤ K)
    (h : σ = 1 ∧ X = K + 1 / 2 ∧ K - 1 ≤ Y ∨ σ = -1 ∧ X = K - 1 / 2 ∧ K ≤ Y) :
    m * (1 + 3 * (1 / (100 * m ^ 2))) * X ≤
      (1 - 1 / (10 * m ^ 2)) * (m + 1 + σ / 2 - 3 * (1 / (100 * m ^ 2))) * Y := by
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / m := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; exact hm
  have mr : m * r = 1 := by rw [hr]; field_simp
  have e1 : 1 / (100 * m ^ 2) = r ^ 2 / 100 := by rw [hr]; field_simp
  have e2 : 1 / (10 * m ^ 2) = r ^ 2 / 10 := by rw [hr]; field_simp
  rw [e1, e2]
  have l : m * (1 + 3 * (r ^ 2 / 100)) = m + 3 / 100 * r := by linear_combination (3 / 100 * r) * mr
  rw [l]
  have r2 : r ^ 2 ≤ r := by nlinarith
  rcases h with ⟨rfl, rfl, hY⟩ | ⟨rfl, rfl, hY⟩
  · have c : m + 3 / 2 - 1 / 10 * r - 18 / 100 * r ^ 2 ≤
        (1 - r ^ 2 / 10) * (m + 1 + 1 / 2 - 3 * (r ^ 2 / 100)) := by
      have : (1 - r ^ 2 / 10) * (m + 1 + 1 / 2 - 3 * (r ^ 2 / 100)) =
          m + 3 / 2 - 1 / 10 * r * (m * r) - 18 / 100 * r ^ 2 + 3 / 1000 * r ^ 4 := by ring
      rw [this, mr]; nlinarith [sq_nonneg (r ^ 2)]
    have c0 : 0 ≤ m + 3 / 2 - 1 / 10 * r - 18 / 100 * r ^ 2 := by nlinarith
    refine le_trans ?_ (mul_le_mul c hY (by linarith) (c0.trans c))
    obtain ⟨t, rfl⟩ : ∃ t, K = m + 2 + t := ⟨K - m - 2, by ring⟩
    have t0 : 0 ≤ t := by linarith
    have e : (m + 3 / 2 - 1 / 10 * r - 18 / 100 * r ^ 2) * (m + 2 + t - 1) -
        (m + 3 / 100 * r) * (m + 2 + t + 1 / 2) =
        3 / 2 - 1 / 10 * r - 18 / 100 * r ^ 2 - 5 / 2 * (3 / 100 * r) - 13 / 100 * (m * r) - 18 / 100 * r * (m * r) +
          t * (3 / 2 - 13 / 100 * r - 18 / 100 * r ^ 2) := by ring
    rw [mr] at e
    have := mul_nonneg t0 (by nlinarith : 0 ≤ 3 / 2 - 13 / 100 * r - 18 / 100 * r ^ 2)
    nlinarith
  · have c : m + 3 / 100 * r ≤ (1 - r ^ 2 / 10) * (m + 1 + -1 / 2 - 3 * (r ^ 2 / 100)) := by
      have : (1 - r ^ 2 / 10) * (m + 1 + -1 / 2 - 3 * (r ^ 2 / 100)) =
          m + 1 / 2 - 1 / 10 * r * (m * r) - 8 / 100 * r ^ 2 + 3 / 1000 * r ^ 4 := by ring
      rw [this, mr]; nlinarith [sq_nonneg (r ^ 2)]
    exact mul_le_mul c (by linarith) (by linarith) (le_trans (by positivity) c)

theorem ends_W1 (hs : 0 < s) {X : ℝ} (σ : ℝ) (hX : 0 < X) :
    endsW s n T σ (-1) X = (n * T / (2 * s) + σ / 2 - X ^ 2 / (2 * s)) / X := by
  unfold endsW; field_simp; ring

set_option maxHeartbeats 800000 in
/-- The region `K² ≤ ζ s`, `ζ = 1/(100 m²)`. -/
theorem ends_regionA (h : EndsPar m B s n T a) {σ K K' : ℝ} (hσ : σ ^ 2 = 1) (hK : n + 1 ≤ K) (hK' : K' = K - σ)
    (hA : K ^ 2 ≤ 1 / (100 * m ^ 2) * s) {Y Y' : ℝ} (hY : Y = K ∧ Y' = K' ∨ Y = K' ∧ Y' = K) :
    m * (1 / 2 + n * T / (2 * K * K')) ≤
      (1 - 1 / (10 * m ^ 2)) * endsW s n T σ (-1) (K + σ / 2) * |endsPhi n T Y| := by
  have hm := h.m1
  have hs := h.s2
  have hq := h.q_ge
  have hn := h.n_ge
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = 1 / (100 * m ^ 2) := ⟨_, rfl⟩
  have ζ0 : 0 < ζ := by rw [hζ]; positivity
  have ζ1 : ζ ≤ 1 / 100 := by rw [hζ]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  rw [← hζ] at hA
  obtain ⟨q, hq'⟩ : ∃ q, q = n * T := ⟨_, rfl⟩
  have K3 : 3 ≤ K := by linarith
  have σ1 := ends_sign hσ
  have hKK : K - 1 ≤ K' ∧ K' ≤ K + 1 := by rcases σ1 with rfl | rfl <;> constructor <;> linarith
  have k0 : 0 < K := by linarith
  have k0' : 0 < K' := by linarith
  have b1 : (K + 1) ^ 2 ≤ ζ * q := by rw [hq']; nlinarith
  have q0 : 0 < q := by rw [hq']; linarith
  have y0 : 0 < Y := by rcases hY with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
  have y0' : 0 < Y' := by rcases hY with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> assumption
  have yK : Y ≤ K + 1 ∧ Y' ≤ K + 1 := by rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith
  have yy : K * K' = Y * Y' := by rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
  have x0 : 0 < K + σ / 2 := by rcases σ1 with rfl | rfl <;> linarith
  have y2 : Y ^ 2 ≤ ζ * q := (pow_le_pow_left₀ y0.le yK.1 2).trans b1
  have y3 : Y * Y' ≤ ζ * q := (mul_le_mul yK.1 yK.2 y0'.le (by linarith)).trans (by linarith [sq (K + 1)])
  have ζq : ζ * q ≤ 1 / 100 * q := mul_le_mul_of_nonneg_right ζ1 q0.le
  -- `φ(Y)`
  have eφ : |endsPhi n T Y| = (q - Y ^ 2) / (2 * Y) := by
    unfold endsPhi
    rw [← hq', abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), ← neg_div, neg_sub]
  have r1 : q + Y * Y' ≤ (1 + 3 * ζ) * (q - Y ^ 2) := by
    have : (1 + 3 * ζ) * (q - ζ * q) ≤ (1 + 3 * ζ) * (q - Y ^ 2) := by gcongr
    have : 0 ≤ ζ * q * (1 - 3 * ζ) := by have : 0 ≤ 1 - 3 * ζ := by linarith
                                         positivity
    nlinarith
  -- the barrier
  have s0 : 0 < s := by linarith
  have sK : (m + 1) * m ≤ 2 * ζ * s := by
    have c1 : (m + 2) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  have w : (m + 1 + σ / 2 - 3 * ζ) / (K + σ / 2) ≤ endsW s n T σ (-1) (K + σ / 2) := by
    rw [ends_W1 s0 σ x0, ← hq']
    refine div_le_div_of_nonneg_right ?_ x0.le
    have a1 : m + 1 - ζ ≤ q / (2 * s) := by
      rw [le_div_iff₀ (by positivity), hq']
      have c1 := h.nT
      have c2 := mul_nonneg (by linarith : 0 ≤ m + 1) (by linarith [h.s_le] : 0 ≤ B + m - s)
      linarith
    have a2 : (K + σ / 2) ^ 2 / (2 * s) ≤ 2 * ζ := by
      rw [div_le_iff₀ (by positivity)]
      have : (K + σ / 2) ^ 2 ≤ 2 * K ^ 2 := by rcases σ1 with rfl | rfl <;> nlinarith
      nlinarith
    linarith
  have N := ends_num (m := m) (K := K) (Y := Y') (X := K + σ / 2) (σ := σ) hm (by linarith) (by
    rcases σ1 with rfl | rfl
    · left; refine ⟨rfl, rfl, ?_⟩
      rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
    · right; refine ⟨rfl, by ring, ?_⟩
      rcases hY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith)
  rw [← hζ] at N
  have c0 : 0 ≤ 1 - 1 / (10 * m ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith [one_le_pow₀ (n := 2) hm]
  rw [eφ, ← hq']
  have qY : 0 ≤ q - Y ^ 2 := by linarith
  generalize K + σ / 2 = X at x0 w N ⊢
  calc m * (1 / 2 + q / (2 * K * K')) = m * (q + Y * Y') / (2 * (Y * Y')) := by
        rw [← yy]; field_simp; ring
    _ ≤ m * ((1 + 3 * ζ) * (q - Y ^ 2)) / (2 * (Y * Y')) := by gcongr
    _ = m * (1 + 3 * ζ) * X / (X * Y') * ((q - Y ^ 2) / (2 * Y)) := by field_simp
    _ ≤ (1 - 1 / (10 * m ^ 2)) * (m + 1 + σ / 2 - 3 * ζ) * Y' / (X * Y') * ((q - Y ^ 2) / (2 * Y)) := by
        gcongr
    _ = (1 - 1 / (10 * m ^ 2)) * ((m + 1 + σ / 2 - 3 * ζ) / X) * ((q - Y ^ 2) / (2 * Y)) := by field_simp
    _ ≤ _ := by gcongr

/-- The first barrier in the region `2K² ≤ nT`. -/
theorem ends_W1_low (h : EndsPar m B s n T a) {σ K : ℝ} (hσ : σ ^ 2 = 1) (hK : n + 1 ≤ K) (hA : 2 * K ^ 2 ≤ n * T) :
    n * T / (20 * s * K) ≤ endsW s n T σ (-1) (K + σ / 2) := by
  have hs := h.s2
  have hq := h.q_ge
  have hn := h.n_ge
  have hm := h.m1
  have K3 : 3 ≤ K := by linarith
  have σ1 := ends_sign hσ
  have x0 : 0 < K + σ / 2 := by rcases σ1 with rfl | rfl <;> linarith
  have x1 : K + σ / 2 ≤ 5 / 4 * K := by rcases σ1 with rfl | rfl <;> linarith
  have s0 : 0 < s := by linarith
  have q0 : 0 < n * T := by linarith
  have e : endsW s n T σ (-1) (K + σ / 2) = (n * T - (K + σ / 2) ^ 2 + σ * s) / (2 * s * (K + σ / 2)) := by
    unfold endsW; field_simp; ring
  have num : n * T / 8 ≤ n * T - (K + σ / 2) ^ 2 + σ * s := by rcases σ1 with rfl | rfl <;> nlinarith
  rw [e]
  calc n * T / (20 * s * K) = n * T / 8 / (2 * s * (5 / 4 * K)) := by field_simp; ring
    _ ≤ _ := div_le_div₀ (by linarith) num (by positivity) (by gcongr)

theorem ends_e_ge (h : EndsPar m B s n T a) :
    √(3 / (4 * s)) ≤ √((s ^ 2 - ((T - n) / 2) ^ 2) / (2 * s ^ 2)) := by
  have hs := h.s2
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h.g_ge (by positivity : 0 ≤ s)]

/-- The constant of `E²`. -/
def endsM (m : ℝ) : ℝ := 250000 * m ^ 4 * (1 + m)

theorem ends_E_ge (h : EndsPar m B s n T a) : 250000 * m ^ 4 * s ≤ endsE (endsM m) B n T := by
  have := h.aB2
  have hm := h.m1
  have := mul_le_mul_of_nonneg_left h.s_B.2 (by positivity : 0 ≤ 250000 * m ^ 4)
  unfold endsE endsM; linarith

/-- **The change of the scale against the barriers.** -/
theorem ends_rate (h : EndsPar m B s n T a) {σ K K' v : ℝ} (hσ : σ ^ 2 = 1) (hK : n + 1 ≤ K) (hK' : K' = K - σ)
    (h1 : endsW s n T σ (-1) (K + σ / 2) ≤ v) (h2 : √((s ^ 2 - ((T - n) / 2) ^ 2) / (2 * s ^ 2)) ≤ v)
    {Y Y' : ℝ} (hY : Y = K ∧ Y' = K' ∨ Y = K' ∧ Y' = K) :
    m * (1 / 2 + n * T / (2 * K * K')) ≤ (1 - 1 / (10 * m ^ 2)) * v * endsP (endsM m) B n T Y := by
  have hm := h.m1
  have hs := h.s2
  have hq := h.q_ge
  have hn := h.n_ge
  have s0 : 0 < s := by linarith
  have v0 : 0 ≤ v := (Real.sqrt_nonneg _).trans h2
  have E0 := ends_E_ge h
  have c0 : 1 / 2 ≤ 1 - 1 / (10 * m ^ 2) := by
    have : 1 / (10 * m ^ 2) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have pφ : |endsPhi n T Y| ≤ endsP (endsM m) B n T Y :=
    Real.abs_le_sqrt (by have : 0 ≤ 250000 * m ^ 4 * s := by positivity
                         linarith)
  have pE : 500 * m ^ 2 * √s ≤ endsP (endsM m) B n T Y := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt s0.le]
    have := sq_nonneg (endsPhi n T Y)
    nlinarith
  have p0 : 0 ≤ endsP (endsM m) B n T Y := Real.sqrt_nonneg _
  have K3 : 3 ≤ K := by linarith
  have σ1 := ends_sign hσ
  have k1 : 2 / 3 * K ≤ K' := by rw [hK']; rcases σ1 with rfl | rfl <;> linarith
  have k0' : 0 < K' := by linarith
  have q0 : 0 < n * T := by linarith
  have ss := Real.sqrt_pos.2 s0
  have ss2 := Real.sq_sqrt s0.le
  rcases le_or_gt (K ^ 2) (1 / (100 * m ^ 2) * s) with hA | hA
  · refine (ends_regionA h hσ hK hK' hA hY).trans ?_
    gcongr
  · rcases le_or_gt (2 * K ^ 2) (n * T) with hB | hB
    · -- `mΔ ≤ (5/4) m nT/K²`
      have w := (ends_W1_low h hσ hK hB).trans h1
      have d : 1 / 2 + n * T / (2 * K * K') ≤ n * T / K ^ 2 := by
        have a1 : n * T / (2 * K * K') ≤ n * T / (2 * K * (2 / 3 * K)) := by gcongr
        have a2 : n * T / (2 * K * (2 / 3 * K)) = 3 / 4 * (n * T / K ^ 2) := by field_simp; norm_num
        have a3 : 2 ≤ n * T / K ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hB
        linarith
      have kk : √s ≤ 10 * m * K := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at hA
        nlinarith
      calc m * (1 / 2 + n * T / (2 * K * K')) ≤ m * (n * T / K ^ 2) := by gcongr
        _ = n * T / (20 * s * K) * (20 * m * s / K) := by field_simp
        _ ≤ v * (20 * m * s / K) := by gcongr
        _ ≤ v * (1 / 2 * (500 * m ^ 2 * √s)) := by
            gcongr
            rw [div_le_iff₀ (by linarith)]
            nlinarith [mul_le_mul_of_nonneg_left kk (by positivity : 0 ≤ 20 * m * √s)]
        _ ≤ v * ((1 - 1 / (10 * m ^ 2)) * endsP (endsM m) B n T Y) := by gcongr
        _ = _ := by ring
    · have d : 1 / 2 + n * T / (2 * K * K') ≤ 2 := by
        have a1 : n * T / (2 * K * K') ≤ 2 * K ^ 2 / (2 * K * (2 / 3 * K)) := by gcongr
        have a2 : 2 * K ^ 2 / (2 * K * (2 / 3 * K)) = 3 / 2 := by field_simp
        linarith
      have w : 1 / (2 * √s) ≤ v := by
        refine le_trans ?_ ((ends_e_ge h).trans h2)
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, mul_pow, ss2]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc m * (1 / 2 + n * T / (2 * K * K')) ≤ m * 2 := by gcongr
        _ ≤ 1 / (2 * √s) * (1 / 2 * (500 * m ^ 2 * √s)) := by field_simp; nlinarith
        _ ≤ v * ((1 - 1 / (10 * m ^ 2)) * endsP (endsM m) B n T Y) := by gcongr
        _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **The scale is at most a constant times the barriers.** -/
theorem ends_rho_le (h : EndsPar m B s n T a) {σ K v : ℝ} (hσ : σ ^ 2 = 1) (hK : n + 1 ≤ K)
    (h1 : ∀ ε : ℝ, ε ^ 2 = 1 → endsW s n T σ ε (K + σ / 2) ≤ v)
    (h2 : √((s ^ 2 - ((T - n) / 2) ^ 2) / (2 * s ^ 2)) ≤ v) :
    endsP (endsM m) B n T K / B ≤ (1 + m) * (10 + 2 * √(1 + endsM m)) * v := by
  have hm := h.m1
  have hs := h.s2
  have hq := h.q_ge
  have hn := h.n_ge
  have s0 : 0 < s := by linarith
  have v0 : 0 ≤ v := (Real.sqrt_nonneg _).trans h2
  obtain ⟨B0, sB⟩ := h.s_B
  have M0 : 0 < endsM m := by unfold endsM; positivity
  have K3 : 3 ≤ K := by linarith
  have σ1 := ends_sign hσ
  have e0 := (ends_e_ge h).trans h2
  have g := h.g_ge
  have E1 := ends_E_ge h
  have g0 : 0 ≤ s ^ 2 - ((T - n) / 2) ^ 2 := by linarith
  -- the constant part
  have pE : √(endsE (endsM m) B n T) ≤ 2 * √(1 + endsM m) * s * v := by
    have a1 : endsE (endsM m) B n T ≤ (1 + endsM m) * (s ^ 2 - ((T - n) / 2) ^ 2) := by
      unfold endsE
      have := h.s_ge
      have : B ≤ s ^ 2 - ((T - n) / 2) ^ 2 := by linarith
      have : B ^ 2 ≤ s ^ 2 := by nlinarith
      nlinarith
    have a2 : s ^ 2 - ((T - n) / 2) ^ 2 ≤ (2 * s * v) ^ 2 := by
      have := Real.sqrt_le_left v0 |>.1 h2
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith [mul_nonneg (sq_nonneg v) (sq_nonneg s)]
    calc _ ≤ √((1 + endsM m) * (2 * s * v) ^ 2) := Real.sqrt_le_sqrt (a1.trans (by gcongr))
      _ = √(1 + endsM m) * (2 * s * v) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = _ := by ring
  have split : endsP (endsM m) B n T K ≤ |endsPhi n T K| + √(endsE (endsM m) B n T) := by
    have e1 : 0 ≤ endsE (endsM m) B n T := le_trans (by positivity) E1
    unfold endsP
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := Real.sq_sqrt e1
    nlinarith [mul_nonneg (abs_nonneg (endsPhi n T K)) (Real.sqrt_nonneg (endsE (endsM m) B n T)),
      sq_abs (endsPhi n T K)]
  have pφ : |endsPhi n T K| ≤ 10 * s * v := by
    rcases le_or_gt (2 * K ^ 2) (n * T) with hB | hB
    · have w := (ends_W1_low h hσ hK hB).trans (h1 (-1) (by norm_num))
      rw [div_le_iff₀ (by positivity)] at w
      unfold endsPhi
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)), ← neg_div,
        div_le_iff₀ (by linarith)]
      nlinarith
    · have x0 : 0 < K + σ / 2 := by rcases σ1 with rfl | rfl <;> linarith
      have x1 : 5 / 6 * K ≤ K + σ / 2 := by rcases σ1 with rfl | rfl <;> linarith
      have eq : ∀ ε, endsW s n T σ ε (K + σ / 2) = ε * endsPhi n T (K + σ / 2) / s + σ / (2 * (K + σ / 2)) := by
        intro ε; unfold endsW endsPhi; field_simp
      have w1 := h1 1 (by norm_num)
      have w2 := h1 (-1) (by norm_num)
      rw [eq] at w1 w2
      have hK2 : s ≤ K ^ 2 := by nlinarith
      have hKs : √s ≤ K := Real.sqrt_le_iff.2 ⟨by linarith, hK2⟩
      have ss := Real.sqrt_pos.2 s0
      have ss2 := Real.sq_sqrt s0.le
      have t1 : 1 / (2 * √s) ≤ v := by
        refine le_trans ?_ e0
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, mul_pow, ss2, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have t2 : 1 / √s ≤ 2 * v := by
        have : 1 / √s = 2 * (1 / (2 * √s)) := by field_simp
        rw [this]; linarith
      have t3 : |σ / (2 * (K + σ / 2))| ≤ 2 * v := by
        rw [abs_div, abs_of_pos (by linarith : 0 < 2 * (K + σ / 2)),
          show |σ| = 1 by rcases σ1 with rfl | rfl <;> simp]
        exact (one_div_le_one_div_of_le ss (by linarith)).trans t2
      have t4 : |endsPhi n T (K + σ / 2)| ≤ 3 * v * s := by
        have e4 : |endsPhi n T (K + σ / 2)| / s = |endsPhi n T (K + σ / 2) / s| := by
          rw [abs_div, abs_of_pos s0]
        rw [← div_le_iff₀ s0, e4]
        have := abs_le.1 t3
        have e3 : -1 * endsPhi n T (K + σ / 2) / s = -(endsPhi n T (K + σ / 2) / s) := by ring
        rw [e3] at w2
        rw [one_mul] at w1
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have t5 : |endsPhi n T K - endsPhi n T (K + σ / 2)| ≤ 1 := by
        rw [ends_phi_sub n T (by linarith) x0, show K - (K + σ / 2) = -(σ / 2) by ring, abs_mul, abs_neg, abs_div,
          show |σ| = 1 by rcases σ1 with rfl | rfl <;> simp, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        have a0 : 0 ≤ n * T := by linarith
        rw [abs_of_nonneg (by positivity)]
        have a1 : n * T / (2 * K * (K + σ / 2)) ≤ 2 * K ^ 2 / (2 * K * (5 / 6 * K)) := by gcongr
        have a2 : 2 * K ^ 2 / (2 * K * (5 / 6 * K)) = 6 / 5 := by field_simp
        linarith
      have t6 : 1 ≤ 2 * v * s := by
        have : 1 ≤ √s := Real.one_le_sqrt.2 (by linarith)
        rw [div_le_iff₀ (by positivity)] at t1
        nlinarith
      have := abs_add_le (endsPhi n T (K + σ / 2)) (endsPhi n T K - endsPhi n T (K + σ / 2))
      rw [add_sub_cancel] at this
      have : 0 ≤ v * s := by positivity
      linarith
  rw [div_le_iff₀ B0]
  have k0 : 0 ≤ (10 + 2 * √(1 + endsM m)) * v := by positivity
  calc _ ≤ (10 + 2 * √(1 + endsM m)) * v * s := by linarith
    _ ≤ (10 + 2 * √(1 + endsM m)) * v * ((1 + m) * B) := by gcongr
    _ = _ := by ring

end

end LowerDegrees
