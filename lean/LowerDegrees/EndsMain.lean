/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 6: the hypotheses (5)-(8) for the two endpoint
measures.
-/
import LowerDegrees.EndsLink
import LowerDegrees.EndsRepresents
import LowerDegrees.EndsScale

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope

theorem ends_rpow_half {n : ℕ} (hn : 1 ≤ n) : ((n : ℝ)) ^ (-(3 / 2) : ℝ) = 1 / √(n : ℝ) * (1 / n) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (-(3 / 2) : ℝ) = -(1 / 2) + -1 by norm_num, Real.rpow_add n0, Real.rpow_neg n0.le,
    ← Real.sqrt_eq_rpow, Real.rpow_neg_one, one_div, one_div]

/-- An endpoint measure: an even positive weight whose squared links are given by (7.1). -/
structure EndsWt (ν : ℤ → ℚ) (a b m : ℕ) (n T σ κ₀ : ℝ) : Prop where
  even : EvenW (nodes a) ν
  m1 : 1 ≤ m
  a1 : 1 ≤ a
  hab : a + 2 ≤ b
  case : EndsCase n T σ κ₀
  T_eq : T = n + a + 1
  n_ge : (m : ℝ) + 1 ≤ n
  nT : ((m : ℝ) + 1) * (b + m) ≤ n * T
  link : ∀ j ≤ a, ((normOP (nodes a) ν (j + 1) / normOP (nodes a) ν j : ℚ) : ℝ) =
    (T ^ 2 - (κ₀ + σ * ((j + 1 : ℕ) : ℝ)) ^ 2) * ((κ₀ + σ * ((j + 1 : ℕ) : ℝ)) ^ 2 - n ^ 2) /
      (4 * (κ₀ + σ * ((j + 1 : ℕ) : ℝ)) ^ 2 - 1)

section
variable {ν : ℤ → ℚ} {a b m : ℕ} {n T σ κ₀ : ℝ}

theorem EndsWt.par (h : EndsWt ν a b m n T σ κ₀) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ m) :
    EndsPar m ((b : ℝ) / 2) ((b : ℝ) / 2 + k) n T a := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have h2 : (k : ℝ) ≤ m := by exact_mod_cast k2
  have h3 : (a : ℝ) + 2 ≤ b := by exact_mod_cast h.hab
  refine ⟨by linarith, by exact_mod_cast h.a1, h.T_eq, by linarith, by linarith, by linarith, h.n_ge, ?_⟩
  have := h.nT
  rwa [show 2 * ((b : ℝ) / 2) = b by ring]

noncomputable def endsQ (ν : ℤ → ℚ) (b m a k j : ℕ) : ℝ := (1 - endsB ν b m a m k j) / endsB ν b m a m k j

/-- The rate of decay. -/
noncomputable def endsC (m : ℝ) : ℝ := 1 / (10 * m ^ 2) / ((1 + m) * (10 + 2 * √(1 + endsM m)))

theorem EndsWt.base (h : EndsWt ν a b m n T σ κ₀) :
    EndsBase ν a b m (fun j => endsRho m ((b : ℝ) / 2) n T (κ₀ + σ * j)) (endsQ ν b m a) 6 (1 + endsM m)
      (8 + 6 * (1 + endsM m)) (endsC m) := by
  have hab : a < b := by have := h.hab; omega
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have p1 := h.par le_rfl h.m1
  obtain ⟨B1, hn, M1, hT⟩ := p1.pos
  have ch := fun k (k1 : 1 ≤ k) (k2 : k ≤ m) => (h.par k1 k2).chain h.case
    (v := fun j => 2 * endsB ν b m a m k j - 1)
    (by rw [(ends_ratio (m := m) h.even hab m k).zero]; norm_num)
    (fun j _ => by have := (ends_ratio (m := m) h.even hab m k).le_one j; linarith)
    (fun j hj => by
      have l := (ends_ratio (m := m) h.even hab m k).link j
      have e := h.link j (by omega)
      have ew : restWeightV ν b m m = ν := funext fun y => restWeightV_self y
      have e2 : endsV ν b m a m j = ((normOP (nodes a) ν (j + 1) / normOP (nodes a) ν j : ℚ) : ℝ) := by
        unfold endsV; rw [ew]
      rw [e2, e] at l
      obtain ⟨k1', -⟩ := p1.mem h.case (by omega : j + 1 ≤ a + 1)
      obtain ⟨K, hK⟩ : ∃ K, K = κ₀ + σ * ((j + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
      rw [← hK] at l k1' ⊢
      have k3 : 4 * K ^ 2 - 1 ≠ 0 := by nlinarith
      have s0 : (b : ℝ) + 2 * k ≠ 0 := by positivity
      unfold endsU
      have e4 : 4 * (K ^ 2 - 1 / 4) * ((b : ℝ) / 2 + k) ^ 2 = (4 * K ^ 2 - 1) * (b + 2 * k) ^ 2 / 4 := by ring
      rw [e4]
      rw [div_eq_iff k3] at l
      rw [eq_div_iff (by positivity)]
      linear_combination -l)
  have L1 : 2 ≤ 8 + 6 * (1 + endsM (m : ℝ)) := by linarith
  refine ⟨h.even, h.hab, p1.scale h.case, fun j hj => ?_, fun k k1 k2 => ?_, fun k k1 k2 j hj => ?_⟩
  · have r2 := p1.rho_sq (κ₀ + σ * j)
    have r0 := p1.rho_pos (κ₀ + σ * j)
    calc 1 / (b : ℝ) ≤ endsM m / ((b : ℝ) / 2) := by
          rw [div_le_div_iff₀ b0 (by positivity)]; nlinarith
      _ ≤ _ := r2
      _ ≤ _ := pow_le_pow_left₀ r0.le (le_mul_of_one_le_left r0.le (by linarith)) 2
  · obtain ⟨c1, -⟩ := ch k k1 k2
    refine ⟨fun j hj => ?_, fun j hj => ?_, endsB_last h.even hab m k, fun _ => 1, fun j _ => ?_, fun j _ => ?_⟩
    · have := (c1 j hj).1
      have : 1 / (8 + 6 * (1 + endsM (m : ℝ))) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos L1
      linarith
    · obtain ⟨d0, d1⟩ := c1 j hj
      rw [abs_of_nonneg d0]; exact d1
    · rw [mul_zero, pow_zero, mul_one]
      exact ⟨by rw [div_le_one (by linarith)]; linarith, by linarith⟩
    · rw [div_one, mul_one]; rfl
  · have R := ends_ratio (m := m) h.even hab m k
    refine ⟨div_nonneg (by linarith [R.le_one (j + 1)]) (R.pos _).le, ?_⟩
    have c2 := (ch k k1 k2).2 j hj
    have e : (1 - (2 * endsB ν b m a m k (j + 1) - 1)) / (1 + (2 * endsB ν b m a m k (j + 1) - 1)) =
        endsQ ν b m a k (j + 1) := by
      unfold endsQ
      rw [show 1 - (2 * endsB ν b m a m k (j + 1) - 1) = 2 * (1 - endsB ν b m a m k (j + 1)) by ring,
        show 1 + (2 * endsB ν b m a m k (j + 1) - 1) = 2 * endsB ν b m a m k (j + 1) by ring,
        mul_div_mul_left _ _ two_ne_zero]
    rw [e] at c2
    have c3 : ∀ x : ℝ, x ^ (2 * (m : ℝ)) = x ^ (2 * m) := fun x => by
      rw [← Real.rpow_natCast]; push_cast; rfl
    rw [c3] at c2; exact c2

/-- `S e^{-εS} ≤ 1/ε`: the decay in the form of the statement. -/
theorem ends_decay {y : ℕ → ℝ} {r : ℕ} (hy : ∀ i ≤ r, 0 < y i) {R ε t : ℝ} (hR : y 0 ≤ R) (hε : 0 < ε) (ht0 : 0 ≤ t)
    (ht : t ≤ y 0) {i : ℕ} (hi : i ≤ r) : endsH y 0 ε i ≤ (1 + R + 1 / ε) * (1 + ((i : ℝ) + 1) * t)⁻¹ := by
  have d := ends_sum_dn hy i hi
  have w := endsDn_one y i
  have S0 := endsSum_nonneg hy i (by omega)
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have y0 := hy 0 (Nat.zero_le r)
  obtain ⟨S, hS⟩ : ∃ S, S = endsSum y i := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = endsDn y i := ⟨_, rfl⟩
  unfold endsH
  rw [pow_zero, mul_one]
  rw [← hS, ← hD] at d ⊢
  rw [← hS] at S0
  rw [← hD] at w
  have X0 := Real.exp_pos (-(ε * S))
  have X1 : Real.exp (-(ε * S)) ≤ 1 := Real.exp_le_one_iff.2 (by have : 0 ≤ ε * S := by positivity
                                                                 linarith)
  have X2 : S * Real.exp (-(ε * S)) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    have g := Real.add_one_le_exp (ε * S)
    have : Real.exp (ε * S) * Real.exp (-(ε * S)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have f : 1 + ((i : ℝ) + 1) * t ≤ D * (1 + R + S) := by
    have := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (i : ℝ) + 1)
    have := mul_le_mul_of_nonneg_right w (by linarith : 0 ≤ 1 + R)
    linarith
  have D0 : 0 < D := by linarith
  calc _ ≤ 1 / D * Real.exp (-(ε * S)) * (D * (1 + R + S)) := by gcongr
    _ = (1 + R) * Real.exp (-(ε * S)) + S * Real.exp (-(ε * S)) := by field_simp
    _ ≤ (1 + R) * 1 + 1 / ε := add_le_add (mul_le_mul_of_nonneg_left X1 (by linarith)) X2
    _ = _ := by ring

end

/-- **(5)-(8)** for an endpoint measure. -/
theorem ends_profile {m : ℕ} (hm : 1 ≤ m) : ∃ K c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ (ν : ℤ → ℚ) (a b : ℕ) (n T σ κ₀ : ℝ),
    EndsWt ν a b m n T σ κ₀ → a % 2 = b % 2 →
      Profile ν b m a (fun j => 1 / endsTh m ((b : ℝ) / 2) n T (κ₀ + σ * j)) K c ε := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, M₀ = endsM (m : ℝ) := ⟨_, rfl⟩
  have M1 : 1 ≤ M₀ := by
    rw [hM₀]; unfold endsM
    have h4 := one_le_pow₀ (n := 4) m1
    nlinarith
  have c0 : 0 < endsC (m : ℝ) := by
    unfold endsC; positivity
  obtain ⟨M, ε, hM, hε, -, H⟩ := ends_transfer m (Λ := 6) (R := 1 + endsM m) (K := 8 + 6 * (1 + endsM m)) (by norm_num)
    (by rw [← hM₀]; linarith) (by rw [← hM₀]; linarith) c0 m le_rfl
  rw [← hM₀] at H
  obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨C, hC, hasy⟩ := firstO_asymp m'
  rw [← hm'] at hasy
  obtain ⟨G, hG⟩ : ∃ G, G = M₀ * (m + 2) := ⟨_, rfl⟩
  have G0 : 0 < G := by rw [hG]; positivity
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + (1 + M₀) + 1 / ε := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (1 + M₀) + (m + 2) ^ 2 + 6 * (m + 2) + 4 + M * G + C + M * D := ⟨_, rfl⟩
  have z1 : 0 ≤ M * G := by positivity
  have z2 : 0 ≤ M * D := by positivity
  have z3 : 0 ≤ ((m : ℝ) + 2) ^ 2 := by positivity
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K, 1 / (12 * (m + 2)), 1, by positivity, one_pos, fun ν a b n T σ κ₀ h hpar => ?_⟩
  have p := h.par le_rfl hm
  have hb := h.base
  have hc := h.case
  have hab : a < b := by have := h.hab; omega
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have th := fun j : ℕ => p.th_bds (κ₀ + σ * j)
  rw [← hM₀, ← hG] at th
  rw [← hM₀] at hb
  have hp : ∀ i : ℕ, ((i : ℝ) + 1) ^ (-(3 / 2) : ℝ) = firstP i * (1 / ((i : ℝ) + 1)) := fun i => by
    have := ends_rpow_half (n := i + 1) (by omega); push_cast at this; exact this
  constructor
  · intro r hr
    obtain ⟨t0, t1, -, -⟩ := th r
    have r1 := p.rho_le (p.mem hc (by omega : r ≤ a + 1)).1 (p.mem hc (by omega : r ≤ a + 1)).2
    rw [← hM₀] at r1
    rw [mul_one_div, le_div_iff₀ t0]
    have : 1 + M₀ ≤ K := by rw [hK]; linarith
    linarith
  · intro r hr
    obtain ⟨t0, -, -, t3⟩ := th r
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    refine t3.trans ?_
    have : ((m : ℝ) + 2) ^ 2 * ((b : ℝ) / 2) ≤ K * b := by
      refine mul_le_mul ?_ (by linarith) (by positivity) K0
      rw [hK]; linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · intro r hr
    have l := (abs_le.1 (p.th_lip' hc hr (Nat.zero_le a))).2
    rw [p.th_zero hc] at l
    have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rw [Nat.cast_zero, sub_zero, abs_of_nonneg r0] at l
    have k1 : 6 * ((m : ℝ) + 2) ≤ K := by rw [hK]; linarith
    have k2 : 1 ≤ K := by linarith
    have := mul_le_mul_of_nonneg_right k1 r0
    linarith
  · intro r hr r' hr'
    refine (p.th_lip' hc hr hr').trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [hK]; linarith
  · intro r hr j h1 hj hs
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have l := p.links hc hr hj hs (h.link i (by omega))
    have e : linkV ν b m a (i + 1) = √((normOP (nodes a) ν (i + 1) / normOP (nodes a) ν i : ℚ) : ℝ) /
        ((b : ℝ) / 2 + (m + 1) / 2) := by
      unfold linkV; rw [Nat.add_sub_cancel]; congr 1; ring
    rw [e]
    refine l.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    rw [hK]; linarith
  · intro r hr i hi _
    obtain ⟨t0, -, t2, -⟩ := th r
    have h1 := (H ν a b _ _ hb r hr).2 i hi
    have h2 := hasy i
    rw [hp]
    have pp := firstP_pos i
    have n0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = endsTh m ((b : ℝ) / 2) n T (κ₀ + σ * r) := ⟨_, rfl⟩
    rw [← hθ] at t0 t2 ⊢
    have e1 : M * firstP i * endsRho m ((b : ℝ) / 2) n T (κ₀ + σ * r) ≤
        M * G * (firstP i * (1 / ((i : ℝ) + 1)) * (((i : ℝ) + 1) / (1 / θ))) := by
      calc _ ≤ M * firstP i * (G * θ) := by gcongr
        _ = _ := by field_simp
    have tri := abs_sub_le (transferV ν b m a r m i) (firstO m i)
      ((m : ℝ) / √2 * (firstP i * (1 / ((i : ℝ) + 1))))
    have q1 : 0 ≤ firstP i * (1 / ((i : ℝ) + 1)) * (((i : ℝ) + 1) / (1 / θ)) := by positivity
    have q2 : 0 ≤ firstP i * (1 / ((i : ℝ) + 1)) * (1 / ((i : ℝ) + 1)) := by positivity
    refine tri.trans ((add_le_add (h1.trans e1) h2).trans ?_)
    have w1 := mul_le_mul_of_nonneg_right (by rw [hK]; linarith : M * G ≤ K) q1
    have w2 := mul_le_mul_of_nonneg_right (by rw [hK]; linarith : C ≤ K) q2
    have e2 : C * (1 / √((i : ℝ) + 1) * (1 / ((i : ℝ) + 1)) * (1 / ((i : ℝ) + 1))) =
      C * (firstP i * (1 / ((i : ℝ) + 1)) * (1 / ((i : ℝ) + 1))) := rfl
    rw [e2]
    linarith
  · intro r hr i hi
    obtain ⟨t0, t1, -, -⟩ := th r
    have h1 := (H ν a b _ _ hb r hr).1 i hi
    rw [Nat.sub_self] at h1
    rw [hp]
    have pp := firstP_pos i
    have r1 := p.rho_le (p.mem hc (by omega : r ≤ a + 1)).1 (p.mem hc (by omega : r ≤ a + 1)).2
    rw [← hM₀] at r1
    have dc := ends_decay (y := fun i => endsRho m ((b : ℝ) / 2) n T (κ₀ + σ * ((r - i : ℕ) : ℝ))) (r := r)
      (fun i _ => p.rho_pos _) (R := 1 + M₀) (by simpa using r1) hε t0.le (by simpa using t1) hi
    rw [← hD] at dc
    refine h1.trans ?_
    rw [Real.rpow_neg_one, div_div_eq_mul_div, div_one]
    calc _ ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) * _ := mul_le_mul_of_nonneg_left dc (by positivity)
      _ = M * D * (firstP i * (1 / ((i : ℝ) + 1))) *
          (1 + ((i : ℝ) + 1) * endsTh m ((b : ℝ) / 2) n T (κ₀ + σ * r))⁻¹ := by ring
      _ ≤ _ := by
          gcongr
          rw [hK]; linarith
  · exact ends_represents h.even hab hpar m

theorem ends_nT {x a m w : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hm : 0 ≤ m) (hw : 0 ≤ w) :
    (m + 1) * (a + 2 * x + m) ≤ (x + m + w) * (x + m + w + a + 1) := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ x - 1) ha, mul_nonneg (by linarith : 0 ≤ x - 1) (by linarith : 0 ≤ x),
    mul_nonneg hw ha, mul_nonneg hw hw, mul_nonneg hw hm, mul_nonneg hw (by linarith : 0 ≤ x)]

/-- **Section 6**: (5)-(8) for the two finite endpoint measures. -/
theorem profile_ends' {m : ℕ} (hm : 1 ≤ m) : ∃ K c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ a b d : ℕ, 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → (d - a) % 2 = 0 →
    Profile (rayW a ((d - a) / 2)) b m a (endScale b m a d false) K c ε ∧
      Profile (fun y => rayZ d y * rayZ a y) b m a (endScale b m a d true) K c ε := by
  obtain ⟨K, c, ε, hc, hε, H⟩ := ends_profile hm
  refine ⟨K, c, ε, hc, hε, fun a b d ha hab hpar hd hpar' => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (d - a) / 2 := ⟨_, rfl⟩
  have dN : d = a + 2 * N := by omega
  obtain ⟨x, hx⟩ : ∃ x, b = a + 2 * x := ⟨(b - a) / 2, by omega⟩
  have x1 : 1 ≤ x := by omega
  obtain ⟨w, hw⟩ : ∃ w, N = x + m + w := ⟨N - x - m, by omega⟩
  have dR : (d : ℝ) = a + 2 * N := by exact_mod_cast dN
  have bR : (b : ℝ) = a + 2 * x := by exact_mod_cast hx
  have wR : (N : ℝ) = x + m + w := by exact_mod_cast hw
  have xR : (1 : ℝ) ≤ x := by exact_mod_cast x1
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w0 : (0 : ℝ) ≤ w := Nat.cast_nonneg w
  have hn : ((d : ℝ) - a) / 2 = N := by rw [dR]; ring
  have hT : ((d : ℝ) + a) / 2 + 1 = N + a + 1 := by rw [dR]; ring
  have nT : ((m : ℝ) + 1) * (b + m) ≤ N * (N + a + 1) := by
    rw [bR, wR]; exact ends_nT xR a0 m0 w0
  have n1 : (m : ℝ) + 1 ≤ N := by linarith
  have scale : ∀ (top : Bool), endScale b m a d top = fun j : ℕ => 1 / endsTh m ((b : ℝ) / 2) N (N + a + 1)
      ((if top then (N : ℝ) + a + 1 else N) + (if top then -1 else 1) * j) := by
    intro top
    funext j
    unfold endScale endsTh
    dsimp only
    rw [hn, hT, show ((b : ℝ) + m + 1) / 2 = (b : ℝ) / 2 + (m + 1) / 2 by ring,
      show ((N : ℝ) + a + 1 - N) / 2 = (a + 1) / 2 by ring]
    cases top
    · simp
    · simp [sub_eq_add_neg]
  have hj0 : ∀ j ≤ a, (j : ℝ) ≤ a := fun j hj => by exact_mod_cast hj
  constructor
  · rw [← hN, scale false]
    refine H _ a b N (N + a + 1) 1 N ⟨evenW_rayW a N, hm, ha, by omega, Or.inl ⟨rfl, rfl⟩, rfl, n1, nT, fun j hj => ?_⟩
      (by omega)
    rw [linkAt ha N j hj, linkU]
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have N0 : (1 : ℝ) ≤ N := by linarith
    push_cast
    rw [div_eq_div_iff (by positivity) (by nlinarith)]
    ring
  · rw [scale true]
    have hE := evenW_endsTop (d := d) (a := a) (by omega) (by omega)
    refine H (endsTop d a) a b N (N + a + 1) (-1) (N + a + 1) ⟨hE, hm, ha, by omega, Or.inr ⟨rfl, rfl⟩, rfl, n1, nT,
      fun j hj => ?_⟩ (by omega)
    rw [ends_link_top d a (by omega) (by omega) j hj, endsTopU]
    have j0 := hj0 j hj
    have N0 : (1 : ℝ) ≤ N := by linarith
    push_cast
    rw [dR]
    have e1 : (0 : ℝ) < a + 2 * N + a - 2 * j - 1 := by linarith
    have e2 : (0 : ℝ) < a + 2 * N + a - 2 * j + 1 := by linarith
    rw [div_eq_div_iff (mul_pos e1 e2).ne' (by nlinarith)]
    ring

end LowerDegrees
