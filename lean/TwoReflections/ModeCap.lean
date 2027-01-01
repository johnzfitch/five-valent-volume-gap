/-
"Two Reflections at Fixed Common Spin", for the quasi-mode: the solution of the cap problem on sources and outputs together, with two bounded derivatives and its
behaviour at the cap, uniformly in `0 < p ≤ 1` (`right_full` of `GlueNeeds.lean`).
-/
import TwoReflections.ModeCapWaves
import TwoReflections.GlueNeeds

namespace TwoReflections.ModeCap

open Complex Set Filter Topology TwoReflections.Right TwoReflections.Right.Sph TwoReflections.Right.Ode TwoReflections.Right.Amp

lemma cosh_le_two {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.cosh t ≤ 2 := by
  refine ((Real.cosh_le_cosh (x := t) (y := 1)).2 (by rw [abs_of_nonneg h0, abs_one]; exact h1)).trans ?_
  rw [Real.cosh_eq]
  have := Real.exp_one_lt_d9
  have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  linarith

/-- At the cap only the diagonal `n - J = k` is left. -/
lemma psi_cap {al be : ℕ} {k : ℝ} (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ (al + be) = 1) (p : ℝ) (n : ℕ) :
    ((k - (n - (al + be : ℕ) / 2) : ℝ) : ℂ) * psi al be k p 0 n = 0 := by
  have h : ∀ n, (2 * k - (2 * n - ((al + be : ℕ) : ℂ))) * phi al be k (zz (al + be) p) 0 n = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 := phi_raise (zz_re al be p) hk 0 n
      rcases n with _ | _ | n
      · simp only [Real.sinh_zero, Real.cosh_zero, sh, sZ] at h1
        push_cast at h1 ⊢; linear_combination (1 / 2) * h1
      · simp only [Real.sinh_zero, Real.cosh_zero, sh, sZ] at h1
        push_cast at h1 ⊢; linear_combination (1 / 2) * h1
      · have h2 := ih n (by omega)
        simp only [Real.sinh_zero, Real.cosh_zero, sh, sZ] at h1
        push_cast at h1 h2 ⊢; linear_combination (1 / 2) * h1 - h2
  rw [psi]
  have := h n
  push_cast at this ⊢
  linear_combination (cosh 0 / 2) * this

/-- The first two derivatives are bounded, uniformly in `p`. -/
theorem psi_two {R be : ℕ} {lam : ℤ} (hpar : (lam - (R + 2 * be : ℕ)) % 2 = 0) (hR : 1 ≤ R) : ∃ K, 0 ≤ K ∧ ∀ p ∈ Ioc (0 : ℝ) 1, ∀ n, ∀ t ≥ 0,
    HasDerivAt (fun t => psiT (R + be) be (lam / 2) p t n) (deriv (fun t => psiT (R + be) be (lam / 2) p t n) t) t ∧
      ‖psiT (R + be) be (lam / 2) p t n‖ ≤ K ∧ ‖deriv (fun t => psiT (R + be) be (lam / 2) p t n) t‖ ≤ K := by
  set k : ℝ := lam / 2
  have near : ∀ n, ∃ K, 0 ≤ K ∧ ∀ p ∈ Ioc (0 : ℝ) 1, (∀ t, HasDerivAt (fun t => psiT (R + be) be k p t n) (deriv (fun t => psiT (R + be) be k p t n) t) t) ∧
      ∀ t, 0 ≤ t → t ≤ 1 → ‖psiT (R + be) be k p t n‖ ≤ K ∧ ‖deriv (fun t => psiT (R + be) be k p t n) t‖ ≤ K := fun n => by
    obtain ⟨K, hK, h⟩ := sph_two (k := k) (Z := ((R + be : ℕ) + be) / 2 + 2) (by positivity) (smP_kerS (R + be) be 2 n)
    refine ⟨8 * K, by positivity, fun p hp => ?_⟩
    have hz : ‖zz (R + be + be) p‖ ≤ ((R + be : ℕ) + be) / 2 + 2 := by
      rw [zz]
      refine (norm_sub_le _ _).trans ?_
      have e : (1 + ((R + be + be : ℕ) : ℂ) / 2) = ((1 + ((R + be + be : ℕ) : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [e, norm_real, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp.1.le]
      push_cast; linarith [hp.2]
    obtain ⟨g, g', d1, d2, b⟩ := h (zz (R + be + be) p) (zz_re _ _ _) hz
    have e0 : (fun t => phi (R + be) be k (zz (R + be + be) p) t n) = sph (wt k (zz (R + be + be) p) fun t τ θ => (kerS (R + be) be t τ θ).coeff n) := rfl
    have e1 : ∀ t, phiT (R + be) be k (zz (R + be + be) p) t n = g t := fun t => (hasDerivAt_phi (zz_re _ _ p) n t).unique (d1 t)
    have e2 : (fun t => psiT (R + be) be k p t n) = fun t => (Real.sinh t : ℂ) * phi (R + be) be k (zz (R + be + be) p) t n + Real.cosh t * g t :=
      funext fun t => by rw [psiT, e1]
    have D : ∀ t, HasDerivAt (fun t => psiT (R + be) be k p t n) (Real.cosh t * phi (R + be) be k (zz (R + be + be) p) t n + Real.sinh t * g t +
        (Real.sinh t * g t + Real.cosh t * g' t)) t := fun t => by
      rw [e2]
      exact ((Real.hasDerivAt_sinh t).ofReal_comp.mul (d1 t)).add ((Real.hasDerivAt_cosh t).ofReal_comp.mul (d2 t))
    refine ⟨fun t => (D t).differentiableAt.hasDerivAt, fun t h0 h1 => ?_⟩
    obtain ⟨b0, b1, b2⟩ := b t (abs_le.2 ⟨by linarith, h1⟩)
    change ‖phi (R + be) be k (zz (R + be + be) p) t n‖ ≤ K at b0
    have hc : ‖(Real.cosh t : ℂ)‖ ≤ 2 := by
      rw [norm_real, Real.norm_of_nonneg (Real.cosh_pos t).le]
      exact cosh_le_two h0 h1
    have hs : ‖(Real.sinh t : ℂ)‖ ≤ 2 := by
      rw [norm_real, Real.norm_of_nonneg (Real.sinh_nonneg_iff.2 h0)]
      rw [norm_real, Real.norm_of_nonneg (Real.cosh_pos t).le] at hc
      exact (Real.sinh_lt_cosh t).le.trans hc
    have m : ∀ u v : ℂ, ‖u‖ ≤ 2 → ‖v‖ ≤ K → ‖u * v‖ ≤ 2 * K := fun u v hu hv => by rw [norm_mul]; exact mul_le_mul hu hv (norm_nonneg _) zero_le_two
    rw [(D t).deriv, congrFun e2 t]
    constructor
    · refine (norm_add_le _ _).trans ?_
      linarith [m _ _ hs b0, m _ _ hc b1]
    · refine (norm_add_le _ _).trans ?_
      have h2 := norm_add_le ((Real.cosh t : ℂ) * phi (R + be) be k (zz (R + be + be) p) t n) (Real.sinh t * g t)
      have h3 := norm_add_le ((Real.sinh t : ℂ) * g t) (Real.cosh t * g' t)
      linarith [m _ _ hc b0, m _ _ hs b1, m _ _ hc b2]
  have far : ∀ n, ∃ K, 0 ≤ K ∧ ∀ p ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 1, ‖psiT (R + be) be k p t n‖ ≤ K ∧ ‖deriv (fun t => psiT (R + be) be k p t n) t‖ ≤ K := fun n => by
    have h1 := (psi_cl (lam := lam) hpar hR 2 n).der fun p _ t _ => hasDerivAt_psi p n t
    obtain ⟨Kn, hKn, hn⟩ := near n
    have h2 : Cl 0 0 fun p t => deriv (fun t => psiT (R + be) be k p t n) t := h1.der fun p hp t _ => (hn p hp).1 t
    obtain ⟨K1, k1, b1⟩ := h1.bound
    obtain ⟨K2, k2, b2⟩ := h2.bound
    refine ⟨K1 + K2, by positivity, fun p hp t ht => ?_⟩
    have c1 := b1 p hp t ht
    have c2 := b2 p hp t ht
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at c1 c2
    exact ⟨c1.trans (by linarith), c2.trans (by linarith)⟩
  choose A hA a1 using near
  choose B hB b1 using far
  refine ⟨∑ n ∈ Finset.range (R + be + be + 1), (A n + B n), Finset.sum_nonneg fun n _ => add_nonneg (hA n) (hB n), fun p hp n t ht => ⟨(a1 n p hp).1 t, ?_⟩⟩
  rcases lt_or_ge (R + be + be) n with hn | hn
  · have e : (fun t => psi (R + be) be k p t n) = fun _ => 0 := funext fun t => psi_zero p t n hn
    have e1 : (fun t => psiT (R + be) be k p t n) = fun _ => 0 := funext fun t => by
      have h1 := hasDerivAt_psi (al := R + be) (be := be) (k := k) p n t
      rw [e] at h1
      exact h1.unique (hasDerivAt_const t 0)
    rw [e1, congrFun e1 t]
    simp only [deriv_const', norm_zero, and_self]
    exact Finset.sum_nonneg fun n _ => add_nonneg (hA n) (hB n)
  · have h2 : A n + B n ≤ ∑ n ∈ Finset.range (R + be + be + 1), (A n + B n) :=
      Finset.single_le_sum (f := fun n => A n + B n) (fun n _ => add_nonneg (hA n) (hB n)) (Finset.mem_range.2 (by omega))
    rcases le_total t 1 with h | h
    · obtain ⟨c1, c2⟩ := (a1 n p hp).2 t ht h
      exact ⟨by linarith [hB n], by linarith [hB n]⟩
    · obtain ⟨c1, c2⟩ := b1 n p hp t h
      exact ⟨by linarith [hA n], by linarith [hA n]⟩

lemma profile_xe (R be n : ℕ) : Left.profile (R + 2 * be) R n = (-1) ^ be * xe (R + be) be n := by
  unfold Left.profile xe
  rw [show (R + 2 * be + R) / 2 = R + be by omega, show (R + 2 * be - R) / 2 = be by omega,
    show (1 + Polynomial.X : Polynomial ℤ) ^ (R + be) * (1 - Polynomial.X) ^ be = Polynomial.C ((-1) ^ be) * ((Polynomial.X + 1) ^ (R + be) * (Polynomial.X - 1) ^ be) by
      rw [show (1 - Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * (Polynomial.X - 1) by simp, mul_pow, ← Polynomial.C_pow]; ring, Polynomial.coeff_C_mul]

lemma le_tanh {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t ≤ 2 * Real.tanh t := by
  have hc := Real.cosh_pos t
  rw [Real.tanh_eq_sinh_div_cosh, mul_div_assoc', le_div_iff₀ hc]
  have h2 := cosh_le_two h0 h1
  have h3 := Real.self_le_sinh_iff.2 h0
  nlinarith

lemma two_tanh {t : ℝ} (h : 1 ≤ t) : 1 ≤ 2 * Real.tanh t := by
  have hc := Real.cosh_pos t
  rw [Real.tanh_eq_sinh_div_cosh, mul_div_assoc', le_div_iff₀ hc]
  have h1 := Real.self_le_sinh_iff.2 (zero_le_one.trans h)
  have h2 := Real.cosh_sub_sinh t
  have h3 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

/-- **The solution of the cap problem on sources and outputs together.** -/
theorem right_full {S R : ℕ} {lam : ℤ} (hpar : (lam - S) % 2 = 0) (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) :
    ∃ K : ℝ, ∀ p ∈ Ioc (0 : ℝ) 1, ∃ a a' a'' : ℕ → ℝ → ℂ, GlueNeeds.IsWhole S lam R p K a a' a'' ∧
      ∀ n ≤ S, ∀ t > 0, ‖a (n + 1) t - Left.profile S R n * (Right.reflRight S lam R p * ((1 / Real.cosh t : ℝ) : ℂ) ^ (-(p * I)) +
        (-1) ^ (n + 1) * ((1 / Real.cosh t : ℝ) : ℂ) ^ (p * I))‖ ≤ K * Real.exp (-t / 2) := by
  obtain ⟨be, rfl⟩ : ∃ be, S = R + 2 * be := ⟨(S - R) / 2, by omega⟩
  obtain ⟨K1, Kc, hK1, hKc, W⟩ := waves_full rfl hpar hR0
  obtain ⟨K2, hK2, D⟩ := psi_two (be := be) hpar hR0
  have hSe : R + be + be = R + 2 * be := by ring
  have hk := parity (lam := lam) (S := R + be + be) (by rw [hSe]; exact hpar)
  set k : ℝ := lam / 2 with hkd
  set Q : ℝ := ∑ n ∈ Finset.range (R + 2 * be + 1), |k - (n - ((R + 2 * be : ℕ) : ℝ) / 2)| with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K1 + Kc * K2 + Q * (2 * (K1 + Kc * K2)), fun p hp => ?_⟩
  have big : K1 + Kc * K2 ≤ K1 + Kc * K2 + Q * (2 * (K1 + Kc * K2)) := le_add_of_nonneg_right (by positivity)
  have hKK : 0 ≤ Kc * K2 := by positivity
  obtain ⟨c, hc, hw⟩ := W p hp
  set s : ℂ := (-1) ^ be with hs
  have ns : ‖s‖ = 1 := by simp [hs]
  have nsc : ‖s * c‖ ≤ Kc := by rw [norm_mul, ns, one_mul]; exact hc
  let ψ : ℕ → ℝ → ℂ := fun n t => psi (R + be) be k p t n
  let ψ' : ℕ → ℝ → ℂ := fun n t => psiT (R + be) be k p t n
  let a : ℕ → ℝ → ℂ := fun j t => Nat.casesOn j 0 fun n => s * c * ψ n t
  let a' : ℕ → ℝ → ℂ := fun j t => Nat.casesOn j 0 fun n => s * c * ψ' n t
  let a'' : ℕ → ℝ → ℂ := fun j t => Nat.casesOn j 0 fun n => s * c * deriv (ψ' n) t
  have ea : ∀ n t, a (n + 1) t = s * c * ψ n t := fun _ _ => rfl
  have ea' : ∀ n t, a' (n + 1) t = s * c * ψ' n t := fun _ _ => rfl
  have ea'' : ∀ n t, a'' (n + 1) t = s * c * deriv (ψ' n) t := fun _ _ => rfl
  have d1 : ∀ n t, HasDerivAt (a (n + 1)) (a' (n + 1) t) t := fun n t => (hasDerivAt_psi p n t).const_mul (s * c)
  have z1 : ∀ n, R + 2 * be < n → ∀ t, ψ n t = 0 ∧ ψ' n t = 0 := fun n hn t => by
    have e : ψ n = fun _ => 0 := funext fun t => psi_zero p t n (by omega)
    refine ⟨congrFun e t, ?_⟩
    have h1 : HasDerivAt (ψ n) (ψ' n t) t := hasDerivAt_psi p n t
    rw [e] at h1
    exact h1.unique (hasDerivAt_const t 0)
  have m : ∀ v : ℂ, ‖v‖ ≤ K2 → ‖s * c * v‖ ≤ Kc * K2 := fun v hv => by rw [norm_mul]; exact mul_le_mul nsc hv (norm_nonneg _) hKc
  have cont : ∀ n, Continuous (a n) := fun n => by
    rcases n with _ | n
    · exact continuous_const
    · exact continuous_iff_continuousAt.2 fun t => (d1 n t).continuousAt
  have b0 : ∀ n, ∀ t > 0, ‖a (n + 1) t‖ ≤ K1 := fun n t ht => by
    rw [ea, mul_assoc, norm_mul, ns, one_mul]; exact (hw t ht n).1
  have b0' : ∀ n, ∀ t ≥ 0, ‖a (n + 1) t‖ ≤ K1 := fun n t ht => by
    rcases ht.lt_or_eq with h | h
    · exact b0 n t h
    · rw [← h]
      refine le_of_tendsto (((cont (n + 1)).norm.tendsto 0).mono_left nhdsWithin_le_nhds) (?_ : ∀ᶠ t in 𝓝[>] (0 : ℝ), _)
      filter_upwards [self_mem_nhdsWithin] with t ht using b0 n t ht
  refine ⟨a, a', a'', ⟨fun t => ⟨rfl, rfl⟩, fun n hn t => ?_, fun n => (cont n).continuousOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun n hn t ht => ?_⟩
  · rw [ea, ea', (z1 n hn t).1, (z1 n hn t).2, mul_zero]; exact ⟨rfl, rfl⟩
  · intro n t _
    rcases n with _ | n
    · exact hasDerivAt_const t 0
    · exact d1 n t
  · intro n t ht
    rcases n with _ | n
    · exact hasDerivAt_const t 0
    · exact ((D p hp n t ht.le).1).const_mul (s * c)
  · intro n hn t ht
    have h := psi_eqD (al := R + be) (be := be) (k := k) hk p ht n
    rw [← hkd]
    rcases n with _ | n
    · simp only [sh, qq] at h
      rw [ea', ea, ea]
      change _ * ((0 : ℂ) + _ * (0 : ℂ)) + _ = _
      simp only [ψ, ψ']
      push_cast at h ⊢
      linear_combination (s * c) * h
    · simp only [sh, qq] at h
      rw [ea', ea, ea, ea', ea]
      simp only [ψ, ψ']
      push_cast at h ⊢
      linear_combination (s * c) * h
  · intro n t ht
    rcases n with _ | n
    · change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity
    · linarith [b0' n t ht]
  · intro n t ht
    rcases n with _ | n
    · change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity
    · rw [ea']; linarith [m _ (D p hp n t ht.le).2.1]
  · intro n t ht
    rcases n with _ | n
    · change ‖(0 : ℂ)‖ ≤ _; rw [norm_zero]; positivity
    · rw [ea'']; linarith [m _ (D p hp n t ht.le).2.2]
  · intro n hn t ht
    have q1 : |k - (n - ((R + 2 * be : ℕ) : ℝ) / 2)| ≤ Q :=
      Finset.single_le_sum (f := fun n : ℕ => |k - (n - ((R + 2 * be : ℕ) : ℝ) / 2)|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    have ht0 : 0 ≤ Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_nonneg (Real.sinh_nonneg_iff.2 ht) (Real.cosh_pos t).le
    have q2 : |k - (n - ((R + 2 * be : ℕ) : ℝ) / 2)| * ‖a (n + 1) t‖ ≤ Q * (2 * (K1 + Kc * K2)) * Real.tanh t := by
      rcases le_total 1 t with h1 | h1
      · have h2 : 1 ≤ 2 * Real.tanh t := two_tanh h1
        calc _ ≤ Q * K1 := mul_le_mul q1 (b0' n t ht) (norm_nonneg _) hQ0
          _ ≤ Q * (K1 + Kc * K2) * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (by linarith) hQ0
          _ ≤ Q * (K1 + Kc * K2) * (2 * Real.tanh t) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by ring
      · by_cases hd : k - (n - ((R + 2 * be : ℕ) : ℝ) / 2) = 0
        · rw [hd, abs_zero, zero_mul]; positivity
        · have h0 : a (n + 1) 0 = 0 := by
            have h3 := psi_cap (al := R + be) (be := be) hk p n
            rw [hSe] at h3
            have h5 : ψ n 0 = 0 := (mul_eq_zero.1 h3).resolve_left (ofReal_ne_zero.2 hd)
            rw [ea, h5, mul_zero]
          have h4 : ‖a (n + 1) t - a (n + 1) 0‖ ≤ Kc * K2 * (t - 0) :=
            norm_image_sub_le_of_norm_deriv_le_segment' (fun x _ => (d1 n x).hasDerivWithinAt) (fun x hx => m _ (D p hp n x hx.1).2.1) t ⟨ht, le_rfl⟩
          rw [h0, sub_zero, sub_zero] at h4
          calc _ ≤ Q * (Kc * K2 * t) := mul_le_mul q1 h4 (norm_nonneg _) hQ0
            _ ≤ Q * (Kc * K2 * (2 * Real.tanh t)) := by gcongr; exact le_tanh ht h1
            _ ≤ Q * ((K1 + Kc * K2) * (2 * Real.tanh t)) := by gcongr; linarith
            _ = _ := by ring
    refine q2.trans (mul_le_mul_of_nonneg_right (by linarith) ht0)
  · have h := (hw t ht n).2
    rw [profile_xe, ea]
    have e : s * c * ψ n t - (((-1) ^ be * xe (R + be) be n : ℤ) : ℂ) * (Right.reflRight (R + 2 * be) lam R p * ((1 / Real.cosh t : ℝ) : ℂ) ^ (-(p * I)) +
        (-1) ^ (n + 1) * ((1 / Real.cosh t : ℝ) : ℂ) ^ (p * I)) = s * (c * ψ n t - xe (R + be) be n * (-(-1) ^ n * ((1 / Real.cosh t : ℝ) : ℂ) ^ (p * I) +
      Right.reflRight (R + 2 * be) lam R p * ((1 / Real.cosh t : ℝ) : ℂ) ^ (-(p * I)))) := by
      rw [hs, pow_succ]; push_cast; ring
    rw [e, norm_mul, ns, one_mul]
    refine h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

end TwoReflections.ModeCap
