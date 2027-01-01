/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the family of solutions with its two waves, uniform for `0 < p ≤ P`.
-/
import TwoReflections.LeftGoodChain
import TwoReflections.LeftWaveRow
import TwoReflections.LeftMomentLimit
import TwoReflections.LeftReflect

namespace TwoReflections.Left

open Complex Filter Topology

variable {S : ℕ} {m dn κ : ℤ} {G : ℂ → Fun}

lemma Fam.sol (h : Fam S m dn G) (x : ℂ) : Sol S m dn x (G x) := ⟨⟨h.supp x, h.eqM x, h.eqC x⟩, h.low x⟩

lemma continuous_sum_norm {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} (h : ∀ i, Continuous (f i)) : Continuous fun p => ∑ i ∈ s, ‖f i p‖ :=
  continuous_finset_sum _ fun i _ => (h i).norm

/-- The size of the values of a family at one `t` is bounded for bounded `p`. -/
lemma Fam.size_le (h : Fam S m dn G) (κ : ℤ) (t : ℕ) (P : ℝ) : ∃ B, 0 ≤ B ∧ ∀ p : ℝ, 0 ≤ p → p ≤ P → sz S κ (G (p * I)) t ≤ B := by
  have c : ∀ i k, Continuous fun p : ℝ => G (p * I) i k := fun i k => by
    obtain ⟨Q, hQ⟩ := h.poly i k
    have : (fun p : ℝ => G (p * I) i k) = fun p : ℝ => Q.eval (p * I) := funext fun p => hQ _
    rw [this]
    exact Q.continuous.comp (by fun_prop)
  have q : ∀ j, Continuous fun p : ℝ => qv S κ (G (p * I)) t j := fun j => by
    unfold qv; exact (continuous_const.mul (c _ _)).div_const _
  have s : Continuous fun p : ℝ => sz S κ (G (p * I)) t := by
    unfold sz Waves.size zv wv dsum dv
    exact (((q 0).add (q 1)).norm.add ((q 0).sub (q 1)).norm).add (continuous_sum_norm _ fun j => (q (j + 1)).sub (q (j - 1)))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn s.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun p h0 h1 => ((le_abs_self _).trans (hB p ⟨h0, h1⟩)).trans (le_max_left _ _)⟩

/-- The size of the amplitude: the Gamma functions of `wave_row` are bounded below for bounded `p`. -/
lemma gamma_low (hS : 0 < S) (u v : ℤ) (P : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (p : ℝ) (s : ℂ), 0 ≤ p → p ≤ P → (s = 1 ∨ s = -1) →
    c ≤ ‖Gamma (S / 2 - s * (p * I)) / (pairGamma (S / 2) (-|(u : ℝ)|) (S / 2 - s * (p * I)) * pairGamma (S / 2) (-|(v : ℝ)|) (S / 2 - s * (p * I)))‖ := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have c1 : ∀ (a b : ℝ) (e : ℝ), 0 < a → Continuous fun p : ℝ => Gamma ((a : ℂ) + b * (e * p) * I) := fun a b e ha => by
    refine continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (f := fun p : ℝ => (a : ℂ) + b * (e * p) * I) (g := Gamma) ?_ (by fun_prop)
    refine (differentiableAt_Gamma _ fun n h => ?_).continuousAt
    have := congrArg re h
    simp at this
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have n1 : ∀ (a b : ℝ) (e p : ℝ), 0 < a → Gamma ((a : ℂ) + b * (e * p) * I) ≠ 0 := fun a b e p ha => Gamma_ne_zero_of_re_pos (by simpa using ha)
  -- the function with the sign `e`
  have key : ∀ e : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ, 0 ≤ p → p ≤ P →
      c ≤ ‖Gamma (S / 2 - e * (p * I)) / (pairGamma (S / 2) (-|(u : ℝ)|) (S / 2 - e * (p * I)) * pairGamma (S / 2) (-|(v : ℝ)|) (S / 2 - e * (p * I)))‖ := fun e => by
    have P1 : ∀ w : ℝ, 0 ≤ w → ∃ a a' : ℝ, 0 < a ∧ 0 < a' ∧ ∀ p : ℝ, pairGamma (S / 2) (-w) (S / 2 - e * (p * I)) =
        Gamma ((a : ℂ) + (-1 / 2 : ℝ) * (e * p) * I) * Gamma ((a' : ℂ) + (-1 / 2 : ℝ) * (e * p) * I) := fun w hw =>
      ⟨(1 + w + S) / 2, (1 + w) / 2, by positivity, by positivity, fun p => by
        rw [pairGamma]; push_cast; congr 2 <;> ring⟩
    obtain ⟨a1, a2, h1, h2, e1⟩ := P1 |(u : ℝ)| (abs_nonneg _)
    obtain ⟨a3, a4, h3, h4, e2⟩ := P1 |(v : ℝ)| (abs_nonneg _)
    have e0 : ∀ p : ℝ, Gamma (S / 2 - e * (p * I)) = Gamma (((S / 2 : ℝ) : ℂ) + (-1 : ℝ) * (e * p) * I) := fun p => by congr 1; push_cast; ring
    simp only [e0, e1, e2]
    have cont : Continuous fun p : ℝ => ‖Gamma (((S / 2 : ℝ) : ℂ) + (-1 : ℝ) * (e * p) * I) / (Gamma ((a1 : ℂ) + (-1 / 2 : ℝ) * (e * p) * I) * Gamma ((a2 : ℂ) + (-1 / 2 : ℝ) * (e * p) * I) *
        (Gamma ((a3 : ℂ) + (-1 / 2 : ℝ) * (e * p) * I) * Gamma ((a4 : ℂ) + (-1 / 2 : ℝ) * (e * p) * I)))‖ :=
      ((c1 _ _ e (by positivity)).div (((c1 _ _ e h1).mul (c1 _ _ e h2)).mul ((c1 _ _ e h3).mul (c1 _ _ e h4)))
        fun p => mul_ne_zero (mul_ne_zero (n1 _ _ e p h1) (n1 _ _ e p h2)) (mul_ne_zero (n1 _ _ e p h3) (n1 _ _ e p h4))).norm
    by_cases hP : 0 ≤ P
    · obtain ⟨p₀, -, hp₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_isMinOn ⟨0, ⟨le_rfl, hP⟩⟩ cont.continuousOn
      exact ⟨_, norm_pos_iff.2 (div_ne_zero (n1 _ _ e p₀ (by positivity)) (mul_ne_zero (mul_ne_zero (n1 _ _ e p₀ h1) (n1 _ _ e p₀ h2)) (mul_ne_zero (n1 _ _ e p₀ h3) (n1 _ _ e p₀ h4)))),
        fun p h0 h5 => hp₀ ⟨h0, h5⟩⟩
    · exact ⟨1, one_pos, fun p h0 h5 => absurd (h0.trans h5) hP⟩
  obtain ⟨c, hc, H⟩ := key 1
  obtain ⟨c', hc', H'⟩ := key (-1)
  refine ⟨min c c', lt_min hc hc', fun p s h0 h1 hs => ?_⟩
  rcases hs with rfl | rfl
  · have := H p h0 h1
    rw [ofReal_one] at this
    exact (min_le_left _ _).trans this
  · have := H' p h0 h1
    rw [ofReal_neg, ofReal_one] at this
    exact (min_le_right _ _).trans this

/-- **The left problem for `J = r`.** A family of solutions, polynomial in `x`, with the expansion in two waves, uniform for `0 < p ≤ P`. -/
theorem left_main (hS : 0 < S) {a dn : ℕ} (hpar : dn % 2 = S % 2) (hκ : 2 * κ = S + 4 - 2 * a + dn) (P : ℝ) : ∃ G : ℂ → Fun, Fam S (-a) dn G ∧ ∃ (K c₀ : ℝ) (t₀ : ℕ), 0 ≤ K ∧ 0 < c₀ ∧
    ∀ p : ℝ, 0 < p → p ≤ P → ∃ v : ℂ, c₀ ≤ ‖v‖ ∧ ∀ t, t₀ ≤ t → ∀ j ≤ S,
      ‖qv S κ (G (p * I)) t j - v * ((nu S t : ℂ) ^ (-(p * I)) + (-1) ^ (j + 1) * reflLeft S a dn S p * (nu S t : ℂ) ^ (p * I))‖ ≤ K / ((nu S t) ^ (3 / 4 : ℝ)) := by
  obtain ⟨G, hF, hM⟩ := exists_good (S := S) (dn := dn) hS P (Int.natCast_nonneg a) (by omega)
  refine ⟨G, hF, ?_⟩
  obtain ⟨u, v₀, k₀, R⟩ := row_exists (S := S) (m := -(a : ℤ)) (dn := dn) (by omega)
  obtain ⟨b, c₁, hc₁, M⟩ := hM u v₀ k₀ R
  obtain ⟨C, hC, W⟩ := wave_row (m := -(a : ℤ)) hS (by omega) (by omega) R
  obtain ⟨K, t₀, hK, E⟩ := sol_expand (S := S) (m := -(a : ℤ)) (dn := dn) (κ := κ) hS (by rw [hκ]; ring) P
  obtain ⟨B, hB, sB⟩ := hF.size_le κ t₀ P
  obtain ⟨c₂, hc₂, Lo⟩ := gamma_low hS u v₀ P
  have hu : κ = u + 2 := by have := R.hu; omega
  refine ⟨K * B, ‖C‖ * c₁ * c₂ / 2 ^ (S + 1), t₀, by positivity, by positivity, fun p hp hpP => ?_⟩
  obtain ⟨v, v', hv⟩ := E p (G (p * I)) (by rwa [abs_of_pos hp]) (hF.sol _)
  -- the amplitudes
  have amp : ∀ s : ℂ, (s = 1 ∨ s = -1) → s ^ (S / 2) * 2 ^ (S + 1) * pick v v' s = C * moment s (G (p * I)) k₀ *
      (Gamma (S / 2 - s * (p * I)) / (pairGamma (S / 2) (-|(u : ℝ)|) (S / 2 - s * (p * I)) * pairGamma (S / 2) (-|(v₀ : ℝ)|) (S / 2 - s * (p * I)))) := fun s hs => by
    have L1 := moment_limit (g := G (p * I)) hS hs (fun i k h => hF.supp _ i k fun h1 => h h1.2.2.1) hv
    have L2 := W p (G (p * I)) s hs (hF.sol _).left
    have hk₀ : 0 ≤ k₀ := by have := R.hk; have := R.hu; have := R.hv; grind
    obtain ⟨n₀, rfl⟩ := Int.eq_ofNat_of_zero_le hk₀
    have L3 := L1.comp (tendsto_add_atTop_nat n₀)
    have r := pow_ratio (shift_pos ((n₀ : ℝ) + 1)) (shift_pos 1) (shift_ratio ((n₀ : ℝ) + 1)) (u + 1 + s * (p * I))
    have L4 := L2.mul r
    rw [mul_one] at L4
    refine tendsto_nhds_unique L3 (L4.congr fun k => ?_)
    have hne : (((k : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (k : ℝ) + 1 ≠ 0)
    have e : (((k : ℝ) + 1 : ℝ) : ℂ) ^ (u + 1 + s * (p * I)) * (((k : ℝ) + 1 : ℝ) : ℂ) ^ (-(u + 1 + s * (p * I))) = 1 := by
      rw [← cpow_add _ _ hne, add_neg_cancel, cpow_zero]
    simp only [Function.comp]
    rw [show ((k + n₀ : ℕ) : ℤ) = (n₀ : ℤ) + k by push_cast; ring, show (((k + n₀ : ℕ) : ℝ) + 1) = (k : ℝ) + (n₀ + 1) by push_cast; ring,
      show (κ - 1 + s * (p * I) : ℂ) = u + 1 + s * (p * I) by rw [hu]; push_cast; ring]
    linear_combination moment s (G (p * I)) (n₀ + k) * (((k : ℝ) + ((n₀ : ℝ) + 1) : ℝ) : ℂ) ^ (u + 1 + s * (p * I)) * e
  have amp' : ∀ s : ℂ, (s = 1 ∨ s = -1) → s ^ (S / 2) * 2 ^ (S + 1) * pick v v' s = C * (s ^ ((S + S % 2) / 2) * b p) * shape (S / 2) u v₀ (yv S s p) := fun s hs => by
    have hy := yv_im (S := S) hs hp
    have n1 := pairGamma_ne hy (S / 2) u
    have n2 := pairGamma_ne hy (S / 2) v₀
    have n3 := pairGamma_ne hy (S / 2) (-|(u : ℝ)|)
    have n4 := pairGamma_ne hy (S / 2) (-|(v₀ : ℝ)|)
    obtain ⟨e, -⟩ := M p hp hpP s hs
    rw [amp s hs, ← yv, shape]
    generalize pairGamma (S / 2) u (yv S s p) = q1 at *
    generalize pairGamma (S / 2) v₀ (yv S s p) = q2 at *
    generalize pairGamma (S / 2) (-|(u : ℝ)|) (yv S s p) = q3 at *
    generalize pairGamma (S / 2) (-|(v₀ : ℝ)|) (yv S s p) = q4 at *
    rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff (mul_ne_zero n3 n4) (mul_ne_zero n1 n2)]
    linear_combination C * Gamma (yv S s p) * e
  have a1 := amp' 1 (.inl rfl)
  have a2 := amp' (-1) (.inr rfl)
  have p1 : pick v v' 1 = v := by unfold pick; ring
  have p2 : pick v v' (-1) = v' := by unfold pick; ring
  rw [p1, one_pow, one_pow, one_mul, one_mul] at a1
  rw [p2] at a2
  have y1 : yv S 1 p = S / 2 - p * I := by rw [yv, one_mul]
  have y2 : yv S (-1) p = S / 2 + p * I := by rw [yv]; ring
  rw [y1] at a1
  rw [y2] at a2
  have ru : (u : ℝ) = S / 2 - a + dn / 2 := by
    have := congrArg (Int.cast (R := ℝ)) R.hu; push_cast at this; linarith
  have rv : (v₀ : ℝ) = S / 2 - a - dn / 2 := by
    have := congrArg (Int.cast (R := ℝ)) R.hv; push_cast at this; linarith
  have rs := refl_shape (a := a) hS hpar hp.ne'
  rw [← ru, ← rv] at rs
  have low : ‖C‖ * c₁ * c₂ / 2 ^ (S + 1) ≤ ‖v‖ := by
    have h1 := amp 1 (.inl rfl)
    rw [p1, one_pow, one_mul] at h1
    have h2 := congrArg norm h1
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat] at h2
    have h3 := Lo p 1 hp.le hpP (.inl rfl)
    have h4 := (M p hp hpP 1 (.inl rfl)).2
    rw [div_le_iff₀ (by positivity), mul_comm ‖v‖, h2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)) h3 hc₂.le (by positivity)
  have hv0 : v ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) low)
  have h2 : (2 : ℂ) ^ (S + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have sh : shape (S / 2) u v₀ (S / 2 - p * I) ≠ 0 := fun h => by
    rw [h, mul_zero] at a1; exact mul_ne_zero h2 hv0 a1
  have hv' : v' = -reflLeft S a dn S p * v := by
    rw [rs]
    have s1 : ((-1 : ℂ) ^ (S / 2)) * (-1) ^ (S / 2) = 1 := by rw [← mul_pow]; norm_num
    have s2 : ((-1 : ℂ) ^ (S / 2)) * (-1) ^ ((S + S % 2) / 2) = (-1) ^ S := by
      rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := S)]
      congr 1; omega
    refine mul_left_cancel₀ (mul_ne_zero h2 sh) ?_
    have hx := div_mul_cancel₀ (shape (S / 2) u v₀ (S / 2 + p * I)) sh
    generalize shape (S / 2) u v₀ (S / 2 - p * I) = X at *
    generalize shape (S / 2) u v₀ (S / 2 + p * I) = Y at *
    linear_combination (-1 : ℂ) ^ (S / 2) * X * a2 - (2 : ℂ) ^ (S + 1) * v' * X * s1 + C * b p * Y * X * s2 - (-1) ^ S * Y * a1 - 2 ^ (S + 1) * (-1) ^ S * v * hx
  refine ⟨v, low, fun t ht j hj => ?_⟩
  have := hv t ht j hj
  rw [hv'] at this
  refine le_trans (le_of_eq ?_) (this.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sB p hp.le hpP) hK) (Real.rpow_nonneg (zero_le_one.trans (nu_pos S t)) _)))
  congr 1
  ring

end TwoReflections.Left
