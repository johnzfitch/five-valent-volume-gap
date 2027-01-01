/-
"Which Wave at Zero?" (`masses.tex`), Section 4: the digamma function near the real line, and its finite part at the poles.
-/
import ZeroWaves.WaveDefs
import PhaseRule.PhaseDigamma

namespace ZeroWaves.Dig

open Complex Filter Topology

theorem hasDeriv_Gamma {z : ℂ} (h : ∀ m : ℕ, z ≠ -m) : HasDerivAt Gamma (Gamma z * digamma z) z := by
  refine (differentiableAt_Gamma _ h).hasDerivAt.congr_deriv ?_
  rw [digamma, logDeriv_apply]; field_simp [Gamma_ne_zero h]

/-- The reflection formula. -/
theorem refl {z : ℂ} (h : ∀ m : ℕ, z ≠ -m) (h' : ∀ m : ℕ, 1 - z ≠ -m) : (digamma z - digamma (1 - z)) * sin (Real.pi * z) = -(Real.pi * cos (Real.pi * z)) := by
  have h1 := (hasDeriv_Gamma h).mul ((hasDeriv_Gamma h').comp z ((hasDerivAt_id z).const_sub 1))
  have e : ∀ w : ℂ, Gamma w * Gamma (1 - w) * sin (Real.pi * w) = if sin (Real.pi * w) = 0 then 0 else (Real.pi : ℂ) := fun w => by
    rw [Gamma_mul_Gamma_one_sub]
    split_ifs with hs
    · rw [hs, mul_zero]
    · field_simp
  have hG : Gamma z * Gamma (1 - z) ≠ 0 := mul_ne_zero (Gamma_ne_zero h) (Gamma_ne_zero h')
  have hs : sin (Real.pi * z) ≠ 0 := fun hs => hG (by rw [Gamma_mul_Gamma_one_sub, hs, div_zero])
  have h2 : HasDerivAt (fun w : ℂ => sin (Real.pi * w)) (cos (Real.pi * z) * Real.pi) z := by
    simpa using ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).csin
  have h3 := h1.mul h2
  have h4 : HasDerivAt (fun w : ℂ => Gamma w * Gamma (1 - w) * sin (Real.pi * w)) 0 z := by
    refine (hasDerivAt_const z (Real.pi : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [h2.continuousAt.eventually_ne hs] with w hw
    rw [e, ite_eq_right hw]
  have h5 := h3.unique h4
  simp only [Function.comp_apply, Pi.mul_apply] at h5
  have h6 : Gamma z * Gamma (1 - z) * ((digamma z - digamma (1 - z)) * sin (Real.pi * z) + Real.pi * cos (Real.pi * z)) = 0 := by linear_combination h5
  linear_combination (mul_eq_zero.1 h6).resolve_left hG

theorem real_ne {x : ℝ} (h : ¬∃ N : ℕ, x = -N) (m : ℕ) : (x : ℂ) ≠ -m := fun h1 => h ⟨m, by exact_mod_cast h1⟩

theorem digamma_real {x : ℝ} (h : ¬∃ N : ℕ, x = -N) : digamma x = (ConservedQuantity.psi x : ℝ) := by
  have h1 : HasDerivAt Gamma (deriv Gamma x) (x : ℂ) := (differentiableAt_Gamma _ (real_ne h)).hasDerivAt
  have h2 : HasDerivAt Real.Gamma (deriv Real.Gamma x) x := (Real.differentiableAt_Gamma fun m hm => h ⟨m, hm⟩).hasDerivAt
  have h3 := h1.comp_ofReal.unique (h2.ofReal_comp.congr_of_eventuallyEq (Eventually.of_forall fun t => Complex.Gamma_ofReal t))
  rw [digamma, logDeriv_apply, h3, Gamma_ofReal, ConservedQuantity.psi, logDeriv_apply]; push_cast; rfl

/-- The finite part does not change under `x ↦ 1 - x` if `2x` is an integer. -/
theorem psiFin_refl {x : ℝ} {n : ℤ} (h : 2 * x = n) : psiFin (1 - x) = psiFin x := by
  by_cases h1 : ∃ N : ℕ, x = -N
  · obtain ⟨N, hN⟩ := id h1
    have h2 : ¬∃ M : ℕ, 1 - x = -M := by
      rintro ⟨M, hM⟩; have := N.cast_nonneg (α := ℝ); have := M.cast_nonneg (α := ℝ); linarith
    rw [psiFin, psiFin, ite_eq_left h1, ite_eq_right h2]
  · by_cases h2 : ∃ M : ℕ, 1 - x = -M
    · rw [psiFin, psiFin, ite_eq_left h2, ite_eq_right h1, sub_sub_cancel]
    · rw [psiFin, psiFin, ite_eq_right h1, ite_eq_right h2]
      have h3 := refl (z := x) (real_ne h1) (by have := real_ne h2; push_cast at this; exact this)
      have hodd : Odd n := by
        by_contra hn
        obtain ⟨k, hk⟩ := Int.not_odd_iff_even.1 hn
        have hx : x = k := by have : (n : ℝ) = k + k := by exact_mod_cast hk
                              linarith
        rcases le_or_gt k 0 with hk0 | hk0
        · exact h1 ⟨k.natAbs, by rw [hx]; have : (k : ℤ) = -(k.natAbs : ℤ) := by omega
                                 exact_mod_cast this⟩
        · exact h2 ⟨(k - 1).natAbs, by rw [hx]; have : 1 - (k : ℤ) = -((k - 1).natAbs : ℤ) := by omega
                                       exact_mod_cast this⟩
      obtain ⟨k, hk⟩ := hodd
      have hx : Real.pi * x = k * Real.pi + Real.pi / 2 := by
        have : (n : ℝ) = 2 * k + 1 := by exact_mod_cast hk
        rw [this] at h; linear_combination (Real.pi / 2) * h
      have hc : Real.cos (Real.pi * x) = 0 := Real.cos_eq_zero_iff.2 ⟨k, by rw [hx]; ring⟩
      have hs : Real.sin (Real.pi * x) ≠ 0 := fun hs => by have := Real.sin_sq_add_cos_sq (Real.pi * x); rw [hs, hc] at this; norm_num at this
      rw [show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by push_cast; ring, digamma_real h1, digamma_real h2, ← ofReal_mul, ← ofReal_cos, ← ofReal_sin, hc] at h3
      have h4 : (ConservedQuantity.psi x - ConservedQuantity.psi (1 - x)) * Real.sin (Real.pi * x) = 0 := by
        have : (((ConservedQuantity.psi x - ConservedQuantity.psi (1 - x)) * Real.sin (Real.pi * x) : ℝ) : ℂ) = ((0 : ℝ) : ℂ) := by push_cast at h3 ⊢; rw [h3]; simp
        exact_mod_cast this
      linarith [(mul_eq_zero.1 h4).resolve_right hs]

theorem sin_anti : ∀ n : ℕ, ∀ w : ℂ, sin (w - n * Real.pi) = (-1) ^ n * sin w := fun n => by
  induction n with
  | zero => simp
  | succ n ih => intro w; rw [show w - ((n + 1 : ℕ) : ℂ) * Real.pi = (w - Real.pi) - n * Real.pi by push_cast; ring, ih, sin_sub_pi, pow_succ]; ring

theorem cos_anti : ∀ n : ℕ, ∀ w : ℂ, cos (w - n * Real.pi) = (-1) ^ n * cos w := fun n => by
  induction n with
  | zero => simp
  | succ n ih => intro w; rw [show w - ((n + 1 : ℕ) : ℂ) * Real.pi = (w - Real.pi) - n * Real.pi by push_cast; ring, ih, cos_sub_pi, pow_succ]; ring

theorem line_ne {x s : ℝ} (hs : s ≠ 0) (m : ℕ) : (x : ℂ) + s * I ≠ -m := fun h => hs (by simpa using congrArg im h)

/-- The real part of the digamma function near the real line. -/
theorem lim_re (x : ℝ) {c : ℝ} (hc : c ≠ 0) : Tendsto (fun s : ℝ => (digamma (x + (c * s : ℝ) * I)).re) (𝓝[≠] 0) (𝓝 (psiFin x)) := by
  have co : ∀ x c : ℝ, (¬∃ N : ℕ, x = -N) → Tendsto (fun s : ℝ => (digamma (x + (c * s : ℝ) * I)).re) (𝓝[≠] 0) (𝓝 (ConservedQuantity.psi x)) := fun x c hx => by
    have h1 : ContinuousAt digamma ((x : ℂ) + ((c * (0 : ℝ) : ℝ) : ℂ) * I) := by
      rw [mul_zero, ofReal_zero, zero_mul, add_zero]; exact (PhaseRule.PhaseAux.analyticAt_digamma (real_ne hx)).continuousAt
    have h2 : ContinuousAt (fun s : ℝ => (x : ℂ) + ((c * s : ℝ) : ℂ) * I) 0 := by fun_prop
    have h3 := (continuous_re.continuousAt.comp (h1.comp (f := fun s : ℝ => (x : ℂ) + ((c * s : ℝ) : ℂ) * I) (x := (0 : ℝ)) h2)).tendsto
    simp only [Function.comp_apply, mul_zero, ofReal_zero, zero_mul, add_zero, digamma_real hx, ofReal_re] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  by_cases h : ∃ N : ℕ, x = -N
  · rw [psiFin, ite_eq_left h]
    obtain ⟨N, hN⟩ := h
    have h2 : ¬∃ M : ℕ, 1 - x = -M := by
      rintro ⟨M, hM⟩; have := N.cast_nonneg (α := ℝ); have := M.cast_nonneg (α := ℝ); linarith
    refine (co (1 - x) (-c) h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have ht : c * s ≠ 0 := mul_ne_zero hc hs
    generalize hq : c * s = t at ht ⊢
    have e0 : (1 : ℂ) - (x + t * I) = ((1 - x : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    have h3 := refl (line_ne (x := x) ht) (by rw [e0]; exact line_ne (neg_ne_zero.2 ht))
    rw [e0] at h3
    -- the cotangent is imaginary
    have e1 : (Real.pi : ℂ) * (x + t * I) = ((Real.pi * t : ℝ) : ℂ) * I - (N : ℂ) * Real.pi := by rw [hN]; push_cast; ring
    rw [e1, sin_anti N, cos_anti N, sin_mul_I, cos_mul_I] at h3
    have hp : ((-1 : ℂ) ^ N) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4 : (digamma (x + t * I) - digamma (((1 - x : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) * ((Real.sinh (Real.pi * t) : ℝ) : ℂ) = ((Real.pi * Real.cosh (Real.pi * t) : ℝ) : ℂ) * I := by
      push_cast at h3 ⊢
      apply mul_left_cancel₀ hp
      linear_combination (-I) * h3 + ((-1 : ℂ) ^ N * (digamma (x + t * I) - digamma (1 - x + -t * I)) * sinh (Real.pi * t)) * I_mul_I
    have h5 := congrArg re h4
    rw [re_mul_ofReal, re_ofReal_mul, I_re, mul_zero] at h5
    have h6 : Real.sinh (Real.pi * t) ≠ 0 := by rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_ne_zero ht
    have h7 := (mul_eq_zero.1 h5).resolve_right h6
    rw [sub_re] at h7
    rw [show -c * s = -t by rw [← hq]; ring]
    linarith
  · rw [psiFin, ite_eq_right h]; exact co x c h

end ZeroWaves.Dig
