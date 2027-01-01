/-
"Two Reflections at Fixed Common Spin", the high end, `J = r`: the two first-order equations for the integrals `mono` (`CAP.md`, Section 3), and `psi S 0` in
terms of `mono`.
-/
import TwoReflections.RightMono

namespace TwoReflections.Right.Sph

open Complex MeasureTheory Set Filter Topology Polynomial Alg

theorem nice_ab (j i : ℕ) : Nice ((j + i) / 2) (ab j i) := by
  have h : ∀ {f : ℝ → ℝ → ℝ → ℂ}, Nice (1 / 2) f → ∀ n : ℕ, Nice (n / 2) fun t τ θ => f t τ θ ^ n := fun {f} hf n => by
    induction n with
    | zero => simpa using nice_const 1
    | succ n ih =>
      have := ih.mul hf
      rw [show (n : ℝ) / 2 + 1 / 2 = ((n + 1 : ℕ) : ℝ) / 2 by push_cast; ring] at this
      simpa only [pow_succ] using this
  have := (h (nice_va 1 (.inl rfl)) j).mul (h (nice_vb 1 (.inl rfl)) i)
  rw [← add_div] at this
  exact this

theorem nice_dab (j i : ℕ) : Nice ((j + i) / 2) (dab j i) := by
  have h1 : Nice ((j + i) / 2) fun t τ θ => (j : ℂ) * va 1 t τ θ ^ (j - 1) * (cexp t * vb 1 t τ θ) * vb 1 t τ θ ^ i := by
    rcases j with _ | j
    · simpa using nice_zero _
    · have := (nice_ab j (i + 1)).scal (continuous_const.mul ce : Continuous fun t : ℝ => ((j + 1 : ℕ) : ℂ) * cexp t)
      have e : ((j : ℝ) + ((i + 1 : ℕ) : ℝ)) / 2 = (((j + 1 : ℕ) : ℝ) + i) / 2 := by push_cast; ring
      rw [e] at this
      convert this using 4
      simp only [ab, Nat.add_sub_cancel, Pi.mul_apply]; ring
  have h2 : Nice ((j + i) / 2) fun t τ θ => va 1 t τ θ ^ j * ((i : ℂ) * vb 1 t τ θ ^ (i - 1) * (cexp (-t) * va 1 t τ θ)) := by
    rcases i with _ | i
    · simpa using nice_zero _
    · have := (nice_ab (j + 1) i).scal (continuous_const.mul ce' : Continuous fun t : ℝ => ((i + 1 : ℕ) : ℂ) * cexp (-t))
      have e : (((j + 1 : ℕ) : ℝ) + i) / 2 = ((j : ℝ) + ((i + 1 : ℕ) : ℝ)) / 2 := by push_cast; ring
      rw [e] at this
      convert this using 4
      simp only [ab, Nat.add_sub_cancel, Pi.mul_apply]; ring
  have := (h1.add h2).const_mul (1 / 2)
  convert this using 4
  rw [dab]; ring

theorem nice_abs (j i : ℕ) (z : ℂ) : Nice ((j + i) / 2 + 1) (abT j i z) ∧ Nice ((j + i) / 2 + 1) (abTau j i z) ∧ Nice ((j + i) / 2 + 1) (abTh j i z) := by
  obtain ⟨a1, a2, a3, a4⟩ := nice_aa 1 (-1) (.inl rfl) (.inr rfl)
  obtain ⟨-, -, b3, -⟩ := nice_aa (-1) 1 (.inr rfl) (.inl rfl)
  have n0 := (a1.add a2).const_mul 2
  have k1 := nice_ab j i
  have k2 := nice_dab j i
  rw [add_comm]
  exact ⟨(n0.mul (k1.const_mul (((j : ℂ) - i) / 2))).sub ((((a1.sub a2).const_mul 2).const_mul z).mul k1),
    (n0.mul k2).sub ((((a3.add b3).scal (ce.add ce')).const_mul z).mul k1), (n0.mul k2).sub ((((a4.sub a3).scal (ce.sub ce')).const_mul z).mul k1)⟩

noncomputable def mono (k p : ℝ) (j i : ℕ) (t : ℝ) : ℂ := Real.cosh t * sph (wt k (zz (j + i) p) (ab j i)) t
noncomputable def monoT (k p : ℝ) (j i : ℕ) (t : ℝ) : ℂ :=
  Real.sinh t * sph (wt k (zz (j + i) p) (ab j i)) t + Real.cosh t * sph (wt k (zz (j + i) p + 1) (abT j i (zz (j + i) p))) t

section

variable (k p : ℝ) (S : ℕ)

theorem zz_re' : (zz S p).re = S / 2 + 1 := by simpa using zz_re S 0 p

theorem wt1 {j i : ℕ} (h : j + i = S) : Nice (-1) (wt k (zz S p) (ab j i)) := by
  subst h
  have := (nice_ab j i).wt k (zz (j + i) p)
  rwa [zz_re', show ((j : ℝ) + i) / 2 - (((j + i : ℕ) : ℝ) / 2 + 1) = -1 by push_cast; ring] at this

theorem wt2 {j i : ℕ} (h : j + i = S) {f : ℝ → ℝ → ℝ → ℂ} (hf : Nice ((j + i) / 2 + 1) f) : Nice (-1) (wt k (zz S p + 1) f) := by
  subst h
  have := hf.wt k (zz (j + i) p + 1)
  rwa [add_re, one_re, zz_re', show ((j : ℝ) + i) / 2 + 1 - (((j + i : ℕ) : ℝ) / 2 + 1 + 1) = -1 by push_cast; ring] at this

theorem hasDerivAt_mono (j i : ℕ) (t : ℝ) : HasDerivAt (mono k p j i) (monoT k p j i t) t :=
  (Real.hasDerivAt_cosh t).ofReal_comp.mul (hasDerivAt_sph (wt1 k p _ rfl) (wt2 k p _ rfl (nice_abs j i _).1) (fun t τ θ => ab_t j i k _ t τ θ) t)

theorem tau0 {j i : ℕ} (h : j + i = S) (t : ℝ) : sph (wt k (zz S p + 1) (abTau j i (zz S p))) t = 0 :=
  sph_tau (wt1 k p S h) (wt2 k p S h (nice_abs j i _).2.1) fun τ θ => ab_tau j i k _ t τ θ

theorem theta0 {j i : ℕ} (h : j + i = S) (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ S = 1) (t : ℝ) :
    sph (wt k (zz S p + 1) (abTh j i (zz S p))) t = k * sph (wt k (zz S p) (ab j i)) t := by
  have h1 := wt2 k p S h (nice_abs j i (zz S p)).2.2
  have h2 := wt1 k p S h
  have h0 := sph_theta ((h1.sub (h2.const_mul k)).const_mul I) (t := t) (fun τ θ => ab_theta j i k _ t τ θ) fun τ => by
    simp only [wt]
    have e1 : ab j i t τ (2 * Real.pi) = (-1) ^ S * ab j i t τ 0 := by
      rw [ab, ab, va_per 1 t τ (.inl rfl), vb_per 1 t τ (.inl rfl), neg_pow, neg_pow (vb 1 t τ 0), ← h]; ring
    have e2 : size t τ (2 * Real.pi) = size t τ 0 := by simp [size]
    rw [e1, e2]
    calc _ = cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ S * (ab j i t τ 0 * (size t τ 0 : ℂ) ^ (-(zz S p))) := by ring
      _ = _ := by rw [hk]; simp
  have h3 : (fun t τ θ => wt k (zz S p + 1) (abTh j i (zz S p)) t τ θ - k * wt k (zz S p) (ab j i) t τ θ) =
      fun t τ θ => wt k (zz S p + 1) (abTh j i (zz S p)) t τ θ + (-k) * wt k (zz S p) (ab j i) t τ θ := by
    funext t τ θ; ring
  rw [sph_mul (fun _ => I), h3, sph_add h1 (h2.const_mul (-k)), sph_mul (fun _ => -(k : ℂ))] at h0
  have h4 := (mul_eq_zero.1 h0).resolve_left I_ne_zero
  rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h4
  exact h4

end

variable {k : ℝ}

/-- The first equation, for `a^(j+1) b^i`. -/
theorem mono_first (p : ℝ) {j i : ℕ} (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ (j + 1 + i) = 1) {t : ℝ} (ht : 0 < t) :
    monoT k p (j + 1) i t = (Real.tanh t + I * p - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (i + 1)) * mono k p (j + 1) i t -
      j * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 * mono k p (j - 1) (i + 2) t + k * (Real.sinh t)⁻¹ * mono k p j (i + 1) t := by
  have hS1 : j + 1 + i = j + (i + 1) := by ring
  have key : (fun t τ θ => (2 * Real.sinh t * Real.cosh t : ℂ) * wt k (zz (j + 1 + i) p + 1) (abT (j + 1) i (zz (j + 1 + i) p)) t τ θ + j * wt k (zz (j + 1 + i) p) (ab (j - 1) (i + 2)) t τ θ +
      2 * Real.sinh t * wt k (zz (j + 1 + i) p + 1) (abTau j (i + 1) (zz (j + 1 + i) p)) t τ θ) = fun t τ θ =>
      (2 * Real.sinh t * Real.cosh t * (I * p) - (Real.sinh t ^ 2 + Real.cosh t ^ 2) * (i + 1) : ℂ) * wt k (zz (j + 1 + i) p) (ab (j + 1) i) t τ θ +
        2 * Real.cosh t * wt k (zz (j + 1 + i) p + 1) (abTh j (i + 1) (zz (j + 1 + i) p)) t τ θ := by
    funext t τ θ
    rw [ab_first j i k (zz (j + 1 + i) p) t τ θ (p := p) (by rw [zz])]; ring
  have k2 := congrArg (fun f => sph f t) key
  have n1 := wt2 k p (j + 1 + i) rfl (nice_abs (j + 1) i (zz (j + 1 + i) p)).1
  have n3 := wt2 k p (j + 1 + i) hS1.symm (nice_abs j (i + 1) (zz (j + 1 + i) p)).2.1
  have n4 := wt1 k p (j + 1 + i) (j := j + 1) (i := i) rfl
  have n5 := wt2 k p (j + 1 + i) hS1.symm (nice_abs j (i + 1) (zz (j + 1 + i) p)).2.2
  have cs : Continuous fun t : ℝ => (Real.sinh t : ℂ) := continuous_ofReal.comp Real.continuous_sinh
  have cc : Continuous fun t : ℝ => (Real.cosh t : ℂ) := continuous_ofReal.comp Real.continuous_cosh
  have n2 : Nice (-1) fun t τ θ => (j : ℂ) * wt k (zz (j + 1 + i) p) (ab (j - 1) (i + 2)) t τ θ := by
    rcases j with _ | j
    · simpa using nice_zero _
    · exact (wt1 k p (j + 1 + 1 + i) (j := j) (i := i + 2) (by ring)).const_mul _
  have m1 := n1.scal (show Continuous fun t : ℝ => (2 * Real.sinh t * Real.cosh t : ℂ) by fun_prop)
  have m3 := n3.scal (show Continuous fun t : ℝ => (2 * Real.sinh t : ℂ) by fun_prop)
  have m4 := n4.scal (show Continuous fun t : ℝ => (2 * Real.sinh t * Real.cosh t * (I * p) - (Real.sinh t ^ 2 + Real.cosh t ^ 2) * (i + 1) : ℂ) by fun_prop)
  have m5 := n5.scal (show Continuous fun t : ℝ => (2 * Real.cosh t : ℂ) by fun_prop)
  rw [sph_add (m1.add n2) m3, sph_add m1 n2, sph_add m4 m5, sph_mul (fun t => (2 * Real.sinh t * Real.cosh t : ℂ)), sph_mul (fun _ => (j : ℂ)),
    sph_mul (fun t => (2 * Real.sinh t : ℂ)), sph_mul (fun t => (2 * Real.sinh t * Real.cosh t * (I * p) - (Real.sinh t ^ 2 + Real.cosh t ^ 2) * (i + 1) : ℂ)),
    sph_mul (fun t => (2 * Real.cosh t : ℂ)), tau0 k p _ hS1.symm, theta0 k p _ hS1.symm hk] at k2
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sinh_pos_iff.2 ht).ne'
  have hc : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos t).ne'
  have q5 : (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cosh_sq_sub_sinh_sq t
  have e2 : (j : ℂ) * mono k p (j - 1) (i + 2) t = j * (Real.cosh t * sph (wt k (zz (j + 1 + i) p) (ab (j - 1) (i + 2))) t) := by
    rcases j with _ | j
    · simp
    · rw [mono, show j + 1 - 1 + (i + 2) = j + 1 + 1 + i by simp; ring]
  have e3 : mono k p j (i + 1) t = Real.cosh t * sph (wt k (zz (j + 1 + i) p) (ab j (i + 1))) t := by rw [mono, ← hS1]
  have e4 : (j : ℂ) * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 * mono k p (j - 1) (i + 2) t = ((Real.tanh t : ℂ)⁻¹ - Real.tanh t) / 2 * (j * mono k p (j - 1) (i + 2) t) := by
    simp only [ofReal_inv]; ring
  rw [e4, e2, e3, mono, monoT]
  simp only [ofReal_inv]
  rw [show (Real.tanh t : ℂ) = Real.sinh t / Real.cosh t by rw [Real.tanh_eq_sinh_div_cosh]; push_cast; ring]
  generalize sph (wt k (zz (j + 1 + i) p + 1) (abT (j + 1) i (zz (j + 1 + i) p))) t = A at *
  generalize sph (wt k (zz (j + 1 + i) p) (ab (j - 1) (i + 2))) t = B at *
  generalize sph (wt k (zz (j + 1 + i) p) (ab (j + 1) i)) t = D at *
  generalize sph (wt k (zz (j + 1 + i) p) (ab j (i + 1))) t = F at *
  generalize (Real.sinh t : ℂ) = s at *
  generalize (Real.cosh t : ℂ) = c at *
  field_simp
  linear_combination k2 + j * B * q5

/-- The second equation, for `a^j b^(i+1)`. -/
theorem mono_second (p : ℝ) {j i : ℕ} (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ (j + (i + 1)) = 1) {t : ℝ} (ht : 0 < t) :
    monoT k p j (i + 1) t = (Real.tanh t - I * p - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (j + 1)) * mono k p j (i + 1) t -
      i * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 * mono k p (j + 2) (i - 1) t + k * (Real.sinh t)⁻¹ * mono k p (j + 1) i t := by
  have hS1 : j + (i + 1) = j + 1 + i := by ring
  have key : (fun t τ θ => (2 * Real.sinh t * Real.cosh t : ℂ) * wt k (zz (j + (i + 1)) p + 1) (abT j (i + 1) (zz (j + (i + 1)) p)) t τ θ + i * wt k (zz (j + (i + 1)) p) (ab (j + 2) (i - 1)) t τ θ +
      -2 * Real.sinh t * wt k (zz (j + (i + 1)) p + 1) (abTau (j + 1) i (zz (j + (i + 1)) p)) t τ θ) = fun t τ θ =>
      (-(2 * Real.sinh t * Real.cosh t * (I * p)) - (Real.sinh t ^ 2 + Real.cosh t ^ 2) * (j + 1) : ℂ) * wt k (zz (j + (i + 1)) p) (ab j (i + 1)) t τ θ +
        2 * Real.cosh t * wt k (zz (j + (i + 1)) p + 1) (abTh (j + 1) i (zz (j + (i + 1)) p)) t τ θ := by
    funext t τ θ
    rw [ab_second j i k (zz (j + (i + 1)) p) t τ θ (p := p) (by rw [zz])]; ring
  have k2 := congrArg (fun f => sph f t) key
  have n1 := wt2 k p (j + (i + 1)) rfl (nice_abs j (i + 1) (zz (j + (i + 1)) p)).1
  have n3 := wt2 k p (j + (i + 1)) hS1.symm (nice_abs (j + 1) i (zz (j + (i + 1)) p)).2.1
  have n4 := wt1 k p (j + (i + 1)) (j := j) (i := i + 1) rfl
  have n5 := wt2 k p (j + (i + 1)) hS1.symm (nice_abs (j + 1) i (zz (j + (i + 1)) p)).2.2
  have cs : Continuous fun t : ℝ => (Real.sinh t : ℂ) := continuous_ofReal.comp Real.continuous_sinh
  have cc : Continuous fun t : ℝ => (Real.cosh t : ℂ) := continuous_ofReal.comp Real.continuous_cosh
  have n2 : Nice (-1) fun t τ θ => (i : ℂ) * wt k (zz (j + (i + 1)) p) (ab (j + 2) (i - 1)) t τ θ := by
    rcases i with _ | i
    · simpa using nice_zero _
    · exact (wt1 k p (j + (i + 1 + 1)) (j := j + 2) (i := i) (by ring)).const_mul _
  have m1 := n1.scal (show Continuous fun t : ℝ => (2 * Real.sinh t * Real.cosh t : ℂ) by fun_prop)
  have m3 := n3.scal (show Continuous fun t : ℝ => (-2 * Real.sinh t : ℂ) by fun_prop)
  have m4 := n4.scal (show Continuous fun t : ℝ => (-(2 * Real.sinh t * Real.cosh t * (I * p)) - (Real.sinh t ^ 2 + Real.cosh t ^ 2) * (j + 1) : ℂ) by fun_prop)
  have m5 := n5.scal (show Continuous fun t : ℝ => (2 * Real.cosh t : ℂ) by fun_prop)
  rw [sph_add (m1.add n2) m3, sph_add m1 n2, sph_add m4 m5, sph_mul (fun t => (2 * Real.sinh t * Real.cosh t : ℂ)), sph_mul (fun _ => (i : ℂ)),
    sph_mul (fun t => (-2 * Real.sinh t : ℂ)), sph_mul (fun t => (-(2 * Real.sinh t * Real.cosh t * (I * p)) - (Real.sinh t ^ 2 + Real.cosh t ^ 2) * (j + 1) : ℂ)),
    sph_mul (fun t => (2 * Real.cosh t : ℂ)), tau0 k p _ hS1.symm, theta0 k p _ hS1.symm hk] at k2
  have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sinh_pos_iff.2 ht).ne'
  have hc : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos t).ne'
  have q5 : (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cosh_sq_sub_sinh_sq t
  have e2 : (i : ℂ) * mono k p (j + 2) (i - 1) t = i * (Real.cosh t * sph (wt k (zz (j + (i + 1)) p) (ab (j + 2) (i - 1))) t) := by
    rcases i with _ | i
    · simp
    · rw [mono, show j + 2 + (i + 1 - 1) = j + (i + 1 + 1) by simp; ring]
  have e3 : mono k p (j + 1) i t = Real.cosh t * sph (wt k (zz (j + (i + 1)) p) (ab (j + 1) i)) t := by rw [mono, ← hS1]
  have e4 : (i : ℂ) * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 * mono k p (j + 2) (i - 1) t = ((Real.tanh t : ℂ)⁻¹ - Real.tanh t) / 2 * (i * mono k p (j + 2) (i - 1) t) := by
    simp only [ofReal_inv]; ring
  rw [e4, e2, e3, mono, monoT]
  simp only [ofReal_inv]
  rw [show (Real.tanh t : ℂ) = Real.sinh t / Real.cosh t by rw [Real.tanh_eq_sinh_div_cosh]; push_cast; ring]
  generalize sph (wt k (zz (j + (i + 1)) p + 1) (abT j (i + 1) (zz (j + (i + 1)) p))) t = A at *
  generalize sph (wt k (zz (j + (i + 1)) p) (ab (j + 2) (i - 1))) t = B at *
  generalize sph (wt k (zz (j + (i + 1)) p) (ab j (i + 1))) t = D at *
  generalize sph (wt k (zz (j + (i + 1)) p) (ab (j + 1) i)) t = F at *
  generalize (Real.sinh t : ℂ) = s at *
  generalize (Real.cosh t : ℂ) = c at *
  field_simp
  linear_combination k2 + i * B * q5

/-- The coefficient of `U^n` in `(U + 1)^j (U - 1)^i`. -/
noncomputable def xe (j i n : ℕ) : ℤ := (((X + 1 : ℤ[X]) ^ j) * (X - 1) ^ i).coeff n

theorem xe_eq (j i n : ℕ) : (((X + 1 : ℂ[X]) ^ j) * (X - 1) ^ i).coeff n = (xe j i n : ℂ) := by
  have : ((X + 1 : ℂ[X]) ^ j) * (X - 1) ^ i = (((X + 1 : ℤ[X]) ^ j) * (X - 1) ^ i).map (Int.castRingHom ℂ) := by simp
  rw [this, coeff_map]; rfl

/-- `psi S 0` is a combination of the integrals of the monomials. -/
theorem psi_mono (S : ℕ) (k p t : ℝ) (n : ℕ) : psi S 0 k p t n = ∑ j ∈ Finset.range (S + 1), (S.choose j : ℂ) * xe j (S - j) n * mono k p j (S - j) t := by
  have key : (wt k (zz (S + 0) p) fun t τ θ => (kerS S 0 t τ θ).coeff n) = fun t τ θ =>
      ∑ j ∈ Finset.range (S + 1), ((S.choose j : ℂ) * xe j (S - j) n) * wt k (zz (S + 0) p) (ab j (S - j)) t τ θ := by
    funext t τ θ
    have h : kerS S 0 t τ θ = ∑ j ∈ Finset.range (S + 1), C ((S.choose j : ℂ) * ab j (S - j) t τ θ) * ((X + 1) ^ j * (X - 1) ^ (S - j)) := by
      rw [kerS, Alg.ker, pow_zero, mul_one, fA, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ab, map_mul, map_pow, map_natCast, mul_pow]; ring
    simp only [wt]
    rw [h, finsetSum_coeff, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, xe_eq]; ring
  rw [psi, phi, ip, key, sph, integral_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j + (S - j) = S + 0 := by have := Finset.mem_range.1 hj; omega
    rw [integral_const_mul, mono, hj', sph]; ring
  · intro j hj
    have hj' : j + (S - j) = S + 0 := by have := Finset.mem_range.1 hj; omega
    exact ((wt1 k p (S + 0) hj').const_mul _).integrable t

theorem mono_bound (k M : ℝ) (j i : ℕ) : ∃ K, 0 ≤ K ∧ ∀ p t, |t| ≤ M → ‖mono k p j i t‖ ≤ K := by
  obtain ⟨K, hK, h⟩ := (nice_ab j i).2 M
  refine ⟨Real.cosh M * (K * Real.exp M * ∫ x : ℝ × ℝ, (1 + x.1 ^ 2)⁻¹ ∂mu),
    mul_nonneg (Real.cosh_pos _).le (mul_nonneg (by positivity) (integral_nonneg fun x => by positivity)), fun p t ht => ?_⟩
  rw [mono, norm_mul, norm_real, Real.norm_of_nonneg (Real.cosh_pos t).le]
  refine mul_le_mul (Real.cosh_le_cosh.2 (ht.trans (le_abs_self M))) (norm_sph_le fun τ θ => ?_) (norm_nonneg _) (Real.cosh_pos _).le
  have hs := size_pos t τ θ
  rw [wt, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs, neg_re, zz_re',
    show -(I * k * θ) = ((-(k * θ) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
  calc _ ≤ K * size t τ θ ^ (((j : ℝ) + i) / 2) * size t τ θ ^ (-(((j + i : ℕ) : ℝ) / 2 + 1)) := by gcongr; exact h t τ θ ht
    _ = K * (size t τ θ)⁻¹ := by rw [mul_assoc, ← Real.rpow_add hs, ← Real.rpow_neg_one]; push_cast; ring_nf
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (size_inv_le ht τ θ) hK

end TwoReflections.Right.Sph
