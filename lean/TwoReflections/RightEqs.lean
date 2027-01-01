/-
"Two Reflections at Fixed Common Spin", the high end: the integral `phi` satisfies the equation (D) of `CAP.md`, and raising maps `phi al be` to
`2z · phi (al + 1) (be + 1)`.
-/
import TwoReflections.RightField

namespace TwoReflections.Right.Sph

open Complex MeasureTheory Set Filter Topology Polynomial Alg

noncomputable def phi (al be : ℕ) (k : ℝ) (z : ℂ) (t : ℝ) (n : ℕ) : ℂ := ip k z (kerS al be) t n

/-- The derivative of `phi` in `t`. -/
noncomputable def phiT (al be : ℕ) (k : ℝ) (z : ℂ) (t : ℝ) (n : ℕ) : ℂ := ip k (z + 1) (numTS al be z) t n

theorem niceP_fA : NiceP (1 / 2) fun t τ θ => fA (va 1 t τ θ) (vb 1 t τ θ) := by
  have h1 := NiceP.C_mul (nice_va 1 (.inl rfl)) (niceP_const (X + 1))
  have h2 := NiceP.C_mul (nice_vb 1 (.inl rfl)) (niceP_const (X - 1))
  rw [add_zero] at h1 h2
  exact h1.add h2

theorem niceP_fB : NiceP (1 / 2) fun t τ θ => fB (va (-1) t τ θ) (vb (-1) t τ θ) := by
  have h1 := NiceP.C_mul (nice_va (-1) (.inr rfl)) (niceP_const (X - 1))
  have h2 := NiceP.C_mul (nice_vb (-1) (.inr rfl)) (niceP_const (X + 1))
  rw [add_zero] at h1 h2
  exact h2.sub h1

theorem niceP_kerS (al be : ℕ) : NiceP ((al + be) / 2) (kerS al be) := by
  have := (niceP_fA.pow al).mul (niceP_fB.pow be)
  rw [show (al : ℝ) * (1 / 2) + be * (1 / 2) = (al + be) / 2 by ring] at this
  exact this

theorem NiceP.lin {d : ℝ} {u v : ℝ → ℝ → ℝ → ℂ} (hu : Nice d u) (hv : Nice d v) (p q : ℂ[X]) :
    NiceP d fun t τ θ => C (u t τ θ) * p + C (v t τ θ) * q := by
  have h1 := NiceP.C_mul hu (niceP_const p)
  have h2 := NiceP.C_mul hv (niceP_const q)
  rw [add_zero] at h1 h2
  exact h1.add h2

theorem niceP_der (al be : ℕ) {u v u' v' : ℝ → ℝ → ℝ → ℂ} (h1 : Nice (1 / 2) u) (h2 : Nice (1 / 2) v) (h3 : Nice (1 / 2) u') (h4 : Nice (1 / 2) v') :
    NiceP ((al + be) / 2) fun t τ θ => der al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) (u t τ θ) (v t τ θ) (u' t τ θ) (v' t τ θ) := by
  have kA : NiceP (1 / 2) fun t τ θ => fA (u t τ θ) (v t τ θ) := NiceP.lin h1 h2 _ _
  have kB : NiceP (1 / 2) fun t τ θ => fB (u' t τ θ) (v' t τ θ) := by
    have := NiceP.lin h4 h3.neg (X + 1) (X - 1)
    simpa only [fB, map_neg, neg_mul, ← sub_eq_add_neg] using this
  refine NiceP.add ?_ ?_
  · rcases al with _ | al
    · simpa using niceP_zero _
    · simp only [Nat.add_sub_cancel]
      have := (((niceP_const ((al + 1 : ℕ) : ℂ[X])).mul (niceP_fA.pow al)).mul kA).mul (niceP_fB.pow be)
      convert this using 1
      push_cast; ring
  · rcases be with _ | be
    · simpa using niceP_zero _
    · simp only [Nat.add_sub_cancel]
      have := (niceP_fA.pow al).mul (((niceP_const ((be + 1 : ℕ) : ℂ[X])).mul (niceP_fB.pow be)).mul kB)
      convert this using 1
      push_cast; ring

theorem nice_aa (x y : ℝ) (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) : Nice 1 (fun t τ θ => va x t τ θ * va y t τ θ) ∧ Nice 1 (fun t τ θ => vb x t τ θ * vb y t τ θ) ∧
    Nice 1 (fun t τ θ => va x t τ θ * vb y t τ θ) ∧ Nice 1 (fun t τ θ => vb x t τ θ * va y t τ θ) := by
  have e : (1 / 2 + 1 / 2 : ℝ) = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← e]
  · exact (nice_va x hx).mul (nice_va y hy)
  · exact (nice_vb x hx).mul (nice_vb y hy)
  · exact (nice_va x hx).mul (nice_vb y hy)
  · exact (nice_vb x hx).mul (nice_va y hy)

theorem niceP_num (al be : ℕ) {u v u' v' q r : ℝ → ℝ → ℝ → ℂ} (h1 : Nice (1 / 2) u) (h2 : Nice (1 / 2) v) (h3 : Nice (1 / 2) u') (h4 : Nice (1 / 2) v')
    (hq : Nice 1 q) (hr : Nice 1 r) : NiceP ((al + be) / 2 + 1) fun t τ θ => C (q t τ θ) * der al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ)
      (u t τ θ) (v t τ θ) (u' t τ θ) (v' t τ θ) - C (r t τ θ) * kerS al be t τ θ := by
  rw [add_comm]
  exact (NiceP.C_mul hq (niceP_der al be h1 h2 h3 h4)).sub (NiceP.C_mul hr (niceP_kerS al be))

theorem ce : Continuous fun t : ℝ => cexp t := by fun_prop
theorem ce' : Continuous fun t : ℝ => cexp (-t) := by fun_prop

theorem niceP_numTS (al be : ℕ) (z : ℂ) : NiceP ((al + be) / 2 + 1) (numTS al be z) := by
  obtain ⟨a1, a2, -, -⟩ := nice_aa 1 (-1) (.inl rfl) (.inr rfl)
  exact niceP_num al be (nice_va 1 (.inl rfl)) (nice_vb 1 (.inl rfl)).neg (nice_va (-1) (.inr rfl)) (nice_vb (-1) (.inr rfl)).neg (a1.add a2)
    ((a1.sub a2).const_mul (2 * z))

theorem niceP_numThS (al be : ℕ) (z : ℂ) : NiceP ((al + be) / 2 + 1) (numThS al be z) := by
  obtain ⟨a1, a2, a3, a4⟩ := nice_aa 1 (-1) (.inl rfl) (.inr rfl)
  exact niceP_num al be ((nice_vb 1 (.inl rfl)).scal ce) ((nice_va 1 (.inl rfl)).scal ce') ((nice_vb (-1) (.inr rfl)).scal ce).neg
    ((nice_va (-1) (.inr rfl)).scal ce').neg (a1.add a2) ((a4.sub a3).scal (continuous_const.mul (ce.sub ce')))

theorem niceP_numTauS (al be : ℕ) (z : ℂ) : NiceP ((al + be) / 2 + 1) (numTauS al be z) := by
  obtain ⟨a1, a2, a3, a4⟩ := nice_aa 1 (-1) (.inl rfl) (.inr rfl)
  obtain ⟨-, -, b3, -⟩ := nice_aa (-1) 1 (.inr rfl) (.inl rfl)
  exact niceP_num al be ((nice_vb 1 (.inl rfl)).scal ce) ((nice_va 1 (.inl rfl)).scal ce') ((nice_vb (-1) (.inr rfl)).scal ce)
    ((nice_va (-1) (.inr rfl)).scal ce') (a1.add a2) ((a3.add b3).scal (continuous_const.mul (ce.add ce')))

theorem ip_size {k : ℝ} {z : ℂ} {f : ℝ → ℝ → ℝ → ℂ[X]} {t : ℝ} :
    ip k (z + 1) (fun t τ θ => C (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * f t τ θ) t = (1 / 2 : ℂ) • ip k z f t := by
  funext n
  rw [Pi.smul_apply, smul_eq_mul, ip, ip, ← sph_mul (fun _ => 1 / 2)]
  congr 1; funext t τ θ
  simp only [wt, coeff_C_mul]; rw [size_split t τ θ z]; ring

section

variable {al be : ℕ} {k : ℝ} {z : ℂ} (hz : z.re = (al + be) / 2 + 1)
include hz

theorem nice1 : NiceP (z.re - 1) (kerS al be) := by rw [hz, add_sub_cancel_right]; exact niceP_kerS al be
theorem nice2 {f : ℝ → ℝ → ℝ → ℂ[X]} (h : NiceP ((al + be) / 2 + 1) f) : NiceP ((z + 1).re - 1) f := by
  rw [add_re, one_re, hz, add_sub_cancel_right]; exact h

theorem hasDerivAt_phi (n : ℕ) (t : ℝ) : HasDerivAt (fun t => phi al be k z t n) (phiT al be k z t n) t :=
  hasDerivAt_sph (nice_wt (nice1 hz) n) (nice_wt (nice2 hz (niceP_numTS al be z)) n) (fun t τ θ => ker_t t τ θ al be k z n) t

theorem ip_tau (t : ℝ) : ip k (z + 1) (numTauS al be z) t = 0 := by
  funext n
  exact sph_tau (nice_wt (nice1 hz) n) (nice_wt (nice2 hz (niceP_numTauS al be z)) n) fun τ θ => ker_tau t τ θ al be k z n

theorem ip_theta (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ (al + be) = 1) (t : ℝ) :
    ip k (z + 1) (numThS al be z) t = (k : ℂ) • phi al be k z t := by
  funext n
  have h1 := nice_wt (k := k) (nice2 hz (niceP_numThS al be z)) n
  have h2 := nice_wt (k := k) (nice1 hz) n
  have h := sph_theta ((h1.sub (h2.const_mul k)).const_mul I) (t := t) (fun τ θ => ker_theta t τ θ al be k z n) fun τ => by
    simp only [wt]
    have e1 : kerS al be t τ (2 * Real.pi) = C ((-1) ^ (al + be)) * kerS al be t τ 0 := by
      simp only [kerS, Alg.ker, va_per 1 t τ (.inl rfl), vb_per 1 t τ (.inl rfl), va_per (-1) t τ (.inr rfl), vb_per (-1) t τ (.inr rfl)]
      have q1 : ∀ a b : ℂ, fA (-a) (-b) = -1 * fA a b := fun a b => by simp only [fA, map_neg]; ring
      have q2 : ∀ a b : ℂ, fB (-a) (-b) = -1 * fB a b := fun a b => by simp only [fB, map_neg]; ring
      rw [q1, q2, mul_pow, mul_pow, map_pow, map_neg, map_one]; ring
    have e2 : size t τ (2 * Real.pi) = size t τ 0 := by simp [size]
    rw [e1, e2, coeff_C_mul]
    calc _ = cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ (al + be) * ((kerS al be t τ 0).coeff n * (size t τ 0 : ℂ) ^ (-z)) := by ring
      _ = _ := by rw [hk]; simp
  have h3 : (fun t τ θ => wt k (z + 1) (fun t τ θ => (numThS al be z t τ θ).coeff n) t τ θ - k * wt k z (fun t τ θ => (kerS al be t τ θ).coeff n) t τ θ) =
      fun t τ θ => wt k (z + 1) (fun t τ θ => (numThS al be z t τ θ).coeff n) t τ θ + (-k) * wt k z (fun t τ θ => (kerS al be t τ θ).coeff n) t τ θ := by
    funext t τ θ; ring
  rw [sph_mul (fun _ => I), h3, sph_add h1 (h2.const_mul (-k)), sph_mul (fun _ => -(k : ℂ))] at h
  have h4 := (mul_eq_zero.1 h).resolve_left I_ne_zero
  rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h4
  exact h4

end

end TwoReflections.Right.Sph
