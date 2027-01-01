/-
"Two Reflections at Fixed Common Spin", the high end: the equation (D) and the raising operator for the integral `phi` (`CAP.md`, Sections 1 and 2).
-/
import TwoReflections.RightAlgAll
import TwoReflections.RightEqs

namespace TwoReflections.Right.Sph

open Complex MeasureTheory Set Filter Topology Polynomial Alg

variable {al be : ℕ} {k : ℝ} {z : ℂ}

theorem half_cosh (t : ℝ) : cexp t + cexp (-t) = 2 * Real.cosh t ∧ cexp t - cexp (-t) = 2 * Real.sinh t := by
  rw [ofReal_cosh, ofReal_sinh, Complex.cosh, Complex.sinh]; constructor <;> ring

/-- The equation of the cap problem for `phi`, in terms of sequences, multiplied by `4 sinh t cosh t`. -/
theorem phi_cap (hz : z.re = (al + be) / 2 + 1) (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ (al + be) = 1) (t : ℝ) (n : ℕ) :
    (4 * Real.sinh t * Real.cosh t : ℂ) * sR (al + be) (phiT al be k z t) n + 4 * Real.sinh t ^ 2 * sR (al + be) (phi al be k z t) n +
      4 * Real.cosh t * k * sP (al + be) (phi al be k z t) n - 2 * sP (al + be) (sZ (al + be) (phi al be k z t)) n =
      2 * Real.sinh t * Real.cosh t * ((al - be) * (2 + al + be - 2 * z)) * phi al be k z t n := by
  have k0 := nice1 hz
  have kT := nice2 hz (niceP_numTS al be z)
  have kTh := nice2 hz (niceP_numThS al be z)
  have kTau := nice2 hz (niceP_numTauS al be z)
  have h1 : Nice 1 fun t τ θ => va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ :=
    let ⟨a1, a2, _, _⟩ := nice_aa 1 (-1) (.inl rfl) (.inr rfl); a1.add a2
  have up : ∀ {f : ℝ → ℝ → ℝ → ℂ[X]}, NiceP (z.re - 1) f →
      NiceP ((z + 1).re - 1) fun t τ θ => C (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * f t τ θ := fun h => by
    have := NiceP.C_mul h1 h; rwa [show 1 + (z.re - 1) = (z + 1).re - 1 by simp] at this
  have sc : ∀ {u : ℝ → ℂ} {f : ℝ → ℝ → ℝ → ℂ[X]}, Continuous u → NiceP ((z + 1).re - 1) f → NiceP ((z + 1).re - 1) fun t τ θ => C (u t) * f t τ θ :=
    fun hu h => by simpa using NiceP.C_mul (nice_scal hu) h
  let u1 : ℝ → ℂ := fun t => (cexp t - cexp (-t)) * (cexp t + cexp (-t))
  let u2 : ℝ → ℂ := fun t => 2 * (cexp t - cexp (-t)) ^ 2
  let u3 : ℝ → ℂ := fun t => 2 * (cexp t + cexp (-t))
  let u4 : ℝ → ℂ := fun t => (cexp t + cexp (-t)) ^ 2 - (cexp t - cexp (-t)) ^ 2
  let u5 : ℝ → ℂ := fun t => 2 * (cexp t - cexp (-t))
  let u6 : ℝ → ℂ := fun t => ((al : ℂ) - be) * (2 + al + be - 2 * z) * u1 t
  have c1 : Continuous u1 := by fun_prop
  have c2 : Continuous u2 := by fun_prop
  have c3 : Continuous u3 := by fun_prop
  have c4 : Continuous u4 := by fun_prop
  have c5 : Continuous u5 := by fun_prop
  have key : (fun t τ θ => C (u1 t) * opR (al + be) (numTS al be z t τ θ) +
      C (u2 t) * (C (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * opR (al + be) (kerS al be t τ θ)) +
      C (u3 t) * opP (al + be) (numThS al be z t τ θ) -
      C (u4 t) * (C (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * opP (al + be) (opZ (al + be) (kerS al be t τ θ))) +
      C (u5 t) * opZ (al + be) (numTauS al be z t τ θ)) =
      fun t τ θ => C (u6 t) * (C (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * kerS al be t τ θ) := by
    funext t τ θ
    have := cap_identity al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) z (cexp t) (cexp (-t))
    simp only [← mul_assoc, ← C_mul]
    refine this.trans ?_
    simp only [u6, u1, kerS]
    congr 2; ring
  have key2 := congrFun (congrArg (fun f => ip k (z + 1) f t) key) n
  have t1 := sc c1 (kT.R (al + be))
  have t2 := sc c2 (up (k0.R (al + be)))
  have t3 := sc c3 (kTh.P (al + be))
  have t4 := sc c4 (up ((k0.Z (al + be)).P (al + be)))
  have t5 := sc c5 (kTau.Z (al + be))
  rw [ip_add (((t1.add t2).add t3).sub t4) t5, ip_sub ((t1.add t2).add t3) t4, ip_add (t1.add t2) t3, ip_add t1 t2, ip_C, ip_C, ip_C, ip_C, ip_C, ip_C, ip_size, ip_size, ip_size,
    ip_R _ kT, ip_R _ k0, ip_P _ kTh, ip_P _ (k0.Z _), ip_Z, ip_Z, ip_tau hz, ip_theta hz hk] at key2
  obtain ⟨q1, q2⟩ := half_cosh t
  simp only [u1, u2, u3, u4, u5, u6, q1, q2, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at key2
  have q3 : sP (al + be) ((k : ℂ) • phi al be k z t) n = k * sP (al + be) (phi al be k z t) n := by
    rcases n with _ | n <;> simp only [sP, sh, sV, sU, Pi.smul_apply, smul_eq_mul] <;> ring
  have q4 : sZ (al + be) 0 n = 0 := by simp [sZ]
  have q5 : (Real.cosh t : ℂ) ^ 2 - (Real.sinh t : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cosh_sq_sub_sinh_sq t
  rw [q3, q4] at key2
  have e1 : ip k z (kerS al be) t = phi al be k z t := rfl
  have e2 : ip k (z + 1) (numTS al be z) t = phiT al be k z t := rfl
  rw [e1, e2] at key2
  linear_combination key2 + 2 * sP (al + be) (sZ (al + be) (phi al be k z t)) n * q5

/-- The raising operator, multiplied by `4 sinh t cosh t`. -/
theorem phi_raise (hz : z.re = (al + be) / 2 + 1) (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ (al + be) = 1) (t : ℝ) (n : ℕ) :
    (4 * Real.sinh t * Real.cosh t : ℂ) * (sh (sh (phiT al be k z t)) n - phiT al be k z t n) +
      (4 * Real.cosh t * k * (sh (sh (phi al be k z t)) n + phi al be k z t n) -
        2 * Real.cosh t ^ 2 * (sh (sh (sZ (al + be) (phi al be k z t))) n + sZ (al + be) (phi al be k z t) n)) -
      4 * Real.sinh t ^ 2 * sh (sP (al + be) (phi al be k z t)) n =
      2 * z * (4 * Real.sinh t * Real.cosh t) * phi (al + 1) (be + 1) k (z + 1) t n := by
  have k0 := nice1 hz
  have kT := nice2 hz (niceP_numTS al be z)
  have kTh := nice2 hz (niceP_numThS al be z)
  have kTau := nice2 hz (niceP_numTauS al be z)
  have h1 : Nice 1 fun t τ θ => va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ :=
    let ⟨a1, a2, _, _⟩ := nice_aa 1 (-1) (.inl rfl) (.inr rfl); a1.add a2
  have up : ∀ {f : ℝ → ℝ → ℝ → ℂ[X]}, NiceP (z.re - 1) f →
      NiceP ((z + 1).re - 1) fun t τ θ => C (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * f t τ θ := fun h => by
    have := NiceP.C_mul h1 h; rwa [show 1 + (z.re - 1) = (z + 1).re - 1 by simp] at this
  have sc : ∀ {u : ℝ → ℂ} {f : ℝ → ℝ → ℝ → ℂ[X]}, Continuous u → NiceP ((z + 1).re - 1) f → NiceP ((z + 1).re - 1) fun t τ θ => C (u t) * f t τ θ :=
    fun hu h => by simpa using NiceP.C_mul (nice_scal hu) h
  let u1 : ℝ → ℂ := fun t => (cexp t - cexp (-t)) * (cexp t + cexp (-t))
  let u2 : ℝ → ℂ := fun t => 2 * (cexp t + cexp (-t))
  let u3 : ℝ → ℂ := fun t => (cexp t + cexp (-t)) ^ 2
  let u4 : ℝ → ℂ := fun t => 2 * (2 * (cexp t - cexp (-t)))
  let u5 : ℝ → ℂ := fun t => 2 * (cexp t - cexp (-t)) ^ 2
  let u6 : ℝ → ℂ := fun t => 2 * z * u1 t
  have c1 : Continuous u1 := by fun_prop
  have c2 : Continuous u2 := by fun_prop
  have c3 : Continuous u3 := by fun_prop
  have c4 : Continuous u4 := by fun_prop
  have c5 : Continuous u5 := by fun_prop
  let g1 : ℝ → ℝ → ℝ → ℂ[X] := fun t τ θ => C (u1 t) * numTS al be z t τ θ
  let g2 : ℝ → ℝ → ℝ → ℂ[X] := fun t τ θ => C (u2 t) * numThS al be z t τ θ -
    C (u3 t) * (C (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * opZ (al + be) (kerS al be t τ θ))
  let g3 : ℝ → ℝ → ℝ → ℂ[X] := fun t τ θ => C (u4 t) * numTauS al be z t τ θ +
    C (u5 t) * (C (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * opP (al + be) (kerS al be t τ θ))
  have n1 : NiceP ((z + 1).re - 1) g1 := sc c1 kT
  have n2a := sc c2 kTh
  have n2b := sc c3 (up (k0.Z (al + be)))
  have n2 : NiceP ((z + 1).re - 1) g2 := n2a.sub n2b
  have n3a := sc c4 kTau
  have n3b := sc c5 (up (k0.P (al + be)))
  have n3 : NiceP ((z + 1).re - 1) g3 := n3a.add n3b
  have key : (fun t τ θ => X * (X * g1 t τ θ) - g1 t τ θ + (X * (X * g2 t τ θ) + g2 t τ θ) - X * g3 t τ θ) =
      fun t τ θ => C (u6 t) * kerS (al + 1) (be + 1) t τ θ := by
    funext t τ θ
    have := raise_identity al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) z (cexp t) (cexp (-t))
    refine Eq.trans ?_ this
    simp only [g1, g2, g3, u1, u2, u3, u4, u5, numTS, numThS, numTauS, kerS, map_mul, map_ofNat]
    ring
  have key2 := congrFun (congrArg (fun f => ip k (z + 1) f t) key) n
  have x1 := n1.X_mul.X_mul
  have x2 := n2.X_mul.X_mul
  rw [ip_sub ((x1.sub n1).add (x2.add n2)) n3.X_mul, ip_add (x1.sub n1) (x2.add n2), ip_sub x1 n1, ip_add x2 n2, ip_X, ip_X, ip_X, ip_X, ip_X] at key2
  have v1 : ip k (z + 1) g1 t = u1 t • phiT al be k z t := ip_C _
  have v2 : ip k (z + 1) g2 t = u2 t • (k : ℂ) • phi al be k z t - u3 t • (1 / 2 : ℂ) • sZ (al + be) (phi al be k z t) := by
    rw [ip_sub n2a n2b, ip_C, ip_C, ip_size, ip_Z, ip_theta hz hk]; rfl
  have v3 : ip k (z + 1) g3 t = u5 t • (1 / 2 : ℂ) • sP (al + be) (phi al be k z t) := by
    rw [ip_add n3a n3b, ip_C, ip_C, ip_size, ip_P _ k0, ip_tau hz, smul_zero, zero_add]; rfl
  have v4 : ip k (z + 1) (fun t τ θ => C (u6 t) * kerS (al + 1) (be + 1) t τ θ) t = u6 t • phi (al + 1) (be + 1) k (z + 1) t := ip_C _
  rw [v1, v2, v3, v4] at key2
  obtain ⟨q1, q2⟩ := half_cosh t
  simp only [u1, u2, u3, u5, u6, q1, q2] at key2
  refine Eq.trans ?_ (key2.trans ?_)
  · rcases n with _ | _ | n <;> simp only [sh, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  · simp only [Pi.smul_apply, smul_eq_mul]; ring

end TwoReflections.Right.Sph
