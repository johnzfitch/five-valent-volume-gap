/-
"Two Reflections at Fixed Common Spin", the high end: the derivatives of the kernel, and of its integral (`CAP.md`, Section 1).
-/
import TwoReflections.RightKernel

namespace TwoReflections.Right.Sph

open Complex MeasureTheory Set Filter Topology Polynomial Alg

/-! ### Polynomials with nice coefficients -/

def NiceP (d : ℝ) (f : ℝ → ℝ → ℝ → ℂ[X]) : Prop := ∀ n, Nice d fun t τ θ => (f t τ θ).coeff n

theorem NiceP.add {d : ℝ} {f g : ℝ → ℝ → ℝ → ℂ[X]} (hf : NiceP d f) (hg : NiceP d g) : NiceP d fun t τ θ => f t τ θ + g t τ θ := fun n => by
  simpa only [coeff_add] using (hf n).add (hg n)

theorem NiceP.sub {d : ℝ} {f g : ℝ → ℝ → ℝ → ℂ[X]} (hf : NiceP d f) (hg : NiceP d g) : NiceP d fun t τ θ => f t τ θ - g t τ θ := fun n => by
  simpa only [coeff_sub] using (hf n).sub (hg n)

theorem NiceP.mul {d e : ℝ} {f g : ℝ → ℝ → ℝ → ℂ[X]} (hf : NiceP d f) (hg : NiceP e g) : NiceP (d + e) fun t τ θ => f t τ θ * g t τ θ := fun n => by
  simp only [coeff_mul]
  exact Nice.sum fun i _ => (hf i.1).mul (hg i.2)

theorem NiceP.C_mul {d e : ℝ} {u : ℝ → ℝ → ℝ → ℂ} {f : ℝ → ℝ → ℝ → ℂ[X]} (hu : Nice d u) (hf : NiceP e f) :
    NiceP (d + e) fun t τ θ => C (u t τ θ) * f t τ θ := fun n => by
  simp only [coeff_C_mul]
  exact hu.mul (hf n)

theorem niceP_const (q : ℂ[X]) : NiceP 0 fun _ _ _ => q := fun _ => nice_const _

theorem niceP_zero (d : ℝ) : NiceP d fun _ _ _ => 0 := fun _ => by simpa using nice_zero d

theorem NiceP.pow {d : ℝ} {f : ℝ → ℝ → ℝ → ℂ[X]} (hf : NiceP d f) (n : ℕ) : NiceP (n * d) fun t τ θ => f t τ θ ^ n := by
  induction n with
  | zero => simpa using niceP_const 1
  | succ n ih => have := ih.mul hf; simp only [← pow_succ] at this; convert this using 1; push_cast; ring

/-- `f'` is the derivative of `f` in each coefficient. -/
def PDer (f : ℝ → ℂ[X]) (f' : ℂ[X]) (x : ℝ) : Prop := ∀ n, HasDerivAt (fun x => (f x).coeff n) (f'.coeff n) x

theorem PDer.mul {f g : ℝ → ℂ[X]} {f' g' : ℂ[X]} {x : ℝ} (hf : PDer f f' x) (hg : PDer g g' x) : PDer (fun x => f x * g x) (f' * g x + f x * g') x := fun n => by
  simp only [coeff_mul, coeff_add, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hf i.1).mul (hg i.2)

theorem PDer.pow {f : ℝ → ℂ[X]} {f' : ℂ[X]} {x : ℝ} (hf : PDer f f' x) (n : ℕ) : PDer (fun x => f x ^ n) ((n : ℂ[X]) * f x ^ (n - 1) * f') x := by
  induction n with
  | zero => intro n; simpa using hasDerivAt_const x _
  | succ n ih =>
    have h := ih.mul hf
    simp only [← pow_succ] at h
    convert h using 1
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]; push_cast; ring

theorem pder_lin {u v : ℝ → ℂ} {u' v' : ℂ} {x : ℝ} (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) (p q : ℂ[X]) :
    PDer (fun x => C (u x) * p + C (v x) * q) (C u' * p + C v' * q) x := fun n => by
  simp only [coeff_add, coeff_C_mul]
  exact (hu.mul_const _).add (hv.mul_const _)

theorem pder_ker (al be : ℕ) {a b a' b' : ℝ → ℂ} {u v u' v' : ℂ} {x : ℝ} (h1 : HasDerivAt a u x) (h2 : HasDerivAt b v x) (h3 : HasDerivAt a' u' x)
    (h4 : HasDerivAt b' v' x) : PDer (fun x => ker al be (a x) (b x) (a' x) (b' x)) (der al be (a x) (b x) (a' x) (b' x) u v u' v') x := by
  have k1 : PDer (fun x => fA (a x) (b x)) (fA u v) x := pder_lin h1 h2 _ _
  have k2 : PDer (fun x => fB (a' x) (b' x)) (fB u' v') x := by
    have := pder_lin h4 h3.neg (X + 1) (X - 1)
    simpa only [fB, Pi.neg_apply, map_neg, neg_mul, ← sub_eq_add_neg] using this
  exact (k1.pow al).mul (k2.pow be)

/-! ### The kernel -/

noncomputable def kerS (al be : ℕ) (t τ θ : ℝ) : ℂ[X] := ker al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ)
noncomputable def numTS (al be : ℕ) (z : ℂ) (t τ θ : ℝ) : ℂ[X] := numT al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) z
noncomputable def numThS (al be : ℕ) (z : ℂ) (t τ θ : ℝ) : ℂ[X] :=
  numTh al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) z (cexp t) (cexp (-t))
noncomputable def numTauS (al be : ℕ) (z : ℂ) (t τ θ : ℝ) : ℂ[X] :=
  numTau al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) z (cexp t) (cexp (-t))

/-- `exp (-ikθ) f N^(-w)`. -/
noncomputable def wt (k : ℝ) (w : ℂ) (f : ℝ → ℝ → ℝ → ℂ) (t τ θ : ℝ) : ℂ := cexp (-(I * k * θ)) * (f t τ θ * (size t τ θ : ℂ) ^ (-w))

theorem Nice.wt {d : ℝ} {f : ℝ → ℝ → ℝ → ℂ} (hf : Nice d f) (k : ℝ) (w : ℂ) : Nice (d - w.re) (wt k w f) := by
  have h1 : Nice 0 fun _ _ θ : ℝ => cexp (-(I * k * θ)) := by
    refine ⟨by fun_prop, fun M => ⟨1, zero_le_one, fun t τ θ _ => ?_⟩⟩
    change ‖cexp (-(I * k * θ))‖ ≤ _
    rw [show -(I * k * θ) = ((-(k * θ) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]; simp
  have h2 := h1.mul (hf.mul (nice_pow (-w)))
  rw [neg_re, zero_add, ← sub_eq_add_neg] at h2
  exact h2

section Derivatives

variable (t τ θ : ℝ)

theorem size_t : HasDerivAt (fun t => (size t τ θ : ℂ)) (2 * (va 1 t τ θ * va (-1) t τ θ - vb 1 t τ θ * vb (-1) t τ θ)) t := by
  simp only [size_eq]
  refine ((((va_t 1 t τ θ).mul (va_t (-1) t τ θ)).add ((vb_t 1 t τ θ).mul (vb_t (-1) t τ θ))).const_mul 2).congr_deriv ?_
  ring

theorem size_tau : HasDerivAt (fun τ => (size t τ θ : ℂ)) ((cexp t + cexp (-t)) * (va 1 t τ θ * vb (-1) t τ θ + va (-1) t τ θ * vb 1 t τ θ)) τ := by
  simp only [size_eq]
  refine ((((va_tau 1 t τ θ).mul (va_tau (-1) t τ θ)).add ((vb_tau 1 t τ θ).mul (vb_tau (-1) t τ θ))).const_mul 2).congr_deriv ?_
  ring

theorem size_theta : HasDerivAt (fun θ => (size t τ θ : ℂ)) (I * ((cexp t - cexp (-t)) * (vb 1 t τ θ * va (-1) t τ θ - va 1 t τ θ * vb (-1) t τ θ))) θ := by
  simp only [size_eq]
  refine ((((va_theta 1 t τ θ).mul (va_theta (-1) t τ θ)).add ((vb_theta 1 t τ θ).mul (vb_theta (-1) t τ θ))).const_mul 2).congr_deriv ?_
  push_cast; ring

theorem cpow_der {f : ℝ → ℝ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt (fun x => (f x : ℂ)) f' x) (h0 : 0 < f x) (z : ℂ) :
    HasDerivAt (fun x => (f x : ℂ) ^ (-z)) (-z * f' * (f x : ℂ) ^ (-(z + 1))) x := by
  have h := HasDerivAt.comp x ((hasDerivAt_id (f x : ℂ)).cpow_const (c := -z) (Or.inl (by simpa using h0))) hf
  refine h.congr_deriv ?_
  simp only [id_eq, neg_add']; ring

theorem size_split (z : ℂ) : (size t τ θ : ℂ) ^ (-z) = 2 * (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * (size t τ θ : ℂ) ^ (-(z + 1)) := by
  have h : (size t τ θ : ℂ) ≠ 0 := ofReal_ne_zero.2 (size_pos t τ θ).ne'
  rw [← size_eq, show -z = 1 + -(z + 1) by ring, cpow_add _ _ h, cpow_one]

variable (al be : ℕ) (k : ℝ) (z : ℂ) (n : ℕ)

theorem ker_t : HasDerivAt (fun t => wt k z (fun t τ θ => (kerS al be t τ θ).coeff n) t τ θ) (wt k (z + 1) (fun t τ θ => (numTS al be z t τ θ).coeff n) t τ θ) t := by
  have h := pder_ker al be (va_t 1 t τ θ) (vb_t 1 t τ θ) (va_t (-1) t τ θ) (vb_t (-1) t τ θ) n
  refine ((h.mul (cpow_der (size_t t τ θ) (size_pos t τ θ) z)).const_mul (cexp (-(I * k * θ)))).congr_deriv ?_
  simp only [wt]
  rw [size_split t τ θ z, numTS, numT, coeff_sub, coeff_C_mul, coeff_C_mul]
  have e : der al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) (va 1 t τ θ / 2) (-vb 1 t τ θ / 2) (va (-1) t τ θ / 2) (-vb (-1) t τ θ / 2) =
      C (1 / 2) * der al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) (va 1 t τ θ) (-vb 1 t τ θ) (va (-1) t τ θ) (-vb (-1) t τ θ) := by
    simp only [der, fA, fB, div_eq_inv_mul, map_mul, mul_one]; ring
  rw [e, coeff_C_mul]; ring

theorem ker_tau : HasDerivAt (fun τ => wt k z (fun t τ θ => (kerS al be t τ θ).coeff n) t τ θ) (wt k (z + 1) (fun t τ θ => (numTauS al be z t τ θ).coeff n) t τ θ) τ := by
  have h := pder_ker al be (va_tau 1 t τ θ) (vb_tau 1 t τ θ) (va_tau (-1) t τ θ) (vb_tau (-1) t τ θ) n
  refine ((h.mul (cpow_der (size_tau t τ θ) (size_pos t τ θ) z)).const_mul (cexp (-(I * k * θ)))).congr_deriv ?_
  simp only [wt]
  rw [size_split t τ θ z, numTauS, numTau, coeff_sub, coeff_C_mul, coeff_C_mul]
  have e : ∀ u v u' v' : ℂ, der al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) (u / 2) (v / 2) (u' / 2) (v' / 2) =
      C (1 / 2) * der al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) u v u' v' := fun u v u' v' => by
    simp only [der, fA, fB, div_eq_inv_mul, map_mul, mul_one]; ring
  rw [e, coeff_C_mul]; ring

theorem ker_theta : HasDerivAt (fun θ => wt k z (fun t τ θ => (kerS al be t τ θ).coeff n) t τ θ)
    (I * (wt k (z + 1) (fun t τ θ => (numThS al be z t τ θ).coeff n) t τ θ - k * wt k z (fun t τ θ => (kerS al be t τ θ).coeff n) t τ θ)) θ := by
  have h := pder_ker al be (va_theta 1 t τ θ) (vb_theta 1 t τ θ) (va_theta (-1) t τ θ) (vb_theta (-1) t τ θ) n
  have h0 : HasDerivAt (fun θ : ℝ => cexp (-(I * k * θ))) (cexp (-(I * k * θ)) * (-(I * k))) θ :=
    (((hasDerivAt_id θ).ofReal_comp.const_mul (I * k)).neg.cexp).congr_deriv (by simp)
  refine (h0.mul (h.mul (cpow_der (size_theta t τ θ) (size_pos t τ θ) z))).congr_deriv ?_
  simp only [wt, kerS, Pi.mul_apply]
  rw [size_split t τ θ z, numThS, numTh, coeff_sub, coeff_C_mul, coeff_C_mul]
  have e : ∀ u v u' v' : ℂ, der al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) ((1 : ℝ) * I * (u / 2)) ((1 : ℝ) * I * (v / 2)) ((-1 : ℝ) * I * (u' / 2))
      ((-1 : ℝ) * I * (v' / 2)) = C (I / 2) * der al be (va 1 t τ θ) (vb 1 t τ θ) (va (-1) t τ θ) (vb (-1) t τ θ) u v (-u') (-v') := fun u v u' v' => by
    simp only [der, fA, fB, div_eq_inv_mul, map_mul, map_neg, map_one, ofReal_one, ofReal_neg, one_mul]; ring
  rw [e, coeff_C_mul]; ring

end Derivatives

end TwoReflections.Right.Sph
