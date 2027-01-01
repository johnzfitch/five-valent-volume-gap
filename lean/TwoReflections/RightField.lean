/-
"Two Reflections at Fixed Common Spin", the high end: the explicit solution and its first-order equations (`CAP.md`, Sections 1 and 2).

`phi al be k z t n` is the integral of the coefficient `n`; `cosh t · phi` is the solution. Sequences `ℕ → ℂ` stand for polynomials.
-/
import TwoReflections.RightDeriv

namespace TwoReflections.Right.Sph

open Complex MeasureTheory Set Filter Topology Polynomial Alg

/-! ### The operators on sequences -/

/-- Multiplication by `U`. -/
def sh (u : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | n + 1 => u n

noncomputable def sV (S : ℕ) (u : ℕ → ℂ) (n : ℕ) : ℂ := (S - n) * u n
noncomputable def sU (u : ℕ → ℂ) (n : ℕ) : ℂ := u (n + 1) * (n + 1)
noncomputable def sR (S : ℕ) (u : ℕ → ℂ) (n : ℕ) : ℂ := sh (sV S u) n + sU u n
noncomputable def sP (S : ℕ) (u : ℕ → ℂ) (n : ℕ) : ℂ := sh (sV S u) n - sU u n
noncomputable def sZ (S : ℕ) (u : ℕ → ℂ) (n : ℕ) : ℂ := (2 * n - S) * u n

theorem coeff_sh (f : ℂ[X]) : (X * f).coeff = sh f.coeff := by
  funext n; cases n <;> simp [sh, coeff_X_mul]

theorem coeff_sV (S : ℕ) (f : ℂ[X]) : (dV S f).coeff = sV S f.coeff := by
  funext n
  rcases n with _ | n
  · simp [dV, sV, mul_coeff_zero]
  · simp only [dV, sV, coeff_sub, coeff_natCast_mul, coeff_X_mul, coeff_derivative]; push_cast; ring

theorem coeff_sU (f : ℂ[X]) : (derivative f).coeff = sU f.coeff := by
  funext n; simp [sU, coeff_derivative]

theorem coeff_sR (S : ℕ) (f : ℂ[X]) : (opR S f).coeff = sR S f.coeff := by
  funext n; simp only [opR, coeff_add, sR, coeff_sh, coeff_sV, coeff_sU]
theorem coeff_sP (S : ℕ) (f : ℂ[X]) : (opP S f).coeff = sP S f.coeff := by
  funext n; simp only [opP, coeff_sub, sP, coeff_sh, coeff_sV, coeff_sU]
theorem coeff_sZ (S : ℕ) (f : ℂ[X]) : (opZ S f).coeff = sZ S f.coeff := by
  funext n
  rcases n with _ | n
  · simp [opZ, coeff_sV, sZ, sV, mul_coeff_zero]
  · simp only [opZ, coeff_sub, coeff_sV, sZ, sV, coeff_X_mul, coeff_derivative]; push_cast; ring

/-! ### The integral of a sequence -/

/-- The integral of `exp (-ikθ) f N^(-w)`, coefficient by coefficient. -/
noncomputable def ip (k : ℝ) (w : ℂ) (f : ℝ → ℝ → ℝ → ℂ[X]) (t : ℝ) (n : ℕ) : ℂ := sph (wt k w fun t τ θ => (f t τ θ).coeff n) t

section Linear

variable {k : ℝ} {w : ℂ} {f g : ℝ → ℝ → ℝ → ℂ[X]} {t : ℝ}

theorem nice_wt (hf : NiceP (w.re - 1) f) (n : ℕ) : Nice (-1) (wt k w fun t τ θ => (f t τ θ).coeff n) := by
  have := (hf n).wt k w
  rwa [show w.re - 1 - w.re = -1 by ring] at this

theorem ip_add (hf : NiceP (w.re - 1) f) (hg : NiceP (w.re - 1) g) : ip k w (fun t τ θ => f t τ θ + g t τ θ) t = ip k w f t + ip k w g t := by
  funext n
  rw [Pi.add_apply, ip, ip, ip, ← sph_add (nice_wt hf n) (nice_wt hg n)]
  congr 1; funext t τ θ; simp only [wt, coeff_add]; ring

theorem ip_C (u : ℝ → ℂ) : ip k w (fun t τ θ => C (u t) * f t τ θ) t = u t • ip k w f t := by
  funext n
  rw [Pi.smul_apply, smul_eq_mul, ip, ip, ← sph_mul]
  congr 1; funext t τ θ; simp only [wt, coeff_C_mul]; ring

theorem ip_sub (hf : NiceP (w.re - 1) f) (hg : NiceP (w.re - 1) g) : ip k w (fun t τ θ => f t τ θ - g t τ θ) t = ip k w f t - ip k w g t := by
  have h1 : NiceP (w.re - 1) fun t τ θ => C (-1) * g t τ θ := by simpa using (NiceP.C_mul (nice_const (-1)) hg)
  have h2 := ip_add (k := k) (t := t) hf h1
  rw [ip_C (fun _ => -1)] at h2
  simpa [sub_eq_add_neg] using h2

theorem ip_X : ip k w (fun t τ θ => X * f t τ θ) t = sh (ip k w f t) := by
  funext n
  rcases n with _ | n
  · simp [ip, sh, wt, sph]
  · simp only [ip, sh, coeff_X_mul]

theorem ip_scalar (g : ℝ → ℝ → ℝ → ℂ[X]) (c : ℂ) (n m : ℕ) (h : ∀ t τ θ, (g t τ θ).coeff n = c * (f t τ θ).coeff m) : ip k w g t n = c * ip k w f t m := by
  rw [ip, ip, ← sph_mul (fun _ => c)]
  congr 1; funext t τ θ; simp only [wt, h]; ring

theorem ip_V (S : ℕ) : ip k w (fun t τ θ => dV S (f t τ θ)) t = sV S (ip k w f t) := by
  funext n; exact ip_scalar _ _ n n fun t τ θ => by rw [coeff_sV]; rfl

theorem ip_U : ip k w (fun t τ θ => derivative (f t τ θ)) t = sU (ip k w f t) := by
  funext n; rw [ip_scalar (f := f) _ (n + 1) n (n + 1) fun t τ θ => by rw [coeff_derivative, mul_comm], sU, mul_comm]

theorem ip_Z (S : ℕ) : ip k w (fun t τ θ => opZ S (f t τ θ)) t = sZ S (ip k w f t) := by
  funext n; exact ip_scalar _ _ n n fun t τ θ => by rw [coeff_sZ]; rfl

theorem NiceP.X_mul {d : ℝ} (hf : NiceP d f) : NiceP d fun t τ θ => X * f t τ θ := by simpa using (niceP_const X).mul hf
theorem NiceP.scalar {d : ℝ} (hf : NiceP d f) (u : ℕ → ℂ) (m : ℕ → ℕ) {g : ℝ → ℝ → ℝ → ℂ[X]} (h : ∀ t τ θ n, (g t τ θ).coeff n = u n * (f t τ θ).coeff (m n)) :
    NiceP d g := fun n => by simpa only [h] using (hf (m n)).const_mul (u n)
theorem NiceP.V {d : ℝ} (hf : NiceP d f) (S : ℕ) : NiceP d fun t τ θ => dV S (f t τ θ) :=
  hf.scalar (fun n => (S : ℂ) - n) id fun t τ θ n => by rw [coeff_sV]; rfl
theorem NiceP.U {d : ℝ} (hf : NiceP d f) : NiceP d fun t τ θ => derivative (f t τ θ) :=
  hf.scalar (fun n => (n : ℂ) + 1) (· + 1) fun t τ θ n => by rw [coeff_derivative, mul_comm]
theorem NiceP.Z {d : ℝ} (hf : NiceP d f) (S : ℕ) : NiceP d fun t τ θ => opZ S (f t τ θ) :=
  hf.scalar (fun n => (2 * n : ℂ) - S) id fun t τ θ n => by rw [coeff_sZ]; rfl
theorem NiceP.R {d : ℝ} (hf : NiceP d f) (S : ℕ) : NiceP d fun t τ θ => opR S (f t τ θ) := (hf.V S).X_mul.add hf.U
theorem NiceP.P {d : ℝ} (hf : NiceP d f) (S : ℕ) : NiceP d fun t τ θ => opP S (f t τ θ) := (hf.V S).X_mul.sub hf.U

theorem ip_R (S : ℕ) (hf : NiceP (w.re - 1) f) : ip k w (fun t τ θ => opR S (f t τ θ)) t = sR S (ip k w f t) := by
  funext n; simp only [opR]; rw [ip_add (hf.V S).X_mul hf.U, ip_X, ip_V, ip_U]; rfl
theorem ip_P (S : ℕ) (hf : NiceP (w.re - 1) f) : ip k w (fun t τ θ => opP S (f t τ θ)) t = sP S (ip k w f t) := by
  funext n; simp only [opP]; rw [ip_sub (hf.V S).X_mul hf.U, ip_X, ip_V, ip_U]; rfl

end Linear

end TwoReflections.Right.Sph
