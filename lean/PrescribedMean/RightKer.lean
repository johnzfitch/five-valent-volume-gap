/-
The right end, part 9: the kernels `S_ν(a, ξ)` for integral `ν`, and `T(ν, j, k)(u, v, ξ) = E^k (v^j S_ν((1 - v²)/8, ξ))` with `E = ∂_v - σu/2`, defined by a recursion.
-/
import PrescribedMean.RightPhi

namespace PrescribedMean.Right

open Set Filter Topology

/-- `S_ν(a, ξ)`. -/
noncomputable def sS (ν : ℤ) (a ξ : ℝ) : ℝ :=
  match ν with
  | Int.ofNat n => a ^ n * phi n (a * ξ)
  | Int.negSucc n => (-ξ) ^ (n + 1) * phi (n + 1) (a * ξ)

theorem sS_nat (n : ℕ) (a ξ : ℝ) : sS n a ξ = a ^ n * phi n (a * ξ) := rfl

theorem sS_neg (n : ℕ) (a ξ : ℝ) : sS (-n) a ξ = (-ξ) ^ n * phi n (a * ξ) := by
  cases n with
  | zero => simp [show sS 0 a ξ = _ from sS_nat 0 a ξ]
  | succ n => rfl

theorem continuous_sS (ν : ℤ) : Continuous fun p : ℝ × ℝ => sS ν p.1 p.2 := by
  cases ν with
  | ofNat n => exact (continuous_fst.pow n).mul ((continuous_phi n).comp (continuous_fst.mul continuous_snd))
  | negSucc n => exact (continuous_snd.neg.pow (n + 1)).mul ((continuous_phi (n + 1)).comp (continuous_fst.mul continuous_snd))

theorem sS_a (ν : ℤ) (a ξ : ℝ) : HasDerivAt (fun a => sS ν a ξ) (sS (ν - 1) a ξ) a := by
  have hp : ∀ n, HasDerivAt (fun a => phi n (a * ξ)) (-phi (n + 1) (a * ξ) * ξ) a := fun n => by
    have h : HasDerivAt (fun a => a * ξ) ξ a := ((hasDerivAt_id a).mul_const ξ).congr_deriv (one_mul ξ)
    exact (hasDerivAt_phi n (a * ξ)).comp a h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg ν
  · cases n with
    | zero =>
      have e : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by norm_num
      rw [e, sS_neg]
      refine ((hp 0).congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
      simpa using sS_nat 0 a ξ
    | succ n =>
      have e : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
      rw [e, sS_nat]
      refine (((hasDerivAt_pow (n + 1) a).mul (hp (n + 1))).congr_deriv ?_)
      have := phi_rec n (a * ξ)
      simp only [Nat.add_sub_cancel]; push_cast
      linear_combination (-a ^ n) * this
  · have e : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]
    simp only [sS_neg]
    exact ((hp n).const_mul ((-ξ) ^ n)).congr_deriv (by ring)

theorem sS_xi (ν : ℤ) (a ξ : ℝ) : HasDerivAt (fun ξ => sS ν a ξ) (-sS (ν + 1) a ξ) ξ := by
  have hp : ∀ n, HasDerivAt (fun ξ => phi n (a * ξ)) (-phi (n + 1) (a * ξ) * a) ξ := fun n => by
    have h : HasDerivAt (fun ξ => a * ξ) a ξ := ((hasDerivAt_id ξ).const_mul a).congr_deriv (mul_one a)
    exact (hasDerivAt_phi n (a * ξ)).comp ξ h
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg ν
  · have e : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, sS_nat]
    simp only [sS_nat]
    exact ((hp n).const_mul (a ^ n)).congr_deriv (by ring)
  · cases n with
    | zero =>
      have e : -((0 : ℕ) : ℤ) + 1 = ((1 : ℕ) : ℤ) := by norm_num
      rw [e, sS_nat]
      simp only [sS_neg]
      exact ((hp 0).const_mul ((-ξ) ^ 0)).congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun ξ => by simp)
    | succ n =>
      have e : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      rw [e, sS_neg]
      simp only [sS_neg]
      refine ((((hasDerivAt_neg ξ).pow (n + 1)).mul (hp (n + 1))).congr_deriv ?_)
      have := phi_rec n (a * ξ)
      simp only [Nat.add_sub_cancel, Pi.pow_apply]; push_cast
      linear_combination ((-ξ) ^ n) * this

/-- `T(ν, j, k)(u, v, ξ)`. -/
noncomputable def TT (σ : ℝ) : ℤ → ℕ → ℕ → ℝ → ℝ → ℝ → ℝ
  | ν, j, 0, _, v, ξ => v ^ j * sS ν ((1 - v ^ 2) / 8) ξ
  | ν, j, k + 1, u, v, ξ => j * TT σ ν (j - 1) k u v ξ - 1 / 4 * TT σ (ν - 1) (j + 1) k u v ξ - σ * (u / 2) * TT σ ν j k u v ξ

variable {σ : ℝ}

theorem TT_zero (ν : ℤ) (j : ℕ) (u v ξ : ℝ) : TT σ ν j 0 u v ξ = v ^ j * sS ν ((1 - v ^ 2) / 8) ξ := rfl

theorem TT_succ (ν : ℤ) (j k : ℕ) (u v ξ : ℝ) : TT σ ν j (k + 1) u v ξ =
    j * TT σ ν (j - 1) k u v ξ - 1 / 4 * TT σ (ν - 1) (j + 1) k u v ξ - σ * (u / 2) * TT σ ν j k u v ξ := rfl

theorem continuous_TT (k : ℕ) : ∀ (ν : ℤ) (j : ℕ), Continuous fun p : ℝ × ℝ × ℝ => TT σ ν j k p.1 p.2.1 p.2.2 := by
  induction k with
  | zero =>
    intro ν j
    simp only [TT_zero]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 ^ j).mul ((continuous_sS ν).comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => ((1 - p.2.1 ^ 2) / 8, p.2.2)))
  | succ k ih =>
    intro ν j
    simp only [TT_succ]
    have h1 := ih ν (j - 1); have h2 := ih (ν - 1) (j + 1); have h3 := ih ν j
    fun_prop

theorem TT_v (k : ℕ) : ∀ (ν : ℤ) (j : ℕ) (u v ξ : ℝ), HasDerivAt (fun v => TT σ ν j k u v ξ) (TT σ ν j (k + 1) u v ξ + σ * (u / 2) * TT σ ν j k u v ξ) v := by
  induction k with
  | zero =>
    intro ν j u v ξ
    have h1 : HasDerivAt (fun v : ℝ => (1 - v ^ 2) / 8) (-v / 4) v := (((hasDerivAt_pow 2 v).const_sub 1).div_const 8).congr_deriv (by norm_num; ring)
    refine ((hasDerivAt_pow j v).mul ((sS_a ν _ ξ).comp v h1)).congr_deriv ?_
    simp only [TT_succ, TT_zero, Function.comp]
    ring
  | succ k ih =>
    intro ν j u v ξ
    refine ((((ih ν (j - 1) u v ξ).const_mul (j : ℝ)).sub ((ih (ν - 1) (j + 1) u v ξ).const_mul (1 / 4))).sub ((ih ν j u v ξ).const_mul (σ * (u / 2)))).congr_deriv ?_
    rw [TT_succ ν j (k + 1), TT_succ ν j k]
    ring

theorem TT_u (k : ℕ) : ∀ (ν : ℤ) (j : ℕ) (u v ξ : ℝ), HasDerivAt (fun u => TT σ ν j k u v ξ) (-(k * σ / 2) * TT σ ν j (k - 1) u v ξ) u := by
  induction k with
  | zero => intro ν j u v ξ; simp only [TT_zero]; exact (hasDerivAt_const u _).congr_deriv (by simp)
  | succ k ih =>
    intro ν j u v ξ
    have h0 : HasDerivAt (fun u : ℝ => σ * (u / 2)) (σ / 2) u := (((hasDerivAt_id u).div_const 2).const_mul σ).congr_deriv (by ring)
    refine ((((ih ν (j - 1) u v ξ).const_mul (j : ℝ)).sub ((ih (ν - 1) (j + 1) u v ξ).const_mul (1 / 4))).sub (h0.mul (ih ν j u v ξ))).congr_deriv ?_
    rw [Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, TT_succ ν j k]; push_cast; ring

theorem TT_xi (k : ℕ) : ∀ (ν : ℤ) (j : ℕ) (u v ξ : ℝ), HasDerivAt (fun ξ => TT σ ν j k u v ξ) (-TT σ (ν + 1) j k u v ξ) ξ := by
  induction k with
  | zero => intro ν j u v ξ; exact ((sS_xi ν _ ξ).const_mul (v ^ j)).congr_deriv (by rw [TT_zero]; ring)
  | succ k ih =>
    intro ν j u v ξ
    refine ((((ih ν (j - 1) u v ξ).const_mul (j : ℝ)).sub ((ih (ν - 1) (j + 1) u v ξ).const_mul (1 / 4))).sub ((ih ν j u v ξ).const_mul (σ * (u / 2)))).congr_deriv ?_
    rw [TT_succ (ν + 1) j k, show ν - 1 + 1 = ν + 1 - 1 by ring]
    ring

/-- Multiplication by `v`. -/
theorem TT_mul (k : ℕ) : ∀ (ν : ℤ) (j : ℕ) (u v ξ : ℝ), TT σ ν (j + 1) k u v ξ = v * TT σ ν j k u v ξ + k * TT σ ν j (k - 1) u v ξ := by
  induction k with
  | zero => intro ν j u v ξ; simp only [TT_zero]; push_cast; ring
  | succ k ih =>
    intro ν j u v ξ
    have h1 : (j : ℝ) * TT σ ν j k u v ξ = j * (v * TT σ ν (j - 1) k u v ξ + k * TT σ ν (j - 1) (k - 1) u v ξ) := by
      cases j with
      | zero => simp
      | succ j => rw [Nat.add_sub_cancel, ih ν j]
    have h2 : (k : ℝ) * TT σ ν j k u v ξ = k * (j * TT σ ν (j - 1) (k - 1) u v ξ - 1 / 4 * TT σ (ν - 1) (j + 1) (k - 1) u v ξ - σ * (u / 2) * TT σ ν j (k - 1) u v ξ) := by
      cases k with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, TT_succ ν j k]
    rw [TT_succ ν (j + 1) k, TT_succ ν j k, ih (ν - 1) (j + 1), ih ν j, Nat.add_sub_cancel, Nat.add_sub_cancel]
    push_cast
    linear_combination h1 - h2

/-- The first identity behind the equation. -/
theorem TT_eq (hσ : σ ^ 2 = 1) (ν : ℤ) (k : ℕ) (u v ξ : ℝ) :
    k * σ / 2 * TT σ (ν - 1) 1 (k - 1) u v ξ + u * TT σ ν 1 k u v ξ = (u * v - 2 * σ * k) * TT σ ν 0 k u v ξ := by
  have h1 := TT_mul (σ := σ) k ν 0 u v ξ
  have h2 : (k : ℝ) * TT σ ν 0 k u v ξ = k * (-(1 / 4) * TT σ (ν - 1) 1 (k - 1) u v ξ - σ * (u / 2) * TT σ ν 0 (k - 1) u v ξ) := by
    cases k with
    | zero => simp
    | succ k => rw [Nat.add_sub_cancel, TT_succ ν 0 k]; push_cast; ring
  rw [zero_add] at h1
  rw [h1]
  linear_combination (2 * σ) * h2 - k * u * TT σ ν 0 (k - 1) u v ξ * hσ

theorem TT_neg_zero (k : ℕ) : ∀ (n j : ℕ) (u v : ℝ), TT σ (-(n + 1 : ℤ)) j k u v 0 = 0 := by
  induction k with
  | zero => intro n j u v; rw [TT_zero, show (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, sS_neg]; simp
  | succ k ih =>
    intro n j u v
    have := ih (n + 1) (j + 1) u v
    rw [TT_succ, ih, ih, show (-(n + 1 : ℤ)) - 1 = -(((n + 1 : ℕ) : ℤ) + 1) by push_cast; ring, this]; simp

theorem TT_diag (k : ℕ) (u v : ℝ) : TT σ 0 0 k u v 0 = (-σ * u / 2) ^ k := by
  induction k with
  | zero => rw [TT_zero, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, sS_nat, mul_zero, phi_at_zero]; simp
  | succ k ih =>
    have := TT_neg_zero (σ := σ) k 0 1 u v
    rw [TT_succ, ih, show (0 : ℤ) - 1 = -(((0 : ℕ) : ℤ) + 1) by simp, this]; simp; ring

/-- The second identity behind the equation. -/
theorem TT_diag' (hσ : σ ^ 2 = 1) (k : ℕ) (u v : ℝ) : u * TT σ 0 1 k u v 0 = (u * v - 2 * σ * k) * (-σ * u / 2) ^ k := by
  have h1 := TT_mul (σ := σ) k 0 0 u v 0
  rw [zero_add, TT_diag, TT_diag] at h1
  rw [h1]
  cases k with
  | zero => simp
  | succ k => rw [Nat.add_sub_cancel, pow_succ]; push_cast; linear_combination (-(k + 1) * u * (-σ * u / 2) ^ k) * hσ

end PrescribedMean.Right
