/-
"Square-root growth for four outer spins of bounded diameter", Section 5, Lemma (wave): the functions
`(sin θ)^{(M+1)/2} d_n Q_n(cos θ)` are orthogonal on `(0, π)` with a common square norm. They are indexed by integers and
vanish for negative indices, so the recurrence has no boundary case.
-/
import SquareRootGrowth.DiamBaseSup

namespace SquareRootGrowth.Diam.Wave

open MeasureTheory (volume)
open intervalIntegral

variable {M : ℕ}

/-! ### The derivative -/

/-- The derivative of `Q`. -/
noncomputable def Qd (M : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => (Q M x (n + 1) + x * Qd M x (n + 1) - fq M (n + 1) * Qd M x n) / fp M (n + 1)

lemma Q_deriv (x : ℝ) (n : ℕ) : HasDerivAt (fun y => Q M y n) (Qd M x n) x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp only [Q_zero, Qd]; exact hasDerivAt_const x 1
    | 1 => simp only [Q_one, Qd]; exact hasDerivAt_id x
    | n + 2 =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have := (((hasDerivAt_id x).mul h1).sub (h0.const_mul (fq M (n + 1)))).div_const (fp M (n + 1))
      rw [Qd]
      convert this using 1
      · funext y; rw [Q]; rfl
      · simp

lemma Qd_rec (x : ℝ) (n : ℕ) : fp M (n + 1) * Qd M x (n + 2) =
    Q M x (n + 1) + x * Qd M x (n + 1) - fq M (n + 1) * Qd M x n := by
  rw [Qd]; have := fp_pos M (n + 1); field_simp

/-- `n (n + M + 1) / (2 n + M + 1)`. -/
noncomputable def fr (M n : ℕ) : ℝ := (n : ℝ) * (n + M + 1) / (2 * n + M + 1)

lemma Qd_rel (x : ℝ) (n : ℕ) : (1 - x ^ 2) * Qd M x (n + 1) = fr M (n + 1) * (Q M x n - Q M x (n + 2)) := by
  have e1 : (1 - x ^ 2) * Qd M x 1 = fr M 1 * (Q M x 0 - Q M x 2) := by
    have h := Q_rec (M := M) x 0
    have h1 := fpq M 1
    have h2 : fr M 1 = fp M 1 := by unfold fr fp; push_cast; ring
    rw [zero_add, zero_add, Q_zero, Q_one] at h
    rw [Q_zero, h2, Qd]
    linear_combination h - h1
  have h2p := fp_pos M 1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact e1
    | 1 =>
      have R1 := Q_rec (M := M) x 0
      have R2 := Q_rec (M := M) x 1
      have hd : fp M 1 * Qd M x 2 = Q M x 1 + x * Qd M x 1 - fq M 1 * Qd M x 0 :=
        Qd_rec x 0
      have e0 : Qd M x 0 = 0 := by rw [Qd]
      simp only [zero_add, show 1 + 2 = 3 from rfl, show 1 + 1 = 2 from rfl] at R1 R2 ⊢
      have c2 : (fp M 1 + fr M 1) * fp M 2 = fp M 1 * fr M 2 := by unfold fr fp; push_cast; field_simp; ring
      have c3 : 1 + (fr M 1 - fq M 1) - (fp M 1 + fr M 1) * fq M 2 - fp M 1 * fr M 2 = 0 := by
        unfold fr fp fq; push_cast; field_simp; ring
      have hQ0 : x * Q M x 0 = Q M x 1 := by rw [Q_zero, Q_one, mul_one]
      refine mul_left_cancel₀ h2p.ne' ?_
      linear_combination (1 - x ^ 2) * hd + x * e1 - (1 - x ^ 2) * fq M 1 * e0 + x * R1 +
        (fp M 1 + fr M 1) * R2 - Q M x 3 * c2 + Q M x 1 * c3 + (fr M 1 - fq M 1) * hQ0
    | n + 2 =>
      have h1 := ih n (by omega)
      have h2 := ih (n + 1) (by omega)
      have R1 := Q_rec (M := M) x n
      have R2 := Q_rec (M := M) x (n + 1)
      have R3 := Q_rec (M := M) x (n + 2)
      have hp := fp_pos M (n + 2)
      have hd : fp M (n + 2) * Qd M x (n + 3) = Q M x (n + 2) + x * Qd M x (n + 2) - fq M (n + 2) * Qd M x (n + 1) :=
        Qd_rec x (n + 1)
      simp only [show n + 1 + 1 = n + 2 from rfl, show n + 1 + 2 = n + 3 from rfl, 
        show n + 2 + 2 = n + 4 from rfl] at *
      have c1 : (fr M (n + 2) - fq M (n + 2)) * fq M (n + 1) = fq M (n + 2) * fr M (n + 1) := by
        unfold fr fq; push_cast; field_simp; ring
      have c2 : (fp M (n + 2) + fr M (n + 2)) * fp M (n + 3) = fp M (n + 2) * fr M (n + 3) := by
        unfold fr fp; push_cast; field_simp; ring
      have c3 : 1 + (fr M (n + 2) - fq M (n + 2)) * fp M (n + 1) - (fp M (n + 2) + fr M (n + 2)) * fq M (n + 3) +
          fq M (n + 2) * fr M (n + 1) - fp M (n + 2) * fr M (n + 3) = 0 := by
        unfold fr fp fq; push_cast; field_simp; ring
      refine mul_left_cancel₀ hp.ne' ?_
      linear_combination (1 - x ^ 2) * hd + x * h2 - fq M (n + 2) * h1 + x * R2 +
        (fp M (n + 2) + fr M (n + 2)) * R3 - (fr M (n + 2) - fq M (n + 2)) * R1 - Q M x (n + 4) * c2 + Q M x (n + 2) * c3
          + Q M x n * c1

/-! ### The integrals -/

lemma Q_cont (n : ℕ) : Continuous fun θ : ℝ => Q M (Real.cos θ) n := by
  have h : Continuous fun y : ℝ => Q M y n :=
    continuous_iff_continuousAt.2 fun x => (Q_deriv x n).continuousAt
  exact h.comp Real.continuous_cos

/-- `∫ sin^{M+1} Q_n(cos θ)`. -/
noncomputable def mq (M n : ℕ) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (M + 1) * Q M (Real.cos θ) n

lemma mq_int (n : ℕ) : IntervalIntegrable (fun θ => Real.sin θ ^ (M + 1) * Q M (Real.cos θ) n) volume 0 Real.pi :=
  ((Real.continuous_sin.pow _).mul (Q_cont n)).intervalIntegrable _ _

lemma parts {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ θ, Real.sin θ ^ (M + 1) * f θ = Real.sin θ ^ (M + 1) *
      ((M + 2) * (Real.cos θ * Q M (Real.cos θ) n) - (1 - Real.cos θ ^ 2) * Qd M (Real.cos θ) n)) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (M + 1) * f θ = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt (fun θ => Real.sin θ ^ (M + 2) * Q M (Real.cos θ) n)
      (Real.sin θ ^ (M + 1) * f θ) θ := by
    intro θ _
    have h1 := (Real.hasDerivAt_sin θ).pow (M + 2)
    have h2 := (Q_deriv (M := M) (Real.cos θ) n).comp θ (Real.hasDerivAt_cos θ)
    have h3 := h1.mul h2
    rw [h]
    refine h3.congr_deriv ?_
    have : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by have := Real.sin_sq_add_cos_sq θ; linarith
    rw [this]
    simp only [Pi.pow_apply, Function.comp_apply, show M + 2 - 1 = M + 1 from rfl]
    push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt hd (((Real.continuous_sin.pow _).mul hf).intervalIntegrable _ _)]
  simp

lemma mq_zero (n : ℕ) : mq M (n + 1) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      have h := parts (M := M) (n := 0) (f := fun θ => (M + 2) * Q M (Real.cos θ) 1) ((Q_cont 1).const_mul _)
        (fun θ => by rw [Q_one, Q_zero, Qd]; ring)
      have e : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (M + 1) * ((M + 2) * Q M (Real.cos θ) 1) = (M + 2) * mq M 1 := by
        unfold mq; rw [← integral_const_mul]; congr 1; funext θ; ring
      rw [e] at h
      exact (mul_eq_zero.1 h).resolve_left (by positivity)
    | n + 1 =>
      set A := (M + 2) * fp M (n + 1) + fr M (n + 1) with hA
      set B := (M + 2) * fq M (n + 1) - fr M (n + 1) with hB
      have h := parts (M := M) (n := n + 1) (f := fun θ => A * Q M (Real.cos θ) (n + 2) + B * Q M (Real.cos θ) n)
        (((Q_cont _).const_mul _).add ((Q_cont _).const_mul _))
        (fun θ => by rw [Qd_rel, ← Q_rec, hA, hB]; ring)
      have e : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (M + 1) * (A * Q M (Real.cos θ) (n + 2) + B * Q M (Real.cos θ) n) =
          A * mq M (n + 2) + B * mq M n := by
        unfold mq
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((mq_int _).const_mul _) ((mq_int _).const_mul _)]
        congr 1; funext θ; ring
      rw [e] at h
      have hB0 : B * mq M n = 0 := by
        rcases n with _ | n
        · have : B = 0 := by rw [hB]; unfold fq fr; push_cast; field_simp; ring
          rw [this, zero_mul]
        · rw [ih n (by omega), mul_zero]
      rw [hB0, add_zero] at h
      have hApos : 0 < A := by
        have := fp_pos M (n + 1)
        have : 0 ≤ fr M (n + 1) := by unfold fr; positivity
        rw [hA]; positivity
      exact (mul_eq_zero.1 h).resolve_left hApos.ne'

/-- The functions with integral indices. -/
noncomputable def ph (M : ℕ) (z : ℤ) (θ : ℝ) : ℝ :=
  if z < 0 then 0 else √(Real.sin θ) ^ (M + 1) * uf M (Real.cos θ) z.toNat

/-- The links with integral indices: `al M z` joins `z - 1` and `z`. -/
noncomputable def al (M : ℕ) (z : ℤ) : ℝ := if z ≤ 0 then 0 else lkk M (z - 1).toNat

lemma ph_nat (n : ℕ) (θ : ℝ) : ph M n θ = √(Real.sin θ) ^ (M + 1) * uf M (Real.cos θ) n := by
  unfold ph; rw [ite_eq_right (by omega)]; simp
lemma ph_neg {z : ℤ} (hz : z < 0) (θ : ℝ) : ph M z θ = 0 := by unfold ph; rw [ite_eq_left hz]
lemma al_nat (n : ℕ) : al M ((n : ℤ) + 1) = lkk M n := by
  unfold al; rw [ite_eq_right (by omega)]; congr 1; omega
lemma al_nonpos {z : ℤ} (hz : z ≤ 0) : al M z = 0 := by unfold al; rw [ite_eq_left hz]

lemma ph_cont (z : ℤ) : Continuous (ph M z) := by
  by_cases hz : z < 0
  · have : ph M z = fun _ => 0 := funext fun θ => ph_neg hz θ
    rw [this]; exact continuous_const
  · have : ph M z = fun θ => √(Real.sin θ) ^ (M + 1) * uf M (Real.cos θ) z.toNat := by
      funext θ; unfold ph; rw [ite_eq_right hz]
    rw [this]
    exact ((Real.continuous_sqrt.comp Real.continuous_sin).pow _).mul ((Q_cont _).const_mul _)

/-- The recurrence, without boundary cases. -/
lemma ph_rec (z : ℤ) (θ : ℝ) : al M (z + 1) * ph M (z + 1) θ + al M z * ph M (z - 1) θ = Real.cos θ * ph M z θ := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [al_nonpos (by omega), al_nonpos (by omega), ph_neg hz]; ring
  · have h := u_rec0 (M := M) (Real.cos θ)
    have e1 := al_nat (M := M) 0
    have e2 := ph_nat (M := M) 1 θ
    have e3 := ph_nat (M := M) 0 θ
    simp only [Nat.cast_zero, zero_add, Nat.cast_one] at e1 e2 e3
    rw [zero_add, al_nonpos le_rfl, e1, e2, e3]
    unfold uf
    linear_combination √(Real.sin θ) ^ (M + 1) * h
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = (n : ℤ) + 1 := ⟨(z - 1).toNat, by omega⟩
    have h := u_rec (M := M) (Real.cos θ) n
    have e1 := al_nat (M := M) (n + 1)
    have e2 := ph_nat (M := M) (n + 1) θ
    have e3 := ph_nat (M := M) (n + 2) θ
    push_cast at e1 e2 e3
    rw [e1, e2, show (n : ℤ) + 1 + 1 = n + 2 by ring, e3, al_nat, add_sub_cancel_right, ph_nat]
    unfold uf
    linear_combination √(Real.sin θ) ^ (M + 1) * h

/-- The common square norm. -/
noncomputable def kM (M : ℕ) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (M + 1)

lemma kM_pos (M : ℕ) : 0 < kM M := integral_sin_pow_pos _

/-- The inner product. -/
noncomputable def ip (M : ℕ) (z y : ℤ) : ℝ := ∫ θ in (0 : ℝ)..Real.pi, ph M z θ * ph M y θ

lemma ip_int (z y : ℤ) (a b : ℝ) : IntervalIntegrable (fun θ => ph M z θ * ph M y θ) volume a b :=
  ((ph_cont z).mul (ph_cont y)).intervalIntegrable _ _

lemma ip_zero (z : ℤ) : ip M z 0 = if z = 0 then kM M else 0 := by
  by_cases hz : z < 0
  · rw [ite_eq_right (by omega)]; unfold ip; simp [ph_neg hz]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, z = n := ⟨z.toNat, by omega⟩
  have e : ip M n 0 = √(wd M n) * mq M n := by
    unfold ip mq
    rw [← integral_const_mul]
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hs := Real.sin_nonneg_of_mem_Icc hθ
    have e3 := ph_nat (M := M) 0 θ
    rw [Nat.cast_zero] at e3
    rw [ph_nat, e3]
    unfold uf
    rw [Q_zero, wd_zero, Real.sqrt_one]
    have : √(Real.sin θ) ^ (M + 1) * √(Real.sin θ) ^ (M + 1) = Real.sin θ ^ (M + 1) := by
      rw [← mul_pow, Real.mul_self_sqrt hs]
    linear_combination √(wd M n) * Q M (Real.cos θ) n * this
  rw [e]
  rcases n with _ | n
  · rw [wd_zero]; unfold mq kM; simp [Q_zero]
  · rw [mq_zero, mul_zero, ite_eq_right (by omega)]

lemma ip_shift (z y : ℤ) : al M (y + 1) * ip M z (y + 1) + al M y * ip M z (y - 1) =
    al M (z + 1) * ip M (z + 1) y + al M z * ip M (z - 1) y := by
  unfold ip
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  rw [← integral_add ((ip_int _ _ _ _).const_mul _) ((ip_int _ _ _ _).const_mul _),
    ← integral_add ((ip_int _ _ _ _).const_mul _) ((ip_int _ _ _ _).const_mul _)]
  congr 1; funext θ
  linear_combination ph M z θ * ph_rec (M := M) y θ - ph M y θ * ph_rec (M := M) z θ

/-- **Orthogonality.** -/
theorem ip_eq (z : ℤ) (n : ℕ) : ip M z n = if z = n then kM M else 0 := by
  induction n using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    match n with
    | 0 => exact ip_zero z
    | n + 1 =>
      have h := ip_shift (M := M) z n
      have ha : al M ((n : ℤ) + 1) ≠ 0 := by rw [al_nat]; exact (lkk_pos n).ne'
      have h1 := ih n (by omega)
      have h2 : al M (n : ℤ) * ip M z ((n : ℤ) - 1) = al M (n : ℤ) * if z = (n : ℤ) - 1 then kM M else 0 := by
        rcases n with _ | k
        · simp [al_nonpos]
        · have := ih k (by omega) z
          rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring, this]
      rw [h2, h1, h1] at h
      push_cast
      refine mul_left_cancel₀ ha ?_
      by_cases c1 : z = n + 1
      · subst c1
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at h
        rw [ite_eq_left rfl]; linarith
      · rw [ite_eq_right c1]
        by_cases c2 : z = n - 1
        · subst c2
          rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right (by omega), sub_add_cancel] at h
          linarith
        · rw [ite_eq_right c2, ite_eq_right (by omega), ite_eq_right (by omega)] at h
          linarith

end SquareRootGrowth.Diam.Wave
