/-
Section 9, the model: the rescaled Gegenbauer polynomials, and the exact value of their integrals against
`(1 - s²)^(m-1) ds` at the argument `θ = s²` (a Vandermonde sum). This replaces (9.8)-(9.10).
-/
import SharpSlope.TailLink
import SharpSlope.TailModel

namespace SharpSlope

open Finset
open scoped Nat

/-- `(c)_j/j!`. -/
noncomputable def uC (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => uC c j * (c + j) / (j + 1)

theorem uC_pos {c : ℝ} (hc : 0 < c) : ∀ j, 0 < uC c j
  | 0 => one_pos
  | j + 1 => div_pos (mul_pos (uC_pos hc j) (by positivity)) (by positivity)

theorem uC_mul (c : ℝ) (j : ℕ) : ((j : ℝ) + 1) * uC c (j + 1) = (c + j) * uC c j := by
  simp only [uC]; field_simp

/-- The coefficient of `z^n` in `(1 - θ z)^(-c) (1 - z)^(-d)`. -/
noncomputable def conv (c d θ : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, uC c p.1 * uC d p.2 * θ ^ p.1

noncomputable def convX (c d θ : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, (p.1 : ℝ) * (uC c p.1 * uC d p.2 * θ ^ p.1)
noncomputable def convY (c d θ : ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, (p.2 : ℝ) * (uC c p.1 * uC d p.2 * θ ^ p.1)

theorem convX_succ (c d θ : ℝ) (n : ℕ) :
    convX c d θ (n + 1) = θ * (c * conv c d θ n + convX c d θ n) := by
  unfold convX conv
  rw [Nat.sum_antidiagonal_succ, mul_sum, ← sum_add_distrib, mul_sum]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  refine sum_congr rfl fun p _ => ?_
  have := uC_mul c p.1
  push_cast
  linear_combination (uC d p.2 * θ ^ (p.1 + 1)) * this

theorem convY_succ (c d θ : ℝ) (n : ℕ) :
    convY c d θ (n + 1) = d * conv c d θ n + convY c d θ n := by
  unfold convY conv
  rw [Nat.sum_antidiagonal_succ', mul_sum, ← sum_add_distrib]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  refine sum_congr rfl fun p _ => ?_
  have := uC_mul d p.2
  push_cast
  linear_combination (uC c p.1 * θ ^ p.1) * this

theorem conv_add (c d θ : ℝ) (n : ℕ) : convX c d θ n + convY c d θ n = n * conv c d θ n := by
  unfold convX convY conv
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp]; push_cast; ring

/-- The Vandermonde sum. -/
theorem conv_one (c d : ℝ) (n : ℕ) : conv c d 1 n = uC (c + d) n := by
  induction n with
  | zero => simp [conv, uC]
  | succ n ih =>
    have h1 := conv_add c d 1 (n + 1)
    rw [convX_succ, convY_succ] at h1
    have h2 := conv_add c d 1 n
    have h3 := uC_mul (c + d) n
    have h4 : ((n : ℝ) + 1) ≠ 0 := by positivity
    refine mul_left_cancel₀ h4 ?_
    rw [h3, ← ih]
    push_cast at h1
    linear_combination -h1 + h2

/-- The three-term relation of the Gegenbauer polynomials. -/
theorem conv_rec (c θ : ℝ) (n : ℕ) : ((n : ℝ) + 2) * conv c c θ (n + 2) =
    (n + 1 + c) * (1 + θ) * conv c c θ (n + 1) - (n + 2 * c) * θ * conv c c θ n := by
  have h2 := conv_add c c θ (n + 2)
  rw [convX_succ, convY_succ] at h2
  have h1 := conv_add c c θ (n + 1)
  have h0 := conv_add c c θ n
  have x1 := convX_succ c c θ n
  have y1 := convY_succ c c θ n
  push_cast at h2 h1
  linear_combination -h2 + (1 + θ) * h1 - x1 - θ * y1 - θ * h0

/-- The links `h_n^∘` of the model. -/
noncomputable def hM (m n : ℕ) : ℝ := 4 * n * (n + 2 * m) / (4 * ((n : ℝ) + m) ^ 2 - 1)

theorem hM_bounds {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) : 0 < hM m n ∧ hM m n ≤ 1 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : 0 < 4 * ((n : ℝ) + m) ^ 2 - 1 := by nlinarith
  unfold hM
  refine ⟨by positivity, ?_⟩
  rw [div_le_one h3]; nlinarith

/-- `λ = m + 1/2`. -/
theorem cp_model {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ n, cp (hM m) θ n * uC (m + 1 / 2) n = conv (m + 1 / 2) (m + 1 / 2) θ n := by
  intro n
  have hl : (0 : ℝ) < m + 1 / 2 := by positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [cp, conv, uC]
    | 1 =>
      simp [cp, conv, uC, cf, Nat.antidiagonal_succ]; ring
    | n + 2 =>
      have i0 := ih n (by omega)
      have i1 := ih (n + 1) (by omega)
      have hR := (cf_bounds (h := hM m) hθ (n := n)
        fun k hk _ => ⟨(hM_bounds hm hk).1.le, (hM_bounds hm hk).2⟩).1
      have u0 := uC_mul (m + 1 / 2) n
      have u1 := uC_mul (m + 1 / 2) (n + 1)
      have r := conv_rec (m + 1 / 2) θ n
      rw [← i0, ← i1] at r
      rw [cp_rec (by linarith)]
      have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      refine mul_left_cancel₀ h2 ?_
      rw [r]
      have hh : hM m (n + 1) * ((n + 1 + (m + 1 / 2)) * (m + 1 / 2 + n)) =
          (n + 2 * (m + 1 / 2)) * (n + 1) := by
        have h3 : 0 < 4 * (((n + 1 : ℕ) : ℝ) + m) ^ 2 - 1 := by
          push_cast
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          nlinarith
        unfold hM
        rw [div_mul_eq_mul_div, div_eq_iff h3.ne']
        push_cast; ring
      push_cast at u1
      have h4 : ((n : ℝ) + 1) ≠ 0 := by positivity
      refine mul_left_cancel₀ h4 ?_
      linear_combination ((n : ℝ) + 1) * ((1 + θ) * cp (hM m) θ (n + 1) -
        hM m (n + 1) * θ * cp (hM m) θ n) * u1 - θ * cp (hM m) θ n *
          (hM m (n + 1) * (n + 1 + (m + 1 / 2)) * u0 + uC (m + 1 / 2) n * hh)

/-! ### The integrals -/

/-- `∫ s^(2j) (1 - s²)^K`. -/
noncomputable def mom (K j : ℕ) : ℝ := ∫ s in (0 : ℝ)..1, (s ^ 2) ^ j * (1 - s ^ 2) ^ K

theorem mom_succ (K j : ℕ) : (2 * j + 2 * K + 3) * mom K (j + 1) = (2 * j + 1) * mom K j := by
  have key : ∫ s in (0 : ℝ)..1, ((2 * j + 1) * ((s ^ 2) ^ j * (1 - s ^ 2) ^ K) -
      (2 * j + 2 * K + 3) * ((s ^ 2) ^ (j + 1) * (1 - s ^ 2) ^ K)) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (f := fun s : ℝ => s ^ (2 * j + 1) * (1 - s ^ 2) ^ (K + 1))
      (f' := fun s : ℝ => (2 * j + 1) * ((s ^ 2) ^ j * (1 - s ^ 2) ^ K) -
        (2 * j + 2 * K + 3) * ((s ^ 2) ^ (j + 1) * (1 - s ^ 2) ^ K)) (fun s _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    · rw [h]; simp
    · have h1 := (hasDerivAt_pow (2 * j + 1) s).mul
        ((((hasDerivAt_pow 2 s).const_sub 1)).pow (K + 1))
      refine h1.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Pi.pow_apply]
      push_cast
      rw [← pow_mul, ← pow_mul]
      ring
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at key
  unfold mom; linarith

theorem mom_pos (K : ℕ) : 0 < mom K 0 := by
  unfold mom
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun s hs => ?_) one_pos
  have : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
  have : 0 < 1 - s ^ 2 := by linarith
  positivity

theorem mom_eq (K j : ℕ) :
    mom K j * uC ((K + 1 : ℕ) + 1 / 2) j = mom K 0 * uC (1 / 2) j := by
  induction j with
  | zero => simp [uC]
  | succ j ih =>
    have h1 := mom_succ K j
    have h2 := uC_mul ((K + 1 : ℕ) + 1 / 2) j
    have h3 := uC_mul (1 / 2) j
    have h4 : (0 : ℝ) < (j + 1) * (2 * j + 2 * K + 3) := by positivity
    refine mul_left_cancel₀ h4.ne' ?_
    push_cast at *
    linear_combination (2 * j + 2 * K + 3) * mom K (j + 1) * h2 +
      ((K : ℝ) + 1 + 1 / 2 + j) * uC (K + 1 + 1 / 2) j * h1 +
        (2 * j + 1) * ((K : ℝ) + 1 + 1 / 2 + j) * ih - (2 * j + 2 * K + 3) * mom K 0 * h3

/-- **The integral of the model** is a Vandermonde sum. -/
theorem int_model (K i : ℕ) : (∫ s in (0 : ℝ)..1, cp (hM (K + 1)) (s ^ 2) i * (1 - s ^ 2) ^ K) *
    uC ((K + 1 : ℕ) + 1 / 2) i = mom K 0 * uC (K + 2) i := by
  rw [← intervalIntegral.integral_mul_const]
  have e : ∀ s : ℝ, cp (hM (K + 1)) (s ^ 2) i * (1 - s ^ 2) ^ K * uC ((K + 1 : ℕ) + 1 / 2) i =
      ∑ p ∈ antidiagonal i, uC ((K + 1 : ℕ) + 1 / 2) p.1 * uC ((K + 1 : ℕ) + 1 / 2) p.2 *
        ((s ^ 2) ^ p.1 * (1 - s ^ 2) ^ K) := fun s => by
    have := cp_model (m := K + 1) (by omega) (sq_nonneg s) i
    rw [mul_right_comm, this, conv, sum_mul]
    exact sum_congr rfl fun p _ => by ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum
    fun p _ => Continuous.intervalIntegrable (by fun_prop) _ _]
  have v := conv_one (1 / 2) ((K + 1 : ℕ) + 1 / 2) i
  rw [show (1 / 2 : ℝ) + ((K + 1 : ℕ) + 1 / 2) = K + 2 by push_cast; ring] at v
  rw [← v, conv, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [intervalIntegral.integral_const_mul]
  change _ * mom K p.1 = _
  have := mom_eq K p.1
  rw [one_pow]
  linear_combination uC ((K + 1 : ℕ) + 1 / 2) p.2 * this

/-- The normalised model integrals: `T_i^∘`. -/
noncomputable def TM (K i : ℕ) : ℝ := (∫ s in (0 : ℝ)..1, cp (hM (K + 1)) (s ^ 2) i *
  (1 - s ^ 2) ^ K) / √(∏ k ∈ range i, hM (K + 1) (k + 1))

theorem hM_prod_pos (K i : ℕ) : 0 < ∏ k ∈ range i, hM (K + 1) (k + 1) :=
  prod_pos fun k _ => (hM_bounds (by omega) (by omega)).1

/-- `(i+m)!²/(i!(i+2m)!)`. -/
noncomputable def gM (m i : ℕ) : ℝ := ((i + m)! : ℝ) * (i + m)! / (i ! * (i + m + m)!)

theorem TM_pos (K i : ℕ) : 0 < TM K i := by
  have h := int_model K i
  have u := uC_pos (by positivity : (0 : ℝ) < (K + 1 : ℕ) + 1 / 2) i
  have : 0 < (∫ s in (0 : ℝ)..1, cp (hM (K + 1)) (s ^ 2) i * (1 - s ^ 2) ^ K) := by
    refine pos_of_mul_pos_left ?_ u.le
    rw [h]; exact mul_pos (mom_pos K) (uC_pos (by positivity) i)
  exact div_pos this (Real.sqrt_pos.2 (hM_prod_pos K i))

/-- The scale of the functional. -/
noncomputable def sM (K : ℕ) : ℝ := mom K 0 ^ 2 / ((2 * K + 3) * gM (K + 1) 0)

theorem gM_pos (m i : ℕ) : 0 < gM m i := by unfold gM; positivity
theorem sM_pos (K : ℕ) : 0 < sM K := by
  have := mom_pos K; have := gM_pos (K + 1) 0; unfold sM; positivity

theorem TM_sq (K i : ℕ) : TM K i ^ 2 = sM K * ((2 * i + 2 * K + 3) * gM (K + 1) i) := by
  have hu : ∀ i, 0 < uC ((K + 1 : ℕ) + 1 / 2) i := uC_pos (by positivity)
  have e : ∀ i, TM K i ^ 2 = (mom K 0 * uC (K + 2) i / uC ((K + 1 : ℕ) + 1 / 2) i) ^ 2 /
      ∏ k ∈ range i, hM (K + 1) (k + 1) := fun i => by
    unfold TM
    rw [div_pow, Real.sq_sqrt (hM_prod_pos K i).le, ← int_model, mul_div_cancel_right₀ _ (hu i).ne']
  induction i with
  | zero =>
    rw [e]
    have := gM_pos (K + 1) 0
    simp only [uC, range_zero, prod_empty, sM]
    push_cast; field_simp; ring
  | succ i ih =>
    have h1 : TM K (i + 1) ^ 2 = TM K i ^ 2 * ((i + K + 2) ^ 2 / ((K + 1 : ℕ) + 1 / 2 + i) ^ 2 /
        hM (K + 1) (i + 1)) := by
      rw [e, e, prod_range_succ]
      have := (hu i).ne'
      have := (hM_prod_pos K i).ne'
      have := (hM_bounds (m := K + 1) (n := i + 1) (by omega) (by omega)).1.ne'
      simp only [uC]
      field_simp; ring
    have h2 : gM (K + 1) (i + 1) = gM (K + 1) i * ((i + K + 2) ^ 2 / ((i + 1) * (i + 2 * K + 3))) := by
      unfold gM
      rw [show i + 1 + (K + 1) = i + (K + 1) + 1 by ring, show i + (K + 1) + 1 + (K + 1) =
        i + (K + 1) + (K + 1) + 1 by ring, Nat.factorial_succ (i + (K + 1)),
        Nat.factorial_succ (i + (K + 1) + (K + 1)), Nat.factorial_succ i]
      push_cast; field_simp; ring
    have h3 : (4 * (((i + 1 : ℕ) : ℝ) + (K + 1 : ℕ)) ^ 2 - 1) = (2 * i + 2 * K + 3) * (2 * i + 2 * K + 5) := by
      push_cast; ring
    rw [h1, ih, h2, hM, h3]
    push_cast
    field_simp; ring

end SharpSlope
