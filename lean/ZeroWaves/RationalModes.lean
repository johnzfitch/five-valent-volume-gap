/-
The free modes are eigenvectors of the operator on the traces, and the traces of the separated products are a basis of their span.
-/
import ZeroWaves.RationalTrace

namespace ZeroWaves

open Polynomial

/-- The first order relations between neighbouring Chebyshev polynomials of the second kind. -/
lemma U_first (k : ℤ) : (1 - X ^ 2) * derivative (Chebyshev.U ℚ k) = -(k : ℚ[X]) * X * Chebyshev.U ℚ k + ((k : ℚ[X]) + 1) * Chebyshev.U ℚ (k - 1) := by
  have h := Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℚ) k
  have h2 := Chebyshev.T_eq_U_sub_X_mul_U ℚ (k + 1)
  have h3 := Chebyshev.U_add_one ℚ k
  rw [show k + 1 - 1 = k by ring] at h2
  linear_combination h - ((k : ℚ[X]) + 1) * h2 - ((k : ℚ[X]) + 1) * h3

lemma U_first' (k : ℤ) : (1 - X ^ 2) * derivative (Chebyshev.U ℚ (k - 1)) = ((k : ℚ[X]) + 1) * X * Chebyshev.U ℚ (k - 1) - (k : ℚ[X]) * Chebyshev.U ℚ k := by
  have h := U_first (k - 1)
  have h3 := Chebyshev.U_sub_one ℚ (k - 1)
  rw [show k - 1 + 1 = k by ring] at h3
  push_cast at h
  linear_combination h + (k : ℚ[X]) * h3

lemma one_sub_X_ne : (1 - X : ℚ[X]) ≠ 0 := by
  intro h; have := congrArg (eval 0) h; simp at this

lemma one_add_X_ne : (1 + X : ℚ[X]) ≠ 0 := by
  intro h; have := congrArg (eval 0) h; simp at this

/-- The half-odd modes: first order relation and differential equation. -/
lemma W_first (k : ℤ) : (1 - X) * derivative (Chebyshev.U ℚ k + Chebyshev.U ℚ (k - 1)) =
    ((k : ℚ[X]) + 1) * Chebyshev.U ℚ (k - 1) - (k : ℚ[X]) * Chebyshev.U ℚ k := by
  apply mul_left_cancel₀ one_add_X_ne
  rw [derivative_add]
  linear_combination U_first k + U_first' k

lemma W_ode (k : ℤ) : (1 - X ^ 2) * derivative (derivative (Chebyshev.U ℚ k + Chebyshev.U ℚ (k - 1))) =
    (1 + 2 * X) * derivative (Chebyshev.U ℚ k + Chebyshev.U ℚ (k - 1)) - (k : ℚ[X]) * ((k : ℚ[X]) + 1) * (Chebyshev.U ℚ k + Chebyshev.U ℚ (k - 1)) := by
  have h1 := W_first k
  have h2 := congrArg derivative h1
  simp only [derivative_mul, derivative_sub, derivative_add, derivative_X, derivative_one, derivative_intCast] at h2
  rw [derivative_add] at h1
  simp only [derivative_add]
  apply mul_left_cancel₀ one_sub_X_ne
  linear_combination (1 - X ^ 2) * h2 + ((k : ℚ[X]) + 1) * U_first' k - (k : ℚ[X]) * U_first k - X * h1

lemma thP_eigen {dn : ℕ} {R : ℤ} (hR : Even (R - dn)) : dOp dn (thP dn R) = C (((R : ℚ) / 2) ^ 2) * thP dn R := by
  have c4 : (C (1 / 4) : ℚ[X]) * 4 = 1 := by rw [show (4 : ℚ[X]) = C 4 from rfl, ← C_mul]; norm_num
  by_cases he : Even dn
  · obtain ⟨r, rfl⟩ : ∃ r, R = 2 * r := by
      obtain ⟨n, rfl⟩ := he; obtain ⟨r, hr⟩ := hR; exact ⟨r + n, by push_cast at hr; linarith⟩
    have h := Chebyshev.one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U (R := ℚ) (r - 1)
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h
    simp only [dOp, thP, he, ite_true, C_1]
    rw [show 2 * r / 2 = r by omega, show ((2 * r : ℤ) : ℚ) / 2 = r by push_cast; ring, C_pow, show (C (r : ℚ) : ℚ[X]) = r by simp]
    push_cast at h
    linear_combination -h
  · obtain ⟨k, rfl⟩ : ∃ k, R = 2 * k + 1 := by
      obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.mp he; obtain ⟨r, hr⟩ := hR; exact ⟨r + n, by push_cast at hr; linarith⟩
    have h := W_ode k
    simp only [dOp, thP, he, ite_false]
    rw [show (2 * k + 1) / 2 = k by omega, show (((2 * k + 1 : ℤ) : ℚ) / 2) ^ 2 = k * (k + 1) + 1 / 4 by push_cast; ring, C_add, C_mul, C_add,
      show (C (k : ℚ) : ℚ[X]) = k by simp, C_1]
    linear_combination -h

lemma thP_neg {dn : ℕ} {R : ℤ} (hR : Even (R - dn)) : thP dn (-R) = -thP dn R := by
  by_cases he : Even dn
  · obtain ⟨r, rfl⟩ : ∃ r, R = 2 * r := by
      obtain ⟨n, rfl⟩ := he; obtain ⟨r, hr⟩ := hR; exact ⟨r + n, by push_cast at hr; linarith⟩
    simp only [thP, he, ite_true]
    rw [show -(2 * r) / 2 - 1 = -r - 1 by omega, show 2 * r / 2 = r by omega, Chebyshev.U_neg_sub_one]
  · obtain ⟨k, rfl⟩ : ∃ k, R = 2 * k + 1 := by
      obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.mp he; obtain ⟨r, hr⟩ := hR; exact ⟨r + n, by push_cast at hr; linarith⟩
    simp only [thP, he, ite_false]
    rw [show -(2 * k + 1) / 2 = -k - 1 by omega, show (2 * k + 1) / 2 = k by omega, Chebyshev.U_neg_sub_one,
      show -k - 1 - 1 = -k - 2 by ring, Chebyshev.U_neg_sub_two]
    ring

/-! ### The first trace -/

lemma gA_zero (k : ℕ) : ∃ c : ℚ, c ≠ 0 ∧ gA 0 k = C c * Chebyshev.U ℚ k := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by simp [gA]⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * (k + 1), by positivity, ?_⟩
    rw [gA_succ, h]
    have h1 := U_first k
    have h2 := Chebyshev.U_add_one ℚ k
    simp only [derivative_mul, derivative_C, C_mul, C_add, C_1, C_eq_natCast]
    push_cast at h1 h2 ⊢
    linear_combination (-C c) * h1 - C c * ((k : ℚ[X]) + 1) * h2

lemma gC_zero (k : ℕ) : ∃ c : ℚ, c ≠ 0 ∧ gC 0 k = C c * (Chebyshev.U ℚ k + Chebyshev.U ℚ (k - 1)) := by
  induction k with
  | zero => exact ⟨1, one_ne_zero, by simp [gC]⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * (k + 1 / 2), by positivity, ?_⟩
    rw [gC_succ, h]
    have h1 := W_first k
    have h2 := Chebyshev.U_add_one ℚ k
    rw [derivative_mul, derivative_C]
    simp only [C_mul, C_add, C_eq_natCast]
    push_cast at h1 h2 ⊢
    rw [show (k : ℤ) + 1 - 1 = k by ring]
    linear_combination (-(1 + X) * C c) * h1 - C c * ((k : ℚ[X]) + C (1 / 2)) * h2 - C c * X * Chebyshev.U ℚ k * C_half +
      C c * Chebyshev.U ℚ (k - 1) * C_half

lemma U_mul_step (a : ℕ) : ∀ b : ℤ, Chebyshev.U ℚ (a + 1) * Chebyshev.U ℚ b - Chebyshev.U ℚ a * Chebyshev.U ℚ (b - 1) = Chebyshev.U ℚ (a + b + 1) := by
  induction a with
  | zero => intro b; have := Chebyshev.U_add_one ℚ b; simp only [Nat.cast_zero, zero_add, Chebyshev.U_one, Chebyshev.U_zero]; linear_combination -this
  | succ a ih =>
    intro b
    have h1 := Chebyshev.U_add_two ℚ a
    have h2 := Chebyshev.U_add_one ℚ b
    have h3 := ih (b + 1)
    push_cast
    rw [show (a : ℤ) + 1 + 1 = a + 2 by ring, show (a : ℤ) + 1 + b + 1 = a + (b + 1) + 1 by ring, ← h3, show b + 1 - 1 = b by ring]
    linear_combination Chebyshev.U ℚ b * h1 - Chebyshev.U ℚ (a + 1) * h2

lemma U_mul (a : ℕ) : ∀ b : ℤ, Chebyshev.U ℚ a * Chebyshev.U ℚ b = ∑ i ∈ Finset.range (a + 1), Chebyshev.U ℚ (b - a + 2 * i) := by
  induction a with
  | zero => intro b; simp
  | succ a ih =>
    intro b
    have h := U_mul_step a b
    rw [ih (b - 1)] at h
    rw [Finset.sum_range_succ]
    push_cast
    rw [show b - ((a : ℤ) + 1) + 2 * (a + 1) = a + b + 1 by ring, ← h]
    have : ∀ i : ℕ, b - ((a : ℤ) + 1) + 2 * i = b - 1 - a + 2 * i := fun i => by ring
    simp only [this]
    ring

/-! ### Independence, and the coefficients of the modes -/

/-- Functions with different orders of vanishing at `1` are independent. -/
lemma indep_aux {K : Type*} [Field K] {β : K[X]} (h0 : β ≠ 0) (h1 : β.eval 1 = 0) (m : ℕ) :
    ∀ (E : ℕ → K[X]) (c : ℕ → K), (∀ j < m, (E j).eval 1 ≠ 0) → ∑ j ∈ Finset.range m, C (c j) * (β ^ j * E j) = 0 → ∀ j < m, c j = 0 := by
  induction m with
  | zero => intro E c _ _ j hj; omega
  | succ m ih =>
    intro E c hE h
    rw [Finset.sum_range_succ'] at h
    have e : ∑ j ∈ Finset.range m, C (c (j + 1)) * (β ^ (j + 1) * E (j + 1)) = β * ∑ j ∈ Finset.range m, C (c (j + 1)) * (β ^ j * E (j + 1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e] at h
    have hc0 : c 0 = 0 := by
      have h2 := congrArg (eval 1) h
      simp only [eval_add, eval_mul, h1, eval_C, zero_mul, zero_add, pow_zero, one_mul, eval_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_right (hE 0 (Nat.succ_pos m))
    rw [hc0] at h
    simp only [C_0, zero_mul, add_zero] at h
    have h3 := ih (fun j => E (j + 1)) (fun j => c (j + 1)) (fun j hj => hE (j + 1) (by omega)) ((mul_eq_zero.mp h).resolve_left h0)
    intro j hj
    rcases j with _ | j
    · exact hc0
    · exact h3 j (by omega)

lemma aP_one (m j : ℕ) : (aP m j).eval 1 ≠ 0 := (gA_eval_one_pos _ _).ne'

lemma cP_one (dn j : ℕ) : (cP dn j).eval 1 ≠ 0 := by
  unfold cP; split_ifs
  · exact (gA_eval_one_pos _ _).ne'
  · exact (gC_eval_one_pos _ _).ne'

lemma bP_ne (dn : ℕ) : bP dn ≠ 0 := by
  intro h; have := congrArg (eval 0) h; unfold bP at this; split_ifs at this <;> simp at this

lemma bP_one (dn : ℕ) : (bP dn).eval 1 = 0 := by unfold bP; split_ifs <;> simp

/-- The traces are independent over every field that contains `ℚ`. -/
lemma tP_indep {K : Type*} [Field K] [Algebra ℚ K] (m dn : ℕ) (c : ℕ → K)
    (h : ∑ j ∈ Finset.range m, C (c j) * (tP m dn j).map (algebraMap ℚ K) = 0) : ∀ j < m, c j = 0 := by
  have hv : ∀ p : ℚ[X], (p.map (algebraMap ℚ K)).eval 1 = algebraMap ℚ K (p.eval 1) := fun p => by
    rw [eval_map, ← map_one (algebraMap ℚ K), eval₂_at_apply]
  refine indep_aux (β := (bP dn).map (algebraMap ℚ K)) ?_ ?_ m (fun j => (aP m j * cP dn j).map (algebraMap ℚ K)) c ?_ ?_
  · exact (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr (bP_ne dn)
  · rw [hv, bP_one, map_zero]
  · intro j _
    rw [hv, eval_mul]
    exact (_root_.map_ne_zero _).mpr (mul_ne_zero (aP_one m j) (cP_one dn j))
  · simpa only [tP, Polynomial.map_mul, Polynomial.map_pow] using h

lemma xc_ne {m dn j : ℕ} (hi : Even dn → 2 * m ≤ dn) (hj : j + 1 < m) : xc m dn j ≠ 0 := by
  have h1 : ((m : ℚ) - 1 - j) ≠ 0 := by
    have : ((j + 1 : ℕ) : ℚ) < m := by exact_mod_cast hj
    push_cast at this; linarith
  unfold xc; split_ifs with he
  · have h2 : ((dn : ℚ) / 2 - 1 - j) ≠ 0 := by
      have : ((2 * (j + 1) : ℕ) : ℚ) < dn := by exact_mod_cast (show 2 * (j + 1) < dn by have := hi he; omega)
      push_cast at this; linarith
    positivity
  · have h2 : (((dn : ℚ) - 1) / 2 - (j + 1 / 2)) ≠ 0 := by
      intro h
      have : (dn : ℚ) = ((2 * (j + 1) : ℕ) : ℚ) := by push_cast; linarith
      have : dn = 2 * (j + 1) := by exact_mod_cast this
      exact he ⟨j + 1, by omega⟩
    positivity

/-- The span of the free modes. -/
noncomputable def modes (m dn : ℕ) : Submodule ℚ ℚ[X] := Submodule.span ℚ ((freeFreq m dn).image fun R : ℕ => thP dn R : Finset ℚ[X])

lemma freeFreq_even {m dn R : ℕ} (hR : R ∈ freeFreq m dn) : Even ((R : ℤ) - dn) := by
  simp only [freeFreq, Finset.mem_image, Finset.mem_range] at hR
  obtain ⟨j, _, rfl⟩ := hR
  rw [Int.even_iff]; omega

lemma thP_mem {m dn i : ℕ} (hi : i < m) : thP dn ((dn : ℤ) - 2 * m + 2 + 4 * i) ∈ modes m dn := by
  have hm : ((dn : ℤ) - 2 * m + 2 + 4 * i).natAbs ∈ freeFreq m dn := Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have h : thP dn (((dn : ℤ) - 2 * m + 2 + 4 * i).natAbs : ℤ) ∈ modes m dn :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, hm, rfl⟩))
  rcases Int.natAbs_eq ((dn : ℤ) - 2 * m + 2 + 4 * i) with e | e
  · rw [e]; simpa using h
  · rw [e, thP_neg (freeFreq_even hm)]; exact Submodule.neg_mem _ h

lemma tP_zero_mem {m dn : ℕ} (hm : 1 ≤ m) (hi : Even dn → 2 * m ≤ dn) : tP m dn 0 ∈ modes m dn := by
  obtain ⟨c, _, h1⟩ := gA_zero (m - 1)
  have hsm : ∀ (q : ℚ) (p : ℚ[X]), p ∈ modes m dn → C q * p ∈ modes m dn := fun q p hp => by
    rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hp
  by_cases he : Even dn
  · obtain ⟨d, _, h2⟩ := gA_zero (dn / 2 - 1)
    have hd : 2 * m ≤ dn := hi he
    have e : tP m dn 0 = C (c * d) * ∑ i ∈ Finset.range (m - 1 + 1), Chebyshev.U ℚ (((dn / 2 - 1 : ℕ) : ℤ) - (m - 1 : ℕ) + 2 * i) := by
      rw [← U_mul]; simp only [tP, aP, cP, he, ite_true, Nat.sub_zero, h1, h2, pow_zero, C_mul]; ring
    rw [e]
    refine hsm _ _ (Submodule.sum_mem _ fun i hi' => ?_)
    have h := thP_mem (dn := dn) (show i < m by have := Finset.mem_range.mp hi'; omega)
    simp only [thP, he, ite_true] at h
    convert h using 2
    obtain ⟨n, rfl⟩ := he
    omega
  · obtain ⟨d, _, h2⟩ := gC_zero (dn / 2)
    have e : tP m dn 0 = C (c * d) * ∑ i ∈ Finset.range (m - 1 + 1), (Chebyshev.U ℚ (((dn / 2 : ℕ) : ℤ) - (m - 1 : ℕ) + 2 * i) +
        Chebyshev.U ℚ (((dn / 2 : ℕ) : ℤ) - 1 - (m - 1 : ℕ) + 2 * i)) := by
      rw [Finset.sum_add_distrib, ← U_mul, ← U_mul]
      simp only [tP, aP, cP, he, ite_false, Nat.sub_zero, h1, h2, pow_zero, C_mul]; ring
    rw [e]
    refine hsm _ _ (Submodule.sum_mem _ fun i hi' => ?_)
    have h := thP_mem (dn := dn) (show i < m by have := Finset.mem_range.mp hi'; omega)
    simp only [thP, he, ite_false] at h
    obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.mp he
    convert h using 3 <;> omega

lemma dOp_mem {m dn : ℕ} {p : ℚ[X]} (hp : p ∈ modes m dn) : dOp dn p ∈ modes m dn := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    rw [thP_eigen (freeFreq_even hR), ← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  | zero => simp [dOp]
  | add x y _ _ hx hy => convert Submodule.add_mem _ hx hy using 1; simp only [dOp, derivative_add]; ring
  | smul a x _ hx => convert Submodule.smul_mem _ a hx using 1; simp only [dOp, smul_eq_C_mul, derivative_C_mul]; ring

lemma tP_mem {m dn : ℕ} (hm : 1 ≤ m) (hi : Even dn → 2 * m ≤ dn) (j : ℕ) : j < m → tP m dn j ∈ modes m dn := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases j with _ | j
    · exact tP_zero_mem hm hi
    · have h := tP_tri hi (show j < m by omega)
      have hsm : ∀ (q : ℚ) (p : ℚ[X]), p ∈ modes m dn → C q * p ∈ modes m dn := fun q p hp => by
        rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hp
      have h1 : C (xc m dn j) * tP m dn (j + 1) ∈ modes m dn := by
        rw [show C (xc m dn j) * tP m dn (j + 1) = dOp dn (tP m dn j) - C (yc m dn j) * tP m dn j - C (zc m dn j) * tP m dn (j - 1) by
          rw [h]; ring]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (dOp_mem (ih j (by omega) (by omega))) (hsm _ _ (ih j (by omega) (by omega))))
          (hsm _ _ (ih (j - 1) (by omega) (by omega)))
      have h2 := hsm (xc m dn j)⁻¹ _ h1
      rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ (xc_ne hi hj), C_1, one_mul] at h2

/-- Every free mode is a rational combination of the traces. -/
lemma exists_coeff {m dn R : ℕ} (hm : 1 ≤ m) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) :
    ∃ c : ℕ → ℚ, ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R := by
  have hli : LinearIndependent ℚ fun j : Fin m => tP m dn j := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h := tP_indep (K := ℚ) m dn (fun i => if h : i < m then g ⟨i, h⟩ else 0) (by
      rw [Finset.sum_range]
      simpa [smul_eq_C_mul] using hg) j j.2
    simpa using h
  have hle : Submodule.span ℚ (Set.range fun j : Fin m => tP m dn j) ≤ modes m dn :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact tP_mem hm hi j j.2)
  have : FiniteDimensional ℚ (modes m dn) := FiniteDimensional.span_finset ℚ _
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
    refine (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans ?_)
    exact Finset.card_image_le.trans (by simp))
  have hmem : thP dn R ∈ modes m dn := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨R, hR, rfl⟩))
  rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨g, hg⟩ := hmem
  refine ⟨fun i => if h : i < m then g ⟨i, h⟩ else 0, ?_⟩
  rw [Finset.sum_range, ← hg]
  exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_C_mul]

/-- A family with the same tridiagonal relations inherits the eigenvector. -/
lemma transfer {m dn R : ℕ} (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) {c : ℕ → ℚ}
    (hc : ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R) (G : ℕ → ℚ[X]) :
    ∑ j ∈ Finset.range m, C (c j) * (C (xc m dn j) * G (j + 1) + C (yc m dn j) * G j + C (zc m dn j) * G (j - 1)) =
      C (((R : ℚ) / 2) ^ 2) * ∑ j ∈ Finset.range m, C (c j) * G j := by
  set e : ℕ → ℚ := fun j => (if j = 0 then 0 else c (j - 1) * xc m dn (j - 1)) + c j * yc m dn j + (if j + 1 < m then c (j + 1) * zc m dn (j + 1) else 0) with he
  have hx : ∀ j, j + 1 = m → xc m dn j = 0 := by
    intro j hj; subst hj; unfold xc; split_ifs <;> · push_cast; ring
  have hz : zc m dn 0 = 0 := by simp [zc]
  have key : ∀ G : ℕ → ℚ[X], ∑ j ∈ Finset.range m, C (c j) * (C (xc m dn j) * G (j + 1) + C (yc m dn j) * G j + C (zc m dn j) * G (j - 1)) =
      ∑ j ∈ Finset.range m, C (e j) * G j := by
    intro G
    rcases m with _ | m
    · simp
    simp only [he, C_add, add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_range_succ, Finset.sum_range_succ', hx m rfl]
        simp [mul_assoc]
      · exact Finset.sum_congr rfl fun j _ => by rw [C_mul]; ring
    · rw [Finset.sum_range_succ', Finset.sum_range_succ, hz]
      simp only [C_0, zero_mul, mul_zero, add_zero, lt_irrefl, ite_false]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (by have := Finset.mem_range.mp hj; omega), C_mul, Nat.add_sub_cancel]; ring
  have h1 : ∑ j ∈ Finset.range m, C (e j) * tP m dn j = C (((R : ℚ) / 2) ^ 2) * ∑ j ∈ Finset.range m, C (c j) * tP m dn j := by
    rw [← key, hc]
    have h2 := thP_eigen (dn := dn) (freeFreq_even hR)
    rw [Int.cast_natCast] at h2
    rw [← h2, ← hc]
    have hlin : ∀ (s : Finset ℕ), dOp dn (∑ j ∈ s, C (c j) * tP m dn j) = ∑ j ∈ s, C (c j) * dOp dn (tP m dn j) := by
      intro s
      simp only [dOp, derivative_sum, derivative_C_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hlin]
    exact Finset.sum_congr rfl fun j hj => by rw [tP_tri hi (Finset.mem_range.mp hj)]
  have h3 : ∀ j < m, e j - ((R : ℚ) / 2) ^ 2 * c j = 0 := by
    refine tP_indep (K := ℚ) m dn (fun j => e j - ((R : ℚ) / 2) ^ 2 * c j) ?_
    simp only [Algebra.algebraMap_self, Polynomial.map_id, C_sub, C_mul, sub_mul, Finset.sum_sub_distrib]
    rw [h1, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show e j = ((R : ℚ) / 2) ^ 2 * c j by linear_combination h3 j (Finset.mem_range.mp hj), C_mul]; ring

end ZeroWaves
