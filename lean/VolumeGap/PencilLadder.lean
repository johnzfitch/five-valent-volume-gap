/-
Helpers for `VolumeGap.Pencil`: the ladder operators `Z`, `P = J₊`, `M = J₋` of an angular momentum on a
complex vector space, the series `∑ χ_k M^k P^k` of the extremal projector, and Chu-Vandermonde.
-/
import Mathlib

namespace VolumeGap

namespace PencilAux

open Finset

/-! ### The coefficients -/

/-- `χ_k = (-1)^k / (k! (c)_k)`. -/
noncomputable def chi (c : ℝ) (k : ℕ) : ℝ :=
  (-1) ^ k / ((k.factorial : ℝ) * ∏ i ∈ range k, (c + i))

lemma poch_pos {c : ℝ} (hc : 0 < c) (k : ℕ) : 0 < ∏ i ∈ range k, (c + i) :=
  prod_pos fun i _ => by positivity

lemma poch_shift (c : ℝ) (k : ℕ) :
    c * ∏ i ∈ range k, (c + 1 + i) = (∏ i ∈ range k, (c + i)) * (c + k) := by
  rw [← prod_range_succ (fun i : ℕ => c + (i : ℝ)), prod_range_succ']
  push_cast
  rw [add_zero, mul_comm]
  congr 1
  exact prod_congr rfl fun i _ => by ring

@[simp] lemma chi_zero (c : ℝ) : chi c 0 = 1 := by simp [chi]

lemma chi_succ {c : ℝ} (hc : 0 < c) (k : ℕ) : chi c (k + 1) * (((k : ℝ) + 1) * (c + k)) = -chi c k := by
  have h1 := (poch_pos hc k).ne'
  have h2 : c + k ≠ 0 := by positivity
  have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [chi, chi, prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

lemma chi_shift {c : ℝ} (hc : 0 < c) (k : ℕ) : c * chi c k = (c + k) * chi (c + 1) k := by
  have h1 := (poch_pos hc k).ne'
  have h2 := (poch_pos (by positivity : 0 < c + 1) k).ne'
  have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h := poch_shift c k
  rw [chi, chi]
  field_simp
  linear_combination h

/-- Chu-Vandermonde. -/
lemma chu_vandermonde (r : ℕ) : ∀ b c : ℝ, 0 < c →
    ∑ k ∈ range (r + 1), (-1) ^ k * (r.choose k : ℝ) *
      ((∏ i ∈ range k, (b + i)) / ∏ i ∈ range k, (c + i)) =
      (∏ i ∈ range r, (c - b + i)) / ∏ i ∈ range r, (c + i) := by
  induction r with
  | zero => intro b c _; simp
  | succ r ih =>
    intro b c hc
    have e : ∀ x : ℝ, ∀ k : ℕ, ∏ i ∈ range (k + 1), (x + i) = x * ∏ i ∈ range k, (x + 1 + i) :=
      fun x k => by rw [poch_shift, prod_range_succ]
    have h1 := ih b c hc
    have h2 := ih (b + 1) (c + 1) (by positivity)
    have key : ∑ k ∈ range (r + 1 + 1), (-1) ^ k * ((r + 1).choose k : ℝ) *
        ((∏ i ∈ range k, (b + i)) / ∏ i ∈ range k, (c + i)) =
        (∑ k ∈ range (r + 1), (-1) ^ k * (r.choose k : ℝ) *
          ((∏ i ∈ range k, (b + i)) / ∏ i ∈ range k, (c + i))) -
        b / c * ∑ k ∈ range (r + 1), (-1) ^ k * (r.choose k : ℝ) *
          ((∏ i ∈ range k, (b + 1 + i)) / ∏ i ∈ range k, (c + 1 + i)) := by
      have h3 : ∑ k ∈ range (r + 1), (-1) ^ k * (r.choose k : ℝ) *
          ((∏ i ∈ range k, (b + i)) / ∏ i ∈ range k, (c + i)) =
          ∑ k ∈ range (r + 1 + 1), (-1) ^ k * (r.choose k : ℝ) *
          ((∏ i ∈ range k, (b + i)) / ∏ i ∈ range k, (c + i)) := by
        rw [sum_range_succ _ (r + 1)]; simp
      rw [h3, sum_range_succ', sum_range_succ' _ (r + 1), mul_sum, add_sub_right_comm,
        ← sum_sub_distrib]
      congr 1
      · refine sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, e b, e c]
        have := (poch_pos (by positivity : 0 < c + 1) k).ne'
        push_cast
        field_simp
        ring
      · simp
    rw [key, h1, h2]
    have p1 := (poch_pos hc r).ne'
    have p2 := (poch_pos (by positivity : 0 < c + 1) r).ne'
    have p3 : c + r ≠ 0 := by positivity
    have e1 : ∏ i ∈ range r, (c + 1 - (b + 1) + i) = ∏ i ∈ range r, (c - b + i) :=
      prod_congr rfl fun i _ => by ring
    have e2 := poch_shift c r
    have e3 : ∏ i ∈ range r, (c + 1 + i) = (∏ i ∈ range r, (c + i)) * (c + r) / c := by
      rw [← e2]; field_simp
    rw [e1, e3, prod_range_succ, prod_range_succ]
    field_simp
    ring

lemma cast_descFactorial_prod (r k : ℕ) : ((r.descFactorial k : ℕ) : ℝ) = ∏ i ∈ range k, ((r : ℝ) - i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, prod_range_succ, ← ih]
    rcases le_or_gt k r with h | h
    · push_cast [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_eq_zero_iff_lt.2 h]; simp

/-- The scalar of the series on a total spin. -/
lemma chi_sum {c : ℝ} (hc : 0 < c) (b : ℝ) {r N : ℕ} (hr : r < N) :
    ∑ k ∈ range N, chi c k * ∏ i ∈ range k, (((r : ℝ) - i) * (b + i)) =
      (∏ i ∈ range r, (c - b + i)) / ∏ i ∈ range r, (c + i) := by
  rw [← chu_vandermonde r b c hc]
  symm
  refine sum_subset_zero_on_sdiff (range_subset_range.2 hr) (fun k hk => ?_) fun k _ => ?_
  · have : r < k := by simp at hk; omega
    rw [prod_mul_distrib, ← cast_descFactorial_prod, Nat.descFactorial_eq_zero_iff_lt.2 this]
    simp
  · rw [prod_mul_distrib, ← cast_descFactorial_prod, Nat.descFactorial_eq_factorial_mul_choose, chi]
    have h1 := (poch_pos hc k).ne'
    have h3 : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp

/-! ### The ladder -/

section Ladder

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The relations of `Z = J_z`, `P = J₊`, `M = J₋`. -/
structure Sl2 (Z P M : Module.End ℂ E) : Prop where
  zp : ∀ x, Z (P x) = P (Z x) + P x
  zm : ∀ x, Z (M x) = M (Z x) - M x
  pm : ∀ x, P (M x) = M (P x) + (2 : ℂ) • Z x

variable {Z P M : Module.End ℂ E}

lemma psucc (A : Module.End ℂ E) (k : ℕ) (x : E) : (A ^ (k + 1)) x = A ((A ^ k) x) := by
  rw [pow_succ', Module.End.mul_apply]

lemma psucc' (A : Module.End ℂ E) (k : ℕ) (x : E) : (A ^ (k + 1)) x = (A ^ k) (A x) := by
  rw [pow_succ, Module.End.mul_apply]

lemma Sl2.weight_up (h : Sl2 Z P M) {x : E} {m : ℂ} (hx : Z x = m • x) (k : ℕ) :
    Z ((P ^ k) x) = (m + k) • (P ^ k) x := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [psucc, h.zp, ih, map_smul]; push_cast; module

lemma Sl2.weight_down (h : Sl2 Z P M) {x : E} {m : ℂ} (hx : Z x = m • x) (k : ℕ) :
    Z ((M ^ k) x) = (m - k) • (M ^ k) x := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [psucc, h.zm, ih, map_smul]; push_cast; module

/-- `J₊ J₋^(k+1) = J₋^(k+1) J₊ + (k + 1) (2m - k) J₋^k` on the weight `m`. -/
lemma Sl2.raise_pow (h : Sl2 Z P M) {x : E} {m : ℂ} (hx : Z x = m • x) (k : ℕ) :
    P ((M ^ (k + 1)) x) = (M ^ (k + 1)) (P x) + (((k : ℂ) + 1) * (2 * m - k)) • (M ^ k) x := by
  induction k with
  | zero => simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, h.pm, hx]; push_cast; module
  | succ k ih =>
    rw [psucc M (k + 1), h.pm, ih, h.weight_down hx, map_add, map_smul, ← psucc, ← psucc]
    push_cast; module

/-- The series of the extremal projector. -/
noncomputable def ser (P M : Module.End ℂ E) (c : ℝ) (N : ℕ) (x : E) : E :=
  ∑ k ∈ range N, ((chi c k : ℝ) : ℂ) • (M ^ k) ((P ^ k) x)

/-- `J₊` telescopes the series. -/
lemma Sl2.raise_ser (h : Sl2 Z P M) {c : ℝ} (hc : 0 < c) {x : E} {m : ℂ} (hx : Z x = m • x) {N : ℕ}
    (hN : (P ^ N) x = 0) :
    P (ser P M c N x) = ((c - 2 * m - 2) / c) • ser P M (c + 1) N (P x) := by
  set t : ℕ → E := fun k => (((chi c k : ℝ) : ℂ) * (k * (2 * m + k + 1))) • (M ^ (k - 1)) ((P ^ k) x)
    with ht
  have h1 : ∀ k, P (((chi c k : ℝ) : ℂ) • (M ^ k) ((P ^ k) x)) =
      ((chi c k : ℝ) : ℂ) • (M ^ k) ((P ^ (k + 1)) x) + t k := by
    intro k
    cases k with
    | zero => simp [ht]
    | succ k =>
      rw [map_smul, h.raise_pow (h.weight_up hx (k + 1)), psucc P (k + 1), ht]
      simp only [Nat.add_sub_cancel]
      push_cast; module
  have h2 : ∑ k ∈ range N, t k = ∑ k ∈ range N, t (k + 1) := by
    have a1 := sum_range_succ t N
    have a2 := sum_range_succ' t N
    have a3 : t N = 0 := by simp [ht, hN]
    have a4 : t 0 = 0 := by simp [ht]
    rw [a3, add_zero] at a1
    rw [a4, add_zero] at a2
    rw [← a1, a2]
  rw [ser, map_sum, sum_congr rfl fun k _ => h1 k, sum_add_distrib, h2, ← sum_add_distrib, ser, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  have c1 : ((chi c (k + 1) : ℝ) : ℂ) * (((k : ℂ) + 1) * (c + k)) = -((chi c k : ℝ) : ℂ) := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (chi_succ hc k)
  have c2 : (c : ℂ) * ((chi c k : ℝ) : ℂ) = (c + k) * ((chi (c + 1) k : ℝ) : ℂ) := by
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (chi_shift hc k)
  have c3 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have c4 : (c : ℂ) + k ≠ 0 := by
    have : c + k ≠ 0 := by positivity
    exact_mod_cast this
  simp only [ht, Nat.add_sub_cancel]
  rw [← psucc', smul_smul, ← add_smul]
  congr 1
  have c5 : ((chi c (k + 1) : ℝ) : ℂ) * ((k : ℂ) + 1) = -((chi c k : ℝ) : ℂ) / (c + k) := by
    rw [eq_div_iff c4, ← c1]; ring
  have c6 : ((chi (c + 1) k : ℝ) : ℂ) = c * ((chi c k : ℝ) : ℂ) / (c + k) := by
    rw [eq_div_iff c4, c2]; ring
  rw [c6]
  push_cast
  rw [← mul_assoc, c5]
  field_simp
  ring

/-- The series fixes the vectors that `J₊` annihilates. -/
lemma ser_fix (c : ℝ) {N : ℕ} (hN : 0 < N) {x : E} (hx : P x = 0) : ser P M c N x = x := by
  rw [ser, sum_eq_single_of_mem 0 (mem_range.2 hN)]
  · simp
  · intro k _ hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Nat.succ_eq_add_one, psucc' P, hx]; simp

lemma Sl2.weight_ser (h : Sl2 Z P M) (c : ℝ) (N : ℕ) {x : E} {m : ℂ} (hx : Z x = m • x) :
    Z (ser P M c N x) = m • ser P M c N x := by
  rw [ser, map_sum, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_smul, h.weight_down (h.weight_up hx k) k]; module

/-- `J₋^k J₊^k` on a total spin. -/
lemma Sl2.pow_casimir (h : Sl2 Z P M) {x : E} {m g : ℂ} (hx : Z x = m • x)
    (hC : M (P x) = (g * (g + 1) - m * (m + 1)) • x) (k : ℕ) :
    M (P ((P ^ k) x)) = ((g - m - k) * (g + m + 1 + k)) • (P ^ k) x := by
  induction k with
  | zero => simp only [pow_zero, Module.End.one_apply, hC]; push_cast; congr 1; ring
  | succ k ih =>
    have h1 := h.pm (P ((P ^ k) x))
    rw [ih, map_smul, ← psucc, h.weight_up hx] at h1
    rw [eq_sub_of_add_eq h1.symm]
    push_cast; module

lemma Sl2.pow_pow (h : Sl2 Z P M) {x : E} {m g : ℂ} (hx : Z x = m • x)
    (hC : M (P x) = (g * (g + 1) - m * (m + 1)) • x) (k : ℕ) :
    (M ^ k) ((P ^ k) x) = (∏ i ∈ range k, ((g - m - i) * (g + m + 1 + i))) • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [psucc' M, psucc P, h.pow_casimir hx hC, map_smul, ih, prod_range_succ]; module

end Ladder

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Z P M : Module.End ℂ E}

/-- `‖J₋ y‖² = 2 w ‖y‖²` on a highest-weight vector. -/
lemma Sl2.norm_lower (h : Sl2 Z P M) (hadj : ∀ x y, inner ℂ (P x) y = inner ℂ x (M y)) {y : E} {w : ℝ}
    (hy : Z y = (w : ℂ) • y) (hP : P y = 0) : ‖M y‖ ^ 2 = 2 * w * ‖y‖ ^ 2 := by
  have h1 : inner ℂ (M y) (M y) = ((2 * w : ℝ) : ℂ) * inner ℂ y y := by
    rw [← hadj, h.pm, hP, map_zero, zero_add, hy, smul_smul, inner_smul_left]
    congr 1
    rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    congr 1
    exact Complex.conj_ofReal 2
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact Complex.ofReal_injective (by push_cast at h1 ⊢; exact h1)

lemma Sl2.weight_nonneg (h : Sl2 Z P M) (hadj : ∀ x y, inner ℂ (P x) y = inner ℂ x (M y)) {y : E} {w : ℝ}
    (hy : Z y = (w : ℂ) • y) (hP : P y = 0) (h0 : y ≠ 0) : 0 ≤ w := by
  have h1 := h.norm_lower hadj hy hP
  have h2 : 0 < ‖y‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
  by_contra hw
  push Not at hw
  nlinarith [sq_nonneg ‖M y‖]

/-- A highest-weight vector of weight `S / 2` is annihilated by `J₋^(S+1)`. -/
lemma Sl2.lower_pow_eq_zero (h : Sl2 Z P M) (hadj : ∀ x y, inner ℂ (P x) y = inner ℂ x (M y)) {y : E}
    {S : ℕ} (hy : Z y = ((S : ℂ) / 2) • y) (hP : P y = 0) : (M ^ (S + 1)) y = 0 := by
  by_contra h0
  have h1 := h.raise_pow hy S
  rw [hP, map_zero, zero_add, show (2 : ℂ) * (S / 2) - S = 0 by ring, mul_zero, zero_smul] at h1
  have h2 := h.weight_down hy (S + 1)
  have h3 := h.weight_nonneg hadj (w := (S : ℝ) / 2 - ((S : ℝ) + 1)) (by rw [h2]; push_cast; rfl) h1 h0
  have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  linarith

/-- The scalar of the series on a vector of weight `m` and Casimir value `g (g + 1)`. -/
theorem Sl2.ser_scalar (h : Sl2 Z P M) (hadj : ∀ x y, inner ℂ (P x) y = inner ℂ x (M y)) {x : E} {m g : ℝ}
    (hg : 0 ≤ g) (hx : Z x = (m : ℂ) • x) (h0 : x ≠ 0)
    (hC : M (P x) = ((g : ℂ) * (g + 1) - m * (m + 1)) • x) {c : ℝ} (hc : 0 < c) {N : ℕ}
    (hN : (P ^ N) x = 0) :
    ∃ r : ℕ, g = m + r ∧ ser P M c N x =
      (((∏ i ∈ range r, (c - (2 * m + r + 1) + i)) / ∏ i ∈ range r, (c + i) : ℝ) : ℂ) • x := by
  classical
  have hex : ∃ n, (P ^ n) x = 0 := ⟨N, hN⟩
  obtain ⟨r, hr⟩ : ∃ r, Nat.find hex = r + 1 := Nat.exists_eq_succ_of_ne_zero fun h1 => h0 (by
    have := Nat.find_spec hex; rw [h1] at this; simpa using this)
  have hr1 : P ((P ^ r) x) = 0 := by rw [← psucc, ← hr]; exact Nat.find_spec hex
  have hr0 : (P ^ r) x ≠ 0 := Nat.find_min hex (by omega)
  have hrN : r < N := by have := Nat.find_min' hex hN; omega
  have hw := h.weight_nonneg hadj (w := m + r) (by rw [h.weight_up hx]; push_cast; rfl) hr1 hr0
  have h2 := h.pow_casimir hx hC r
  rw [hr1, map_zero, eq_comm, smul_eq_zero, or_iff_left hr0] at h2
  have h3 : (g - m - r) * (g + m + 1 + r) = 0 := by exact_mod_cast h2
  have hgm : g = m + r := by
    rcases mul_eq_zero.1 h3 with h4 | h4 <;> linarith
  refine ⟨r, hgm, ?_⟩
  rw [← chi_sum hc _ hrN, ser, Complex.ofReal_sum, sum_smul]
  refine sum_congr rfl fun k _ => ?_
  rw [h.pow_pow hx hC, smul_smul]
  congr 1
  push_cast
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [hgm]; push_cast; ring

end Inner

end PencilAux

end VolumeGap
