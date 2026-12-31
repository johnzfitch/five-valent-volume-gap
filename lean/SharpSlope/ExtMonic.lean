/-
Monic orthogonal polynomials on a finite set of integer nodes: the polynomials behind `monicOP`,
orthogonality, uniqueness, norms, and positivity to the right of the nodes.
-/
import SharpSlope.Defs
import Mathlib.LinearAlgebra.Lagrange

namespace SharpSlope

open Finset Polynomial ThreeSpin

/-- The pairing `∑ W p q` on the nodes. -/
noncomputable def ip (N : Finset ℤ) (W : ℤ → ℚ) (p q : ℚ[X]) : ℚ :=
  ∑ y ∈ N, W y * (p.eval (y : ℚ) * q.eval (y : ℚ))

section ip
variable {N : Finset ℤ} {W : ℤ → ℚ}

theorem ip_comm (p q : ℚ[X]) : ip N W p q = ip N W q p := by
  unfold ip; exact sum_congr rfl fun y _ => by ring

theorem ip_add (p q r : ℚ[X]) : ip N W p (q + r) = ip N W p q + ip N W p r := by
  unfold ip; rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by rw [eval_add]; ring

theorem ip_sub (p q r : ℚ[X]) : ip N W p (q - r) = ip N W p q - ip N W p r := by
  unfold ip; rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by rw [eval_sub]; ring

theorem ip_C (c : ℚ) (p q : ℚ[X]) : ip N W p (C c * q) = c * ip N W p q := by
  unfold ip; rw [mul_sum]; exact sum_congr rfl fun y _ => by rw [eval_mul, eval_C]; ring

theorem ip_X (p q : ℚ[X]) : ip N W (X * p) q = ip N W p (X * q) := by
  unfold ip; exact sum_congr rfl fun y _ => by simp only [eval_mul, eval_X]; ring

theorem ip_congr {W' : ℤ → ℚ} (h : ∀ y ∈ N, W y = W' y) (p q : ℚ[X]) :
    ip N W p q = ip N W' p q := by
  unfold ip; exact sum_congr rfl fun y hy => by rw [h y hy]

theorem ip_self_eq_zero (hW : ∀ y ∈ N, 0 < W y) {p : ℚ[X]} (h : ip N W p p = 0) :
    ∀ y ∈ N, p.eval (y : ℚ) = 0 := by
  intro y hy
  have := (sum_eq_zero_iff_of_nonneg fun y hy =>
    mul_nonneg (hW y hy).le (mul_self_nonneg (p.eval (y : ℚ)))).1 h y hy
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (hW y hy).ne'
  · exact mul_self_eq_zero.1 h

theorem ip_self_nonneg (hW : ∀ y ∈ N, 0 ≤ W y) (p : ℚ[X]) : 0 ≤ ip N W p p :=
  sum_nonneg fun y hy => mul_nonneg (hW y hy) (mul_self_nonneg _)

end ip

/-- A polynomial of degree less than the number of its zeros is zero. -/
theorem poly_eq_zero {N : Finset ℤ} {p : ℚ[X]} (hd : p.degree < N.card)
    (h : ∀ y ∈ N, p.eval (y : ℚ) = 0) : p = 0 := by
  refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero
    (N.map ⟨fun y : ℤ => (y : ℚ), Int.cast_injective⟩) (by rwa [card_map]) ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_map.1 hx
  exact h y hy

/-- `p` is the monic orthogonal polynomial of degree `j`. -/
structure IsOP (N : Finset ℤ) (W : ℤ → ℚ) (j : ℕ) (p : ℚ[X]) : Prop where
  monic : p.Monic
  deg : p.natDegree = j
  orth : ∀ q : ℚ[X], q.degree < j → ip N W p q = 0

theorem IsOP.degree {N : Finset ℤ} {W : ℤ → ℚ} {j : ℕ} {p : ℚ[X]} (h : IsOP N W j p) :
    p.degree = j := by rw [degree_eq_natDegree h.monic.ne_zero, h.deg]

theorem IsOP.sub_degree {N N' : Finset ℤ} {W W' : ℤ → ℚ} {j : ℕ} {p q : ℚ[X]} (hp : IsOP N W j p)
    (hq : IsOP N' W' j q) : (p - q).degree < j := by
  rw [← hp.degree]
  exact degree_sub_lt_left (by rw [hp.degree, hq.degree]) hp.monic.ne_zero
    (by rw [hp.monic.leadingCoeff, hq.monic.leadingCoeff])

theorem IsOP.unique {N : Finset ℤ} {W : ℤ → ℚ} (hW : ∀ y ∈ N, 0 < W y) {j : ℕ} (hj : j ≤ N.card)
    {p q : ℚ[X]} (hp : IsOP N W j p) (hq : IsOP N W j q) : p = q := by
  have hd := hp.sub_degree hq
  have h0 : ip N W (p - q) (p - q) = 0 := by
    rw [ip_sub, ip_comm _ p, ip_comm _ q, hp.orth _ hd, hq.orth _ hd, sub_zero]
  exact sub_eq_zero.1 (poly_eq_zero (hd.trans_le (by exact_mod_cast hj)) (ip_self_eq_zero hW h0))

theorem IsOP.congr {N N' : Finset ℤ} {W W' : ℤ → ℚ} {j : ℕ} {p : ℚ[X]} (h : IsOP N W j p)
    {c : ℚ} (hc : ∀ q, ip N' W' p q = c * ip N W p q) : IsOP N' W' j p :=
  ⟨h.monic, h.deg, fun q hq => by rw [hc, h.orth q hq, mul_zero]⟩

/-- The norm of a monic orthogonal polynomial is its pairing with any monic one of its degree. -/
theorem IsOP.ip_monic {N : Finset ℤ} {W : ℤ → ℚ} {j : ℕ} {p q : ℚ[X]} (h : IsOP N W j p)
    (hq : q.Monic) (hd : q.natDegree = j) : ip N W p q = ip N W p p := by
  have : (q - p).degree < j := by
    have hq' : q.degree = j := by rw [degree_eq_natDegree hq.ne_zero, hd]
    rw [← hq']
    exact degree_sub_lt_left (by rw [h.degree, hq']) hq.ne_zero
      (by rw [h.monic.leadingCoeff, hq.leadingCoeff])
  have h2 := h.orth _ this
  rw [ip_sub] at h2; linarith

/-- The polynomials of the recurrence of `monicOP`. -/
noncomputable def opPoly (N : Finset ℤ) (W : ℤ → ℚ) : ℕ → ℚ[X]
  | 0 => 1
  | 1 => X
  | i + 2 => X * opPoly N W (i + 1) - C (normOP N W (i + 1) / normOP N W i) * opPoly N W i

theorem opPoly_succ (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) : opPoly N W (i + 2) =
    X * opPoly N W (i + 1) - C (normOP N W (i + 1) / normOP N W i) * opPoly N W i := rfl

theorem monicOP_eq_eval (N : Finset ℤ) (W : ℤ → ℚ) (x : ℤ) :
    ∀ i, monicOP N W i x = (opPoly N W i).eval (x : ℚ)
  | 0 => by simp [monicOP, opPoly]
  | 1 => by simp [monicOP, opPoly]
  | i + 2 => by
    simp only [monicOP, opPoly, eval_sub, eval_mul, eval_X, eval_C,
      ← monicOP_eq_eval N W x (i + 1), ← monicOP_eq_eval N W x i, normOP]

theorem normOP_eq_ip (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) :
    normOP N W i = ip N W (opPoly N W i) (opPoly N W i) := by
  unfold normOP ip
  exact sum_congr rfl fun y _ => by rw [monicOP_eq_eval, sq]

theorem opPoly_monic_deg (N : Finset ℤ) (W : ℤ → ℚ) :
    ∀ i, (opPoly N W i).Monic ∧ (opPoly N W i).natDegree = i
  | 0 => by simp [opPoly]
  | 1 => by simp [opPoly, monic_X]
  | i + 2 => by
    obtain ⟨m1, d1⟩ := opPoly_monic_deg N W (i + 1)
    obtain ⟨m0, d0⟩ := opPoly_monic_deg N W i
    have hm : (X * opPoly N W (i + 1)).Monic := monic_X.mul m1
    have hd : (X * opPoly N W (i + 1)).natDegree = i + 2 := by
      rw [monic_X.natDegree_mul m1, natDegree_X, d1]; ring
    have hdeg : (X * opPoly N W (i + 1)).degree = ((i + 2 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
    have hlt : (C (normOP N W (i + 1) / normOP N W i) * opPoly N W i).degree <
        (X * opPoly N W (i + 1)).degree := by
      rw [hdeg]
      refine lt_of_le_of_lt (b := ((i : ℕ) : WithBot ℕ)) ?_ (by exact_mod_cast (by omega : i < i + 2))
      refine degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans d0.le)
    refine ⟨by unfold opPoly; exact hm.sub_of_left hlt, ?_⟩
    unfold opPoly
    exact natDegree_eq_of_degree_eq_some (by rw [degree_sub_eq_left_of_degree_lt hlt, hdeg])

theorem opPoly_monic (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) : (opPoly N W i).Monic :=
  (opPoly_monic_deg N W i).1

theorem opPoly_natDegree (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) : (opPoly N W i).natDegree = i :=
  (opPoly_monic_deg N W i).2

theorem opPoly_degree (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) : (opPoly N W i).degree = i := by
  rw [degree_eq_natDegree (opPoly_monic N W i).ne_zero, opPoly_natDegree]

theorem opPoly_eval_neg (N : Finset ℤ) (W : ℤ → ℚ) (x : ℚ) :
    ∀ i, (opPoly N W i).eval (-x) = (-1) ^ i * (opPoly N W i).eval x
  | 0 => by simp [opPoly]
  | 1 => by simp [opPoly]
  | i + 2 => by
    simp only [opPoly, eval_sub, eval_mul, eval_X, eval_C, opPoly_eval_neg N W x (i + 1),
      opPoly_eval_neg N W x i]
    ring

theorem opPoly_coeff (N : Finset ℤ) (W : ℤ → ℚ) : ∀ i, (opPoly N W (i + 1)).coeff i = 0
  | 0 => by simp [opPoly]
  | i + 1 => by
    simp only [opPoly, coeff_sub, coeff_X_mul, coeff_C_mul, opPoly_coeff N W i]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [opPoly_natDegree]; omega)]
    simp

theorem coeff_self {N : Finset ℤ} {W : ℤ → ℚ} {j : ℕ} {p : ℚ[X]} (h : IsOP N W j p) :
    p.coeff j = 1 := by
  have := h.monic.coeff_natDegree; rwa [h.deg] at this

/-- An even positive weight on a symmetric set of nodes. -/
structure EvenW (N : Finset ℤ) (W : ℤ → ℚ) : Prop where
  neg_mem : ∀ y ∈ N, -y ∈ N
  even : ∀ y ∈ N, W (-y) = W y
  pos : ∀ y ∈ N, 0 < W y

namespace EvenW
variable {N : Finset ℤ} {W : ℤ → ℚ}

theorem ip_X_self (h : EvenW N W) (i : ℕ) :
    ip N W (opPoly N W i) (X * opPoly N W i) = 0 := by
  have key : ip N W (opPoly N W i) (X * opPoly N W i) =
      -ip N W (opPoly N W i) (X * opPoly N W i) := by
    conv_lhs => unfold ip
    unfold ip
    rw [← sum_neg_distrib]
    refine sum_nbij' (fun y => -y) (fun y => -y) h.neg_mem h.neg_mem (by simp) (by simp) ?_
    intro y hy
    rw [h.even y hy]
    push_cast
    simp only [eval_mul, eval_X, opPoly_eval_neg]
    have : ((-1 : ℚ) ^ i) * (-1) ^ i = 1 := by rw [← mul_pow]; simp
    linear_combination (-(W y) * y * (opPoly N W i).eval (y : ℚ) ^ 2) * this
  linarith

/-- A polynomial of degree at most `i` is a multiple of the monic one plus a polynomial of lower degree. -/
theorem split_deg {p q : ℚ[X]} {i : ℕ} (hp : p.Monic) (hd : p.natDegree = i)
    (hq : q.degree < ((i + 1 : ℕ) : WithBot ℕ)) : (q - C (q.coeff i) * p).degree < i := by
  rw [degree_lt_iff_coeff_zero] at hq ⊢
  intro m hm
  rw [coeff_sub, coeff_C_mul]
  rcases hm.eq_or_lt with hm | hm
  · have := hp.coeff_natDegree; rw [hd] at this; rw [← hm, this]; ring
  · rw [hq m (by omega), coeff_eq_zero_of_natDegree_lt (p := p) (n := m) (by omega)]; ring

theorem orth_step (h : EvenW N W) {i : ℕ}
    (h0 : ∀ q : ℚ[X], q.degree < i → ip N W (opPoly N W i) q = 0)
    (h1 : ∀ q : ℚ[X], q.degree < ((i + 1 : ℕ) : WithBot ℕ) → ip N W (opPoly N W (i + 1)) q = 0) :
    ∀ q : ℚ[X], q.degree < ((i + 2 : ℕ) : WithBot ℕ) → ip N W (opPoly N W (i + 2)) q = 0 := by
  have e : ∀ q, ip N W (opPoly N W (i + 2)) q = ip N W (opPoly N W (i + 1)) (X * q) -
      normOP N W (i + 1) / normOP N W i * ip N W (opPoly N W i) q := by
    intro q
    rw [ip_comm, opPoly_succ, ip_sub, ip_C, ip_comm q, ip_X, ip_comm q]
  have hX : ∀ q : ℚ[X], q.degree < i → (X * q).degree < ((i + 1 : ℕ) : WithBot ℕ) := by
    intro q hq
    rw [degree_lt_iff_coeff_zero] at hq ⊢
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_X_mul]; exact hq m (by omega)
  have a1 : ip N W (opPoly N W (i + 2)) (opPoly N W (i + 1)) = 0 := by
    rw [e, h.ip_X_self, ip_comm, h1 _ (by rw [opPoly_degree]; exact_mod_cast Nat.lt_succ_self i)]
    ring
  have hxi : ip N W (opPoly N W (i + 1)) (X * opPoly N W i) = normOP N W (i + 1) := by
    rw [normOP_eq_ip]
    exact IsOP.ip_monic ⟨opPoly_monic .., opPoly_natDegree .., h1⟩ (monic_X.mul (opPoly_monic ..))
      (by rw [monic_X.natDegree_mul (opPoly_monic ..), natDegree_X, opPoly_natDegree]; ring)
  have a0 : ip N W (opPoly N W (i + 2)) (opPoly N W i) = 0 := by
    rw [e, hxi, ← normOP_eq_ip]
    by_cases hh : normOP N W i = 0
    · have hz := ip_self_eq_zero h.pos (by rwa [normOP_eq_ip] at hh)
      have : normOP N W (i + 1) = 0 := by
        rw [← hxi]
        refine sum_eq_zero fun y hy => ?_
        rw [eval_mul, hz y hy]; ring
      rw [this]; ring
    · rw [div_mul_cancel₀ _ hh, sub_self]
  intro q hq
  have s1 := split_deg (opPoly_monic N W (i + 1)) (opPoly_natDegree N W (i + 1)) hq
  have s2 := split_deg (opPoly_monic N W i) (opPoly_natDegree N W i) s1
  set c := q.coeff (i + 1)
  set r := q - C c * opPoly N W (i + 1)
  set d := r.coeff i
  have hr : ip N W (opPoly N W (i + 2)) (r - C d * opPoly N W i) = 0 := by
    rw [e, h0 _ s2, h1 _ (hX _ s2)]; ring
  rw [ip_sub, ip_C, a0, ip_sub, ip_C, a1] at hr
  linarith

/-- **`opPoly` is the monic orthogonal polynomial**, in every degree. -/
theorem isOP (h : EvenW N W) (i : ℕ) : IsOP N W i (opPoly N W i) := by
  refine ⟨opPoly_monic .., opPoly_natDegree .., ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 =>
      intro q hq
      have : q = 0 := by
        by_contra h0
        rw [degree_eq_natDegree h0] at hq
        exact absurd hq (by simp)
      simp [this, ip]
    | 1 =>
      intro q hq
      have h0 := h.ip_X_self 0
      rw [eq_C_of_degree_le_zero (Order.lt_succ_iff.1 hq)]
      rw [← mul_one (C _), ip_C]
      simp only [opPoly] at h0 ⊢
      rw [ip_comm] at h0
      rw [mul_one] at h0
      rw [h0, mul_zero]
    | i + 2 => exact h.orth_step (ih i (by omega)) (ih (i + 1) (by omega))

theorem norm_pos (h : EvenW N W) {i : ℕ} (hi : i < N.card) : 0 < normOP N W i := by
  rw [normOP_eq_ip]
  refine (ip_self_nonneg (fun y hy => (h.pos y hy).le) _).lt_of_ne fun h0 => ?_
  exact (opPoly_monic N W i).ne_zero (poly_eq_zero (by rw [opPoly_degree]; exact_mod_cast hi)
    (ip_self_eq_zero h.pos h0.symm))

/-- From the degree `card N` on the polynomials vanish on the nodes. -/
theorem norm_zero (h : EvenW N W) {i : ℕ} (hi : N.card ≤ i) : normOP N W i = 0 := by
  rw [normOP_eq_ip]
  set p := (∏ y ∈ N, (X - C (y : ℚ))) * X ^ (i - N.card)
  have m1 : (∏ y ∈ N, (X - C (y : ℚ))).Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C _
  have hm : p.Monic := m1.mul (monic_X_pow _)
  have hd : p.natDegree = i := by
    rw [m1.natDegree_mul (monic_X_pow _), natDegree_X_pow, natDegree_prod_of_monic _ _
      fun y _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one]
    omega
  rw [← (h.isOP i).ip_monic hm hd]
  refine sum_eq_zero fun y hy => ?_
  rw [eval_mul, eval_prod, prod_eq_zero hy (by simp)]; ring

theorem eval_zero (h : EvenW N W) {i : ℕ} (hi : N.card ≤ i) {y : ℤ} (hy : y ∈ N) :
    (opPoly N W i).eval (y : ℚ) = 0 :=
  ip_self_eq_zero h.pos (by rw [← normOP_eq_ip]; exact h.norm_zero hi) y hy

end EvenW

end SharpSlope
