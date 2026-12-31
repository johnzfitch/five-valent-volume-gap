/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4: orthonormal polynomials with real
coefficients on the nodes (expansion, Parseval, parity, recurrence), and the identity behind the null array
(4.2)-(4.3).
-/
import LowerDegrees.Profile
import SharpSlope.ExtNodes

namespace LowerDegrees

open Finset Polynomial SharpSlope ThreeSpin

/-- The orthonormal polynomial as a polynomial with real coefficients. -/
noncomputable def simOP (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) : ℝ[X] :=
  C (1 / √((normOP N W i : ℚ) : ℝ)) * (opPoly N W i).map (algebraMap ℚ ℝ)

section basis
variable {N : Finset ℤ} {W : ℤ → ℚ}

theorem simOP_eval (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) (y : ℤ) :
    (simOP N W i).eval (y : ℝ) = orthoOP N W i y := by
  have : (y : ℝ) = algebraMap ℚ ℝ (y : ℚ) := by simp
  rw [simOP, eval_mul, eval_C, this, eval_map_algebraMap, aeval_algebraMap_apply, orthoOP, monicOP_eq_eval]
  simp only [coe_aeval_eq_eval, eq_ratCast]
  ring

theorem simOP_degree (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) : (simOP N W i).degree ≤ i := by
  refine (degree_mul_le _ _).trans ((add_le_add degree_C_le
    ((degree_map_le).trans (opPoly_degree N W i).le)).trans (le_of_eq (zero_add _)))

theorem simOP_neg (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) :
    (simOP N W i).comp (-X) = C ((-1) ^ i) * simOP N W i := by
  have h : (opPoly N W i).comp (-X) = C ((-1) ^ i) * opPoly N W i := by
    apply Polynomial.funext
    intro x
    rw [eval_comp, eval_neg, eval_X, opPoly_eval_neg, eval_mul, eval_C]
  have h2 : ((opPoly N W i).map (algebraMap ℚ ℝ)).comp (-X) =
      C ((-1) ^ i) * (opPoly N W i).map (algebraMap ℚ ℝ) := by
    have := congrArg (Polynomial.map (algebraMap ℚ ℝ)) h
    rw [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_neg, map_X, map_C] at this
    simpa using this
  rw [simOP, mul_comp, C_comp, h2]; ring

theorem sim_orthonormal (h : EvenW N W) {i j : ℕ} (hi : i < N.card) (hj : j < N.card) :
    ∑ y ∈ N, (W y : ℝ) * (orthoOP N W i y * orthoOP N W j y) = if i = j then 1 else 0 := by
  have e : ∑ y ∈ N, (W y : ℝ) * (orthoOP N W i y * orthoOP N W j y) =
      ((ip N W (opPoly N W i) (opPoly N W j) : ℚ) : ℝ) /
        (√((normOP N W i : ℚ) : ℝ) * √((normOP N W j : ℚ) : ℝ)) := by
    unfold ip
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun y _ => ?_
    rw [orthoOP, orthoOP, monicOP_eq_eval, monicOP_eq_eval]
    ring
  rw [e]
  split_ifs with hij
  · subst hij
    have : (0 : ℝ) < ((normOP N W i : ℚ) : ℝ) := by exact_mod_cast h.norm_pos hi
    rw [Real.mul_self_sqrt this.le, ← normOP_eq_ip, div_self this.ne']
  · rcases lt_or_gt_of_ne hij with h1 | h1
    · rw [ip_comm, (h.isOP j).orth _ (by rw [opPoly_degree]; exact_mod_cast h1)]; simp
    · rw [(h.isOP i).orth _ (by rw [opPoly_degree]; exact_mod_cast h1)]; simp

/-- Every polynomial of degree less than `d ≤ card N` is a combination of the first `d` of them. -/
theorem sim_span (h : EvenW N W) : ∀ d : ℕ, d ≤ N.card → ∀ f : ℝ[X], f.degree < d →
    ∃ c : ℕ → ℝ, f = ∑ r ∈ range d, C (c r) * simOP N W r := by
  intro d
  induction d with
  | zero =>
    intro _ f hf
    refine ⟨0, ?_⟩
    rw [range_zero, sum_empty]
    by_contra h0
    rw [degree_eq_natDegree h0] at hf
    exact absurd hf (by simp)
  | succ d ih =>
    intro hd f hf
    have hn : (0 : ℝ) < √((normOP N W d : ℚ) : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast h.norm_pos (by omega : d < N.card))
    set p := (opPoly N W d).map (algebraMap ℚ ℝ) with hp
    have hm : p.Monic := (opPoly_monic N W d).map _
    have hdeg : p.natDegree = d := by rw [hp, natDegree_map, opPoly_natDegree]
    have hlt : (f - C (f.coeff d) * p).degree < d := by
      rw [degree_lt_iff_coeff_zero] at hf ⊢
      intro k hk
      rw [coeff_sub, coeff_C_mul]
      rcases hk.eq_or_lt with hk | hk
      · have := hm.coeff_natDegree; rw [hdeg] at this; rw [← hk, this]; ring
      · rw [hf k (by omega), coeff_eq_zero_of_natDegree_lt (p := p) (n := k) (by omega)]; ring
    obtain ⟨c, hc⟩ := ih (by omega) _ hlt
    refine ⟨fun r => if r = d then f.coeff d * √((normOP N W d : ℚ) : ℝ) else c r, ?_⟩
    rw [sum_range_succ]
    beta_reduce
    rw [ite_eq_left rfl]
    have e1 : ∑ r ∈ range d, C (if r = d then f.coeff d * √((normOP N W d : ℚ) : ℝ) else c r) *
        simOP N W r = f - C (f.coeff d) * p := by
      rw [hc]
      exact sum_congr rfl fun r hr => by rw [ite_eq_right (mem_range.1 hr).ne]
    have e2 : C (f.coeff d * √((normOP N W d : ℚ) : ℝ)) * simOP N W d = C (f.coeff d) * p := by
      rw [simOP, ← mul_assoc, ← C_mul]
      congr 2; field_simp
    rw [e1, e2]; ring

/-- The coefficient of `f` at the orthonormal polynomial of degree `r`. -/
noncomputable def simCo (N : Finset ℤ) (W : ℤ → ℚ) (r : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun f := ∑ y ∈ N, (W y : ℝ) * (f.eval (y : ℝ) * orthoOP N W r y)
  map_add' f g := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun y _ => by rw [eval_add]; ring
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun y _ => by rw [eval_smul, smul_eq_mul]; ring

theorem simCo_apply (N : Finset ℤ) (W : ℤ → ℚ) (r : ℕ) (f : ℝ[X]) :
    simCo N W r f = ∑ y ∈ N, (W y : ℝ) * (f.eval (y : ℝ) * orthoOP N W r y) := rfl

theorem simCo_eq (h : EvenW N W) {d : ℕ} (hd : d ≤ N.card) (c : ℕ → ℝ) {r : ℕ} (hr : r < N.card) :
    simCo N W r (∑ k ∈ range d, C (c k) * simOP N W k) = if r < d then c r else 0 := by
  rw [map_sum]
  have : ∀ k ∈ range d, simCo N W r (C (c k) * simOP N W k) = if k = r then c k else 0 := by
    intro k hk
    have e := sim_orthonormal h (i := k) (j := r) (by have := mem_range.1 hk; omega) hr
    rw [simCo_apply]
    simp only [eval_mul, eval_C, simOP_eval]
    calc _ = c k * ∑ y ∈ N, (W y : ℝ) * (orthoOP N W k y * orthoOP N W r y) := by
          rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [e]; split_ifs <;> simp
  rw [sum_congr rfl this, sum_ite_eq']
  simp only [mem_range]

/-- Past the degree of `f` the coefficients vanish. -/
theorem simCo_zero (h : EvenW N W) {d r : ℕ} (hd : d ≤ r) (hr : r < N.card) {f : ℝ[X]} (hf : f.degree < d) :
    simCo N W r f = 0 := by
  obtain ⟨c, hc⟩ := sim_span h d (by omega) f hf
  rw [hc, simCo_eq h (by omega) c hr, ite_eq_right (by omega)]

theorem simCo_expand (h : EvenW N W) {f : ℝ[X]} (hf : f.degree < N.card) :
    f = ∑ r ∈ range N.card, C (simCo N W r f) * simOP N W r := by
  obtain ⟨c, hc⟩ := sim_span h N.card le_rfl f hf
  conv_lhs => rw [hc]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.1 hr
  rw [hc, simCo_eq h le_rfl c hr, ite_eq_left hr]

/-- Parseval for a combination of orthonormal polynomials. -/
theorem sim_parseval (h : EvenW N W) {d : ℕ} (hd : d ≤ N.card) (c : ℕ → ℝ) :
    ∑ y ∈ N, (W y : ℝ) * (∑ r ∈ range d, c r * orthoOP N W r y) ^ 2 = ∑ r ∈ range d, c r ^ 2 := by
  calc _ = ∑ y ∈ N, ∑ r ∈ range d, ∑ s ∈ range d,
        c r * c s * ((W y : ℝ) * (orthoOP N W r y * orthoOP N W s y)) := by
        refine sum_congr rfl fun y _ => ?_
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun s _ => by ring
    _ = ∑ r ∈ range d, ∑ s ∈ range d, c r * c s * (if r = s then 1 else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun r hr => ?_
        rw [sum_comm]
        refine sum_congr rfl fun s hs => ?_
        have := mem_range.1 hr; have := mem_range.1 hs
        rw [← mul_sum, sim_orthonormal h (by omega) (by omega)]
    _ = _ := by
        refine sum_congr rfl fun r hr => ?_
        simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, hr, ite_true]; ring

theorem simCo_parity (h : EvenW N W) (r : ℕ) {e : ℝ} {f : ℝ[X]} (hf : f.comp (-X) = C e * f) :
    simCo N W r f = (-1) ^ r * e * simCo N W r f := by
  have e1 : ∀ y : ℤ, f.eval (((-y : ℤ)) : ℝ) = e * f.eval (y : ℝ) := by
    intro y
    have := congrArg (Polynomial.eval (y : ℝ)) hf
    rw [eval_comp, eval_neg, eval_X, eval_mul, eval_C] at this
    push_cast; exact this
  have e2 : ∀ y : ℤ, orthoOP N W r (-y) = (-1) ^ r * orthoOP N W r y := by
    intro y
    have := congrArg (Polynomial.eval (y : ℝ)) (simOP_neg N W r)
    rw [eval_comp, eval_neg, eval_X, eval_mul, eval_C, simOP_eval] at this
    rw [← simOP_eval, ← this]; push_cast; rfl
  conv_lhs => rw [simCo_apply]
  rw [simCo_apply, mul_sum]
  refine sum_nbij' (fun y => -y) (fun y => -y) h.neg_mem h.neg_mem (by simp) (by simp) ?_
  intro y hy
  have h1 := e1 y
  have h2 := e2 y
  have s : ((-1 : ℝ) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
  have h3 := e1 (-y)
  rw [neg_neg] at h3
  rw [h.even y hy, h2, h3]
  linear_combination (-(W y : ℝ) * e * f.eval ((-y : ℤ) : ℝ) * orthoOP N W r y) * s

/-- The three-term recurrence in orthonormal form. -/
theorem sim_rec (h : EvenW N W) {j : ℕ} (hj : j + 1 < N.card) (y : ℤ) :
    (y : ℝ) * orthoOP N W j y =
      √((normOP N W (j + 1) / normOP N W j : ℚ) : ℝ) * orthoOP N W (j + 1) y +
        if 1 ≤ j then √((normOP N W j / normOP N W (j - 1) : ℚ) : ℝ) * orthoOP N W (j - 1) y else 0 := by
  have pos : ∀ k, k < N.card → (0 : ℝ) < ((normOP N W k : ℚ) : ℝ) := fun k hk => by
    exact_mod_cast h.norm_pos hk
  have p1 := pos (j + 1) hj
  have p0 := pos j (by omega)
  have s1 := Real.sqrt_pos.2 p1
  have s0 := Real.sqrt_pos.2 p0
  have q0 := Real.sq_sqrt p0.le
  push_cast
  rw [Real.sqrt_div' _ p0.le]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [ite_eq_right (by omega)]
    simp only [orthoOP, monicOP]
    push_cast; field_simp; ring
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have pm := pos k (by omega)
    have sm := Real.sqrt_pos.2 pm
    have qm := Real.sq_sqrt pm.le
    rw [ite_eq_left (by omega), Nat.add_sub_cancel, Real.sqrt_div' _ pm.le]
    have e : ((monicOP N W (k + 1 + 1) y : ℚ) : ℝ) = y * ((monicOP N W (k + 1) y : ℚ) : ℝ) -
        ((normOP N W (k + 1) : ℚ) : ℝ) / ((normOP N W k : ℚ) : ℝ) * ((monicOP N W k y : ℚ) : ℝ) := by
      rw [monicOP_eq_eval, monicOP_eq_eval, monicOP_eq_eval, opPoly_succ]
      simp only [eval_sub, eval_mul, eval_X, eval_C]
      push_cast; ring
    simp only [orthoOP]
    rw [e]
    set u := √((normOP N W (k + 1) : ℚ) : ℝ)
    set z := √((normOP N W k : ℚ) : ℝ)
    rw [← q0, ← qm]
    field_simp
    ring

end basis

/-! ### The null array -/

theorem sim_shift_sum {f : ℕ → ℝ} {M : ℕ} (h0 : f 0 = 0) (hM : f M = 0) :
    ∑ i ∈ range M, f (i + 1) = ∑ i ∈ range M, f i := by
  have := sum_range_succ' f M
  rw [sum_range_succ, h0, hM] at this
  linarith

/-- **(4.2)-(4.3).** An array of multiples of `x - y` does not change the sum on the diagonal. -/
theorem sim_null {r M : ℕ} (hM : r + 1 ≤ M) (t : ℝ) (p q P Q : ℕ → ℝ) (A : ℕ → ℕ → ℝ)
    (hP : ∀ i < r, t * P i = p (i + 1) * P (i + 1) + if 1 ≤ i then p i * P (i - 1) else 0)
    (hQ : ∀ i < r, t * Q i = q (i + 1) * Q (i + 1) + if 1 ≤ i then q i * Q (i - 1) else 0)
    (hA0 : ∀ l, A 0 l = 0) (hA : ∀ i l, r ≤ i + 2 * l → A (i + 1) l = 0) :
    ∑ i ∈ range M, ∑ l ∈ range M, (if i + 2 * l ≤ r then
      (p i * A i l - q (r - i - 2 * l) * A (i + 1) l +
        if 1 ≤ l then p (i + 1) * A (i + 2) (l - 1) - q (r - i - 2 * l + 1) * A (i + 1) (l - 1) else 0) *
          (P i * Q (r - i - 2 * l)) else 0) = 0 := by
  set t1 : ℕ → ℕ → ℝ := fun i l => p i * A i l * (P i * Q (r - i - 2 * l)) with h1
  set t3 : ℕ → ℕ → ℝ := fun i l => q (r - i - 2 * l) * A (i + 1) l * (P i * Q (r - i - 2 * l)) with h3
  set t2 : ℕ → ℕ → ℝ := fun i l =>
    if 1 ≤ l then p (i + 1) * A (i + 2) (l - 1) * (P i * Q (r - i - 2 * l)) else 0 with h2
  set t4 : ℕ → ℕ → ℝ := fun i l => if 1 ≤ l ∧ i + 2 * l ≤ r then
    q (r - i - 2 * l + 1) * A (i + 1) (l - 1) * (P i * Q (r - i - 2 * l)) else 0 with h4
  set u : ℕ → ℕ → ℝ := fun i l =>
    if 1 ≤ i then p i * A (i + 1) l * (P (i - 1) * Q (r - (i - 1) - 2 * (l + 1))) else 0 with hu
  have hA1 : ∀ i l, r < i + 2 * l → A i l = 0 := by
    intro i l hil
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hA0 l
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact hA k l (by omega)
  have e1 : ∀ i l, (if i + 2 * l ≤ r then
      (p i * A i l - q (r - i - 2 * l) * A (i + 1) l +
        if 1 ≤ l then p (i + 1) * A (i + 2) (l - 1) - q (r - i - 2 * l + 1) * A (i + 1) (l - 1) else 0) *
          (P i * Q (r - i - 2 * l)) else 0) = t1 i l - t3 i l + t2 i l - t4 i l := by
    intro i l
    simp only [h1, h2, h3, h4]
    by_cases hil : i + 2 * l ≤ r
    · by_cases hl : 1 ≤ l
      · simp only [hil, hl, ite_true, and_self]; ring
      · simp only [hil, hl, ite_true, ite_false, false_and]; ring
    · by_cases hl : 1 ≤ l
      · simp only [hil, hl, ite_true, ite_false, and_false]
        rw [hA1 i l (by omega), hA i l (by omega), hA1 (i + 2) (l - 1) (by omega)]; ring
      · simp only [hil, hl, ite_false, and_false]
        rw [hA1 i l (by omega), hA i l (by omega)]; ring
  have s1 : ∑ i ∈ range M, ∑ l ∈ range M, t1 i l = ∑ i ∈ range M, ∑ l ∈ range M, t1 (i + 1) l := by
    rw [sum_comm, sum_comm (s := range M) (t := range M) (f := fun i l => t1 (i + 1) l)]
    refine sum_congr rfl fun l _ => (sim_shift_sum (f := fun i => t1 i l) ?_ ?_).symm
    · simp [h1, hA0]
    · simp [h1, hA1 M l (by omega)]
  have s2 : ∑ i ∈ range M, ∑ l ∈ range M, t2 i l = ∑ i ∈ range M, ∑ l ∈ range M, u i l := by
    have a1 : ∑ i ∈ range M, ∑ l ∈ range M, t2 i l = ∑ i ∈ range M, ∑ l ∈ range M, u (i + 1) l := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sim_shift_sum (f := fun l => t2 i l) (by simp [h2])
        (by simp [h2, hA1 (i + 2) (M - 1) (by omega)])]
      refine sum_congr rfl fun l _ => ?_
      simp only [h2, hu, ite_eq_left (Nat.le_add_left 1 _), Nat.add_sub_cancel]
    rw [a1, sum_comm, sum_comm (s := range M) (t := range M) (f := fun i l => u i l)]
    refine sum_congr rfl fun l _ => sim_shift_sum (f := fun i => u i l) (by simp [hu]) ?_
    simp [hu, hA M l (by omega)]
  have s4 : ∑ i ∈ range M, ∑ l ∈ range M, t4 i l = ∑ i ∈ range M, ∑ l ∈ range M, t4 i (l + 1) := by
    refine sum_congr rfl fun i _ => (sim_shift_sum (f := fun l => t4 i l) (by simp [h4]) ?_).symm
    simp only [h4]; rw [ite_eq_right (by omega)]
  simp only [e1, sum_add_distrib, sum_sub_distrib]
  rw [s1, s2, s4]
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_eq_zero fun i _ => sum_eq_zero fun l _ => ?_
  by_cases hil : r ≤ i + 2 * l
  · simp only [h1, h3, hu, h4, Nat.add_sub_cancel, hA i l hil]
    simp
  · obtain ⟨j, hj⟩ : ∃ j, r = i + 2 * l + j + 1 := ⟨r - (i + 2 * l) - 1, by omega⟩
    have hp := hP i (by omega)
    have hq := hQ j (by omega)
    have c1 : r - (i + 1) - 2 * l = j := by omega
    have c3 : r - i - 2 * l = j + 1 := by omega
    have c4 : r - i - 2 * (l + 1) = j - 1 := by omega
    have eu : u i l = A (i + 1) l * Q j * (if 1 ≤ i then p i * P (i - 1) else 0) := by
      simp only [hu]
      split_ifs with hi
      · rw [show r - (i - 1) - 2 * (l + 1) = j by omega]; ring
      · ring
    have e4 : t4 i (l + 1) = A (i + 1) l * P i * (if 1 ≤ j then q j * Q (j - 1) else 0) := by
      simp only [h4, c4, Nat.add_sub_cancel]
      by_cases hj1 : 1 ≤ j
      · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hj1, show j - 1 + 1 = j by omega]; ring
      · rw [ite_eq_right (by omega), ite_eq_right hj1]; ring
    rw [eu, e4]
    simp only [h1, h3, c1, c3]
    linear_combination (A (i + 1) l * P i) * hq - (A (i + 1) l * Q j) * hp

end LowerDegrees
