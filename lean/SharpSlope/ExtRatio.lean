/-
Two changes of weight: the factors `d - x` and `(d + x)(e - x)`. Positivity of the monic orthogonal
polynomials at and to the right of the last node, and the recursion of their ratios.
-/
import SharpSlope.ExtMonic

namespace SharpSlope

open Finset Polynomial ThreeSpin

namespace EvenW
variable {N : Finset ℤ} {W : ℤ → ℚ}

/-- The link `u_{j+1} = h_{j+1}/h_j`. -/
theorem eval_succ (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) (x : ℚ) : (opPoly N W (i + 2)).eval x =
    x * (opPoly N W (i + 1)).eval x - normOP N W (i + 1) / normOP N W i * (opPoly N W i).eval x := by
  rw [opPoly_succ]; simp

/-- The factor `d - x`: the new monic polynomial is `(M_{j+1} - R M_j)/(x - d)`. -/
theorem linear (h : EvenW N W) (j : ℕ) {d R : ℚ}
    (hR : (opPoly N W (j + 1)).eval d = R * (opPoly N W j).eval d) :
    ∃ q : ℚ[X], (X - C d) * q = opPoly N W (j + 1) - C R * opPoly N W j ∧
      IsOP N (fun y => (d - y) * W y) j q ∧ ∀ i, j = i + 1 → q.coeff i = d - R := by
  obtain ⟨q, hq⟩ : (X - C d) ∣ opPoly N W (j + 1) - C R * opPoly N W j := by
    rw [dvd_iff_isRoot]; simp [hR]
  have hlt : (C R * opPoly N W j).degree < (opPoly N W (j + 1)).degree := by
    rw [opPoly_degree]
    refine lt_of_le_of_lt (b := ((j : ℕ) : WithBot ℕ)) ?_ (by exact_mod_cast Nat.lt_succ_self j)
    exact degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans (opPoly_natDegree ..).le)
  have hm : ((X - C d) * q).Monic := by rw [← hq]; exact (opPoly_monic ..).sub_of_left hlt
  have hqm : q.Monic := (monic_X_sub_C d).of_mul_monic_left hm
  have hd : ((X - C d) * q).natDegree = j + 1 := by
    rw [← hq]; exact natDegree_eq_of_degree_eq_some
      (by rw [degree_sub_eq_left_of_degree_lt hlt, opPoly_degree])
  rw [(monic_X_sub_C d).natDegree_mul hqm, natDegree_X_sub_C] at hd
  have hop : IsOP N (fun y => (d - y) * W y) j q := by
    refine ⟨hqm, by omega, fun r hr => ?_⟩
    have e : ip N (fun y => (d - y) * W y) q r = -ip N W ((X - C d) * q) r := by
      unfold ip; rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
    rw [e, ← hq, ip_comm, ip_sub, ip_C, ip_comm r, ip_comm r, (h.isOP j).orth r hr,
      (h.isOP (j + 1)).orth r (hr.trans (by exact_mod_cast Nat.lt_succ_self j))]
    ring
  refine ⟨q, hq.symm, hop, ?_⟩
  rintro i rfl
  have h1 := congrArg (fun p => p.coeff (i + 1)) hq
  simp only [coeff_sub, opPoly_coeff, coeff_C_mul, coeff_self (h.isOP (i + 1)), sub_mul, coeff_X_mul,
    coeff_self hop] at h1
  linarith

/-- The factor `(d + x)(e - x)`: the next coefficient of the new monic polynomial is `-κ`. -/
theorem quadratic (h : EvenW N W) (j : ℕ) {d e κ b : ℚ} (hde : d + e ≠ 0)
    (h1 : (opPoly N W (j + 2)).eval d - (d - e - κ) * (opPoly N W (j + 1)).eval d +
      b * (opPoly N W j).eval d = 0)
    (h2 : (opPoly N W (j + 2)).eval e + (d - e - κ) * (opPoly N W (j + 1)).eval e +
      b * (opPoly N W j).eval e = 0) :
    ∃ q : ℚ[X], (X + C d) * (X - C e) * q =
        opPoly N W (j + 2) + (C (d - e - κ) * opPoly N W (j + 1) + C b * opPoly N W j) ∧
      IsOP N (fun y => (d + y) * (e - y) * W y) j q ∧ ∀ i, j = i + 1 → q.coeff i = -κ := by
  set T := C (d - e - κ) * opPoly N W (j + 1) + C b * opPoly N W j with hT
  obtain ⟨q, hq⟩ : (X + C d) * (X - C e) ∣ opPoly N W (j + 2) + T := by
    refine IsCoprime.mul_dvd ?_ ?_ ?_
    · rw [show X + C d = X - C (-d) by simp]
      exact isCoprime_X_sub_C_of_isUnit_sub (by
        rw [isUnit_iff_ne_zero]; intro h0; apply hde; linarith)
    · rw [show X + C d = X - C (-d) by simp, dvd_iff_isRoot]
      simp only [IsRoot.def, hT, eval_add, eval_mul, eval_C, opPoly_eval_neg]
      linear_combination ((-1 : ℚ) ^ j) * h1
    · rw [dvd_iff_isRoot]
      simp only [IsRoot.def, hT, eval_add, eval_mul, eval_C]
      linear_combination h2
  have hTd : T.degree ≤ ((j + 1 : ℕ) : WithBot ℕ) := by
    refine degree_le_of_natDegree_le ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · exact (natDegree_C_mul_le _ _).trans (opPoly_natDegree ..).le
    · exact ((natDegree_C_mul_le _ _).trans (opPoly_natDegree ..).le).trans (Nat.le_succ j)
  have hlt : T.degree < (opPoly N W (j + 2)).degree := by
    rw [opPoly_degree]; exact hTd.trans_lt (by exact_mod_cast Nat.lt_succ_self (j + 1))
  have hc : ((X + C d) * (X - C e)).Monic := (monic_X_add_C d).mul (monic_X_sub_C e)
  have hcd : ((X + C d) * (X - C e)).natDegree = 2 := by
    rw [(monic_X_add_C d).natDegree_mul (monic_X_sub_C e), natDegree_X_add_C, natDegree_X_sub_C]
  have hm : ((X + C d) * (X - C e) * q).Monic := by
    rw [← hq]; exact (opPoly_monic ..).add_of_left hlt
  have hqm : q.Monic := hc.of_mul_monic_left hm
  have hd : ((X + C d) * (X - C e) * q).natDegree = j + 2 := by
    rw [← hq]; exact natDegree_eq_of_degree_eq_some
      (by rw [degree_add_eq_left_of_degree_lt hlt, opPoly_degree])
  rw [hc.natDegree_mul hqm, hcd] at hd
  have hop : IsOP N (fun y => (d + y) * (e - y) * W y) j q := by
    refine ⟨hqm, by omega, fun r hr => ?_⟩
    have e : ip N (fun y => (d + y) * (e - y) * W y) q r =
        -ip N W ((X + C d) * (X - C e) * q) r := by
      unfold ip; rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by
        simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C]; ring
    have o : ∀ i, j ≤ i → ip N W r (opPoly N W i) = 0 := fun i hi => by
      rw [ip_comm]; exact (h.isOP i).orth r (hr.trans_le (by exact_mod_cast hi))
    rw [e, ← hq, ip_comm, hT, ip_add, ip_add, ip_C, ip_C, o _ le_rfl, o _ (Nat.le_succ j),
      o _ (by omega)]
    ring
  refine ⟨q, hq.symm, hop, ?_⟩
  rintro i rfl
  have h1 := congrArg (fun p => p.coeff (i + 2)) hq
  have e1 : (X + C d) * (X - C e) * q = X * (X * q) + C (d - e) * (X * q) - C (d * e) * q := by
    simp only [C_sub, C_mul]; ring
  have e2 : q.coeff (i + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hop.deg]; omega)
  have e3 : (opPoly N W (i + 1)).coeff (i + 2) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [opPoly_natDegree]; omega)
  simp only [e1, hT, coeff_add, coeff_sub, opPoly_coeff, coeff_C_mul,
    coeff_self (h.isOP (i + 1 + 1)), coeff_X_mul, coeff_self hop, e2, e3] at h1
  linarith

/-- Positivity at `d` at or to the right of the last node: `R_j(d) h_j = ∑ (d - x) W q²`. -/
theorem ratio_pos (h : EvenW N W) {d : ℚ} (hd : ∀ y ∈ N, (y : ℚ) ≤ d) {j : ℕ}
    (hc : j < (N.filter fun y : ℤ => (y : ℚ) < d).card) (hj : 0 < (opPoly N W j).eval d) :
    0 < (opPoly N W (j + 1)).eval d := by
  set R := (opPoly N W (j + 1)).eval d / (opPoly N W j).eval d with hR
  obtain ⟨q, hq, hop, -⟩ := h.linear j (d := d) (R := R) (by rw [hR, div_mul_cancel₀ _ hj.ne'])
  have hn : 0 < normOP N W j := h.norm_pos (hc.trans_le (card_filter_le _ _))
  have e : ip N (fun y => (d - y) * W y) q q = R * normOP N W j := by
    have e : ip N (fun y => (d - y) * W y) q q = -ip N W ((X - C d) * q) q := by
      unfold ip; rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
    rw [e, hq, ip_comm, ip_sub, ip_C, ip_comm q, ip_comm q,
      (h.isOP j).ip_monic hop.monic hop.deg, (h.isOP (j + 1)).orth q
        (by rw [hop.degree]; exact_mod_cast Nat.lt_succ_self j), normOP_eq_ip]
    ring
  have hW : ∀ y ∈ N, 0 ≤ (d - y) * W y := fun y hy =>
    mul_nonneg (sub_nonneg.2 (hd y hy)) (h.pos y hy).le
  have hp : 0 < ip N (fun y => (d - y) * W y) q q := by
    refine (ip_self_nonneg hW q).lt_of_ne fun h0 => ?_
    refine hop.monic.ne_zero (poly_eq_zero (N := N.filter fun y : ℤ => (y : ℚ) < d)
      (by rw [hop.degree]; exact_mod_cast hc) ?_)
    refine ip_self_eq_zero (W := fun y => (d - y) * W y) ?_ ?_
    · intro y hy
      rw [mem_filter] at hy
      exact mul_pos (sub_pos.2 hy.2) (h.pos y hy.1)
    · rw [h0]; unfold ip
      refine sum_subset (filter_subset _ _) fun y hy hy' => ?_
      have : (y : ℚ) = d := le_antisymm (hd y hy) (not_lt.1 fun hl => hy' (mem_filter.2 ⟨hy, hl⟩))
      simp [this]
  rw [e] at hp
  have : 0 < R := pos_of_mul_pos_left hp hn.le
  exact (div_pos_iff_of_pos_right hj).1 this

theorem eval_pos (h : EvenW N W) {d : ℚ} (hd : ∀ y ∈ N, (y : ℚ) ≤ d) :
    ∀ {j : ℕ}, j ≤ (N.filter fun y : ℤ => (y : ℚ) < d).card → 0 < (opPoly N W j).eval d
  | 0, _ => by simp [opPoly]
  | _ + 1, hj => h.ratio_pos hd (by omega) (h.eval_pos hd (by omega))

/-- Strictly to the right of the nodes all the polynomials are positive. -/
theorem eval_pos' (h : EvenW N W) {d : ℚ} (hd0 : 0 < d) (hd : ∀ y ∈ N, (y : ℚ) < d) (j : ℕ) :
    0 < (opPoly N W j).eval d := by
  have hf : (N.filter fun y : ℤ => (y : ℚ) < d) = N := filter_true_of_mem hd
  induction j with
  | zero => simp [opPoly]
  | succ j ih =>
    by_cases hj : j < N.card
    · exact h.ratio_pos (fun y hy => (hd y hy).le) (by rwa [hf]) ih
    · cases j with
      | zero => simpa [opPoly] using hd0
      | succ j => rw [eval_succ, h.norm_zero (by omega), zero_div, zero_mul, sub_zero]
                  exact mul_pos hd0 ih

theorem link_nonneg (h : EvenW N W) (j : ℕ) : 0 ≤ normOP N W (j + 1) / normOP N W j := by
  simp only [normOP_eq_ip]
  exact div_nonneg (ip_self_nonneg (fun y hy => (h.pos y hy).le) _)
    (ip_self_nonneg (fun y hy => (h.pos y hy).le) _)

/-- `M_{j+1}(d) ≤ d M_j(d)`. -/
theorem eval_le (h : EvenW N W) {d : ℚ} (j : ℕ) (hj : 0 ≤ (opPoly N W (j - 1)).eval d) :
    (opPoly N W (j + 1)).eval d ≤ d * (opPoly N W j).eval d := by
  cases j with
  | zero => simp [opPoly]
  | succ j => rw [eval_succ]; have := mul_nonneg (h.link_nonneg j) hj; simp at this; linarith

end EvenW

end SharpSlope
