/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`): the space of trial functions has at least the dimension `(D + 1) N D`.
-/
import HalfStrip.TrialsGraph

namespace HalfStrip.Trial

open MeasureTheory Set Corner Filter Topology

variable {N D : ℕ} {x : ℕ → ℝ} {P Q : ℕ → ℝ → ℝ} {lam : ℤ} {c : ℝ}

/-- A trial function that vanishes almost everywhere has zero coefficients. -/
theorem coef_zero (hx : Part N x) (hP : ∀ n, Poly ℝ N x (P n)) (h : tr D P =ᵐ[volume.restrict strip] fun _ => 0) {m : ℕ} (hm : m ≤ D) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) : P m y = 0 := by
  have h1 : EqOn (tr D P) (fun _ => 0) strip :=
    Measure.eqOn_open_of_ae_eq h Op.isOpen_strip ((tr_cont hx hP D).mono strip_subset_closedStrip) continuousOn_const
  have hs : 0 < -Real.log y := neg_pos.2 (Real.log_neg hy.1 hy.2)
  have he : Real.exp (- -Real.log y) = y := by rw [neg_neg, Real.exp_log hy.1]
  have h2 : ∀ t ∈ Ioo 0 Real.pi, ∑ n ∈ Finset.range (D + 1), P n y * sn n t = 0 := fun t ht => by
    have hp : (-Real.log y, t) ∈ strip := ⟨hs, ht⟩
    have h3 := h1 hp
    have h4 := hh_pos hp
    unfold hh at h4
    unfold tr at h3
    simp only [he] at h3 h4
    exact (mul_eq_zero.1 h3).resolve_left (mul_pos (pow_pos hy.1 3) (pow_pos h4 2)).ne'
  have h3 : ∫ t in Ioo 0 Real.pi, ∑ n ∈ Finset.range (D + 1), P n y * (sn n t * sn m t) = 0 := by
    refine (setIntegral_congr_fun (g := fun _ => (0 : ℝ)) measurableSet_Ioo fun t ht => ?_).trans (by simp)
    have := congrArg (· * sn m t) (h2 t ht)
    simp only [Finset.sum_mul, zero_mul, mul_assoc] at this
    exact this
  have hc : ∀ n, Continuous (sn n) := fun n => (sn_smooth n).continuous
  have hi : ∀ n, IntegrableOn (fun t => P n y * (sn n t * sn m t)) (Ioo 0 Real.pi) := fun n =>
    (Continuous.integrableOn_Icc (continuous_const.mul ((hc n).mul (hc m)))).mono_set Ioo_subset_Icc_self
  rw [integral_finsetSum _ fun n _ => hi n] at h3
  simp only [integral_const_mul, orth_sn.2, mul_ite, mul_zero] at h3
  rw [Finset.sum_ite_eq' _ _, ite_eq_left (Finset.mem_range.2 (Nat.lt_succ_of_le hm))] at h3
  exact (mul_eq_zero.1 h3).resolve_right (by positivity)

/-- `(x_(i+1) - y)^(j+1)` on the interval number `i`, zero to the right of it and constant to the left. -/
noncomputable def el (x : ℕ → ℝ) (i j : ℕ) (y : ℝ) : ℝ := (x (i + 1) - max (x i) (min y (x (i + 1)))) ^ (j + 1)

theorem el_right (hx : Part N x) {i j : ℕ} (hi : i < N) {y : ℝ} (hy : x (i + 1) ≤ y) : el x i j y = 0 := by
  unfold el
  rw [min_eq_right hy, max_eq_right (hx.2.2 i hi).le, sub_self, zero_pow (Nat.succ_ne_zero _)]

theorem el_left {i j : ℕ} {y : ℝ} (hy : y ≤ x i) : el x i j y = (x (i + 1) - x i) ^ (j + 1) := by
  unfold el
  rw [max_eq_left ((min_le_left _ _).trans hy)]

theorem el_mid {i j : ℕ} {y : ℝ} (hy : y ∈ Icc (x i) (x (i + 1))) : el x i j y = (x (i + 1) - y) ^ (j + 1) := by
  unfold el
  rw [min_eq_left hy.2, max_eq_right hy.1]

theorem el_coef (hx : Part N x) {i j : ℕ} (hi : i < N) (hj : j < D) :
    (∀ l < N, ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧ ∀ y ∈ Icc (x l) (x (l + 1)), el x i j y = p.eval y) ∧ el x i j 1 = 0 := by
  refine ⟨fun l hl => ?_, el_right hx hi (hx.le_one hi)⟩
  rcases lt_trichotomy l i with h | rfl | h
  · exact ⟨Polynomial.C _, by simp, fun y hy => by rw [el_left (hy.2.trans (hx.mono h hi.le)), Polynomial.eval_C]⟩
  · refine ⟨(Polynomial.C (x (l + 1)) - Polynomial.X) ^ (j + 1), ?_, fun y hy => by rw [el_mid hy]; simp⟩
    refine (Polynomial.natDegree_pow_le).trans ?_
    have : (Polynomial.C (x (l + 1)) - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    calc (j + 1) * _ ≤ (j + 1) * 1 := Nat.mul_le_mul_left _ this
      _ ≤ D := by omega
  · exact ⟨0, by simp, fun y hy => by rw [el_right hx hi ((hx.mono h hl.le).trans hy.1), Polynomial.eval_zero]⟩

/-- The functions `el` are linearly independent. -/
theorem el_indep (hx : Part N x) (a : Fin N → Fin D → ℝ) (h : ∀ y ∈ Ioo (0 : ℝ) 1, ∑ i, ∑ j, a i j * el x i j y = 0) (i : Fin N) (j : Fin D) :
    a i j = 0 := by
  set b : ℝ := ∑ l ∈ Finset.univ.erase i, if i < l then ∑ j : Fin D, a l j * (x (l + 1) - x l) ^ ((j : ℕ) + 1) else 0 with hb
  set p : Polynomial ℝ := Polynomial.C b + ∑ j : Fin D, Polynomial.C (a i j) * Polynomial.X ^ ((j : ℕ) + 1) with hp
  have h1 := hx.2.2 i i.2
  have h2 : ∀ u ∈ Ioo 0 (x (i + 1) - x i), p.IsRoot u := fun u hu => by
    have hy : x (i + 1) - u ∈ Ioo (x i) (x (i + 1)) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h3 := h _ ⟨(hx.nonneg i.2.le).trans_lt hy.1, hy.2.trans_le (hx.le_one i.2)⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h3
    rw [Polynomial.IsRoot, hp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum, ← h3, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [el_mid (Ioo_subset_Icc_self hy)]
      simp
    · refine Finset.sum_congr rfl fun l hl => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hl) with h4 | h4
      · rw [ite_eq_right (not_lt.2 h4.le)]
        exact (Finset.sum_eq_zero fun j _ => by rw [el_right hx l.2 ((hx.mono (Nat.succ_le_of_lt h4) i.2.le).trans hy.1.le), mul_zero]).symm
      · rw [ite_eq_left h4]
        exact Finset.sum_congr rfl fun j _ => by rw [el_left (hy.2.le.trans (hx.mono (Nat.succ_le_of_lt h4) l.2.le))]
  have h3 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p ((Ioo_infinite (sub_pos.2 h1)).mono h2)
  have h4 := congrArg (fun p => Polynomial.coeff p ((j : ℕ) + 1)) h3
  simp only [hp, Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero, zero_add, add_left_inj, mul_ite, mul_one, mul_zero] at h4
  rw [Finset.sum_eq_single j (fun l _ hl => ite_eq_right fun h => hl (Fin.ext h.symm)) (fun h => absurd (Finset.mem_univ j) h)] at h4
  simpa using h4

/-- The dimension: there is a subspace of each dimension up to `(D + 1) N D`. -/
theorem exists_dim (hx : Part N x) (lam : ℤ) (c : ℝ) {k : ℕ} (hk : k ≤ (D + 1) * (N * D)) :
    ∃ W ≤ trSub hx lam c D, Module.finrank ℝ W = k := by
  let B : Fin (D + 1) × Fin N × Fin D → ℕ → ℝ → ℝ := fun q n y => if n = q.1 then el x q.2.1 q.2.2 y else 0
  have hB : ∀ q, Coef N x D (B q) := fun q n => by
    by_cases h : n = q.1
    · simp only [B, h, ite_true]; exact el_coef hx q.2.1.2 q.2.2.2
    · simp only [B, h, ite_false]; exact ⟨fun _ _ => ⟨0, by simp, fun _ _ => by simp⟩, trivial⟩
  choose v hv hv1 _ using fun q => exists_graph hx (hB q) lam c
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have key : ∀ s : Finset (Fin (D + 1) × Fin N × Fin D), Coef N x D (fun n y => ∑ q ∈ s, a q * B q n y) ∧
        (∑ q ∈ s, a q • v q).1 =ᵐ[volume.restrict strip] tr D (fun n y => ∑ q ∈ s, a q * B q n y) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨Coef.zero, (Lp.coeFn_zero ℝ 2 _).trans (.of_forall fun p => by simp [tr])⟩
      | insert q s hq ih =>
        simp only [Finset.sum_insert hq]
        refine ⟨Coef.add (Coef.smul (a q) (hB q)) ih.1, ?_⟩
        filter_upwards [Lp.coeFn_add (a q • v q).1 (∑ q ∈ s, a q • v q).1, Lp.coeFn_smul (a q) (v q).1, hv1 q, ih.2] with p e1 e2 e3 e4
        refine e1.trans ?_
        rw [tr_add, tr_smul, ← e3, ← e4]
        exact congrArg (· + _) e2
    obtain ⟨h1, h2⟩ := key Finset.univ
    rw [ha] at h2
    have h3 := fun (m : ℕ) (hm : m ≤ D) (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) => coef_zero hx h1.poly (h2.symm.trans (Lp.coeFn_zero ℝ 2 _)) hm hy
    rintro ⟨m, i, j⟩
    refine el_indep hx (fun i j => a (m, i, j)) (fun y hy => ?_) i j
    have h4 := h3 m (Nat.lt_succ_iff.1 m.2) y hy
    rw [← h4, Fintype.sum_prod_type, Finset.sum_eq_single m, Fintype.sum_prod_type]
    · simp [B]
    · intro n _ hn
      refine Finset.sum_eq_zero fun q _ => ?_
      simp only [B]
      rw [ite_eq_right fun h => hn (Fin.ext h.symm), mul_zero]
    · exact fun h => absurd (Finset.mem_univ m) h
  have h5 := finrank_span_eq_card hli
  simp only [Fintype.card_prod, Fintype.card_fin] at h5
  obtain ⟨W, hW, hd⟩ := exists_le_finrank_eq (W := Submodule.span ℝ (range v)) (n := k) (by rw [h5]; exact hk)
  exact ⟨W, hW.trans (Submodule.span_le.2 (by rintro _ ⟨q, rfl⟩; exact hv q)), hd⟩

end HalfStrip.Trial
