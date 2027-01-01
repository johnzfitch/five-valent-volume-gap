/-
The left end, part 17: the `m` products for given `m` and `n = dn / 2`, the independence of their traces, and the existence of the solution
with the trace `sin rt`.
-/
import FreeEnd.LeftEndExists

namespace FreeEnd.LeftEnd

open Polynomial Set HalfStrip HalfStrip.Corner MeasureTheory Filter Topology

/-- The number of raising steps in `y`. -/
def kk (dn j : ℕ) : ℕ := if Even dn then dn / 2 - 1 - j else dn / 2

/-- The solution number `j`, `j < m`. -/
noncomputable def fam (m dn j : ℕ) : ℝ × ℝ → ℝ := zz' (decide (Even dn)) j (xp j (m - 1 - j)) (qp (decide (Even dn)) j (kk dn j))

noncomputable def trf (m dn j : ℕ) : ℝ → ℝ := tr (decide (Even dn)) j (xp j (m - 1 - j)) (qp (decide (Even dn)) j (kk dn j))

theorem par_y {m dn j : ℕ} (hmn : Even dn → 2 * m ≤ dn) (hj : j < m) : d0 (decide (Even dn)) j + kk dn j = (dn : ℝ) / 2 := by
  by_cases h : Even dn
  · obtain ⟨k, hk⟩ := h
    have h' : Even dn := ⟨k, hk⟩
    have h1 := hmn h'
    have e : dn / 2 - 1 - j = k - (1 + j) := by omega
    simp only [d0, kk, h', decide_true, ite_true, e]
    rw [Nat.cast_sub (by omega), hk]; push_cast; ring
  · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 h
    have e : dn / 2 = k := by omega
    simp only [d0, kk, h, decide_false, ite_false, Bool.false_eq_true, e]
    rw [hk]; push_cast; ring

theorem par_x {m j : ℕ} (hj : j < m) : (j : ℝ) + 1 + ((m - 1 - j : ℕ) : ℝ) = m := by
  have : j + 1 + (m - 1 - j) = m := by omega
  exact_mod_cast this

theorem fam_eig_x {m j : ℕ} (hj : j < m) : Eig (ax j) (j + 1 / 2) m (xp j (m - 1 - j)) := by
  have := xp_eig j (m - 1 - j); rwa [par_x hj] at this

theorem fam_eig_y {m dn j : ℕ} (hmn : Even dn → 2 * m ≤ dn) (hj : j < m) :
    Eig (ay (decide (Even dn)) j) (j + 1 / 2) (dn / 2) (qp (decide (Even dn)) j (kk dn j)) := by
  have := qp_eig (decide (Even dn)) j (kk dn j); rwa [par_y hmn hj] at this

theorem fam_isLeft {m dn j : ℕ} (hmn : Even dn → 2 * m ≤ dn) (hj : j < m) : IsLeft m (dn / 2) (Even dn) (fam m dn j) :=
  zz_isLeft _ j (fun h => decide_eq_true h) (fam_eig_x hj) (fam_eig_y hmn hj)

theorem trf_mem {m dn j : ℕ} (hmn : Even dn → 2 * m ≤ dn) (hj : j < m) : trf m dn j ∈ Sp ((dn : ℝ) / 2 - m + 1) (m - 1) := by
  have := tr_mem (decide (Even dn)) j (kk dn j) (m - 1 - j)
  rw [par_y hmn hj] at this
  have e1 : (dn : ℝ) / 2 - j - ((m - 1 - j : ℕ) : ℝ) = (dn : ℝ) / 2 - m + 1 := by have := par_x hj; linarith
  rwa [e1, show j + (m - 1 - j) = m - 1 by omega] at this

theorem xp_neg_one (j k : ℕ) : (xp j k).eval (-1) ≠ 0 := by
  induction k with
  | zero => simp [xp]
  | succ k ih =>
    have h : (xp j (k + 1)).eval (-1) = -(2 * j + k + 2) * (xp j k).eval (-1) := by simp [xp, rr, dd]; ring
    rw [h]
    exact mul_ne_zero (neg_ne_zero.2 (by positivity)) ih

/-- The traces are independent. -/
theorem trf_indep {m dn : ℕ} (a : ℕ → ℝ) (h : ∀ t ∈ Ioo 0 Real.pi, ∑ j ∈ Finset.range m, a j * trf m dn j t = 0) : ∀ j < m, a j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    set cl := decide (Even dn) with hcl
    set τ : ℝ → ℝ := fun t => if cl then Real.sin t else √2 * Real.sin (t / 2) with hτ
    have τc : Continuous τ := by rw [hτ]; cases cl <;> simp <;> fun_prop
    have τ0 : τ 0 = 0 := by rw [hτ]; cases cl <;> simp
    have τp : ∀ t ∈ Ioo 0 Real.pi, 0 < τ t := fun t ht => by
      have h1 := Real.sin_pos_of_mem_Ioo ht
      have h2 : 0 < Real.sin (t / 2) := Real.sin_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
      rw [hτ]; cases cl <;> simp <;> positivity
    set g : ℕ → ℝ → ℝ := fun i t => (xp i (m - 1 - i)).eval (-Real.cos t) * (qp cl i (kk dn i)).eval (Real.cos t) with hg
    have e : ∀ i t, trf m dn i t = τ t ^ (2 * i + 1) * g i t := fun i t => by rw [trf, tr_eq, hg]; simp only [← hcl, hτ]; ring
    have gc : ∀ i, Continuous (g i) := fun i => (((xp i (m - 1 - i)).continuous).comp (by fun_prop)).mul (((qp cl i (kk dn i)).continuous).comp (by fun_prop))
    set G : ℝ → ℝ := fun t => ∑ i ∈ Finset.range m, a i * (τ t ^ (2 * (i - j)) * g i t) with hG
    have Gc : Continuous G := by rw [hG]; fun_prop
    have G0 : ∀ t ∈ Ioo 0 Real.pi, G t = 0 := fun t ht => by
      have h1 : τ t ^ (2 * j + 1) * G t = 0 := by
        rw [← h t ht, hG, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rcases lt_or_ge i j with hij | hij
        · rw [ih i hij (Finset.mem_range.1 hi)]; ring
        · rw [e, show 2 * i + 1 = (2 * j + 1) + 2 * (i - j) by omega, pow_add]; ring
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (τp t ht).ne')
    have G1 : G 0 = 0 := by
      have := EqOn.of_subset_closure (s := Ioo 0 Real.pi) (t := Icc 0 Real.pi) (f := G) (g := fun _ => 0) G0 Gc.continuousOn continuousOn_const
        Ioo_subset_Icc_self (by rw [closure_Ioo Real.pi_pos.ne])
      exact this ⟨le_rfl, Real.pi_pos.le⟩
    have G2 : G 0 = a j * g j 0 := by
      rw [hG]; simp only
      rw [Finset.sum_eq_single j]
      · simp
      · intro i hi hij
        rcases lt_or_gt_of_ne hij with h1 | h1
        · rw [ih i h1 (Finset.mem_range.1 hi)]; ring
        · rw [τ0, zero_pow (by omega)]; ring
      · intro h1; exact absurd (Finset.mem_range.2 hj) h1
    rw [G2] at G1
    refine (mul_eq_zero.1 G1).resolve_right ?_
    simp only [hg, Real.cos_zero]
    exact mul_ne_zero (xp_neg_one _ _) (qp_one _ _ _)

/-- The traces of the products span the sines. -/
theorem sin_of_trf {m dn : ℕ} (hmn : Even dn → 2 * m ≤ dn) (hm : 0 < m) {f : ℝ → ℝ} (hf : f ∈ Sp ((dn : ℝ) / 2 - m + 1) (m - 1)) :
    ∃ c : ℕ → ℝ, f = fun t => ∑ j ∈ Finset.range m, c j * trf m dn j t := by
  set S := Sp ((dn : ℝ) / 2 - m + 1) (m - 1) with hS
  set v : Fin m → ℝ → ℝ := fun j => trf m dn j with hv
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := trf_indep (m := m) (dn := dn) (fun j => if h : j < m then g ⟨j, h⟩ else 0) (fun t _ => by
      have h1 := congrFun hg t
      rw [Finset.sum_range]
      simpa [hv] using h1) i i.2
    simpa using this
  have hle : Submodule.span ℝ (range v) ≤ S := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact trf_mem hmn j.2)
  have : FiniteDimensional ℝ S := by rw [hS, Sp]; exact FiniteDimensional.span_of_finite ℝ (finite_range _)
  have h1 : Module.finrank ℝ S ≤ Module.finrank ℝ (Submodule.span ℝ (range v)) := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
    refine (finrank_range_le_card _).trans ?_
    rw [Fintype.card_fin]; omega
  rw [← Submodule.eq_of_le_of_finrank_le hle h1, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun j => if h : j < m then c ⟨j, h⟩ else 0, ?_⟩
  rw [← hc]; funext t
  rw [Finset.sum_range]; simp [hv]

theorem trf_diff (m dn j : ℕ) : Differentiable ℝ (trf m dn j) := by
  have e : trf m dn j = fun t => tr (decide (Even dn)) j (xp j (m - 1 - j)) (qp (decide (Even dn)) j (kk dn j)) t := rfl
  rw [e]
  simp only [tr_eq]
  have c1 : Differentiable ℝ fun t : ℝ => Real.cos t := by fun_prop
  refine Differentiable.mul (Differentiable.mul ?_ ((xp j (m - 1 - j)).differentiable.comp c1.neg)) ((qp (decide (Even dn)) j (kk dn j)).differentiable.comp c1)
  split_ifs <;> fun_prop

/-- **Lemma 2.1**, existence. -/
theorem left_exists {m dn : ℕ} (hmn : Even dn → 2 * m ≤ dn) {R : ℕ} (hR : leftFree m dn R) :
    ∃ P, IsLeft m (dn / 2) (Even dn) P ∧ ContDiffOn ℝ 2 P (Ioi 0 ×ˢ Icc 0 Real.pi) ∧
      ∃ C : ℝ, ∀ s, 1 ≤ s → ∀ t ∈ Ioo 0 Real.pi, |P (s, t) - Real.sin (R / 2 * t)| ≤ C * Real.exp (-s) ∧
        |deriv (fun x => P (s, x)) t - R / 2 * Real.cos (R / 2 * t)| ≤ C * Real.exp (-s) := by
  obtain ⟨i, hi, hRi⟩ := hR
  have hm : 0 < m := by omega
  have hsin : (fun t => Real.sin ((R : ℝ) / 2 * t)) ∈ Sp ((dn : ℝ) / 2 - m + 1) (m - 1) := by
    have e : (R : ℝ) = |(dn : ℝ) - 2 * m + 2 + 4 * i| := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hRi
    have h1 := sin_mem' (r := (dn : ℝ) / 2 - m + 1) (k := m - 1) (u := ((dn : ℝ) - 2 * m + 2 + 4 * i) / 2) i (by omega) (by ring)
    rcases abs_choice ((dn : ℝ) - 2 * m + 2 + 4 * i) with h | h
    · rw [e, h]; exact h1
    · rw [e, h]
      convert (Sp _ _).smul_mem (-1) h1 using 1
      funext t; simp only [Pi.smul_apply, smul_eq_mul]; rw [neg_div, neg_mul, Real.sin_neg]; ring
  obtain ⟨c, hc⟩ := sin_of_trf hmn hm hsin
  choose C hC0 hC using fun j => zz_rate (decide (Even dn)) j (xp j (m - 1 - j)) (qp (decide (Even dn)) j (kk dn j))
  refine ⟨fun r => ∑ j : Fin m, c j * fam m dn j r, isLeft_sum _ (fun j : Fin m => fam m dn j) (fun j => fam_isLeft hmn j.2) (fun j => c j), ?_,
    ∑ j : Fin m, |c j| * C j, fun s hs t ht => ?_⟩
  · exact ContDiffOn.sum fun j _ => contDiffOn_const.mul (zz_smooth _ _ _ _)
  have hE := Real.exp_pos (-s)
  have e0 : (fun t => Real.sin ((R : ℝ) / 2 * t)) = fun t => ∑ j : Fin m, c j * trf m dn j t := by rw [hc]; funext t; rw [Finset.sum_range]
  constructor
  · rw [show Real.sin ((R : ℝ) / 2 * t) = ∑ j : Fin m, c j * trf m dn j t from congrFun e0 t, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hC j s hs).1 t (Ioo_subset_Icc_self ht)) (abs_nonneg _)
  · have d1 : ∀ j : Fin m, HasDerivAt (fun x => c j * fam m dn j (s, x)) (c j * deriv (fun x => fam m dn j (s, x)) t) t := fun j => by
      have hO : ((s, t) : ℝ × ℝ) ∈ Om := ⟨show 0 < s by linarith, ht⟩
      exact (zz_t hO _ j _ _).differentiableAt.hasDerivAt.const_mul _
    have d2 : ∀ j : Fin m, HasDerivAt (fun x => c j * trf m dn j x) (c j * deriv (trf m dn j) t) t := fun j => (trf_diff m dn j t).hasDerivAt.const_mul _
    have e1 : (R : ℝ) / 2 * Real.cos (R / 2 * t) = ∑ j : Fin m, c j * deriv (trf m dn j) t := by
      have h1 : HasDerivAt (fun t => Real.sin ((R : ℝ) / 2 * t)) ((R : ℝ) / 2 * Real.cos (R / 2 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul ((R : ℝ) / 2)).sin
      rw [e0] at h1
      exact h1.unique (HasDerivAt.fun_sum fun j _ => d2 j)
    rw [e1, (HasDerivAt.fun_sum fun j _ => d1 j).deriv, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hC j s hs).2 t ht) (abs_nonneg _)

end FreeEnd.LeftEnd
