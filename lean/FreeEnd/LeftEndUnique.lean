/-
The left end, part 23: every element of the class `Sl m n` is a combination of the `m` products, by induction on `m` with the lowering operator.
This gives the uniqueness at the left end.
-/
import FreeEnd.LeftEndKer

namespace FreeEnd.LeftEnd

open Polynomial Set HalfStrip HalfStrip.Corner MeasureTheory Filter Topology

theorem zz_sl (cl : Bool) (j : ℕ) {p q : ℝ[X]} {m n : ℝ} (hp : Eig (ax j) (j + 1 / 2) m p) (hq : Eig (ay cl j) (j + 1 / 2) n q) : Sl m n (zz' cl j p q) :=
  sl_of_isLeft (zz_isLeft cl j (closed := False) False.elim hp hq)

/-- The lowering operator on the products. -/
theorem ll_zz (cl : Bool) (j : ℕ) (m : ℝ) (p q : ℝ[X]) {r : ℝ × ℝ} (hr : r ∈ Om) :
    ll m (zz' cl j p q) r = zz' cl j (dd (ax j) p + C (m - 1 / 2) * X * p) q r := by
  obtain ⟨h1, h2, -⟩ := om_facts (s := r.1) (t := r.2) hr
  rw [ll, show Dt (zz' cl j p q) r = _ from (zz_t (s := r.1) (t := r.2) hr cl j p q).deriv, show Ds (zz' cl j p q) r = _ from (zz_s (s := r.1) (t := r.2) hr cl j p q).deriv]
  simp only [zz', eval_add, eval_mul, eval_C, eval_X]
  field_simp
  ring

theorem par_xp (j k : ℕ) : Eig (ax j) (j + 1 / 2) ((j + 1 + k : ℕ) : ℝ) (xp j k) := by
  have := xp_eig j k; push_cast; exact this

/-- The product number `j` for `m`, with given factors in `y`. -/
noncomputable def ff (cl : Bool) (q : ℕ → ℝ[X]) (m j : ℕ) : ℝ × ℝ → ℝ := zz' cl j (xp j (m - 1 - j)) (q j)

theorem ff_sl {cl : Bool} {q : ℕ → ℝ[X]} {n : ℝ} {m j : ℕ} (hj : j < m) (hq : Eig (ay cl j) (j + 1 / 2) n (q j)) : Sl m n (ff cl q m j) := by
  have := par_xp j (m - 1 - j)
  rw [show j + 1 + (m - 1 - j) = m by omega] at this
  exact zz_sl cl j this hq

theorem sl_sum {m n : ℝ} {P : ℝ × ℝ → ℝ} (hP : Sl m n P) (N : ℕ) (f : ℕ → ℝ × ℝ → ℝ) (hf : ∀ j < N, Sl m n (f j)) (c : ℕ → ℝ) :
    Sl m n (fun r => P r + ∑ j ∈ Finset.range N, c j * f j r) ∧
      ∀ r ∈ Om, ll m (fun r => P r + ∑ j ∈ Finset.range N, c j * f j r) r = ll m P r + ∑ j ∈ Finset.range N, c j * ll m (f j) r := by
  induction N with
  | zero => simpa using hP
  | succ N ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hf j (by omega)
    have h3 := h1.add_smul (hf N (by omega)) (c N)
    have e : (fun r => P r + ∑ j ∈ Finset.range (N + 1), c j * f j r) = fun r => (P r + ∑ j ∈ Finset.range N, c j * f j r) + c N * f N r := by
      funext r; rw [Finset.sum_range_succ]; ring
    rw [e]
    refine ⟨h3, fun r hr => ?_⟩
    rw [(Rg.ll_add h1.reg (hf N (by omega)).reg (c N) hr).2, h2 r hr, Finset.sum_range_succ]; ring

/-- The highest product is in the kernel. -/
theorem ff_top (cl : Bool) (q : ℕ → ℝ[X]) (M : ℕ) {r : ℝ × ℝ} (hr : r ∈ Om) : ll ((M : ℝ) + 1) (ff cl q (M + 1) M) r = 0 := by
  rw [ff, ll_zz cl M _ _ _ hr, show M + 1 - 1 - M = 0 by omega]
  have e : dd (ax M) (xp M 0) + C ((M : ℝ) + 1 - 1 / 2) * X * xp M 0 = 0 := by
    rw [show (M : ℝ) + 1 - 1 / 2 = M + 1 / 2 by ring]
    simp only [xp, dd, ax, derivative_one]; ring
  rw [e]; simp [zz']

/-- The other products are lowered to the products for `m - 1`. -/
theorem ff_low (cl : Bool) (q : ℕ → ℝ[X]) {M j : ℕ} (hj : j < M) {r : ℝ × ℝ} (hr : r ∈ Om) :
    ll ((M : ℝ) + 1) (ff cl q (M + 1) j) r = (((M : ℝ) + 1 / 2) ^ 2 - (j + 1 / 2) ^ 2) * ff cl q M j r := by
  rw [ff, ll_zz cl j _ _ _ hr, show M + 1 - 1 - j = (M - 1 - j) + 1 by omega]
  have h1 : ((j : ℝ) + 1 + ((M - 1 - j : ℕ) : ℝ)) = M := by
    have : j + 1 + (M - 1 - j) = M := by omega
    exact_mod_cast this
  have h2 := xp_eig j (M - 1 - j)
  rw [h1] at h2
  have h3 := lower_rr h2
  have e : dd (ax j) (xp j (M - 1 - j + 1)) + C ((M : ℝ) + 1 - 1 / 2) * X * xp j (M - 1 - j + 1) = C (((M : ℝ) + 1 / 2) ^ 2 - (j + 1 / 2) ^ 2) * xp j (M - 1 - j) := by
    rw [show (M : ℝ) + 1 - 1 / 2 = M + 1 / 2 by ring, xp, h1]; exact h3
  rw [e, ff]
  simp only [zz', eval_mul, eval_C]; ring

/-- The highest product is not zero. -/
theorem ff_ne (cl : Bool) (q : ℕ → ℝ[X]) (M : ℕ) (hq : (q M).eval 1 ≠ 0) : ∃ r ∈ Om, ff cl q (M + 1) M r ≠ 0 := by
  have hc : ContinuousOn (fun t : ℝ => (q M).eval ((1 + Real.cosh 1 * Real.cos t) / (Real.cosh 1 + Real.cos t))) (Icc 0 1) := by
    refine (q M).continuous.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ => ?_)
    have := Real.one_lt_cosh.2 (one_ne_zero (α := ℝ)); have := Real.neg_one_le_cos t; linarith
  have h0 : (q M).eval ((1 + Real.cosh 1 * Real.cos 0) / (Real.cosh 1 + Real.cos 0)) ≠ 0 := by
    have : 0 < Real.cosh 1 := Real.cosh_pos 1
    rw [Real.cos_zero, mul_one, add_comm, div_self (by linarith)]; exact hq
  have hev := (hc 0 ⟨le_rfl, zero_le_one⟩).eventually_ne h0
  have hev' := hev.filter_mono (nhdsWithin_mono 0 (Ioo_subset_Icc_self : Ioo (0 : ℝ) 1 ⊆ Icc 0 1))
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨t, h1, h2⟩ := (hev'.and self_mem_nhdsWithin).exists
  have hO : ((1, t) : ℝ × ℝ) ∈ Om := ⟨show (0 : ℝ) < 1 from one_pos, h2.1, by linarith [h2.2, Real.pi_gt_three]⟩
  refine ⟨(1, t), hO, ?_⟩
  rw [ff, show M + 1 - 1 - M = 0 by omega, zz', xp]
  simp only [eval_one, mul_one]
  exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_pos.2 (ww_pos hO cl)).ne') h1

/-- **The structure of the class.** -/
theorem sl_span (cl : Bool) (q : ℕ → ℝ[X]) (n : ℝ) : ∀ m : ℕ, (∀ j < m, Eig (ay cl j) (j + 1 / 2) n (q j) ∧ (q j).eval 1 ≠ 0) → ∀ P, Sl m n P →
    ∃ c : ℕ → ℝ, ∀ r ∈ Om, P r = ∑ j ∈ Finset.range m, c j * ff cl q m j r := by
  intro m
  induction m with
  | zero =>
    intro _ P hP
    refine ⟨fun _ => 0, fun r hr => ?_⟩
    have h0 : Sl 0 n P := by simpa using hP
    rw [null_zero h0 r hr]; simp
  | succ M ih =>
    intro hq P hP
    push_cast at hP
    have hL := hP.lower
    rw [show (M : ℝ) + 1 - 1 = M by ring] at hL
    obtain ⟨c, hc⟩ := ih (fun j hj => hq j (by omega)) _ hL
    set ν : ℕ → ℝ := fun j => ((M : ℝ) + 1 / 2) ^ 2 - (j + 1 / 2) ^ 2 with hν
    have hf : ∀ j < M + 1, Sl ((M : ℝ) + 1) n (ff cl q (M + 1) j) := fun j hj => by
      have := ff_sl (cl := cl) (n := n) hj (hq j hj).1; push_cast at this; exact this
    obtain ⟨s1, s2⟩ := sl_sum hP M (ff cl q (M + 1)) (fun j hj => hf j (by omega)) fun j => -(c j / ν j)
    obtain ⟨r₀, h0, hne⟩ := ff_ne cl q M (hq M (by omega)).2
    obtain ⟨d, hd⟩ := ker_dim s1 (fun r hr => by
      rw [s2 r hr, hc r hr, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [ff_low cl q hj hr]
      have : ν j ≠ 0 := by
        have h1 : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
        have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
        have : 0 < ν j := by simp only [hν]; nlinarith
        exact this.ne'
      change c j * ff cl q M j r + -(c j / ν j) * (ν j * ff cl q M j r) = 0
      field_simp; ring) (hf M (by omega)) (fun r hr => ff_top cl q M hr) h0 hne
    refine ⟨fun j => if j < M then c j / ν j else d, fun r hr => ?_⟩
    have h1 := hd r hr
    rw [Finset.sum_range_succ]
    simp only [lt_irrefl, ite_false]
    rw [← h1]
    have h2 : ∑ j ∈ Finset.range M, (if j < M then c j / ν j else d) * ff cl q (M + 1) j r = -∑ j ∈ Finset.range M, -(c j / ν j) * ff cl q (M + 1) j r := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ite_eq_left (Finset.mem_range.1 hj)]; ring
    rw [h2]; ring

/-- **Lemma 2.1**, uniqueness. -/
theorem left_unique {m dn : ℕ} (hmn : Even dn → 2 * m ≤ dn) {P : ℝ × ℝ → ℝ} (hP : IsLeft m (dn / 2) (Even dn) P) :
    ∃ (a : ℕ → ℝ) (C : ℝ), ∀ s, 1 ≤ s → ∀ t ∈ Icc 0 Real.pi,
      |P (s, t) - ∑ j ∈ Finset.range m, a j * Real.sin (((dn : ℝ) / 2 - m + 1 + 2 * j) * t)| ≤ C * Real.exp (-s) := by
  set cl := decide (Even dn) with hcl
  obtain ⟨c, hc⟩ := sl_span cl (fun j => qp cl j (kk dn j)) ((dn : ℝ) / 2) m (fun j hj => ⟨fam_eig_y hmn hj, qp_one _ _ _⟩) P (sl_of_isLeft hP)
  -- The formula holds up to the sides.
  have hall : ∀ s, 1 ≤ s → ∀ t ∈ Icc 0 Real.pi, P (s, t) = ∑ j ∈ Finset.range m, c j * fam m dn j (s, t) := fun s hs => by
    have hs0 : 0 ≤ s := by linarith
    have hl : ∀ f : ℝ × ℝ → ℝ, ContinuousOn f closedStrip → ContinuousOn (fun t => f (s, t)) (Icc 0 Real.pi) := fun f hf =>
      hf.comp (by fun_prop : Continuous fun t : ℝ => ((s, t) : ℝ × ℝ)).continuousOn fun t ht => ⟨hs0, ht⟩
    refine EqOn.of_subset_closure (s := Ioo 0 Real.pi) (fun t ht => hc (s, t) ⟨show 0 < s by linarith, ht⟩) (hl P hP.1)
      (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (hl _ (zz_cont _ _ _ _))) Ioo_subset_Icc_self ?_
    rw [closure_Ioo Real.pi_pos.ne]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · subst h0
    exact ⟨fun _ => 0, 0, fun s hs t ht => by rw [hall s hs t ht]; simp⟩
  choose C hC0 hC using fun j => zz_rate cl j (xp j (m - 1 - j)) (qp cl j (kk dn j))
  have hmem : (fun t => ∑ j ∈ Finset.range m, c j * trf m dn j t) ∈ Sp ((dn : ℝ) / 2 - m + 1) (m - 1) := by
    have e : (fun t => ∑ j ∈ Finset.range m, c j * trf m dn j t) = ∑ j ∈ Finset.range m, c j • trf m dn j := by funext t; simp
    rw [e]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (trf_mem hmn (Finset.mem_range.1 hj))
  rw [Sp, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨b, hb⟩ := hmem
  refine ⟨fun j => if h : j < m - 1 + 1 then b ⟨j, h⟩ else 0, ∑ j ∈ Finset.range m, |c j| * C j, fun s hs t ht => ?_⟩
  have e : ∑ j ∈ Finset.range m, (if h : j < m - 1 + 1 then b ⟨j, h⟩ else 0) * Real.sin (((dn : ℝ) / 2 - m + 1 + 2 * j) * t) =
      ∑ j ∈ Finset.range m, c j * trf m dn j t := by
    have h1 := congrFun hb t
    rw [← h1, show Finset.range m = Finset.range (m - 1 + 1) by rw [Nat.sub_add_cancel h0], Finset.sum_range]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [dite_eq_left j.2]
  rw [e, hall s hs t ht, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hC j s hs).1 t ht) (abs_nonneg _)

end FreeEnd.LeftEnd
