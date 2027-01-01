/-
The lower bound of `form_limit`, part 19: a min-max value below `x / L` gives a test function of norm `√L` with a small image that is
orthogonal to at most `i` given modes.
-/
import FreeEnd.LowerScale
import HalfStrip.Levels
import HalfStrip.TrialsConv

namespace FreeEnd.Lower.Pick

open MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Upper FreeEnd.Lower.Energy FreeEnd.Lower.Local FreeEnd.Lower.Sum FreeEnd.Lower.Green
  FreeEnd.Lower.Scale Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-! ### The space of test functions -/

theorem core_zero (closed : Prop) : IsCore closed fun _ => 0 :=
  ⟨contDiff_const, ⟨0, fun _ _ _ => rfl⟩, ⟨1, one_pos, fun _ _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem core_false {closed : Prop} {F : ℝ × ℝ → ℝ} (h : IsCore closed F) : IsCore False F :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun h => h.elim⟩

theorem core_add {closed : Prop} (F G : ℝ × ℝ → ℝ) (hF : IsCore closed F) (hG : IsCore closed G) : IsCore closed fun p => F p + G p := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := HalfStrip.Trial.core_add F G (core_false hF) (core_false hG)
  exact ⟨a1, a2, a3, a4, a5, fun h s hs => by simp only [hF.2.2.2.2.2 h s hs, hG.2.2.2.2.2 h s hs, add_zero]⟩

theorem core_smul {closed : Prop} (r : ℝ) (F : ℝ × ℝ → ℝ) (hF : IsCore closed F) : IsCore closed fun p => r * F p := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := HalfStrip.Trial.core_smul r F (core_false hF)
  exact ⟨a1, a2, a3, a4, a5, fun h s hs => by simp only [hF.2.2.2.2.2 h s hs, mul_zero]⟩

theorem mem_core {m n lam c : ℝ} {closed : Prop} {q : H × H} (h : q ∈ Submodule.span ℝ (testGraph m n lam c (IsCore closed))) :
    q ∈ testGraph m n lam c (IsCore closed) :=
  (mem_span_testGraph (core_zero closed) core_add core_smul fun _ hF => contDiff_infty.1 hF.1 2).1 h

/-- The span of the test graph has subspaces of each dimension. -/
theorem exists_sub (m : ℕ) (hpar : (lam - dn) % 2 = 0) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    ∃ W : Submodule ℝ (H × H), W ≤ Submodule.span ℝ (testGraph m (dn / 2) lam c (IsCore (Even dn))) ∧ Module.finrank ℝ W = j := by
  by_cases hf : FiniteDimensional ℝ (Submodule.span ℝ (testGraph m (dn / 2) lam c (IsCore (Even dn))))
  · obtain ⟨W, hW, hd⟩ := stripGraph_exists_finrank (m := m) hpar hc j
    have e : stripGraph m (dn / 2) lam c (Even dn) = Submodule.span ℝ (testGraph m (dn / 2) lam c (IsCore (Even dn))) :=
      (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq
    exact ⟨W, e ▸ hW, hd⟩
  · exact exists_finrank_eq_of_not_finite hf j

/-! ### The modes on the strip -/

/-- A mode on the long rectangle, extended by zero. -/
noncomputable def mode (m dn : ℕ) (lam : ℤ) (c : ℝ) (q : ℕ × ℕ) : ℝ × ℝ → ℝ :=
  (rt (√(len c)) (len c - √(len c)) Real.pi).indicator fun p =>
    Real.sin (q.1 / 2 * p.2) * md (leftFree m dn q.1) (kk m dn lam q) ((p.1 - √(len c)) / (len c - √(len c) - √(len c)))

theorem mode_memLp (c : ℝ) (q : ℕ × ℕ) : MemLp (mode m dn lam c q) 2 (volume.restrict strip) := by
  have c1 := continuous_md (leftFree m dn q.1) (kk m dn lam q)
  have := rt_fin (√(len c)) (len c - √(len c)) Real.pi
  have h1 : MemLp (fun p : ℝ × ℝ => Real.sin (q.1 / 2 * p.2) *
      md (leftFree m dn q.1) (kk m dn lam q) ((p.1 - √(len c)) / (len c - √(len c) - √(len c)))) 2
      (volume.restrict (rt (√(len c)) (len c - √(len c)) Real.pi)) :=
    MemLp.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 (.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_md_le _ _ _)).trans (Real.abs_sin_le_one _))
  exact ((memLp_indicator_iff_restrict (rt_meas _ _ _).nullMeasurableSet).2 h1).mono_measure Measure.restrict_le_self

/-- The product with a mode is the coefficient. -/
theorem mode_coef {c : ℝ} {F : ℝ × ℝ → ℝ} (hF : Continuous F) (hy : 16 ≤ len c) (q : ℕ × ℕ) :
    ∫ p in strip, mode m dn lam c q p * F p = (len c - √(len c) - √(len c)) * coef m dn lam (uu c F) q := by
  obtain ⟨a1, a2, a3⟩ := sqrt_facts hy
  have c1 := continuous_md (leftFree m dn q.1) (kk m dn lam q)
  set b := √(len c) with hb
  set T := len c - b with hT
  have hd : 0 < T - b := by linarith
  have hsub : rt b T Real.pi ⊆ strip := rt_sub (by linarith) le_rfl
  have e1 : ∀ p, mode m dn lam c q p * F p = (rt b T Real.pi).indicator (fun p => F p * Real.sin (q.1 / 2 * p.2) *
      md (leftFree m dn q.1) (kk m dn lam q) ((p.1 - b) / (T - b))) p := fun p => by
    unfold mode
    by_cases hp : p ∈ rt b T Real.pi
    · rw [indicator_of_mem hp, indicator_of_mem hp]; ring
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_mul]
  simp_rw [e1]
  rw [setIntegral_indicator (rt_meas _ _ _), inter_eq_self_of_subset_right hsub]
  unfold rt
  rw [(iter (by fun_prop) (by linarith)).2, coef_eq]
  have h1 := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := 1)
    (f := fun s => ∫ t in (0 : ℝ)..Real.pi, F (s, t) * Real.sin (q.1 / 2 * t) * md (leftFree m dn q.1) (kk m dn lam q) ((s - b) / (T - b))) (T - b) b
  rw [mul_zero, zero_add, mul_one, sub_add_cancel] at h1
  rw [← h1]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => intervalIntegral.integral_congr fun t _ => ?_
  simp only [uu]
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hd.ne', add_comm ((T - b) * x)]

/-- **The choice of the test function.** -/
theorem pick (hpar : (lam - dn) % 2 = 0) {i : ℕ} (S : Finset (ℕ × ℕ)) (hS : S.card ≤ i) {c x : ℝ} (hc : 0 < c) (hc1 : c < Real.exp (-1))
    (hy : 16 ≤ len c) (hx : len c * minMaxValue (stripGraph m (dn / 2) lam c (Even dn)) i < x) :
    ∃ F, Good m dn lam x c F ∧ ∫ p in strip, F p ^ 2 = len c ∧ ∀ q ∈ S, coef m dn lam (uu c F) q = 0 := by
  classical
  have hL : 0 < len c := by linarith
  have h0 : ∀ g, ((0 : H), g) ∈ stripGraph m (dn / 2) lam c (Even dn) → g = 0 := fun g hg => stripGraph_closable _ _ _ _ _ hg
  have hsub := exists_sub m hpar hc (i + 1)
  unfold stripGraph at hx h0
  rw [minMaxValue_closure h0 hsub, mul_comm, ← lt_div_iff₀ hL] at hx
  have h0' : ∀ g, ((0 : H), g) ∈ Submodule.span ℝ (testGraph m (dn / 2) lam c (IsCore (Even dn))) → g = 0 := fun g hg =>
    h0 g (Submodule.le_topologicalClosure _ hg)
  obtain ⟨a, ⟨ha0, W, hW, hd, hWa⟩, hax⟩ := exists_lt_of_csInf_lt (minMaxValue_nonempty h0' hsub) hx
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  set U : Submodule ℝ H := Submodule.span ℝ (S.image fun q => (mode_memLp (m := m) (dn := dn) (lam := lam) c q).toLp (mode m dn lam c q)) with hU
  have : FiniteDimensional ℝ U := FiniteDimensional.span_finset ℝ _
  have hUd : Module.finrank ℝ U < Module.finrank ℝ W := by
    have h1 := finrank_span_finset_le_card (R := ℝ) (S.image fun q => (mode_memLp (m := m) (dn := dn) (lam := lam) c q).toLp (mode m dn lam c q))
    have h2 := Finset.card_image_le (s := S) (f := fun q => (mode_memLp (m := m) (dn := dn) (lam := lam) c q).toLp (mode m dn lam c q))
    unfold Set.finrank at h1
    rw [hd]
    exact Nat.lt_succ_of_le (h1.trans (h2.trans hS))
  obtain ⟨q, hq, hq0, hqU⟩ := exists_orthogonal h0' hW hUd
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 hq0
  set r := √(len c) / ‖q.1‖ with hr
  obtain ⟨F, hF, e1, e2⟩ := mem_core (hW (W.smul_mem r hq))
  have n1 : ∫ p in strip, F p ^ 2 = len c := by
    rw [← HalfStrip.norm_sq_eq _ e1, Prod.smul_fst, norm_smul, hr, norm_div, norm_norm, div_mul_cancel₀ _ hn.ne', Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hL.le]
  have n2 : ∫ p in strip, stripL m (dn / 2) lam c F p ^ 2 ≤ x ^ 2 / len c := by
    rw [← HalfStrip.norm_sq_eq _ e2]
    have h1 := hWa _ (W.smul_mem r hq)
    rw [← HalfStrip.norm_sq_eq _ e1] at n1
    have h2 : ‖(r • q).2‖ ≤ x / len c * ‖(r • q).1‖ := h1.trans (mul_le_mul_of_nonneg_right hax.le (norm_nonneg _))
    calc _ ≤ (x / len c * ‖(r • q).1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = _ := by rw [mul_pow, n1]; field_simp
  refine ⟨F, ⟨hc, hc1, hF, n1.le, n2⟩, n1, fun p hp => ?_⟩
  have h1 := hqU _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem
    (fun q => (mode_memLp (m := m) (dn := dn) (lam := lam) c q).toLp (mode m dn lam c q)) hp)))
  have h2 : inner ℝ ((mode_memLp (m := m) (dn := dn) (lam := lam) c p).toLp (mode m dn lam c p)) (r • q).1 = 0 := by
    rw [Prod.smul_fst, inner_smul_right, h1, mul_zero]
  have h3 : inner ℝ ((mode_memLp (m := m) (dn := dn) (lam := lam) c p).toLp (mode m dn lam c p)) (r • q).1 = ∫ z in strip, mode m dn lam c p z * F z := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(mode_memLp (m := m) (dn := dn) (lam := lam) c p).coeFn_toLp, e1] with z h4 h5
    rw [h4, h5]; simp [mul_comm]
  rw [h2, mode_coef hF.1.continuous hy] at h3
  obtain ⟨a1, a2, a3⟩ := sqrt_facts hy
  exact (mul_eq_zero.1 h3.symm).resolve_left (by linarith)

end FreeEnd.Lower.Pick
