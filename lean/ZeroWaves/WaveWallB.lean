/-
"Which Wave at Zero?" (`masses.tex`), uniqueness of the waves, part 3: the conditions at the walls follow from the graph conditions.
-/
import ZeroWaves.WaveWallA

namespace ZeroWaves.Wall

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Rg ZeroWaves.Fun ZeroWaves.LeftC
open scoped ContDiff

variable {E : End}

/-- An identity for the test functions passes to the graph of `H`. -/
theorem graph_core {u v : Cyl E.rad} (h : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ s ∈ E.rad, φ (s, 0) = 0) → (E.Integral → ∀ s ∈ E.rad, φ (s, Real.pi) = 0) →
    ∀ x : Cyl E.rad × Cyl E.rad, x.1 =ᵐ[volume.restrict (cyl E.rad)] φ → x.2 =ᵐ[volume.restrict (cyl E.rad)] endOp E.pot φ → inner ℝ x.2 u = inner ℝ x.1 v) :
    ∀ x ∈ E.graph, inner ℝ x.2 u = inner ℝ x.1 v := by
  cases E with
  | left m dn =>
    refine graph_test ?_
    rintro x ⟨φ, h1, h2, h3⟩
    exact h φ h1.1 (fun s hs => h1.2.2.2.2.1 s (le_of_lt hs)) (fun hc s hs => h1.2.2.2.2.2 hc s (le_of_lt hs)) x h2 h3
  | right lam =>
    refine graph_test ?_
    rintro x ⟨φ, h1, h2, h3⟩
    exact h φ h1.1 (fun s _ => h1.2.2.1 s) (fun hc s _ => h1.2.2.2 hc s) x h2 h3

theorem mem_endGraph {I : Set ℝ} {V : ℝ × ℝ → ℝ} {P : (ℝ × ℝ → ℝ) → Prop} {φ : ℝ × ℝ → ℝ} (h : P φ) {x : Cyl I × Cyl I} (h1 : x.1 =ᵐ[volume.restrict (cyl I)] φ)
    (h2 : x.2 =ᵐ[volume.restrict (cyl I)] endOp V φ) : x ∈ endGraph I V P := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, h, h1, h2⟩)

/-- The products `η(y) a(t)` with `a(0) = 0`, and `a(π) = 0` for integral spin, are in the graph. -/
theorem mem_graph {η : ℝ → ℝ} {c d : ℝ} (h : Tst E η c d) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (h0 : a 0 = 0) (hπ : E.Integral → a Real.pi = 0) {x : Cyl E.rad × Cyl E.rad}
    (h1 : x.1 =ᵐ[volume.restrict (cyl E.rad)] fun p => η p.1 * a p.2) (h2 : x.2 =ᵐ[volume.restrict (cyl E.rad)] endOp E.pot fun p => η p.1 * a p.2) : x ∈ E.graph := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => η p.1 * a p.2 := (h.smooth.comp contDiff_fst).mul (ha.comp contDiff_snd)
  cases E with
  | left m dn =>
    have hc : (0 : ℝ) < c := h.mem
    refine mem_endGraph (I := Ioi 0) (V := leftV m dn) (P := HalfStrip.IsCore (Even dn)) ⟨hs, ⟨d, fun p _ hp => ?_⟩, ⟨c, hc, fun p _ hp => ?_⟩, fun t _ => ?_, fun s _ => ?_, fun hcl s _ => ?_⟩ h1 h2
    · rw [h.zero p.1 fun h3 => absurd h3.2 (not_lt.2 hp), zero_mul]
    · have h3 : ∀ t : ℝ, |p.1| ≤ dist p (0, t) := fun t => by rw [Prod.dist_eq, Real.dist_eq, sub_zero]; exact le_max_left _ _
      have h4 : |p.1| < c := by rcases hp with hp | hp <;> exact (h3 _).trans_lt hp
      rw [h.zero p.1 fun h5 => absurd (h5.1.trans_le (le_abs_self _)) (not_lt.2 h4.le), zero_mul]
    · show η 0 * a t = 0
      rw [h.zero 0 fun h3 => absurd h3.1 (not_lt.2 hc.le), zero_mul]
    · simp only [h0, mul_zero]
    · simp only [hπ hcl, mul_zero]
  | right lam =>
    refine mem_endGraph (I := univ) (V := rightV lam) (P := IsRightCore (Even lam)) ⟨hs, ⟨|c| + |d|, fun s t _ hst => ?_⟩, fun s => ?_, fun hcl s => ?_⟩ h1 h2
    · simp only
      rw [h.zero s fun h3 => ?_, zero_mul]
      rcases le_total 0 s with h4 | h4
      · rw [abs_of_nonneg h4] at hst; linarith [h3.2, le_abs_self d, abs_nonneg c]
      · rw [abs_of_nonpos h4] at hst; linarith [h3.1, neg_abs_le c, abs_nonneg d]
    · simp only [h0, mul_zero]
    · simp only [hπ hcl, mul_zero]

theorem op_tst {η : ℝ → ℝ} {c d : ℝ} (h : Tst E η c d) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {p : ℝ × ℝ} (hp : p ∈ cyl E.rad) :
    endOp E.pot (fun p => η p.1 * a p.2) p = 2 * (deriv η p.1 * deriv a p.2) + E.pot p * (η p.1 * a p.2) := (h.reg ha).op (rad_open E) _ hp

/-- The two vectors of a test function. -/
theorem vec {η : ℝ → ℝ} {c d : ℝ} (h : Tst E η c d) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : ∃ x y : Cyl E.rad, x =ᵐ[volume.restrict (cyl E.rad)] (fun p => η p.1 * a p.2) ∧
    y =ᵐ[volume.restrict (cyl E.rad)] endOp E.pot fun p => η p.1 * a p.2 := by
  have R := h.reg ha
  have L1 := memLp_box (d := d) h.mem R.c fun p _ h1 => by rw [h.zero p.1 fun h2 => h1 (Ioo_subset_Icc_self h2), zero_mul]
  have L2 := memLp_box (d := d) h.mem ((R.cyt.const_mul 2).add ((pot_cont E).mul R.c)) fun p _ h1 => by
    show 2 * (deriv η p.1 * deriv a p.2) + E.pot p * (η p.1 * a p.2) = 0
    rw [h.dz h1, h.zero p.1 fun h2 => h1 (Ioo_subset_Icc_self h2)]; ring
  refine ⟨L1.toLp _, L2.toLp _, L1.coeFn_toLp, ?_⟩
  filter_upwards [L2.coeFn_toLp, ae_restrict_mem (CutW.meas E)] with p h1 h2
  rw [h1, op_tst h ha h2]; rfl

/-- A cutoff that is `1` up to `d`. -/
theorem exists_one (d : ℝ) : ∃ χ, Cut χ d (d + 1) :=
  ⟨fun y => Real.smoothTransition (d + 1 - y), Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id), fun y hy => Real.smoothTransition.one_of_one_le (by linarith),
    fun y hy => Real.smoothTransition.zero_of_nonpos (by linarith)⟩

/-- **The conditions at the walls.** -/
theorem walls {σ : ℝ} {F Fy Ft Fyt G Gy Gt Gyt : ℝ × ℝ → ℝ} (hU : IsPairSolution E σ (F, G)) (hF : Reg E.rad F Fy Ft Fyt) (hG : Reg E.rad G Gy Gt Gyt) :
    (∀ y ∈ E.rad, Fy (y, 0) = 0) ∧ (E.Integral → ∀ y ∈ E.rad, Fy (y, Real.pi) = 0) ∧ (¬E.Integral → ∀ y ∈ E.rad, Gy (y, Real.pi) = 0) := by
  have hp0 := Real.pi_pos.le
  have m1 : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, hp0⟩
  have m2 : Real.pi ∈ Icc 0 Real.pi := ⟨hp0, le_rfl⟩
  have col : ∀ {g : ℝ × ℝ → ℝ} {t : ℝ}, ContinuousOn g (E.rad ×ˢ Icc 0 Real.pi) → t ∈ Icc 0 Real.pi → ContinuousOn (fun y => g (y, t)) E.rad := fun hg ht =>
    hg.comp (by fun_prop) fun y hy => ⟨hy, ht⟩
  have mem := ae_restrict_mem (μ := volume) (CutW.meas E)
  have eqF : ∀ p ∈ cyl E.rad, 2 * Fyt p + E.pot p * F p = σ * G p := fun p hp => by rw [← hF.op (rad_open E) _ hp]; exact (hU.equation p hp).1
  have eqG : ∀ p ∈ cyl E.rad, 2 * Gyt p + E.pot p * G p = σ * F p := fun p hp => by rw [← hG.op (rad_open E) _ hp]; exact (hU.equation p hp).2
  -- the pairing with a test function in the domain of `H*`
  have keyF : ∀ {b : ℝ → ℝ}, ContDiff ℝ ∞ b → (¬E.Integral → b Real.pi = 0) → ∀ η c d, Tst E η c d → ∫ y in c..d, η y * (Fy (y, Real.pi) * b Real.pi - Fy (y, 0) * b 0) = 0 := by
    intro b hb hbπ η c d h
    obtain ⟨χ, hχ⟩ := exists_one d
    obtain ⟨⟨q, q1, q2, q3⟩, -⟩ := hU.cutoff χ hχ.smooth ⟨d, h.sub ⟨h.lt.le, le_rfl⟩, d + 1, fun y => ⟨hχ.one y, hχ.zero y⟩⟩
    obtain ⟨x, y, hx, hy⟩ := vec h hb
    have dual := graph_core (E := E) (u := x) (v := y) (fun φ h1 h2 h3 z z1 z2 => by
      obtain ⟨φy, φt, φyt, hφ⟩ := reg_of_smooth (rad_open E) (h1.contDiffOn (s := E.rad ×ˢ Icc 0 Real.pi))
      have w1 : ∀ s ∈ E.rad, φy (s, 0) = 0 := fun s hs => (hφ.dy s hs 0 m1).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [(rad_open E).mem_nhds hs] with y hy using h2 y hy))
      have w2 : ∀ s ∈ E.rad, φy (s, Real.pi) * b Real.pi = 0 := fun s hs => by
        by_cases hc : E.Integral
        · rw [(hφ.dy s hs Real.pi m2).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (by
            filter_upwards [(rad_open E).mem_nhds hs] with y hy using h3 hc y hy)), zero_mul]
        · rw [hbπ hc, mul_zero]
      have g := green h hb hφ
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => by
        rw [uIcc_of_le h.lt.le] at hy
        simp only; rw [w1 y (h.sub hy), w2 y (h.sub hy)]; ring, intervalIntegral.integral_zero] at g
      rw [Pair.inner_int z2 hx, Pair.inner_int z1 hy, ← sub_eq_zero]
      have i1 := Pair.integrable_mul z2 hx
      have i2 := Pair.integrable_mul z1 hy
      refine (integral_sub i1 i2).symm.trans (Eq.trans ?_ (g.symm ▸ mul_zero (2 : ℝ) : 2 * ∫ p in cyl E.rad, (φyt p * (η p.1 * b p.2) - φ p * (deriv η p.1 * deriv b p.2)) = 0))
      rw [← integral_const_mul]
      refine setIntegral_congr_fun (CutW.meas E) fun p hp => ?_
      rw [hφ.op (rad_open E) _ hp, op_tst h hb hp]; ring) q q1
    rw [Pair.inner_int q3 hx, Pair.inner_int q2 hy, ← sub_eq_zero] at dual
    have i1 := Pair.integrable_mul q3 hx
    have i2 := Pair.integrable_mul q2 hy
    have e1 := (integral_sub i1 i2).trans dual
    rw [← green h hb hF]
    have e2 : ∫ p in cyl E.rad, 2 * (Fyt p * (η p.1 * b p.2) - F p * (deriv η p.1 * deriv b p.2)) = 0 := by
      refine Eq.trans (setIntegral_congr_fun (CutW.meas E) fun p hp => ?_) e1
      simp only
      rw [op_tst h hb hp]
      by_cases h5 : p.1 ≤ d
      · rw [hχ.one _ h5, hχ.d_one h5]
        linear_combination (η p.1 * b p.2) * eqF p hp
      · rw [h.zero p.1 fun h6 => h5 h6.2.le, h.dz fun h6 => h5 h6.2]; ring
    rw [integral_const_mul] at e2
    exact (mul_eq_zero.1 e2).resolve_left two_ne_zero
  refine ⟨?_, fun hc => ?_, fun hc => ?_⟩
  · have := fund (E := E) ((col hF.cy m1).neg) fun η c d h => by
      have := keyF (b := fun t => Real.cos (t / 2)) (Real.contDiff_cos.comp (contDiff_id.div_const 2)) (fun _ => Real.cos_pi_div_two) η c d h
      simpa using this
    intro y hy
    have := this y hy
    simpa using this
  · refine fund (E := E) (col hF.cy m2) fun η c d h => ?_
    have := keyF (b := fun t => Real.sin (t / 2)) (Real.contDiff_sin.comp (contDiff_id.div_const 2)) (fun h => absurd hc h) η c d h
    simpa using this
  · refine fund (E := E) (col hG.cy m2) fun η c d h => ?_
    have ha : ContDiff ℝ ∞ fun t : ℝ => Real.sin (t / 2) := Real.contDiff_sin.comp (contDiff_id.div_const 2)
    obtain ⟨χ, hχ⟩ := exists_one d
    obtain ⟨-, u, v, u1, u2, u3⟩ := hU.cutoff χ hχ.smooth ⟨d, h.sub ⟨h.lt.le, le_rfl⟩, d + 1, fun y => ⟨hχ.one y, hχ.zero y⟩⟩
    obtain ⟨x, y, hx, hy⟩ := vec h ha
    have dual := u3 (x, y) (mem_graph h ha (by simp) (fun h => absurd h hc) hx hy)
    rw [Pair.inner_int hy u1, Pair.inner_int hx u2, ← sub_eq_zero] at dual
    have e1 := (integral_sub (Pair.integrable_mul hy u1) (Pair.integrable_mul hx u2)).trans dual
    have e2 : ∫ p in cyl E.rad, 2 * ((deriv η p.1 * deriv (fun t : ℝ => Real.sin (t / 2)) p.2) * G p - (η p.1 * Real.sin (p.2 / 2)) * Gyt p) = 0 := by
      refine Eq.trans (setIntegral_congr_fun (CutW.meas E) fun p hp => ?_) e1
      simp only
      rw [op_tst h ha hp]
      by_cases h5 : p.1 ≤ d
      · rw [hχ.one _ h5, hχ.d_one h5]
        linear_combination -(η p.1 * Real.sin (p.2 / 2)) * eqG p hp
      · rw [h.zero p.1 fun h6 => h5 h6.2.le, h.dz fun h6 => h5 h6.2]; ring
    rw [integral_const_mul] at e2
    have e3 := (green' h ha hG).symm.trans ((mul_eq_zero.1 e2).resolve_left two_ne_zero)
    simpa using e3

end ZeroWaves.Wall
