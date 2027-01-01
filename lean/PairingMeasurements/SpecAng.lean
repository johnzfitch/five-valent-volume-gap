/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.2, the probabilities: the overlap of a sine and a plane wave in the coordinate `log (1 + i) / L` (`ang_lim`).
-/
import PairingMeasurements.SpecSine
import PairingMeasurements.BoxProb

namespace PairingMeasurements.Spec

open Finset

/-- A plane wave. -/
noncomputable def plane (t : ℝ) (i : ℕ) : ℂ := ((√(1 + (i : ℝ)))⁻¹ : ℝ) * Complex.exp (Complex.I * ((-(2 * t * Real.log (1 + i)) : ℝ) : ℂ))

/-- The integrand. -/
noncomputable def wv (s : ℕ) (x u : ℝ) : ℂ := (Real.sin (Real.pi * (s + 1) * u) : ℂ) * Complex.exp (Complex.I * x * u)

lemma exp_lip (x y : ℝ) : ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y)‖ ≤ |x - y| := by
  have e : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * y) = Complex.exp (Complex.I * y) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, mul_comm Complex.I (y : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma sin_lip (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have := Real.lipschitzWith_sin.dist_le_mul x y
  simpa [Real.dist_eq] using this

lemma norm_cexp (x : ℝ) : ‖Complex.exp (Complex.I * x)‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma wv_eq (s : ℕ) (x u : ℝ) : wv s x u = (Real.sin (Real.pi * (s + 1) * u) : ℂ) * Complex.exp (Complex.I * ((x * u : ℝ) : ℂ)) := by
  unfold wv; rw [Complex.ofReal_mul x u, mul_assoc Complex.I]

lemma wv_cont (s : ℕ) (x : ℝ) : Continuous (wv s x) := by unfold wv; fun_prop

lemma wv_le (s : ℕ) (x u : ℝ) : ‖wv s x u‖ ≤ 1 := by
  rw [wv_eq, norm_mul, norm_cexp, mul_one, Complex.norm_real]; exact Real.abs_sin_le_one _

lemma wv_lip (s : ℕ) (x u v : ℝ) : ‖wv s x u - wv s x v‖ ≤ (Real.pi * (s + 1) + |x|) * |u - v| := by
  rw [wv_eq, wv_eq]
  have e : ∀ a b : ℝ, ∀ z w : ℂ, (a : ℂ) * z - b * w = ((a - b : ℝ) : ℂ) * z + b * (z - w) := fun a b z w => by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_cexp, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  refine add_le_add ((sin_lip _ _).trans (le_of_eq ?_)) ?_
  · rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  · refine (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans ((exp_lip _ _).trans (le_of_eq ?_))
    rw [← mul_sub, abs_mul]

/-- The modulus of the overlap. -/
noncomputable def ovl (s : ℕ) (x : ℝ) : ℝ := ‖∫ u in (0 : ℝ)..1, wv s x u‖

lemma boxProb_ovl (x : ℝ) (s : ℕ) : boxProb x s = 2 * ovl s x ^ 2 := rfl

lemma ovl_neg (s : ℕ) (x : ℝ) : ovl s (-x) = ovl s x := by
  unfold ovl
  have e : ∀ u, wv s (-x) u = (starRingEnd ℂ) (wv s x u) := fun u => by
    unfold wv
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    push_cast; congr 2; ring
  simp only [e]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, integral_conj, RCLike.norm_conj]

lemma ovl_abs (s : ℕ) (x : ℝ) : ovl s |x| = ovl s x := by
  rcases abs_choice x with h | h <;> rw [h]
  exact ovl_neg s x

lemma ovl_near (s : ℕ) (x y : ℝ) : |ovl s x - ovl s y| ≤ |x - y| := by
  unfold ovl
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← intervalIntegral.integral_sub ((wv_cont s x).intervalIntegrable _ _) ((wv_cont s y).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |x - y|) fun u hu => ?_).trans (by simp)
  rw [Set.uIoc_of_le zero_le_one] at hu
  rw [wv_eq, wv_eq, ← mul_sub, norm_mul, Complex.norm_real]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans ((exp_lip _ _).trans ?_)
  rw [← sub_mul, abs_mul, abs_of_pos hu.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hu.2

/-- The integral of the squared sine. -/
lemma int_sq (s : ℕ) : ∫ u in (0 : ℝ)..1, ((Real.sin (Real.pi * (s + 1) * u) ^ 2 : ℝ) : ℂ) = 1 / 2 := by
  have ha : Real.pi * ((s : ℝ) + 1) ≠ 0 := by positivity
  have h1 : ∫ u in (0 : ℝ)..1, Real.sin (Real.pi * (s + 1) * u) ^ 2 = 1 / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) ha, integral_sin_sq]
    have h2 : Real.sin (Real.pi * ((s : ℝ) + 1) * 1) = 0 := by
      rw [mul_one, mul_comm]; exact_mod_cast Real.sin_nat_mul_pi (s + 1)
    rw [h2, mul_zero, Real.sin_zero, smul_eq_mul]
    field_simp; ring
  rw [intervalIntegral.integral_ofReal, h1]; push_cast; rfl

/-- The three sums. -/
lemma three_sums (s : ℕ) (c B : ℝ) (hc : 0 ≤ c) (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (n : ℕ), 1 ≤ L → 1 ≤ n → |L - Real.log n| ≤ c →
    |∑ i ∈ range n, ‖sine L s i‖ ^ 2 - L / 2| ≤ C ∧ |∑ i ∈ range n, (√(1 + (i : ℝ)))⁻¹ ^ 2 - L| ≤ C ∧
      ∀ t, |2 * t * L| ≤ B → |‖∑ i ∈ range n, star (sine L s i) * plane t i‖ - L * ovl s (2 * t * L)| ≤ C := by
  obtain ⟨a, da⟩ : ∃ a, a = Real.pi * ((s : ℝ) + 1) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [da]; positivity
  refine ⟨2 * (1 + (2 * a + B)) + (c + 1) * 1, by positivity, fun L n hL hn hLn => ?_⟩
  have hL0 : 0 < L := by linarith
  have hsq : ∀ i : ℕ, (√(1 + (i : ℝ)))⁻¹ ^ 2 = (1 + (i : ℝ))⁻¹ := fun i => by rw [inv_pow, Real.sq_sqrt (by positivity)]
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · have h := sum_int (f := fun u => ((Real.sin (Real.pi * (s + 1) * u) ^ 2 : ℝ) : ℂ)) (K := 2 * a) (M := 1) (by fun_prop) (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)) (fun u v => by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_sub_sq, abs_mul]
      have h1 := sin_lip (Real.pi * (s + 1) * u) (Real.pi * (s + 1) * v)
      rw [← mul_sub, abs_mul, ← da, abs_of_pos ha] at h1
      have h2 := (abs_add_le (Real.sin (a * u)) (Real.sin (a * v))).trans (add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
      rw [← da]
      calc _ ≤ (1 + 1) * (a * |u - v|) := mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
        _ = _ := by ring) (by positivity) hL hn hLn
    rw [int_sq] at h
    have e : ∑ i ∈ range n, (((1 + (i : ℝ))⁻¹ : ℝ) : ℂ) * ((Real.sin (Real.pi * (s + 1) * (Real.log (1 + (i : ℝ)) / L)) ^ 2 : ℝ) : ℂ) - L * (1 / 2) = ((∑ i ∈ range n, ‖sine L s i‖ ^ 2 - L / 2 : ℝ) : ℂ) := by
      push_cast
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        have e1 : ‖sine L s i‖ ^ 2 = (1 + (i : ℝ))⁻¹ * Real.sin (Real.pi * (s + 1) * (Real.log (1 + (i : ℝ)) / L)) ^ 2 := by
          unfold sine; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hsq]
        rw [← Complex.ofReal_pow ‖sine L s i‖, e1]; push_cast; rfl
      · ring
    rw [e, Complex.norm_real] at h
    exact h.trans (by linarith)
  · have h := sum_int (f := fun _ => (1 : ℂ)) (K := 0) (M := 1) continuous_const (fun u => by simp) (fun u v => by simp) le_rfl hL hn hLn
    have e : ∑ i ∈ range n, (((1 + (i : ℝ))⁻¹ : ℝ) : ℂ) * 1 - L * ∫ _ in (0 : ℝ)..1, (1 : ℂ) = ((∑ i ∈ range n, (√(1 + (i : ℝ)))⁻¹ ^ 2 - L : ℝ) : ℂ) := by
      simp only [hsq, mul_one, intervalIntegral.integral_const, sub_zero, one_smul]
      push_cast; rfl
    rw [e, Complex.norm_real] at h
    exact h.trans (by linarith)
  · have h := sum_int (f := wv s (-(2 * t * L))) (K := a + |-(2 * t * L)|) (M := 1) (wv_cont _ _) (wv_le _ _) (fun u v => by rw [da]; exact wv_lip _ _ u v) (by positivity) hL hn hLn
    have e : ∑ i ∈ range n, (((1 + (i : ℝ))⁻¹ : ℝ) : ℂ) * wv s (-(2 * t * L)) (Real.log (1 + (i : ℝ)) / L) = ∑ i ∈ range n, star (sine L s i) * plane t i := by
      refine sum_congr rfl fun i _ => ?_
      unfold sine plane
      rw [wv_eq, ← hsq i, show -(2 * t * L) * (Real.log (1 + (i : ℝ)) / L) = -(2 * t * Real.log (1 + i)) by field_simp, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [e] at h
    have h1 := (abs_norm_sub_norm_le _ _).trans h
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0.le, abs_neg] at h1
    change |_ - L * ovl s (-(2 * t * L))| ≤ _ at h1
    rw [ovl_neg] at h1
    exact h1.trans (by linarith)

/-- **The overlap of a sine and a plane wave.** -/
theorem ang_lim (s : ℕ) (x c : ℝ) (hc : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) : ∃ L₀ δ : ℝ, 1 ≤ L₀ ∧ 0 < δ ∧ ∀ (L : ℝ) (n : ℕ), L₀ ≤ L → 1 ≤ n → |L - Real.log n| ≤ c →
    0 < ∑ i ∈ range n, ‖sine L s i‖ ^ 2 ∧ 0 < ∑ i ∈ range n, (√(1 + (i : ℝ)))⁻¹ ^ 2 ∧ ∀ t, |2 * |t| * L - x| ≤ δ →
      |‖∑ i ∈ range n, star (sine L s i) * plane t i‖ ^ 2 / ((∑ i ∈ range n, ‖sine L s i‖ ^ 2) * ∑ i ∈ range n, (√(1 + (i : ℝ)))⁻¹ ^ 2) - boxProb x s| < ε := by
  obtain ⟨C, hC, h⟩ := three_sums s c (|x| + 1) hc (by positivity)
  have hcont : ContinuousAt (fun p : ℝ × ℝ × ℝ => p.1 ^ 2 / (p.2.1 * p.2.2)) (ovl s x, 1 / 2, 1) := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hcont ε hε
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = min (δ / 4) 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ' := by rw [hδ']; positivity
  refine ⟨1 + 4 * C / δ + 4 * C, δ', by have : 0 ≤ 4 * C / δ := by positivity
                                        linarith, hδ0, fun L n hL hn hLn => ?_⟩
  have hz : 0 ≤ 4 * C / δ := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨h1, h2, h3⟩ := h L n hL1 hn hLn
  have hCL : C / L ≤ δ / 4 := by
    have : 4 * C / δ ≤ L := by linarith
    rw [div_le_iff₀ hδ] at this
    rw [div_le_iff₀ hL0]; linarith
  have p1 := (abs_le.1 h1).1
  have p2 := (abs_le.1 h2).1
  refine ⟨by linarith, by linarith, fun t ht => ?_⟩
  have ht1 : |2 * t * L| = 2 * |t| * L := by rw [abs_mul, abs_mul, abs_two, abs_of_pos hL0]
  have h4 := h3 t (by
    rw [ht1]
    have := (abs_le.1 (ht.trans ((le_of_eq hδ').trans (min_le_right _ _)))).2
    linarith [le_abs_self x])
  generalize ‖∑ i ∈ range n, star (sine L s i) * plane t i‖ = X at *
  generalize ∑ i ∈ range n, ‖sine L s i‖ ^ 2 = A at *
  generalize ∑ i ∈ range n, (√(1 + (i : ℝ)))⁻¹ ^ 2 = E at *
  have q : ∀ y z : ℝ, |y - L * z| ≤ C → |y / L - z| ≤ δ / 4 := fun y z hy => by
    have e : y / L - z = (y - L * z) / L := by field_simp
    rw [e, abs_div, abs_of_pos hL0]; exact (div_le_div_of_nonneg_right hy hL0.le).trans hCL
  have q1 := q X _ h4
  have q2 := q A (1 / 2) (by rw [show L * (1 / 2) = L / 2 by ring]; exact h1)
  have q3 := q E 1 (by rw [mul_one]; exact h2)
  have q4 : |ovl s (2 * t * L) - ovl s x| ≤ δ / 4 := by
    rw [← ovl_abs s (2 * t * L), ht1]
    exact (ovl_near _ _ _).trans (ht.trans ((le_of_eq hδ').trans (min_le_left _ _)))
  have hdist : dist (X / L, A / L, E / L) (ovl s x, 1 / 2, 1) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    refine ⟨?_, by change |A / L - 1 / 2| < δ; linarith, by change |E / L - 1| < δ; linarith⟩
    change |X / L - ovl s x| < δ
    have := abs_sub_le (X / L) (ovl s (2 * t * L)) (ovl s x)
    linarith
  have h5 := hd hdist
  rw [Real.dist_eq] at h5
  have e1 : (X / L) ^ 2 / (A / L * (E / L)) = X ^ 2 / (A * E) := by field_simp
  have e2 : ovl s x ^ 2 / (1 / 2 * 1) = boxProb x s := by rw [boxProb_ovl]; ring
  simp only [e1, e2] at h5
  exact h5

end PairingMeasurements.Spec
