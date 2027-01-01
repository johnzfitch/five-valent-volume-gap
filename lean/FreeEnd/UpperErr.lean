/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4, the upper bound: the bound of the image outside the main term, and
the trial functions are in the domain.
-/
import FreeEnd.UpperTrial

namespace FreeEnd.Upper

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology

variable {m dn : ℕ} {lam : ℤ} {l : Prop} {k r b T c C : ℝ} {P A : ℝ × ℝ → ℝ}

theorem exp_one_sub_le (x : ℝ) : Real.exp (1 - x) ≤ 3 * Real.exp (-x) := by
  rw [sub_eq_add_neg, Real.exp_add]
  gcongr
  linarith [Real.exp_one_lt_d9]

/-- The bound of the error. Here `w` bounds `e^(-b)` up to the right end of the rectangle and `e^(-s)` beyond it. -/
theorem err_le (h : Ends m dn lam r (md l k 0) (md l k 1) P A C) (hb : 2 ≤ b) (hbT : b < T) (hc : c ^ 2 * Real.exp (T + b) = 1)
    {p : ℝ × ℝ} (hp : p ∈ strip) {w : ℝ} (h1 : p.1 ≤ T + 1 → Real.exp (-b) ≤ w) (h2 : T ≤ p.1 → Real.exp (-p.1) ≤ w) :
    |err m (dn / 2) lam l k r b T c P A p| ≤ (13 * C ^ 2 + 9 * (|(lam : ℝ)| + 3 + C) + 3 * (|(lam : ℝ)| + 3) * C) * w := by
  have hC := h.nonneg
  have hs : 0 < p.1 := hp.1
  have ht : p.2 ∈ Icc 0 Real.pi := ⟨hp.2.1.le, hp.2.2.le⟩
  have hw : 0 ≤ w := by
    rcases le_or_gt p.1 T with h3 | h3
    · exact (Real.exp_pos _).le.trans (h1 (by linarith))
    · exact (Real.exp_pos _).le.trans (h2 h3.le)
  -- the size of `c² e^s` up to the right end
  have hU : p.1 ≤ T + 1 → c ^ 2 * Real.exp p.1 ≤ 3 * Real.exp (-b) := fun h3 => by
    refine le_trans ?_ (exp_one_sub_le b)
    calc c ^ 2 * Real.exp p.1 ≤ c ^ 2 * Real.exp (T + b + (1 - b)) := by gcongr; linarith
      _ = _ := by rw [Real.exp_add, ← mul_assoc, hc, one_mul]
  have hb3 : 3 * Real.exp (-b) ≤ 1 := by
    have e1 : Real.exp (-b) ≤ Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e2 := Real.exp_neg_one_lt_d9
    have e3 := Real.exp_pos (-1)
    nlinarith
  have hW : p.1 ≤ T + 1 → |potential m (dn / 2) lam c p - potential m (dn / 2) 0 0 p| ≤ (|(lam : ℝ)| + 3) * (3 * w) := fun h3 =>
    (pot_small m (dn / 2) lam c hs.le (hU h3) (by linarith)).trans (by gcongr; exact h1 h3)
  have hexp : b - 1 ≤ p.1 → p.1 ≤ T + 1 → Real.exp (-p.1) ≤ 3 * w := fun h3 h4 => by
    refine le_trans (le_trans (Real.exp_le_exp.2 (by linarith)) (exp_one_sub_le b)) ?_
    gcongr; exact h1 h4
  -- the five terms
  have t1 : |2 * (deriv (cutoff (b - 1)) p.1 * (dt P p - md l k 0 * (r * Real.cos (r * p.2))))| ≤ 6 * C ^ 2 * w := by
    rcases lt_or_ge p.1 (b - 1) with h3 | h3
    · rw [deriv_cutoff_left h3, zero_mul, mul_zero, abs_zero]; positivity
    rcases lt_or_ge b p.1 with h4 | h4
    · rw [deriv_cutoff_zero (by linarith), zero_mul, mul_zero, abs_zero]; positivity
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * (C * (C * (3 * w))) := by
          gcongr
          · exact h.cut _ _
          · exact (h.near p.1 (by linarith) p.2 hp.2).trans (by gcongr; exact hexp h3 (by linarith))
      _ = _ := by ring
  have t2 : |-2 * (deriv (cutoff T) p.1 * (dt A (c ^ 2 * Real.cosh p.1, p.2) - md l k 1 * (r * Real.cos (r * p.2))))| ≤ 6 * C ^ 2 * w := by
    rcases lt_or_ge p.1 T with h3 | h3
    · rw [deriv_cutoff_left h3, zero_mul, mul_zero, abs_zero]; positivity
    rcases lt_or_ge (T + 1) p.1 with h4 | h4
    · rw [deriv_cutoff_zero h4, zero_mul, mul_zero, abs_zero]; positivity
    have h5 : c ^ 2 * Real.cosh p.1 ≤ 3 * Real.exp (-b) := by
      refine le_trans ?_ (hU h4)
      gcongr
      rw [Real.cosh_eq]; linarith [Real.exp_le_exp.2 (by linarith : -p.1 ≤ p.1)]
    rw [abs_mul, abs_mul, abs_neg, abs_two]
    calc _ ≤ 2 * (C * (C * (3 * w))) := by
          gcongr
          · exact h.cut _ _
          · exact (h.start _ ⟨by positivity, h5.trans hb3⟩ p.2 hp.2).trans (mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left (h1 h4) (by norm_num))) hC)
      _ = _ := by ring
  have t3 : |potential m (dn / 2) lam c p * (rest l k b T p.1 * Real.sin (r * p.2))| ≤ 9 * (|(lam : ℝ)| + 3 + C) * w := by
    rcases lt_or_ge p.1 (b - 1) with h3 | h3
    · rw [rest_left hbT h3.le, zero_mul, mul_zero, abs_zero]; positivity
    rcases lt_or_ge (T + 1) p.1 with h4 | h4
    · rw [rest_right hbT h4.le, zero_mul, mul_zero, abs_zero]; positivity
    have h5 : |potential m (dn / 2) lam c p| ≤ (|(lam : ℝ)| + 3) * (3 * w) + C * (3 * w) := by
      have e1 := abs_sub_abs_le_abs_sub (potential m (dn / 2) lam c p) (potential m (dn / 2) 0 0 p)
      have e2 := (h.pot p (by linarith)).trans (mul_le_mul_of_nonneg_left (hexp h3 h4) hC)
      linarith [hW h4]
    rw [abs_mul, abs_mul]
    calc _ ≤ ((|(lam : ℝ)| + 3) * (3 * w) + C * (3 * w)) * (3 * 1) := by
          gcongr
          · exact abs_rest_le _ _ _ _ _
          · exact Real.abs_sin_le_one _
      _ = _ := by ring
  have t4 : |cutoff (b - 1) p.1 * ((potential m (dn / 2) lam c p - potential m (dn / 2) 0 0 p) * P p)| ≤ 3 * (|(lam : ℝ)| + 3) * C * w := by
    rcases lt_or_ge b p.1 with h4 | h4
    · rw [cutoff_zero (by linarith), zero_mul, abs_zero]; positivity
    rw [abs_mul, abs_mul]
    calc _ ≤ 1 * ((|(lam : ℝ)| + 3) * (3 * w) * C) := by
          gcongr
          · exact abs_cutoff_le _ _
          · exact hW (by linarith)
          · exact h.bound p hp
      _ = _ := by ring
  have t5 : |(1 - cutoff T p.1) * (potential m (dn / 2) 0 0 p * A (c ^ 2 * Real.cosh p.1, p.2))| ≤ C ^ 2 * w := by
    rcases lt_or_ge p.1 T with h3 | h3
    · rw [cutoff_one h3.le, sub_self, zero_mul, abs_zero]; positivity
    have h5 : |A (c ^ 2 * Real.cosh p.1, p.2)| ≤ C := by
      refine (h.decay _ (by positivity) p.2 ht).trans (div_le_self hC ?_)
      rw [Real.one_le_sqrt]; linarith [show 0 ≤ c ^ 2 * Real.cosh p.1 by positivity]
    rw [abs_mul, abs_mul]
    calc _ ≤ 1 * (C * w * C) := by
          gcongr
          · exact abs_one_sub_cutoff _ _
          · exact (h.pot p (by linarith)).trans (by gcongr; exact h2 h3)
      _ = _ := by ring
  unfold err
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5).trans (le_of_eq (by ring)))

/-! ### The domain -/

theorem continuousOn_right (hA : IsRight lam A) : Continuous fun p : ℝ × ℝ => (1 - cutoff T p.1) * A (c ^ 2 * Real.cosh p.1, p.2) := by
  have h1 : Continuous (cutoff T) := (contDiff_cutoff T (n := 0)).continuous
  have h2 : Continuous A := hA.1.continuous
  have h3 := Real.continuous_cosh
  exact (continuous_const.sub (h1.comp continuous_fst)).mul (h2.comp (by fun_prop))

theorem continuousOn_trial (h : Ends m dn lam r (md l k 0) (md l k 1) P A C) : ContinuousOn (trial l k r b T c P A) closedStrip := by
  have h1 : Continuous (cutoff (b - 1)) := (contDiff_cutoff (b - 1) (n := 0)).continuous
  have h2 : Continuous (rest l k b T) := continuous_rest
  exact (by fun_prop : Continuous fun p : ℝ × ℝ => rest l k b T p.1 * Real.sin (r * p.2)).continuousOn.add
    (((h1.comp continuous_fst).continuousOn.mul h.left.1).add (continuousOn_right h.right).continuousOn)

theorem strip_subset : strip ⊆ closedStrip := prod_mono Ioi_subset_Ici_self Ioo_subset_Icc_self

theorem aesm_trial (h : Ends m dn lam r (md l k 0) (md l k 1) P A C) : AEStronglyMeasurable (trial l k r b T c P A) (volume.restrict strip) :=
  ((continuousOn_trial h).mono strip_subset).aestronglyMeasurable measurableSet_strip

theorem measurable_amp' : Measurable (amp' l k b T) :=
  (((continuous_md' l k).comp (by fun_prop : Continuous fun s => (s - b) / (T - b))).div_const _).measurable.indicator measurableSet_Ioc

theorem aem_comb {μ : Measure (ℝ × ℝ)} {a d d' V V₀ ρ κ κ' P Q A B x y : ℝ × ℝ → ℝ} (u v : ℝ) (h1 : AEMeasurable a μ) (h2 : AEMeasurable d μ)
    (h3 : AEMeasurable d' μ) (h4 : AEMeasurable V μ) (h5 : AEMeasurable V₀ μ) (h6 : AEMeasurable ρ μ) (h7 : AEMeasurable κ μ)
    (h8 : AEMeasurable κ' μ) (h9 : AEMeasurable P μ) (h10 : AEMeasurable Q μ) (h11 : AEMeasurable A μ) (h12 : AEMeasurable B μ)
    (h13 : AEMeasurable x μ) (h14 : AEMeasurable y μ) : AEMeasurable (fun p => 2 * (a p * x p) + (2 * (d p * (Q p - u * x p)) +
      -2 * (d' p * (B p - v * x p)) + V p * (ρ p * y p) + κ p * ((V p - V₀ p) * P p) + (1 - κ' p) * (V₀ p * A p))) μ := by
  fun_prop

theorem aesm_image (h : Ends m dn lam r (md l k 0) (md l k 1) P A C) :
    AEStronglyMeasurable (image m (dn / 2) lam l k r b T c P A) (volume.restrict strip) := by
  have h1 : Continuous (cutoff (b - 1)) := (contDiff_cutoff (b - 1) (n := 0)).continuous
  have h2 : Continuous (cutoff T) := (contDiff_cutoff T (n := 0)).continuous
  have h3 : Continuous (rest l k b T) := continuous_rest
  have h4 : Continuous (deriv (cutoff (b - 1))) := (contDiff_cutoff (b - 1) (n := 1)).continuous_deriv le_rfl
  have h5 : Continuous (deriv (cutoff T)) := (contDiff_cutoff T (n := 1)).continuous_deriv le_rfl
  have h6 : AEMeasurable P (volume.restrict strip) := ((h.left.1.mono strip_subset).aestronglyMeasurable measurableSet_strip).aemeasurable
  have h7 : AEMeasurable (dt P) (volume.restrict strip) := ((continuousOn_dt h.smooth).aestronglyMeasurable measurableSet_strip).aemeasurable
  have hch := Real.continuous_cosh
  have h8 : Measurable fun p : ℝ × ℝ => A (c ^ 2 * Real.cosh p.1, p.2) := (h.right.1.continuous.comp (by fun_prop)).measurable
  have h9 : Measurable fun p : ℝ × ℝ => dt A (c ^ 2 * Real.cosh p.1, p.2) := by
    have e : dt A = fun p => fderiv ℝ A p (0, 1) := funext fun p => (hasDerivAt_snd h.right.1 p.1 p.2).deriv
    rw [e]
    exact ((contDiff_dt h.right.1).continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (c ^ 2 * Real.cosh p.1, p.2))).measurable
  have ha : Measurable (amp' l k b T) := measurable_amp'
  have hv := measurable_potential m (dn / 2) lam c
  have hv0 := measurable_potential m (dn / 2) 0 0
  refine AEMeasurable.aestronglyMeasurable ?_
  unfold image err
  exact aem_comb (md l k 0) (md l k 1) (ha.comp measurable_fst).aemeasurable (h4.measurable.comp measurable_fst).aemeasurable
    (h5.measurable.comp measurable_fst).aemeasurable hv.aemeasurable hv0.aemeasurable (h3.measurable.comp measurable_fst).aemeasurable
    (h1.measurable.comp measurable_fst).aemeasurable (h2.measurable.comp measurable_fst).aemeasurable h6 h7 h8.aemeasurable h9.aemeasurable
    (by fun_prop : Measurable fun p : ℝ × ℝ => r * Real.cos (r * p.2)).aemeasurable
    (by fun_prop : Measurable fun p : ℝ × ℝ => Real.sin (r * p.2)).aemeasurable

theorem one_add_sq_le {s : ℝ} (hs : 0 ≤ s) : (1 + s) ^ 2 ≤ 4 * Real.cosh s := by
  have h1 := Real.quadratic_le_exp_of_nonneg hs
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-s)]

theorem memLp_trial (h : Ends m dn lam r (md l k 0) (md l k 1) P A C) (hbT : b < T) (hT : 0 ≤ T) (hc : 0 < c) :
    MemLp (trial l k r b T c P A) 2 (volume.restrict strip) := by
  have hC := h.nonneg
  refine memLp_of_weight (B := (3 + C + C) * (1 + (T + 1)) + C * (2 / c)) (aesm_trial h) fun p hp => ?_
  have hs : 0 < p.1 := hp.1
  have h0 := h.decay (c ^ 2 * Real.cosh p.1) (by positivity) p.2 ⟨hp.2.1.le, hp.2.2.le⟩
  have hU : 0 ≤ c ^ 2 * Real.cosh p.1 := by positivity
  have hw : 0 ≤ 1 / (1 + p.1) := by positivity
  rcases le_or_gt p.1 (T + 1) with h3 | h3
  · have h5 : |A (c ^ 2 * Real.cosh p.1, p.2)| ≤ C := h0.trans (div_le_self hC (by rw [Real.one_le_sqrt]; linarith))
    have h6 : |trial l k r b T c P A p| ≤ 3 + C + C := by
      unfold trial
      refine (abs_add_le _ _).trans ?_
      rw [add_assoc]
      refine add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_))
      · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (abs_rest_le _ _ _ _ _)
      · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cutoff_le _ _)).trans (h.bound p hp)
      · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_one_sub_cutoff _ _)).trans h5
    refine (weight_le hs.le h3 (by positivity) h6).trans (mul_le_mul_of_nonneg_right ?_ hw)
    linarith [show 0 ≤ C * (2 / c) by positivity]
  · have e : trial l k r b T c P A p = A (c ^ 2 * Real.cosh p.1, p.2) := by
      unfold trial; rw [rest_right hbT h3.le, cutoff_zero (by linarith), cutoff_zero h3.le]; ring
    rw [e]
    refine h0.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (show C * (2 / c) ≤ _ from ?_) hw))
    · have h7 : (1 + p.1) * (c / 2) ≤ √(1 + c ^ 2 * Real.cosh p.1) := by
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith [one_add_sq_le hs.le, sq_nonneg c, mul_le_mul_of_nonneg_left (one_add_sq_le hs.le) (sq_nonneg c)]
      calc _ ≤ C / ((1 + p.1) * (c / 2)) := by gcongr
        _ = _ := by field_simp
    · linarith [show 0 ≤ (3 + C + C) * (1 + (T + 1)) by positivity]

theorem abs_amp'_le (hbT : b < T) (l : Prop) (k : ℝ) (s : ℝ) : |amp' l k b T s| ≤ (Ioc b T).indicator (fun _ => |Real.pi * k| / (T - b)) s := by
  unfold amp'
  by_cases h : s ∈ Ioc b T
  · rw [indicator_of_mem h, indicator_of_mem h, abs_div, abs_of_pos (sub_pos.2 hbT)]
    have := sub_pos.2 hbT
    refine div_le_div_of_nonneg_right ?_ this.le
    unfold md'
    split_ifs
    · rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [indicator_of_notMem h, indicator_of_notMem h, abs_zero]

theorem memLp_image (h : Ends m dn lam r (md l k 0) (md l k 1) P A C) (hbT : b < T) (hb : 0 ≤ b) {K : ℝ}
    (hK : ∀ p ∈ strip, |err m (dn / 2) lam l k r b T c P A p| ≤ K * (1 / (1 + p.1))) :
    MemLp (image m (dn / 2) lam l k r b T c P A) 2 (volume.restrict strip) := by
  have h0 := sub_pos.2 hbT
  refine memLp_of_weight (B := 2 * (|Real.pi * k| / (T - b) * |r|) * (1 + T) + K) (aesm_image h) fun p hp => ?_
  have hs : 0 < p.1 := hp.1
  unfold image
  refine (abs_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ (hK p hp)
  have h2 := abs_amp'_le hbT l k p.1
  by_cases h3 : p.1 ∈ Ioc b T
  · rw [indicator_of_mem h3] at h2
    refine weight_le hs.le h3.2 (by positivity) ?_
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [indicator_of_notMem h3] at h2
    rw [abs_nonpos_iff.1 h2, zero_mul, mul_zero, abs_zero]
    have : 0 ≤ T := by linarith
    positivity

/-- The trial function with its image is in the graph. -/
theorem trial_mem (h : Ends m dn lam r (md l k 0) (md l k 1) P A C) (hpar : (lam - dn) % 2 = 0) (hr : Even dn → Real.sin (r * Real.pi) = 0)
    (hb : 2 ≤ b) (hbT : b < T) (hc : 0 < c) (m1 : MemLp (trial l k r b T c P A) 2 (volume.restrict strip))
    (m2 : MemLp (image m (dn / 2) lam l k r b T c P A) 2 (volume.restrict strip)) :
    (m1.toLp _, m2.toLp _) ∈ stripGraph m (dn / 2) lam c (Even dn) := by
  have hnear : ∀ p : ℝ × ℝ, p.1 ≤ 1 → trial l k r b T c P A p = P p := fun p hp => by
    unfold trial; rw [rest_left hbT (by linarith), cutoff_one (by linarith), cutoff_one (by linarith)]; ring
  have hd : ∀ (p : ℝ × ℝ) (x : ℝ), dist p (0, x) ≤ 1 → p.1 ≤ 1 := fun p x hp => by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero] at hp
    exact (le_abs_self _).trans ((le_max_left _ _).trans hp)
  obtain ⟨-, a2, a3, a4, ⟨α, hα, D, a5⟩, -⟩ := h.left
  refine mem_graph hc (continuousOn_trial h) m1 m2 (fun t ht => ?_) (fun s hs => ?_) (fun hdn s hs => ?_) ⟨α, hα, D, fun p hp => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
    (trial_prim h hb hbT)
  · rw [hnear _ zero_le_one, a2 t ht]
  · unfold trial; simp only [mul_zero, Real.sin_zero, a3 s hs, h.zero _ (by positivity : 0 ≤ c ^ 2 * Real.cosh s), add_zero]
  · have hl : Even lam := by
      obtain ⟨j, hj⟩ := hdn
      exact Int.even_iff.2 (by omega)
    unfold trial; simp only [hr hdn, a4 hdn s hs, h.wall hl _ (by positivity : 0 ≤ c ^ 2 * Real.cosh s), mul_zero, add_zero]
  · rw [hnear p (hd p _ h1)]; exact (a5 p hp).1 h1
  · rw [hnear p (hd p _ h1)]; exact (a5 p hp).2 h1

end FreeEnd.Upper
