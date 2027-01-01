/-
A flattened tail belongs to the closed graph of the test functions: the outer part satisfies the condition of `good_density`, and the rest has
zero traces at both walls. For Section 3 of `HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTailStripCut

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology Corner HalfStrip.Tail
open scoped ENNReal ContDiff

variable {m n lam c a b : ℝ} {f k g e l : ℝ × ℝ → ℝ} {χ : ℝ → ℝ}

theorem ae_far_snd {P : ℝ → Prop} (h : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), P v) : ∀ᵐ q ∂volume.restrict (far c), P q.2 := by
  rw [far, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact Measure.quasiMeasurePreserving_snd.ae h

/-- The slices in `s`. -/
theorem fib_ae_fst {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂mu, P p) : ∀ᵐ p ∂mu, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), P (x, p.2) := by
  rw [mu_eq] at h ⊢
  have h3 := Measure.measurePreserving_swap (μ := nu) (ν := volume.restrict (Ioi (0 : ℝ))) |>.quasiMeasurePreserving.ae h
  exact Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ))) (ν := nu) |>.ae (Measure.ae_ae_of_ae_prod h3)

/-- The substitution `y = c cosh x`. -/
theorem integral_cosh (hc : 0 < c) (hb : 0 < b) {s : ℝ} (hs : 0 ≤ s) (N : ℝ → ℝ) :
    ∫ y in Ioc (c * Real.cosh b) (c * Real.cosh s), N y = ∫ x in Ioc b s, c * Real.sinh x * N (c * Real.cosh x) := by
  have h1 : (fun x => c * Real.cosh x) '' Ioc b s = Ioc (c * Real.cosh b) (c * Real.cosh s) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      have hx0 := hb.trans hx.1
      refine ⟨mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.2 (by rw [abs_of_pos hb, abs_of_pos hx0]; exact hx.1)) hc, mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 ?_) hc.le⟩
      rw [abs_of_pos hx0, abs_of_nonneg hs]; exact hx.2
    · intro hy
      have h2 : Real.cosh b < y / c := by rw [lt_div_iff₀ hc]; linarith [hy.1]
      have h3 : y / c ≤ Real.cosh s := by rw [div_le_iff₀ hc]; linarith [hy.2]
      have h4 := (Real.one_le_cosh b).trans h2.le
      refine ⟨Real.arcosh (y / c), ⟨?_, ?_⟩, by simp only; rw [Real.cosh_arcosh h4]; field_simp⟩
      · rw [← Real.arcosh_cosh hb.le]; exact (Real.arcosh_lt_arcosh (Real.cosh_pos _) (by linarith)).2 h2
      · rw [← Real.arcosh_cosh hs]; exact (Real.arcosh_le_arcosh (by linarith) (Real.cosh_pos _)).2 h3
  rw [← h1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc (fun x _ => ((Real.hasDerivAt_cosh x).const_mul c).hasDerivWithinAt)]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have := Real.sinh_pos_iff.2 (hb.trans hx.1)
    simp only [smul_eq_mul]; rw [abs_of_pos (by positivity)]
  · intro x hx y hy hxy
    exact Real.cosh_injOn (mem_Ici.2 (hb.trans hx.1).le) (mem_Ici.2 (hb.trans hy.1).le) (mul_left_cancel₀ hc.ne' hxy)

/-- `F_t` for the cut-off outer part. -/
theorem outer_deriv (h : IsOuter c lam g e l) (hc : 0 < c) (hb : 0 < b) (hχ : ContDiff ℝ ∞ χ)
    (h3 : ∀ U ≤ c * Real.cosh b, χ U = 0 ∧ deriv χ U = 0) {q : H × H} (h1 : ∀ᵐ p ∂mu, q.1 p = χ (Phi c p).1 * g (Phi c p))
    (h2 : ∀ᵐ p ∂mu, q.2 p = pull m n c (fun p => χ p.1 * g p) (fun p => χ p.1 * l p + 4 * (deriv χ p.1 * e p)) p) :
    ∀ᵐ p ∂mu, ∫ x in (0 : ℝ)..p.1, (q.2 (x, p.2) - potential m n lam c (x, p.2) * q.1 (x, p.2)) =
      2 * (wall c (Phi c p).2 * (χ (Phi c p).1 * e (Phi c p))) := by
  have e1 : ∀ᵐ p ∂mu, q.2 p - potential m n lam c p * q.1 p = 2 * (jac c p * (deriv χ (Phi c p).1 * e (Phi c p) +
      χ (Phi c p).1 * (1 / 4 * (l (Phi c p) + (Phi c p).1 * (Phi c p).2 * g (Phi c p) - lam * g (Phi c p))))) := by
    filter_upwards [h1, h2] with p f1 f2
    rw [f1, f2, pull_sub_potential (f := fun p => χ p.1 * g p)]; ring
  filter_upwards [fib_ae_fst e1, ae_Phi hc (ae_far_snd (cut_slice h hχ (h3 _ le_rfl).1)), ae_mem_strip] with p f1 f2 hp
  have hp1 : (0 : ℝ) < p.1 := hp.1
  rw [intervalIntegral.integral_of_le hp1.le]
  have f3 := ae_mono (Measure.restrict_mono (fun x (hx : x ∈ Ioc 0 p.1) => mem_Ioi.2 hx.1) le_rfl) f1
  rw [integral_congr_ae f3]
  rcases le_or_gt p.1 b with h4 | h4
  · rw [(h3 _ ((Phi_le_iff hc hb hp1.le).2 h4)).1, setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_]
    · ring
    · have := h3 (Phi c (x, p.2)).1 ((Phi_le_iff hc hb hx.1.le).2 (hx.2.trans h4))
      rw [this.1, this.2]; ring
  · have h5 : c * Real.cosh b ≤ (Phi c p).1 := (not_le.1 fun h => absurd ((Phi_le_iff hc hb hp1.le).1 h) (not_le.2 h4)).le
    rw [show Phi c p = ((Phi c p).1, (Phi c p).2) from rfl, f2 _ h5]
    have h6 := integral_cosh hc hb hp1.le fun y => deriv χ y * e (y, (Phi c p).2) + χ y * (1 / 4 * (l (y, (Phi c p).2) + y * (Phi c p).2 * g (y, (Phi c p).2) - lam * g (y, (Phi c p).2)))
    have h7 : (Phi c p).1 = c * Real.cosh p.1 := rfl
    rw [h7, h6, wall_Phi hc hp, ← integral_const_mul, ← integral_const_mul]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc (Ioc_subset_Ioc_left hb.le) fun x hx => ?_).trans ?_
    · have h8 : x ≤ b := not_lt.1 fun h => hx.2 ⟨h, hx.1.2⟩
      have := h3 (Phi c (x, p.2)).1 ((Phi_le_iff hc hb hx.1.1.le).2 h8)
      rw [this.1, this.2]; ring
    · refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      simp only [jac, Phi]; ring

theorem stripGraph_mono : stripGraph m n lam c True ≤ stripGraph m n lam c False := by
  refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
  rintro q ⟨F, ⟨h1, h2, h3, h4, h5, -⟩, h6⟩
  exact ⟨F, ⟨h1, h2, h3, h4, h5, fun h => h.elim⟩, h6⟩

/-- The cut-off outer part is in the closed graph. -/
theorem outer_mem (h : IsOuter c lam g e l) (hc : 0 < c) (hb : 0 < b) (hχ : ContDiff ℝ ∞ χ)
    (h0 : ∀ U, |χ U| ≤ 1) (h3 : ∀ U ≤ c * Real.cosh b, χ U = 0 ∧ deriv χ U = 0)
    (ht : IsTail c lam (c * Real.cosh b) (fun p => χ p.1 * g p) (fun p => χ p.1 * l p + 4 * (deriv χ p.1 * e p)))
    {q : H × H} (h1 : ∀ᵐ p ∂mu, q.1 p = χ (Phi c p).1 * g (Phi c p))
    (h2 : ∀ᵐ p ∂mu, q.2 p = pull m n c (fun p => χ p.1 * g p) (fun p => χ p.1 * l p + 4 * (deriv χ p.1 * e p)) p) :
    q ∈ stripGraph m n lam c False := by
  have mχ : Measurable χ := hχ.continuous.measurable
  have me := h.me
  set X : ℝ × ℝ → ℝ := fun p => wall c p.2 * (χ p.1 * e p) with hX
  have mX : Measurable X := by fun_prop
  have hXL : MemLp (fun p => X (Phi c p)) 2 mu := by
    refine memLp_f hc hb mX (fun p hp => by simp [hX, (h3 _ hp).1]) ((setLIntegral_mono' (measurableSet_band c) fun p hp => ENNReal.ofReal_le_ofReal ?_).trans_lt h.norme)
    have h5 := wall_pos hp.2
    have h7 := bra_pos p.1
    have h6 : χ p.1 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (h0 _)
    calc _ = χ p.1 ^ 2 * (e p ^ 2 * wall c p.2 / bra p.1) := by simp only [hX]; field_simp
      _ ≤ 1 * _ := by gcongr
      _ = _ := one_mul _
  have hXi : Integrable (fun p => (2 * X (Phi c p)) ^ 2) mu := (hXL.const_mul 2).integrable_sq
  refine good_density hc (inDomain_of_tail hc hb ht (fun h => h.elim) h1 h2) hb ?_ (C := ∫ p, (2 * X (Phi c p)) ^ 2 ∂mu)
    (R := fun k : ℕ => (k : ℝ)) tendsto_natCast_atTop_atTop fun k => ?_
  · filter_upwards [h1, ae_mem_strip] with p f1 hp hpb
    rw [f1, (h3 _ ((Phi_le_iff hc hb hp.1.le).2 hpb.le)).1, zero_mul]
  · have hsub : (Ioo (k : ℝ) (k + 1) ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ strip := prod_mono (fun x hx => k.cast_nonneg.trans_lt hx.1) le_rfl
    calc _ = ∫ p in Ioo (k : ℝ) (k + 1) ×ˢ Ioo 0 Real.pi, (2 * X (Phi c p)) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) (outer_deriv h hc hb hχ h3 h1 h2)] with p hp
          simp only [hp, hX]
      _ ≤ _ := setIntegral_mono_set hXi (.of_forall fun p => sq_nonneg _) hsub.eventuallyLE

/-- A smooth cutoff: `0` for `U ≤ x`, `1` for `U ≥ y`. -/
theorem exists_cutoff {x y : ℝ} (hxy : x < y) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ U, |χ U| ≤ 1) ∧ (∃ D, ∀ U, |deriv χ U| ≤ D) ∧
    (∀ U ≤ x, χ U = 0 ∧ deriv χ U = 0) ∧ ∀ U, y ≤ U → χ U = 1 ∧ deriv χ U = 0 := by
  obtain ⟨χ, k0, k1, k2, k3, ⟨D, hD, k4⟩, k5, -⟩ := Tail.exists_cut
  have hd : 0 < y - x := sub_pos.2 hxy
  have h1 : ∀ U, deriv (fun U => χ ((y - U) / (y - x))) U = deriv χ ((y - U) / (y - x)) * (-1 / (y - x)) := fun U => by
    have e1 : HasDerivAt (fun U => (y - U) / (y - x)) (-1 / (y - x)) U := ((hasDerivAt_id U).const_sub y).div_const _
    exact (((k0.differentiable (by simp)) _).hasDerivAt.comp U e1).deriv
  refine ⟨fun U => χ ((y - U) / (y - x)), k0.comp ((contDiff_const.sub contDiff_id).div_const _), fun U => k3 _,
    ⟨D * |(-1 / (y - x))|, fun U => ?_⟩, fun U hU => ?_, fun U hU => ?_⟩
  · rw [h1, abs_mul]; exact mul_le_mul_of_nonneg_right (k4 _) (abs_nonneg _)
  · have : 1 ≤ (y - U) / (y - x) := (one_le_div hd).2 (by linarith)
    exact ⟨k2 _ this, by rw [h1, k5 _ fun h => absurd h.2 (not_lt.2 this), zero_mul]⟩
  · have : (y - U) / (y - x) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    exact ⟨k1 _ this, by rw [h1, k5 _ fun h => absurd h.1 (not_lt.2 this), zero_mul]⟩

/-- A tail with an outer part that has the same trace at `v = c` is in the closed graph. -/
theorem flat_mem (hc : 0 < c) (ha : 0 < a) (h : IsTail c lam (c * Real.cosh a) f k) (ho : IsOuter c lam g e l)
    (htr : ∀ U, g (U, c) = f (U, c)) {q : H × H} (h1 : ∀ᵐ p ∂mu, q.1 p = f (Phi c p)) (h2 : ∀ᵐ p ∂mu, q.2 p = pull m n c f k p) :
    q ∈ stripGraph m n lam c False := by
  have hb := half_pos ha
  set b := a / 2 with hbd
  have hba : c * Real.cosh b < c * Real.cosh a :=
    mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.2 (by rw [abs_of_pos hb, abs_of_pos ha]; linarith)) hc
  obtain ⟨χ, k0, k1, ⟨D, k2⟩, k3, k4⟩ := exists_cutoff hba
  have t1 := cut_tail ho hc hb k0 k1 k2 k3 fun U hU => (k4 U hU).2
  have t2 := tail_sub hc hb (tail_mono h hba.le) t1
  obtain ⟨r, r1, r2⟩ := exists_pair m n hc hb t1
  have h3 : r ∈ stripGraph m n lam c False := outer_mem ho hc hb k0 k1 k3 t1 r1 r2
  have s1 : ∀ᵐ p ∂mu, (q - r).1 p = f (Phi c p) - χ (Phi c p).1 * g (Phi c p) := by
    filter_upwards [Lp.coeFn_sub q.1 r.1, h1, r1] with p e1 e2 e3
    rw [Prod.fst_sub, e1, Pi.sub_apply, e2, e3]
  have s2 : ∀ᵐ p ∂mu, (q - r).2 p = pull m n c (fun p => f p - χ p.1 * g p) (fun p => k p - (χ p.1 * l p + 4 * (deriv χ p.1 * e p))) p := by
    filter_upwards [Lp.coeFn_sub q.2 r.2, h2, r2] with p e1 e2 e3
    rw [Prod.snd_sub, e1, Pi.sub_apply, e2, e3]; simp only [pull]; ring
  have h4 : q - r ∈ stripGraph m n lam c True := by
    refine tail_closed hc trivial (inDomain_of_tail hc hb t2 (fun _ U => ?_) s1 s2) hb ?_
    · simp only
      rcases le_or_gt (c * Real.cosh a) U with h5 | h5
      · rw [(k4 U h5).1, htr U]; ring
      · rw [htr U, (h.left (U, c) h5.le).1]; ring
    · filter_upwards [s1, ae_mem_strip] with p e1 hp hpb
      have h5 := (Phi_le_iff hc hb hp.1.le).2 hpb.le
      rw [e1, (k3 _ h5).1, (h.left _ (h5.trans hba.le)).1]; ring
  have := Submodule.add_mem _ (stripGraph_mono h4) h3
  rwa [sub_add_cancel] at this

/-- **Flattened tails** are in the closed graph. -/
theorem flattened_mem (hc : 0 < c) (ha : 0 < a) (hU : 1 ≤ c * Real.cosh a) (h : IsTail c lam (c * Real.cosh a) f k) {δ : ℝ} (hδ : 0 < δ)
    {fδ kδ : ℝ × ℝ → ℝ} (h' : IsFlattened c lam (c * Real.cosh a) δ f k fδ kδ) {q : H × H} (h1 : ∀ᵐ p ∂mu, q.1 p = fδ (Phi c p))
    (h2 : ∀ᵐ p ∂mu, q.2 p = pull m n c fδ kδ p) : q ∈ stripGraph m n lam c False := by
  obtain ⟨g, e, l, a1, a2, a3, a4, -, a6, a7, a8, a9, a10, a11⟩ := exists_outer hc hU hδ h h'
  exact flat_mem hc ha h'.1 ⟨a1, a2, a3, a4, a6, a7, a8, a9, a10⟩ a11 h1 h2

end HalfStrip.FreeTail.Strip
