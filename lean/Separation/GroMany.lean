/-
The third fact for the count: for each label there are arbitrarily many low levels.
-/
import Separation.GroLevel
import Separation.GroFact

namespace Separation.Weak

open MeasureTheory Filter Topology Set FreeEnd HalfStrip PhaseRule PhaseRule.LinearTest PhaseRule.Rule Separation.Gro Separation.Lab Separation.Copy Separation.Walls Separation.Rep Separation.Cauchy

variable {m dn : ℕ} {lam : ℤ}

/-- The value `μ` for a parameter. -/
noncomputable def mu (m dn : ℕ) (lam : ℤ) (L : ℝ) (E : ℂ) : ℝ := 4 * E.re + Tst.c0 m (dn / 2) lam (cL L)

lemma EE_mu {L σ : ℝ} {E : ℂ} (h : 4 * E.im = σ) : EE m dn lam L σ (mu m dn lam L E) = E := by
  apply Complex.ext
  · simp [EE, mu]
  · rw [EE_im, ← h]; ring

lemma mu_EE (L σ μ : ℝ) : mu m dn lam L (EE m dn lam L σ μ) = μ := by simp [EE, mu]; ring

/-- A joint pair is a product. -/
lemma JS_product (hpar : (lam - dn) % 2 = 0) {L σ μ : ℝ} (hσ : 0 < σ) {z : H × H} (hz : z ∈ JS m dn lam (cL L) σ μ) (h0 : z ≠ 0) :
    WP m dn lam (cL L ^ 2) (EE m dn lam L σ μ) (z.1, σ⁻¹ • z.2) := by
  obtain ⟨F, hF⟩ := CornerZ.exists_bas m (dn / 2) lam (cL L ^ 2) (EE m dn lam L σ μ)
  obtain ⟨C, h1, h2, h3⟩ := pair_at hpar hσ hz h0 hF
  have ms := Tst.isOpen_strip.measurableSet
  have pr : ∀ s t : ℝ, product F C s t = (fm C F (wc (s, t))).re := fun s t => rfl
  refine ⟨F, C, h1.sol, h1.herm, ?_, ?_⟩
  · filter_upwards [(ae_restrict_iff' ms).2 h2] with p e
    rw [pr, pr]; exact e
  · filter_upwards [(ae_restrict_iff' ms).2 h3, Lp.coeFn_smul σ⁻¹ z.2] with p e e2
    rw [pr, pr]
    show (σ⁻¹ • z.2 : H) p = _
    rw [e2]; exact e

/-- The scaling of the second part. -/
noncomputable def sc (σ : ℝ) : H × H →ₗ[ℝ] H × H := LinearMap.prodMap LinearMap.id (σ⁻¹ • LinearMap.id)

lemma sc_apply (σ : ℝ) (z : H × H) : sc σ z = (z.1, σ⁻¹ • z.2) := rfl

lemma sc_zero {σ : ℝ} (hσ : 0 < σ) {z : H × H} (h : sc σ z = 0) : z = 0 := by
  rw [sc_apply] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext h1 ((smul_eq_zero.1 h2).resolve_left (inv_ne_zero hσ.ne'))

/-- **A product in the singular space gives a joint pair with its parameter.** -/
theorem joint_of_product (hpar : (lam - dn) % 2 = 0) {L σ : ℝ} (hσ : 0 < σ) {E : ℂ} (hE : 4 * E.im = σ) {v : H × H} (hv : v ∈ ES m dn lam (cL L) σ) (h0 : v ≠ 0)
    (hw : WP m dn lam (cL L ^ 2) E (v.1, σ⁻¹ • v.2)) : JP m dn lam L σ (mu m dn lam L E) := by
  classical
  by_contra hno
  have hz : ∀ z ∈ JS m dn lam (cL L) σ (mu m dn lam L E), z = 0 := fun z hz => by
    by_contra h; exact hno ⟨z, hz, h⟩
  have h1 := span_JS (m := m) hpar (cL_pos L) hσ hv
  rw [SetLike.mem_coe, Submodule.span_iUnion] at h1
  simp only [Submodule.span_eq] at h1
  obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
  have hs : ∑ μ ∈ f.support, f μ = v := hs
  have inj : Set.InjOn (EE m dn lam L σ) f.support := fun a _ b _ h => by rw [← mu_EE (m := m) (dn := dn) (lam := lam) L σ a, h, mu_EE]
  have hnot : E ∉ f.support.image (EE m dn lam L σ) := fun h => by
    obtain ⟨μ, hμ, e⟩ := Finset.mem_image.1 h
    have : μ = mu m dn lam L E := by rw [← e, mu_EE]
    exact Finsupp.mem_support_iff.1 hμ (hz _ (this ▸ hf μ))
  let q : ℂ → H × H := fun E' => if E' = E then sc σ (-v) else sc σ (f (mu m dn lam L E'))
  have k := products_independent (m := m) (dn := dn) (lam := lam) (c := cL L) (insert E (f.support.image (EE m dn lam L σ))) q (fun E' hE' => ?_) ?_ E (Finset.mem_insert_self _ _)
  · simp only [q, ite_true] at k
    exact h0 (neg_eq_zero.1 (sc_zero hσ k))
  · by_cases h : E' = E
    · subst h
      simp only [q, ite_true]
      obtain ⟨g, C, a1, a2, a3, a4⟩ := hw
      refine ⟨g, -C, a1, a2.neg, ?_, ?_⟩
      · have e : ∀ s t, product g (-C) s t = -product g C s t := fun s t => by
          unfold product; rw [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
        filter_upwards [a3, Lp.coeFn_neg v.1] with p b1 b2
        show (-v.1 : H) p = _
        rw [b2, Pi.neg_apply, e, e]; rw [show _ = _ from b1]; ring
      · have e : ∀ s t, product g (-C) s t = -product g C s t := fun s t => by
          unfold product; rw [Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]
        filter_upwards [a4, Lp.coeFn_neg (σ⁻¹ • v.2)] with p b1 b2
        show (σ⁻¹ • -v.2 : H) p = _
        rw [smul_neg, b2, Pi.neg_apply, e, e]; rw [show _ = _ from b1]; ring
    · simp only [q, ite_eq_right h]
      obtain ⟨μ, hμ, e⟩ := Finset.mem_image.1 ((Finset.mem_insert.1 hE').resolve_left h)
      rw [← e, mu_EE]
      exact JS_product hpar hσ (hf μ) (Finsupp.mem_support_iff.1 hμ)
  · rw [Finset.sum_insert hnot, Finset.sum_image inj]
    have e : ∑ μ ∈ f.support, q (EE m dn lam L σ μ) = ∑ μ ∈ f.support, sc σ (f μ) := Finset.sum_congr rfl fun μ hμ => by
      have : EE m dn lam L σ μ ≠ E := fun h => hnot (Finset.mem_image.2 ⟨μ, hμ, h⟩)
      simp only [q, ite_eq_right this, mu_EE]
    rw [e, ← map_sum, hs]
    simp only [q, ite_true, map_neg, neg_add_cancel]

lemma len_cL (L : ℝ) : len (cL L) = L := by
  rw [len, cL_sq, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]

lemma cL_zero : Tendsto cL atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall cL_pos⟩
  have : Tendsto (fun L : ℝ => -L / 2) atTop atBot := (tendsto_neg_atTop_atBot).atBot_div_const two_pos
  exact Real.tendsto_exp_atBot.comp this

lemma root_near (R : ℕ) (hR : 0 < R) : ∃ δ > 0, ∀ E : ℂ, ‖E - (R : ℂ) ^ 2 / 16‖ < δ → |4 * (E ^ (1 / 2 : ℂ)).re - R| ≤ 1 / 4 := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have e : ((R : ℂ) ^ 2 / 16) = (((R : ℝ) ^ 2 / 16 : ℝ) : ℂ) := by push_cast; ring
  have h1 : ContinuousAt (fun E : ℂ => 4 * (E ^ (1 / 2 : ℂ)).re) ((R : ℂ) ^ 2 / 16) := by
    refine continuousAt_const.mul (Complex.continuous_re.continuousAt.comp (continuousAt_id.cpow continuousAt_const ?_))
    left; show 0 < ((R : ℂ) ^ 2 / 16).re
    rw [e, Complex.ofReal_re]; positivity
  have h2 : 4 * (((R : ℂ) ^ 2 / 16) ^ (1 / 2 : ℂ)).re = (R : ℝ) := by
    have : ((R : ℂ) ^ 2 / 16) = ((R / 4 : ℝ) : ℂ) ^ (2 : ℕ) := by push_cast; ring
    rw [this, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num, Complex.pow_cpow_nat_inv (x := ((R / 4 : ℝ) : ℂ)) two_ne_zero, Complex.ofReal_re]
    · ring
    · rw [Complex.arg_ofReal_of_nonneg (by positivity)]; have := Real.pi_pos; simp; positivity
    · rw [Complex.arg_ofReal_of_nonneg (by positivity)]; positivity
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 h1 (1 / 4) (by norm_num)
  refine ⟨δ, hδ, fun E hE => ?_⟩
  have := h (by rwa [dist_eq_norm])
  rw [h2, Real.dist_eq] at this
  exact this.le

/-- **Many levels for each label.** -/
theorem many (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (R : ℕ) (hR : 0 < R ∧ R % 2 = dn % 2) (K : ℝ) (n : ℕ) :
    ∃ K₂, ∀ᶠ L in atTop, ∃ S : Finset ℝ, n ≤ S.card ∧ ∀ σ ∈ S, K ≤ L * σ ∧ L * σ ≤ K₂ ∧ Has m dn lam R L σ := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR.1
  have hπ := Real.pi_gt_three
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (K + 1)
  let q : ℕ → ℕ × ℕ := fun j => (R, j₀ + j)
  have hq : ∀ j, IsRecord dn (q j) := fun j => hR
  obtain ⟨δ, hδ, hroot⟩ := root_near R hR.1
  let b : ℕ → ℝ := fun j => beta m dn lam (q j)
  have hb : ∀ j, b j = Real.pi * R * (j₀ + j + 1 - delta m dn lam R / 2) := fun j => by
    simp only [b, q, beta]; push_cast; ring
  have hd : (delta m dn lam R : ℝ) ≤ 1 := by unfold delta; split_ifs <;> simp
  have hlow : ∀ j, K + 1 ≤ b j := fun j => by
    rw [hb]
    have h1 : (j₀ : ℝ) ≤ j₀ + j + 1 - delta m dn lam R / 2 := by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
    have h2 : 1 ≤ Real.pi * R := by nlinarith
    have h3 : (0 : ℝ) ≤ j₀ := j₀.cast_nonneg
    nlinarith
  set η := min (δ / 4) (1 / 4) with hη
  have η0 : 0 < η := lt_min (by positivity) (by norm_num)
  have ev : ∀ j, ∀ᶠ L in atTop, 0 < L ∧ ∃ σ, |L * σ - b j| ≤ 1 / 2 ∧ Has m dn lam R L σ := fun j => by
    obtain ⟨D, hD, h⟩ := exact_pair hpar hmn (hq j)
    have h1 : Tendsto (fun L : ℝ => D / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    filter_upwards [cL_zero.eventually (h η η0), h1.eventually_lt_const η0, eventually_gt_atTop 0] with L ⟨E, e1, e2, e3, v, v1, v2, v3⟩ hDL L0
    rw [len_cL] at e2 e3
    have m1 : η ≤ δ / 4 := min_le_left _ _
    have m2 : η ≤ 1 / 4 := min_le_right _ _
    refine ⟨L0, 4 * E.im, ?_, mu m dn lam L E, ?_, joint_of_product hpar (by positivity) rfl v1 v2 v3⟩
    · rw [mul_comm]; exact e2.trans (by linarith)
    · have : xx m dn lam L (4 * E.im) (mu m dn lam L E) = 4 * (E ^ (1 / 2 : ℂ)).re := by unfold xx; rw [EE_mu rfl]
      rw [this]
      exact hroot E (lt_of_le_of_lt e3 (by linarith))
  obtain ⟨B, hB⟩ := ((Finset.range n).image b).bddAbove
  refine ⟨B + 1, ?_⟩
  filter_upwards [(Finset.eventually_all (Finset.range n)).2 fun j _ => ev j, eventually_gt_atTop 0] with L hL L0
  choose! s hs using fun j hj => (hL j hj).2
  refine ⟨(Finset.range n).image s, ?_, fun σ hσ => ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    have a1 := (hs i hi).1
    have a2 := (hs j hj).1
    rw [← hij] at a2
    have a3 : |b i - b j| ≤ 1 := by
      rw [show b i - b j = (L * s i - b j) - (L * s i - b i) by ring]
      refine (abs_sub _ _).trans (by linarith)
    rw [hb, hb, show Real.pi * R * (j₀ + i + 1 - delta m dn lam R / 2) - Real.pi * R * (j₀ + j + 1 - delta m dn lam R / 2) = Real.pi * R * ((i : ℝ) - j) by ring, abs_mul, abs_of_pos (by positivity)] at a3
    refine nat_eq ?_
    have a4 : 3 ≤ Real.pi * R := by nlinarith
    have a5 := mul_le_mul_of_nonneg_right a4 (abs_nonneg ((i : ℝ) - j))
    linarith
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hσ
    obtain ⟨a1, a2⟩ := hs j hj
    have a3 := abs_le.1 a1
    have a4 : b j ≤ B := hB (Finset.mem_coe.2 (Finset.mem_image_of_mem b hj))
    exact ⟨by linarith [hlow j], by linarith, a2⟩

end Separation.Weak
