/-
The left end, part 10: the test functions form a linear space, and each test function has the bounds `Est` in terms of `‖H F‖` on `s < S` and of
the mass of `F` on `1 < s < 2`.
-/
import PrescribedMean.LeftSol
import FreeEnd.LeftEndSmall

namespace PrescribedMean.LeftCore

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftEst
open FreeEnd.LeftEnd
open scoped ContDiff

variable {closed : Prop} {F F' : ℝ × ℝ → ℝ}

theorem ft_comb (h : ContDiff ℝ ∞ F) (h' : ContDiff ℝ ∞ F') (c : ℝ) (p : ℝ × ℝ) : ft (fun p => F p + c * F' p) p = ft F p + c * ft F' p :=
  ((hasDerivAt_ft h p.1 p.2).add ((hasDerivAt_ft h' p.1 p.2).const_mul c)).deriv

theorem stripL_comb (h : ContDiff ℝ ∞ F) (h' : ContDiff ℝ ∞ F') (c m n : ℝ) (p : ℝ × ℝ) :
    stripL m n 0 0 (fun p => F p + c * F' p) p = stripL m n 0 0 F p + c * stripL m n 0 0 F' p := by
  have e : mx (fun p => F p + c * F' p) p = mx F p + c * mx F' p := by
    have : mx (fun p => F p + c * F' p) p = deriv (fun s => ft (fun p => F p + c * F' p) (s, p.2)) p.1 := rfl
    rw [this]
    simp_rw [ft_comb h h']
    exact ((hasDerivAt_mx h p.1 p.2).add ((hasDerivAt_mx h' p.1 p.2).const_mul c)).deriv
  rw [stripL_eq, stripL_eq, stripL_eq, e]; ring

theorem core_comb (h : IsCore closed F) (h' : IsCore closed F') (c : ℝ) : IsCore closed fun p => F p + c * F' p := by
  obtain ⟨a1, ⟨s, a2⟩, ⟨r, hr, a3⟩, a4, a5, a6⟩ := h
  obtain ⟨b1, ⟨s', b2⟩, ⟨r', hr', b3⟩, b4, b5, b6⟩ := h'
  refine ⟨a1.add (contDiff_const.mul b1), ⟨max s s', fun p hp h => ?_⟩, ⟨min r r', lt_min hr hr', fun p hp h => ?_⟩, fun t ht => ?_, fun s hs => ?_, fun hc s hs => ?_⟩
  · simp only; rw [a2 p hp ((le_max_left _ _).trans h), b2 p hp ((le_max_right _ _).trans h)]; ring
  · simp only; rw [a3 p hp (h.imp (fun h => h.trans_le (min_le_left _ _)) fun h => h.trans_le (min_le_left _ _)),
      b3 p hp (h.imp (fun h => h.trans_le (min_le_right _ _)) fun h => h.trans_le (min_le_right _ _))]; ring
  · simp only; rw [a4 t ht, b4 t ht]; ring
  · simp only; rw [a5 s hs, b5 s hs]; ring
  · simp only; rw [a6 hc s hs, b6 hc s hs]; ring

theorem core_zero : IsCore closed fun _ => 0 :=
  ⟨contDiff_const, ⟨0, fun _ _ _ => rfl⟩, ⟨1, one_pos, fun _ _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem span_core {m n : ℝ} {q : H × H} (hq : q ∈ Submodule.span ℝ (testGraph m n 0 0 (IsCore closed))) : q ∈ testGraph m n 0 0 (IsCore closed) := by
  have hz : (0 : H × H) ∈ testGraph m n 0 0 (IsCore closed) := by
    refine ⟨fun _ => 0, core_zero, Lp.coeFn_zero _ _ _, (Lp.coeFn_zero _ _ _).trans (.of_forall fun p => ?_)⟩
    have : stripL m n 0 0 (fun _ => 0) p = 0 := by rw [stripL]; simp
    rw [this]; rfl
  have hc : ∀ x y : H × H, x ∈ testGraph m n 0 0 (IsCore closed) → y ∈ testGraph m n 0 0 (IsCore closed) → ∀ c : ℝ,
      x + c • y ∈ testGraph m n 0 0 (IsCore closed) := by
    rintro x y ⟨F, h1, h2, h3⟩ ⟨F', h1', h2', h3'⟩ c
    refine ⟨_, core_comb h1 h1' c, ?_, ?_⟩
    · filter_upwards [h2, h2', Lp.coeFn_add x.1 (c • y.1), Lp.coeFn_smul c y.1] with p a1 a2 a3 a4
      change (x.1 + c • y.1 : H) p = _
      rw [a3, Pi.add_apply, a4, Pi.smul_apply, a1, a2, smul_eq_mul]
    · filter_upwards [h3, h3', Lp.coeFn_add x.2 (c • y.2), Lp.coeFn_smul c y.2] with p a1 a2 a3 a4
      change (x.2 + c • y.2 : H) p = _
      rw [a3, Pi.add_apply, a4, Pi.smul_apply, a1, a2, smul_eq_mul, stripL_comb h1.1 h1'.1]
  refine Submodule.span_induction (fun x hx => hx) hz (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) hq
  · have := hc x y hx hy 1; rwa [one_smul] at this
  · have := hc 0 x hz hx c; rwa [zero_add] at this

/-- Pairs of the graph are limits of test functions. -/
theorem exists_seq {m dn : ℕ} {q : H × H} (hq : q ∈ leftGraph m dn) : ∃ (F : ℕ → ℝ × ℝ → ℝ) (x : ℕ → H × H), (∀ k, IsCore (Even dn) (F k)) ∧
    (∀ k, (x k).1 =ᵐ[volume.restrict strip] F k) ∧ (∀ k, (x k).2 =ᵐ[volume.restrict strip] stripL m (dn / 2) 0 0 (F k)) ∧ Tendsto x atTop (𝓝 q) := by
  replace hq : q ∈ (Submodule.span ℝ (testGraph m (dn / 2) 0 0 (IsCore (Even dn)))).topologicalClosure := hq
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hq
  obtain ⟨x, h1, h2⟩ := mem_closure_iff_seq_limit.1 hq
  choose F h3 h4 h5 using fun k => span_core (h1 k)
  exact ⟨F, x, h3, h4, h5, h2⟩

/-- The decay at the first corner. -/
theorem core_corner (m : ℕ) (n : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (closed : Prop) (F : ℝ × ℝ → ℝ) (M N : ℝ), Bd m n closed F M N →
    ∀ p ∈ box 1 1, |F p| ≤ C * (N + M) * (p.1 * p.2) ^ (3 / 8 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := corner_point m
  obtain ⟨D, hD0, hD⟩ := potential_bound m n 0 0
  refine ⟨C * (1 + 2 * D), by positivity, fun closed F M N h => ?_⟩
  have hc : Continuous (mx F) := (mx_smooth h.core.1).continuous
  have hd : ∀ p ∈ box 1 1, dprim (mx F) p = F p := fun p hp => h.dprim hp.1.1.le (box_one_sub hp).2
  have hs : ∀ p ∈ box 1 1, |dprim (mx F) p| ≤ M := fun p hp => by rw [hd p hp]; exact h.sup p (box_one_sub hp)
  have hi : IntegrableOn (mx F) (box 1 1) := (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  set g : ℝ × ℝ → ℝ := fun p => mx F p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * dprim (mx F) p) with hg
  have gm : AEStronglyMeasurable g (volume.restrict (box 1 1)) :=
    hc.aestronglyMeasurable.sub ((measurable_cw.aestronglyMeasurable.mul (aestronglyMeasurable_dprim hi)).const_mul _)
  have hb : ∀ p ∈ box 1 1, g p ^ 2 ≤ stripL m n 0 0 F p ^ 2 + 2 * (D * M) ^ 2 := fun p hp => by
    have e : g p = stripL m n 0 0 F p / 2 - (potential m n 0 0 p / 2 + (4 * (m : ℝ) ^ 2 - 1) * cw p) * F p := by
      rw [hg]; simp only; rw [hd p hp, stripL_eq]; ring
    have h1 : |(potential m n 0 0 p / 2 + (4 * (m : ℝ) ^ 2 - 1) * cw p) * F p| ≤ D * M := by
      rw [abs_mul]; exact mul_le_mul (hD p hp) (h.sup p (box_one_sub hp)) (abs_nonneg _) hD0
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    rw [e]
    nlinarith [sq_nonneg (stripL m n 0 0 F p / 2 + (potential m n 0 0 p / 2 + (4 * (m : ℝ) ^ 2 - 1) * cw p) * F p), sq_nonneg (stripL m n 0 0 F p)]
  have i1 := h.intG.mono_set box_one_sub
  have i2 : IntegrableOn (fun _ : ℝ × ℝ => 2 * (D * M) ^ 2) (box 1 1) := integrableOn_const (volume_box_lt_top 1 1).ne
  have gi : IntegrableOn (fun p => g p ^ 2) (box 1 1) := (i1.add i2).mono' (gm.pow 2) ((ae_restrict_mem (measurableSet_box 1 1)).mono fun p hp => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb p hp)
  have hv : volume.real (box 1 1) = 1 := by
    rw [measureReal_def, box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; simp
  have hN : 0 ≤ N + 2 * (D * M) := by have := h.hN; have := h.hM; positivity
  have hle : ∫ p in box 1 1, g p ^ 2 ≤ (N + 2 * (D * M)) ^ 2 := by
    calc _ ≤ ∫ p in box 1 1, (stripL m n 0 0 F p ^ 2 + 2 * (D * M) ^ 2) := setIntegral_mono_on gi (i1.add i2) (measurableSet_box 1 1) hb
      _ = (∫ p in box 1 1, stripL m n 0 0 F p ^ 2) + 2 * (D * M) ^ 2 := by rw [integral_add i1 i2, setIntegral_const, hv, one_smul]
      _ ≤ N ^ 2 + 2 * (D * M) ^ 2 :=
          add_le_add ((setIntegral_mono_set h.intG (.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall box_one_sub)).trans h.sq) le_rfl
      _ ≤ _ := by have := h.hN; have := h.hM; have : 0 ≤ D * M := by positivity
                  nlinarith
  intro p hp
  have h1 := hC (mx F) hc M _ h.hM hN hs gi hle p hp
  rw [hd p hp] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) _))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have := h.hN; have := h.hM
  nlinarith [mul_nonneg hD0 h.hN]

/-- The quantity in the bounds. -/
noncomputable def en (S : ℝ) (F G : ℝ × ℝ → ℝ) : ℝ := (∫ p in Ioo 0 S ×ˢ Ioo 0 Real.pi, G p ^ 2) + ∫ p in Ioo 1 2 ×ˢ Ioo 0 Real.pi, F p ^ 2

theorem en_nonneg (S : ℝ) (F G : ℝ × ℝ → ℝ) : 0 ≤ en S F G := add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

/-- **The bounds of a test function.** -/
theorem core_est (m dn : ℕ) : ∃ C, 0 ≤ C ∧ ∀ F, IsCore (Even dn) F → ∀ S, 2 ≤ S → Est dn S (C * en S F (stripL m (dn / 2) 0 0 F)) F := by
  obtain ⟨C, hC⟩ := left_estimate m dn
  obtain ⟨D, hD0, hD⟩ := core_corner m (dn / 2)
  obtain ⟨D', hD0', hD'⟩ := core_corner (dn / 2) m
  have hpi := Real.pi_pos
  set K := max C 0
  have hK0 : 0 ≤ K := le_max_right _ _
  set A : ℝ := 1 + √(3 * Real.pi * K)
  have hA : 0 ≤ A := by positivity
  refine ⟨K + (D * A) ^ 2 + (D' * A) ^ 2, by positivity, fun F hF S hS => ?_⟩
  set G := stripL m (dn / 2) 0 0 F with hG
  have hGc := stripL_cont hF m (dn / 2) 0 0
  have he := en_nonneg S F G
  have hsl : ∀ s ∈ Icc 0 S, nsq (ft F) s ≤ K * ((1 + s) * en S F G) := fun s hs => by
    have h1 := hC F hF s hs.1
    have hm : ∫ p in Ioo 0 (max s 2) ×ˢ Ioo 0 Real.pi, G p ^ 2 ≤ ∫ p in Ioo 0 S ×ˢ Ioo 0 Real.pi, G p ^ 2 := by
      refine setIntegral_mono_set (integrableOn_strip (S := S) (hGc.pow 2) (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) (.of_forall fun _ => sq_nonneg _)
        (prod_mono (Ioo_subset_Ioo_right (max_le hs.2 hS)) le_rfl).eventuallyLE
    have i0 : 0 ≤ ∫ p in Ioo 0 (max s 2) ×ˢ Ioo 0 Real.pi, G p ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have j0 : 0 ≤ ∫ p in Ioo 1 2 ×ˢ Ioo 0 Real.pi, F p ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hs0 := hs.1
    refine h1.trans ((mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)).trans (mul_le_mul_of_nonneg_left ?_ hK0))
    rw [en, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hm (by linarith)) (le_mul_of_one_le_left j0 (by linarith))
  have hB : Bd m (dn / 2) (Even dn) F (√(3 * Real.pi * K) * √(en S F G)) (√(en S F G)) := by
    refine ⟨hF, by positivity, by positivity, fun p hp => ?_, ?_⟩
    · refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt he]
      have h1 := sq_le_ft hF.1 hF.2.2.2.2.1 hp.1.1 hp.2
      have h2 := hsl p.1 ⟨hp.1.1, hp.1.2.trans hS⟩
      calc F p ^ 2 ≤ Real.pi * (K * ((1 + p.1) * en S F G)) := h1.trans (by gcongr)
        _ ≤ Real.pi * (K * (3 * en S F G)) := by have := hp.1.2; gcongr; linarith
        _ = _ := by ring
    · rw [Real.sq_sqrt he]
      have ae2 : (Icc 0 2 ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) =ᵐ[volume] Ioo 0 2 ×ˢ Ioo 0 Real.pi := Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm
      rw [setIntegral_congr_set ae2, ← hG]
      refine (setIntegral_mono_set (integrableOn_strip (S := S) (hGc.pow 2) (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) (.of_forall fun _ => sq_nonneg _)
        (prod_mono (Ioo_subset_Ioo_right hS) le_rfl).eventuallyLE).trans (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))
  have hfin : ∀ D₁ : ℝ, 0 ≤ D₁ → (D₁ * A) ^ 2 ≤ K + (D * A) ^ 2 + (D' * A) ^ 2 → D₁ * (√(en S F G) + √(3 * Real.pi * K) * √(en S F G)) ≤
      √((K + (D * A) ^ 2 + (D' * A) ^ 2) * en S F G) := fun D₁ h1 h2 => by
    refine Real.le_sqrt_of_sq_le ?_
    calc _ = (D₁ * A) ^ 2 * √(en S F G) ^ 2 := by ring
      _ ≤ _ := by rw [Real.sq_sqrt he]; gcongr
  refine ⟨by positivity, fun s hs => hF.2.2.2.2.1 s hs.1, fun s hs t ht t' ht' => ?_, fun p hp => ?_, fun he p hp => ?_⟩
  · have h1 := hoelder hF.1 s ht' ht
    have hs0 := hs.1
    calc _ ≤ |t - t'| * (K * ((1 + s) * en S F G)) := h1.trans (mul_le_mul_of_nonneg_left (hsl s hs) (abs_nonneg _))
      _ = (1 + s) * (K * en S F G) * |t - t'| := by ring
      _ ≤ _ := by
        gcongr
        linarith [sq_nonneg (D * A), sq_nonneg (D' * A)]
  · exact (hD _ F _ _ hB p hp).trans (mul_le_mul_of_nonneg_right (hfin D hD0 (by nlinarith [sq_nonneg (D' * A)])) (Real.rpow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) _))
  · obtain ⟨n, rfl⟩ := he
    have e : ((n + n : ℕ) : ℝ) / 2 = ((n + n) / 2 : ℕ) := by rw [show (n + n) / 2 = n by omega]; push_cast; ring
    rw [e] at hB
    exact (hD' _ _ _ _ (hB.flip ⟨n, rfl⟩) p hp).trans
      (mul_le_mul_of_nonneg_right (hfin D' hD0' (by nlinarith [sq_nonneg (D * A)])) (Real.rpow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) _))

end PrescribedMean.LeftCore
