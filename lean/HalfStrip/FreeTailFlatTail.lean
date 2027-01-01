/-
The flattened pair: measurability, continuity, the equation, and the limit `δ → 0` at every point.
-/
import HalfStrip.FreeTailFlatComm

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology
open scoped Interval

variable {a c lam δ : ℝ} {f k : ℝ × ℝ → ℝ}

/-- The flattening operator on functions of `(U, v)`. -/
noncomputable def FF (c a δ : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∑' n, a3 δ n * (JJ c a)^[n] f p

theorem FF_eq (f : ℝ × ℝ → ℝ) (U v : ℝ) : FF c a δ f (U, v) = F3 c v a δ (fun y => f (y, v)) U := by
  simp only [FF, JJ_iter]
  rfl

theorem measurable_iter (hf : Measurable f) (n : ℕ) : Measurable ((JJ c a)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_JJ ih

theorem measurable_FF (hf : Measurable f) : Measurable (Function.uncurry fun δ => FF c a δ f) := by
  refine Measurable.tsum fun n => ?_
  have h1 := measurable_iter (c := c) (a := a) hf n
  have h2 : Measurable fun δ => a3 δ n := by unfold a3; fun_prop
  exact (h2.comp measurable_fst).mul (h1.comp measurable_snd)

theorem FF_left {p : ℝ × ℝ} (h : p.1 ≤ a) (hf : f p = 0) : FF c a δ f p = 0 := by
  obtain ⟨U, v⟩ := p
  rw [FF_eq]
  exact S_of_le h hf

theorem iter_sup_le {κ g : ℝ → ℝ} (hκ : Continuous κ) (h1 : ∀ x, |κ x| ≤ 1) (hg : Loc a g) {M B : ℝ} (hM : 0 ≤ M)
    (h : ∀ U ≤ B, |g U| ≤ M) (hB : a ≤ B) (n : ℕ) {U : ℝ} (hU : U ≤ B) : |(V κ a)^[n] g U| ≤ M * ((B - a) ^ n / n.factorial) := by
  have key : ∀ n : ℕ, ∀ U, a ≤ U → U ≤ B → |(V κ a)^[n] g U| ≤ M * ((U - a) ^ n / n.factorial) := by
    intro n
    induction n with
    | zero => intro U _ hU; simpa using h U hU
    | succ n ih =>
      intro U h2 hU
      rw [Function.iterate_succ_apply', ← integral_pow_fact h2, ← integral_const_mul]
      refine (abs_V_le h1 (hg.iter hκ h1 n) U).trans ?_
      exact setIntegral_mono_on ((hg.iter hκ h1 _).int U).abs ((by fun_prop : Continuous _).integrableOn_Ioc) measurableSet_Ioc
        fun y hy => ih y hy.1.le (hy.2.trans hU)
  rcases le_total a U with h2 | h2
  · refine (key n U h2 hU).trans (mul_le_mul_of_nonneg_left ?_ hM)
    have : 0 ≤ U - a := by linarith
    gcongr
  · have h3 : 0 ≤ M * ((B - a) ^ n / n.factorial) := mul_nonneg hM (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))
    cases n with
    | zero => simpa using h U hU
    | succ n => rwa [Function.iterate_succ_apply', V_of_le h2, abs_zero]

theorem FF_cont (h : PT c lam a f k) (hc : 0 < c) : ContinuousOn (FF c a δ f) (univ ×ˢ Icc (-c) c) := by
  have key : ∀ B, a ≤ B → ContinuousOn (FF c a δ f) (Iio B ×ˢ Icc (-c) c) := by
    intro B hB
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a B ×ˢ Icc (-c) c)).exists_bound_of_continuousOn
      (h.cont.mono (prod_mono_left (subset_univ _)))
    have hb : ∀ v ∈ Icc (-c) c, ∀ U ≤ B, |f (U, v)| ≤ max M 0 := by
      intro v hv U hU
      rcases le_total U a with h2 | h2
      · rw [(h.left (U, v) h2).1]
        simp
      · exact (hM (U, v) ⟨⟨h2, hU⟩, hv⟩).trans (le_max_left _ _)
    refine continuousOn_tsum (u := fun n : ℕ => max M 0 * ((4 * |δ| * (B - a)) ^ n / n.factorial)) (fun n => ?_)
      ((Real.summable_pow_div_factorial _).mul_left _) fun n p hp => ?_
    · exact continuousOn_const.mul ((h.iter hc n).cont.mono (prod_mono_left (subset_univ _)))
    · obtain ⟨U, v⟩ := p
      rw [Real.norm_eq_abs, abs_mul, JJ_iter]
      refine (mul_le_mul (a3_le δ n) (iter_sup_le (jk_cont c v) (abs_jk_le c v) (h.locf hp.2) (le_max_right M 0)
        (hb v hp.2) hB n (mem_Iio.1 hp.1).le) (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow (4 * |δ|)]
      ring
  intro p hp
  have hB : p.1 < max a (p.1 + 1) := (lt_add_one _).trans_le (le_max_right _ _)
  refine ((key _ (le_max_left a (p.1 + 1))) p ⟨hB, hp.2⟩).mono_of_mem_nhdsWithin ?_
  have h1 : Iio (max a (p.1 + 1)) ×ˢ (univ : Set ℝ) ∈ 𝓝 p := (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hB, mem_univ _⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q h2 h3
  exact ⟨h2.1, h3.2⟩

theorem FF_prim (h : PT c lam a f k) (hc : 0 < c) {U v : ℝ} (hU : a ≤ U) (hv : v ∈ Icc (-c) c) :
    FF c a δ f (U, v) = 1 / 4 * ∫ p in box a U c v, rhs lam (FF c a δ f) (FF c a δ k) p := by
  have hbox := measurableSet_box a U c v
  have hsub : box a U c v ⊆ box a U c c := prod_mono_right (Ioo_subset_Ioo_right hv.2)
  set G : ℕ → ℝ × ℝ → ℝ := fun n p => a3 δ n * rhs lam ((JJ c a)^[n] f) ((JJ c a)^[n] k) p
  have iG : ∀ n, IntegrableOn (G n) (box a U c v) := fun n => (integrable_rhs (h.iter hc n).cont (h.iter hc n).int U hv.2).const_mul _
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a U ×ˢ Icc (-c) c)).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => p.1 * p.2 - lam) (by fun_prop)
  have hfi : ∀ B, IntegrableOn f (box a B c c) := fun B => integrableOn_box h.cont B le_rfl
  have sG : Summable fun n => ∫ p in box a U c v, ‖G n p‖ := by
    have hs := (Real.summable_pow_div_factorial (4 * |δ| * (U - a))).mul_left ((∫ p in box a U c c, |k p|) + max K 0 * ∫ p in box a U c c, |f p|)
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hs
    obtain ⟨j1, j2⟩ := iter_box (c := c) h.meas' h.int n hU
    obtain ⟨j3, j4⟩ := iter_box (c := c) h.meas hfi n hU
    have j5 : IntegrableOn (fun p => |(JJ c a)^[n] k p| + max K 0 * |(JJ c a)^[n] f p|) (box a U c c) := j1.abs.add (j3.abs.const_mul _)
    calc ∫ p in box a U c v, ‖G n p‖ ≤ ∫ p in box a U c v, (4 * |δ|) ^ n * (|(JJ c a)^[n] k p| + max K 0 * |(JJ c a)^[n] f p|) := by
          refine setIntegral_mono_on (iG n).norm ((j5.mono_set hsub).const_mul _) hbox fun p hp => ?_
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul (a3_le δ n) ?_ (abs_nonneg _) (by positivity)
          rw [rhs, show (JJ c a)^[n] k p + p.1 * p.2 * (JJ c a)^[n] f p - lam * (JJ c a)^[n] f p =
            (JJ c a)^[n] k p + (p.1 * p.2 - lam) * (JJ c a)^[n] f p by ring]
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hK p (box_subset a U c hv.2 hp)).trans (le_max_left _ _)) (abs_nonneg _)
      _ ≤ (4 * |δ|) ^ n * ∫ p in box a U c c, (|(JJ c a)^[n] k p| + max K 0 * |(JJ c a)^[n] f p|) := by
          rw [integral_const_mul]
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_set j5 (Eventually.of_forall fun p => ?_) hsub.eventuallyLE) (by positivity)
          exact add_nonneg (abs_nonneg _) (mul_nonneg (le_max_right _ _) (abs_nonneg _))
      _ ≤ (4 * |δ|) ^ n * ((U - a) ^ n / n.factorial * (∫ p in box a U c c, |k p|) + max K 0 * ((U - a) ^ n / n.factorial * ∫ p in box a U c c, |f p|)) := by
          rw [integral_add j1.abs (j3.abs.const_mul _), integral_const_mul]
          exact mul_le_mul_of_nonneg_left (add_le_add j2 (mul_le_mul_of_nonneg_left j4 (le_max_right _ _))) (by positivity)
      _ = _ := by rw [mul_pow (4 * |δ|)]; ring
  have key := hasSum_integral_of_summable_integral_norm iG sG
  have e1 : ∀ n, ∫ p in box a U c v, G n p = 4 * (a3 δ n * (JJ c a)^[n] f (U, v)) := by
    intro n
    simp only [G]
    rw [integral_const_mul, (h.iter hc n).prim U v hU hv]
    simp only [rhs]
    ring
  simp_rw [e1] at key
  have e2 : ∫ p in box a U c v, ∑' n, G n p = ∫ p in box a U c v, rhs lam (FF c a δ f) (FF c a δ k) p := by
    refine integral_congr_ae ?_
    filter_upwards [ae_box hv.2 (ae_loc h.meas' h.int) U, ae_restrict_mem hbox] with p hp hq
    have hpv : p.2 ∈ Icc (-c) c := ⟨hq.2.1.le, hq.2.2.le.trans hv.2⟩
    obtain ⟨x, s⟩ := p
    have s1 := (summable_S (jk_cont c s) (abs_jk_le c s) hp (a3_le δ) x).hasSum
    have s2 := (summable_S (jk_cont c s) (abs_jk_le c s) (h.locf hpv) (a3_le δ) x).hasSum
    have s3 := (s1.add (s2.mul_left (x * s))).sub (s2.mul_left lam)
    have s4 : HasSum (fun n => G n (x, s)) (rhs lam (FF c a δ f) (FF c a δ k) (x, s)) := by
      have e3 : rhs lam (FF c a δ f) (FF c a δ k) (x, s) = S (jk c s) a (a3 δ) (fun y => k (y, s)) x + x * s * S (jk c s) a (a3 δ) (fun y => f (y, s)) x -
          lam * S (jk c s) a (a3 δ) (fun y => f (y, s)) x := by
        simp only [rhs, FF_eq]
        rfl
      rw [e3]
      refine s3.congr_fun fun n => ?_
      simp only [G, rhs, JJ_iter]
      ring
    exact s4.tsum_eq
  rw [e2] at key
  have e3 := key.tsum_eq
  rw [tsum_mul_left] at e3
  rw [← e3, FF]
  ring

/-- The flattened function converges at every point as `δ → 0`. -/
theorem FF_tendsto (h : PT c lam a f k) {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-c) c) : Tendsto (fun δ => FF c a δ f p) (𝓝 0) (𝓝 (f p)) := by
  obtain ⟨U, v⟩ := p
  have hs := summable_S (jk_cont c v) (abs_jk_le c v) (h.locf hp) (A := fun n => (4 : ℝ) ^ n) (D := 4) (fun n => by rw [abs_of_pos (by positivity)]) U
  have hc : ContinuousOn (fun δ => FF c a δ f (U, v)) (Icc (-1) 1) := by
    refine continuousOn_tsum (u := fun n => |(4 : ℝ) ^ n * ((V (jk c v) a)^[n] (fun y => f (y, v)) U)|) (fun n => ?_) hs.abs fun n δ hδ => ?_
    · unfold a3
      fun_prop
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, JJ_iter]
      refine mul_le_mul_of_nonneg_right ((a3_le δ n).trans ?_) (abs_nonneg _)
      rw [abs_of_pos (by positivity : (0 : ℝ) < 4 ^ n)]
      have := abs_le.2 hδ
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h0 : FF c a 0 f (U, v) = f (U, v) := by
    rw [FF, tsum_eq_single 0 fun n hn => by simp [a3, hn] ]
    simp [a3]
  have := (hc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))).tendsto (x := 0)
  rwa [h0] at this

end HalfStrip.FreeTail.Flat
