/-
The operators `S` and `O` tend weakly to a multiple of the identity for `δ → 0`: on products by dominated convergence, and in general by the
uniform bounds.
-/
import HalfStrip.TailComm
import HalfStrip.TailGood

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff

variable {c a : ℝ}

/-- The vectors on which bounded operators converge weakly to `Z` times the identity form a closed subspace. -/
theorem weak_closed {P : ℕ → H →L[ℝ] H} {C : ℝ} (hP : ∀ k, ‖P k‖ ≤ C) (Z : ℝ) : ∃ N : Submodule ℝ H, IsClosed (N : Set H) ∧
    ∀ v, v ∈ N ↔ ∀ u : H, Tendsto (fun k => inner ℝ u (P k v)) atTop (𝓝 (inner ℝ u (Z • v))) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hP 0)
  let N : Submodule ℝ H :=
    { carrier := {v | ∀ u : H, Tendsto (fun k => inner ℝ u (P k v)) atTop (𝓝 (inner ℝ u (Z • v)))}
      add_mem' := fun {x y} hx hy u => by simpa only [map_add, smul_add, inner_add_right] using (hx u).add (hy u)
      zero_mem' := fun u => by simp
      smul_mem' := fun x v hv u => by
        simpa only [map_smul, inner_smul_right, smul_comm Z x v] using (hv u).const_mul x }
  refine ⟨N, ?_, fun v => Iff.rfl⟩
  refine isClosed_of_closure_subset fun v hv u => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B := (‖u‖ + 1) * (C + |Z| + 1) with hB
  have hB0 : 0 < B := by positivity
  obtain ⟨w, hw, hwv⟩ := Metric.mem_closure_iff.1 hv (ε / (2 * B)) (by positivity)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (hw u) (ε / 2) (by positivity)
  refine ⟨n, fun k hk => ?_⟩
  have h1 := hn k hk
  rw [Real.dist_eq] at h1 ⊢
  have h2 : inner ℝ u (P k v) - inner ℝ u (Z • v) = (inner ℝ u (P k w) - inner ℝ u (Z • w)) + (inner ℝ u (P k (v - w)) - inner ℝ u (Z • (v - w))) := by
    simp only [map_sub, smul_sub, inner_sub_right]; ring
  have h3 : |inner ℝ u (P k (v - w))| ≤ ‖u‖ * (C * ‖v - w‖) :=
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact ((P k).le_opNorm _).trans (by gcongr; exact hP k))
  have h4 : |inner ℝ u (Z • (v - w))| ≤ ‖u‖ * (|Z| * ‖v - w‖) :=
    (abs_real_inner_le_norm _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
  rw [dist_eq_norm] at hwv
  have h5 : B * ‖v - w‖ < ε / 2 := by
    calc B * ‖v - w‖ < B * (ε / (2 * B)) := by gcongr
      _ = ε / 2 := by field_simp
  have h6 : ‖u‖ * (C * ‖v - w‖) + ‖u‖ * (|Z| * ‖v - w‖) ≤ B * ‖v - w‖ := by
    have := norm_nonneg u
    have := norm_nonneg (v - w)
    have := abs_nonneg Z
    rw [hB, show ‖u‖ * (C * ‖v - w‖) + ‖u‖ * (|Z| * ‖v - w‖) = ‖u‖ * (C + |Z|) * ‖v - w‖ by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) (norm_nonneg _)
  rw [h2]
  have h7 := abs_add_le (inner ℝ u (P k w) - inner ℝ u (Z • w)) (inner ℝ u (P k (v - w)) - inner ℝ u (Z • (v - w)))
  have h8 := abs_sub (inner ℝ u (P k (v - w))) (inner ℝ u (Z • (v - w)))
  linarith

/-- The smoothed product as a function. -/
noncomputable def smoothed (a δ c : ℝ) (f B : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (dilSet a δ ×ˢ univ).indicator (fun p =>
    ∫ t', ker (cosker disc) δ (δ * c ^ 2 / 2) (p, t') * Real.sin t' * (f (dil δ p.1) * B t') ∂nu) p

/-- The average tends to the value at the point. -/
theorem tendsto_ave {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) (x Y : ℝ) :
    Tendsto (fun k => ave disc (δ k) g (δ k * c ^ 2 / 2 * x) Y) atTop (𝓝 ((∫ w, disc w) * g Y)) := by
  rw [← integral_mul_const]
  refine tendsto_integral_of_dominated_convergence (fun w => |disc w| * M) (fun k => ?_) (isDisc_disc.integrable.abs.mul_const M)
    (fun k => .of_forall fun w => ?_) (.of_forall fun w => ?_)
  · exact (isDisc_disc.mul (f := fun w => Real.cos (δ k * c ^ 2 / 2 * x * w.1) * g ((Y + δ k * w.2) / (1 - 2 * δ k)))
      (by fun_prop)).1.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul]
    gcongr
    calc _ ≤ 1 * M := mul_le_mul (Real.abs_cos_le_one _) (hM _) (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  · have h1 : Tendsto (fun k => Real.cos (δ k * c ^ 2 / 2 * x * w.1)) atTop (𝓝 (Real.cos (0 * c ^ 2 / 2 * x * w.1))) :=
      (Real.continuous_cos.tendsto _).comp ((((hδ.mul_const _).div_const _).mul_const _).mul_const _)
    have h2 : Tendsto (fun k => (Y + δ k * w.2) / (1 - 2 * δ k)) atTop (𝓝 ((Y + 0 * w.2) / (1 - 2 * 0))) :=
      (tendsto_const_nhds.add (hδ.mul_const _)).div (tendsto_const_nhds.sub (hδ.const_mul 2)) (by norm_num)
    have h3 := (h1.mul ((hg.tendsto _).comp h2)).const_mul (disc w)
    simpa using h3

theorem smoothed_facts (ha : 0 < a) {S : ℝ} (hS : 0 < S) {f B : ℝ → ℝ} (hf : IsBump (Ioo a S) f) (hB : IsBump (Ioo 0 Real.pi) B) :
    ∃ C S', S ≤ S' ∧ (∀ δ, 0 < δ → δ ≤ 1 / 4 → ∀ p, |smoothed a δ c f B p| ≤ C ∧ (S' ≤ p.1 → smoothed a δ c f B p = 0)) ∧
      ∀ δ : ℕ → ℝ, (∀ k, 0 < δ k ∧ δ k ≤ 1 / 4) → Tendsto δ atTop (𝓝 0) → ∀ p ∈ strip,
        Tendsto (fun k => smoothed a (δ k) c f B p) atTop (𝓝 ((∫ w, disc w) * (f p.1 * B p.2))) := by
  obtain ⟨fh, fh0, fh1, fh2, fh3⟩ := exists_hat ha hf.1 fun s hs => hf.zero fun h => absurd h.1 (not_lt.2 hs)
  obtain ⟨Bh, Bh0, Bh1, Bh2, Bh3⟩ := exists_hat_cos hB
  have e : ∀ δ, 0 < δ → δ ≤ 1 / 4 → ∀ p, smoothed a δ c f B p =
      fh ((1 - 2 * δ) * Real.cosh p.1) * ave disc δ Bh (δ * c ^ 2 / 2 * Real.cosh p.1) (Real.cos p.2) :=
    fun δ h1 h2 p => S_prod ha h1 h2 fh1 fh3 Bh0 Bh1 Bh3 p
  have fhS : ∀ x, Real.cosh S ≤ x → fh x = 0 := fun x hx => by
    have hx1 := (Real.one_le_cosh S).trans hx
    have h7 : S ≤ Real.arcosh x := by
      rw [← Real.arcosh_cosh hS.le]
      exact (Real.arcosh_le_arcosh (Real.cosh_pos S) (by linarith)).2 hx
    rw [← Real.cosh_arcosh hx1, fh1 _ (hS.trans_le h7), hf.zero fun h => absurd h.2 (not_lt.2 h7)]
  obtain ⟨M₁, hM₁⟩ := fh0.continuous.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_Icc (a := 1) (b := Real.cosh S))
    fun x hx => by
      by_cases h : x < Real.cosh a
      · exact (fh3 x h).1
      · exact fhS x (not_lt.1 fun h' => hx ⟨(Real.one_le_cosh a).trans (not_lt.1 h), h'.le⟩))
  obtain ⟨M₂, hM₂⟩ := Bh0.continuous.bounded_above_of_compact_support (HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1))
    fun x hx => (Bh3 x (not_lt.1 fun h => hx (abs_le.1 h.le))).1)
  have h2S : 1 ≤ 2 * Real.cosh S := by linarith [Real.one_le_cosh S]
  have hS' : S ≤ Real.arcosh (2 * Real.cosh S) := by
    rw [← Real.arcosh_cosh hS.le, Real.cosh_arcosh (Real.one_le_cosh S)]
    exact (Real.arcosh_le_arcosh (Real.cosh_pos S) (by linarith)).2 (by linarith [Real.cosh_pos S])
  refine ⟨M₁ * ((∫ w, |disc w|) * M₂), Real.arcosh (2 * Real.cosh S), hS', fun δ h1 h2 p => ⟨?_, fun hp => ?_⟩, fun δ hδ hlim p hp => ?_⟩
  · rw [e δ h1 h2, abs_mul]
    refine mul_le_mul (hM₁ _) ?_ (abs_nonneg _) ((norm_nonneg _).trans (hM₁ 0))
    have h3 : ‖∫ w : ℝ × ℝ, disc w * (Real.cos (δ * c ^ 2 / 2 * Real.cosh p.1 * w.1) * Bh ((Real.cos p.2 + δ * w.2) / (1 - 2 * δ)))‖ ≤
        ∫ w, |disc w| * M₂ := by
      refine norm_integral_le_of_norm_le (isDisc_disc.integrable.abs.mul_const M₂) (.of_forall fun w => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      gcongr
      calc _ ≤ 1 * M₂ := mul_le_mul (Real.abs_cos_le_one _) (hM₂ _) (abs_nonneg _) zero_le_one
        _ = M₂ := one_mul _
    exact h3.trans_eq (integral_mul_const _ _)
  · have h0 := Real.arcosh_nonneg h2S
    have h4 : Real.cosh (Real.arcosh (2 * Real.cosh S)) ≤ Real.cosh p.1 := by
      rw [Real.cosh_le_cosh, abs_of_nonneg h0]; exact hp.trans (le_abs_self _)
    rw [Real.cosh_arcosh h2S] at h4
    rw [e δ h1 h2, fhS _ (by nlinarith [Real.cosh_pos p.1]), zero_mul]
  · simp_rw [fun k => e (δ k) (hδ k).1 (hδ k).2 p]
    rw [← fh1 p.1 hp.1, ← Bh1 p.2 hp.2, mul_left_comm]
    refine Tendsto.mul ?_ (tendsto_ave Bh0.continuous hM₂ hlim _ _)
    have h1 : Tendsto (fun k => (1 - 2 * δ k) * Real.cosh p.1) atTop (𝓝 ((1 - 2 * 0) * Real.cosh p.1)) :=
      (tendsto_const_nhds.sub (hlim.const_mul 2)).mul_const _
    rw [mul_zero, sub_zero, one_mul] at h1
    exact (fh0.continuous.tendsto _).comp h1

/-- Weak limits of smoothed products with a bounded factor `e`. -/
theorem tendsto_smoothed (ha : 0 < a) {S : ℝ} (hS : 0 < S) {f B : ℝ → ℝ} (hf : IsBump (Ioo a S) f) (hB : IsBump (Ioo 0 Real.pi) B)
    {e : ℝ × ℝ → ℝ} (he : Continuous e) {δ : ℕ → ℝ} (hδ : ∀ k, 0 < δ k ∧ δ k ≤ 1 / 4) (hlim : Tendsto δ atTop (𝓝 0)) {w : ℕ → H} {v : H}
    (hw : ∀ k, w k =ᵐ[mu] fun p => e p * smoothed a (δ k) c f B p) (hv : v =ᵐ[mu] fun p => e p * (f p.1 * B p.2)) (u : H) :
    Tendsto (fun k => inner ℝ u (w k)) atTop (𝓝 (inner ℝ u ((∫ w, disc w) • v))) := by
  obtain ⟨C, S', hSS, h1, h2⟩ := smoothed_facts (c := c) ha hS hf hB
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 S' ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ))).exists_bound_of_continuousOn
    he.continuousOn
  have hv0 : MemLp ((box S' Real.pi).indicator e) 2 mu := by
    refine (memLp_indicator_iff_restrict (measurableSet_box _ _).nullMeasurableSet).2 ?_
    have hfin : IsFiniteMeasure (mu.restrict (box S' Real.pi)) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (Measure.restrict_apply_le _ _).trans_lt (volume_box_lt_top _ _)⟩
    refine MemLp.of_bound he.aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem (measurableSet_box _ _)] with p hp
    exact hM p ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2.1.le, hp.2.2⟩
  have key : ∀ g : ℝ × ℝ → ℝ, (∀ p, S' ≤ p.1 → g p = 0) → ∀ p ∈ strip, e p * g p = g p * (box S' Real.pi).indicator e p := fun g hg p hp => by
    by_cases h : p ∈ box S' Real.pi
    · rw [indicator_of_mem h, mul_comm]
    · have : S' ≤ p.1 := not_lt.1 fun h' => h ⟨⟨hp.1, h'.le⟩, hp.2.1, hp.2.2.le⟩
      rw [hg p this]; ring
  refine tendsto_inner_mul (a := fun k p => smoothed a (δ k) c f B p) (b := fun p => (∫ w, disc w) * (f p.1 * B p.2)) (C := C)
    (v := hv0.toLp _) (fun k => .of_forall fun p => (h1 _ (hδ k).1 (hδ k).2 p).1) (ae_mem_strip.mono fun p hp => h2 δ hδ hlim p hp)
    (fun k => ?_) ?_ u
  · filter_upwards [hw k, hv0.coeFn_toLp, ae_mem_strip] with p e1 e2 hp
    rw [e1, e2]
    exact key _ (fun p hp => (h1 _ (hδ k).1 (hδ k).2 p).2 hp) p hp
  · filter_upwards [hv, hv0.coeFn_toLp, ae_mem_strip, Lp.coeFn_smul (∫ w, disc w) v] with p e1 e2 hp e3
    rw [e3, Pi.smul_apply, e1, e2, smul_eq_mul, mul_assoc]
    congr 1
    exact key (fun p => f p.1 * B p.2) (fun p hp => by
      rw [hf.zero fun h => absurd h.2 (not_lt.2 (hSS.trans hp)), zero_mul]) p hp

/-- Division of a function with compact support by a function that does not vanish there. -/
theorem IsBump.div {U : Set ℝ} {f g : ℝ → ℝ} (hf : IsBump U f) (hg : ContDiff ℝ ∞ g) (h0 : ∀ x ∈ U, g x ≠ 0) : IsBump U fun x => f x / g x := by
  have hs : tsupport (fun x => f x / g x) ⊆ tsupport f := by
    simp only [div_eq_mul_inv]; exact tsupport_mul_subset_left
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, HasCompactSupport.of_support_subset_isCompact hf.2.1.isCompact
    ((subset_tsupport _).trans hs), hs.trans hf.2.2⟩
  by_cases hx : x ∈ tsupport f
  · exact hf.1.contDiffAt.div hg.contDiffAt (h0 x (hf.2.2 hx))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    exact (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp only [hy, Pi.zero_apply, zero_div]

end HalfStrip.Tail
