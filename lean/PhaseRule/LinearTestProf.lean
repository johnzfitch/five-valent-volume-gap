/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: a pair of functions on the strip with
`2 F_{st} + V F = σ G`, `2 G_{st} + V G = σ F`, the boundary values and the size that the products of two solutions have. First consequences:
continuity, square integrability, integrability of `V F`.
-/
import PhaseRule.EquationDefs
import HalfStrip.RegularGraph
import HalfStrip.RegularFlip
import HalfStrip.CornerCut
import HalfStrip.CornerSpace

namespace PhaseRule.LinearTest

open MeasureTheory Filter Topology Set HalfStrip HalfStrip.Corner

/-- The closed strip without the two corners. -/
def Dm : Set (ℝ × ℝ) := {p | p ∈ closedStrip ∧ p ≠ (0, 0) ∧ p ≠ (0, Real.pi)}

/-- The data of the pair `(F, G)` with the derivatives in `s`. -/
structure Prof (V : ℝ × ℝ → ℝ) (σ : ℝ) (closed : Prop) (F G Fs Gs : ℝ × ℝ → ℝ) : Prop where
  dF : ∀ p ∈ Dm, HasDerivAt (fun s => F (s, p.2)) (Fs p) p.1
  dG : ∀ p ∈ Dm, HasDerivAt (fun s => G (s, p.2)) (Gs p) p.1
  dFt : ∀ p ∈ Dm, HasDerivAt (fun t => Fs (p.1, t)) ((σ * G p - V p * F p) / 2) p.2
  dGt : ∀ p ∈ Dm, HasDerivAt (fun t => Gs (p.1, t)) ((σ * F p - V p * G p) / 2) p.2
  cF : ContinuousOn F Dm
  cG : ContinuousOn G Dm
  cFs : ContinuousOn Fs Dm
  cGs : ContinuousOn Gs Dm
  left : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0
  low : ∀ s, 0 ≤ s → F (s, 0) = 0
  high : closed → ∀ s, 0 ≤ s → F (s, Real.pi) = 0
  free : ¬closed → ∀ s, 0 < s → G (s, Real.pi) = 0
  corner : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧ ∀ p ∈ Dm,
    (dist p (0, 0) ≤ r → |F p| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ) ∧ |G p| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ)) ∧
    (dist p (0, Real.pi) ≤ r → |F p| ≤ C * dist p (0, Real.pi) ^ (1 / 2 : ℝ) ∧ |G p| ≤ C * dist p (0, Real.pi) ^ (1 / 2 : ℝ))
  tail : ∃ C X : ℝ, ∀ p ∈ closedStrip, X ≤ p.1 → |F p| ≤ C * Real.exp (-p.1) ∧ |G p| ≤ C * Real.exp (-p.1)

variable {V F G Fs Gs : ℝ × ℝ → ℝ} {σ : ℝ} {closed : Prop}

theorem zero_mem : ((0, 0) : ℝ × ℝ) ∈ closedStrip := ⟨mem_Ici.2 le_rfl, le_rfl, Real.pi_pos.le⟩
theorem pi_mem : ((0, Real.pi) : ℝ × ℝ) ∈ closedStrip := ⟨mem_Ici.2 le_rfl, Real.pi_pos.le, le_rfl⟩

theorem mem_Dm_of_pos {s t : ℝ} (hs : 0 < s) (ht : t ∈ Icc 0 Real.pi) : (s, t) ∈ Dm :=
  ⟨⟨hs.le, ht⟩, fun h => hs.ne' (congrArg Prod.fst h), fun h => hs.ne' (congrArg Prod.fst h)⟩

theorem strip_sub : strip ⊆ Dm := fun _ hp => mem_Dm_of_pos hp.1 ⟨hp.2.1.le, hp.2.2.le⟩

theorem box_sub (S : ℝ) : box S Real.pi ⊆ Dm := fun _ hp => mem_Dm_of_pos hp.1.1 ⟨hp.2.1.le, hp.2.2⟩

theorem mem_Dm_of_Ioo {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Ioo 0 Real.pi) : (s, t) ∈ Dm :=
  ⟨⟨hs, ht.1.le, ht.2.le⟩, fun h => ht.1.ne' (congrArg Prod.snd h), fun h => ht.2.ne (congrArg Prod.snd h)⟩

/-- A function on the strip without corners is continuous on the closed strip as soon as it tends to its values at the corners. -/
theorem contOn_closed {A : ℝ × ℝ → ℝ} (hA : ContinuousOn A Dm) (h0 : ContinuousWithinAt A closedStrip (0, 0))
    (h1 : ContinuousWithinAt A closedStrip (0, Real.pi)) : ContinuousOn A closedStrip := fun p hp => by
  by_cases e0 : p = (0, 0)
  · rw [e0]; exact h0
  by_cases e1 : p = (0, Real.pi)
  · rw [e1]; exact h1
  refine (hA p ⟨hp, e0, e1⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds e0), mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds e1)]
    with q a b c using ⟨a, b, c⟩

/-- A product with a function that vanishes near the corners. -/
theorem contOn_mul {A B : ℝ × ℝ → ℝ} (hA : ContinuousOn A closedStrip) (hB : ContinuousOn B Dm) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ p ∈ closedStrip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → A p = 0) : ContinuousOn (fun p => A p * B p) closedStrip := by
  have key : ∀ q ∈ closedStrip, (∀ p ∈ closedStrip, dist p q < r → A p = 0) → ContinuousWithinAt (fun p => A p * B p) closedStrip q := fun q hq h => by
    have h2 : (fun p => A p * B p) =ᶠ[𝓝[closedStrip] q] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q hr)] with p h3 h4
      rw [h p h3 h4, zero_mul]
    exact continuousWithinAt_const.congr_of_eventuallyEq h2 (by rw [h q hq (by rwa [dist_self]), zero_mul])
  exact contOn_closed ((hA.mono fun p hp => hp.1).mul hB) (key _ zero_mem fun p h1 h2 => h0 p h1 (Or.inl h2))
    (key _ pi_mem fun p h1 h2 => h0 p h1 (Or.inr h2))

namespace Prof

variable (P : Prof V σ closed F G Fs Gs)
include P

theorem contF : ContinuousOn F closedStrip := by
  obtain ⟨C, r, hC, hr, -, h⟩ := P.corner
  have key : ∀ q ∈ closedStrip, F q = 0 → (∀ p ∈ closedStrip, dist p q ≤ r → |F p| ≤ C * dist p q ^ (1 / 2 : ℝ)) →
      ContinuousWithinAt F closedStrip q := fun q _ h0 h1 => by
    have h2 : Tendsto (fun p => C * dist p q ^ (1 / 2 : ℝ)) (𝓝[closedStrip] q) (𝓝 0) := by
      have h3 : ContinuousAt (fun p => C * dist p q ^ (1 / 2 : ℝ)) q :=
        continuousAt_const.mul ((continuous_id.dist continuous_const).continuousAt.rpow_const (Or.inr (by norm_num)))
      have h4 := h3.tendsto
      rw [dist_self, Real.zero_rpow (by norm_num), mul_zero] at h4
      exact h4.mono_left nhdsWithin_le_nhds
    unfold ContinuousWithinAt
    rw [h0]
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds q hr)] with p h3 h4 using h1 p h3 h4
  have hpi := Real.pi_pos.le
  have e0 : F (0, 0) = 0 := P.low 0 le_rfl
  have e1 : F (0, Real.pi) = 0 := P.left _ ⟨hpi, le_rfl⟩
  refine contOn_closed P.cF (key _ zero_mem e0 fun p hp hd => ?_) (key _ pi_mem e1 fun p hp hd => ?_)
  all_goals
    by_cases h1 : p = (0, 0)
    · rw [h1, e0, abs_zero]; positivity
    by_cases h2 : p = (0, Real.pi)
    · rw [h2, e1, abs_zero]; positivity
  · exact ((h p ⟨hp, h1, h2⟩).1 hd).1
  · exact ((h p ⟨hp, h1, h2⟩).2 hd).1

/-- Both functions are bounded by a multiple of `e^(-s)`. -/
theorem bound : ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |F p| ≤ C * Real.exp (-p.1) ∧ |G p| ≤ C * Real.exp (-p.1) := by
  obtain ⟨C, r, hC, hr, hr1, h⟩ := P.corner
  obtain ⟨C', X, h'⟩ := P.tail
  have hK : IsCompact ((Icc 0 X ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ∩ {p | r ≤ dist p (0, 0) ∧ r ≤ dist p (0, Real.pi)}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le (f := fun _ => r) (g := fun p : ℝ × ℝ => dist p (0, 0)) (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun _ => r) (g := fun p : ℝ × ℝ => dist p (0, Real.pi)) (by fun_prop) (by fun_prop)))
  have hKs : ((Icc 0 X ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ∩ {p | r ≤ dist p (0, 0) ∧ r ≤ dist p (0, Real.pi)}) ⊆ Dm := fun p hp =>
    ⟨⟨hp.1.1.1, hp.1.2⟩, fun h => by have := hp.2.1; rw [h, dist_self] at this; linarith, fun h => by
      have := hp.2.2; rw [h, dist_self] at this; linarith⟩
  obtain ⟨M₁, hM1⟩ := hK.exists_bound_of_continuousOn (P.cF.mono hKs)
  obtain ⟨M₂, hM2⟩ := hK.exists_bound_of_continuousOn (P.cG.mono hKs)
  refine ⟨|C'| + (C + |M₁| + |M₂|) * Real.exp |X|, by positivity, fun p hp => ?_⟩
  have e1 := Real.exp_pos (-p.1)
  by_cases hX : X ≤ p.1
  · obtain ⟨a, b⟩ := h' p hp.1 hX
    have h3 : C' * Real.exp (-p.1) ≤ (|C'| + (C + |M₁| + |M₂|) * Real.exp |X|) * Real.exp (-p.1) := by
      refine mul_le_mul_of_nonneg_right ((le_abs_self C').trans (le_add_of_nonneg_right (by positivity))) e1.le
    exact ⟨a.trans h3, b.trans h3⟩
  · have hX := le_of_not_ge hX
    have h3 : ∀ y : ℝ, y ≤ C + |M₁| + |M₂| → y ≤ (|C'| + (C + |M₁| + |M₂|) * Real.exp |X|) * Real.exp (-p.1) := fun y hy => by
      have h4 : 1 ≤ Real.exp |X| * Real.exp (-p.1) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [le_abs_self X])
      calc y ≤ (C + |M₁| + |M₂|) * 1 := by linarith
        _ ≤ (C + |M₁| + |M₂|) * (Real.exp |X| * Real.exp (-p.1)) := by gcongr
        _ ≤ |C'| * Real.exp (-p.1) + (C + |M₁| + |M₂|) * (Real.exp |X| * Real.exp (-p.1)) := le_add_of_nonneg_left (by positivity)
        _ = _ := by ring
    have h5 : ∀ {d : ℝ}, 0 ≤ d → d ≤ r → C * d ^ (1 / 2 : ℝ) ≤ C + |M₁| + |M₂| := fun {d} h0 hd => by
      have := Real.rpow_le_one h0 (hd.trans hr1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith [abs_nonneg M₁, abs_nonneg M₂]
    by_cases c1 : dist p (0, 0) ≤ r
    · obtain ⟨a, b⟩ := (h p hp).1 c1
      exact ⟨h3 _ (a.trans (h5 dist_nonneg c1)), h3 _ (b.trans (h5 dist_nonneg c1))⟩
    by_cases c2 : dist p (0, Real.pi) ≤ r
    · obtain ⟨a, b⟩ := (h p hp).2 c2
      exact ⟨h3 _ (a.trans (h5 dist_nonneg c2)), h3 _ (b.trans (h5 dist_nonneg c2))⟩
    have hpK : p ∈ ((Icc 0 X ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ∩ {p | r ≤ dist p (0, 0) ∧ r ≤ dist p (0, Real.pi)}) :=
      ⟨⟨⟨hp.1.1, hX⟩, hp.1.2⟩, (lt_of_not_ge c1).le, (lt_of_not_ge c2).le⟩
    exact ⟨h3 _ ((hM1 p hpK).trans (by linarith [le_abs_self M₁, abs_nonneg M₂])), h3 _ ((hM2 p hpK).trans (by linarith [le_abs_self M₂, abs_nonneg M₁]))⟩

theorem memLp : MemLp F 2 (volume.restrict strip) ∧ MemLp G 2 (volume.restrict strip) := by
  obtain ⟨C, hC, h⟩ := P.bound
  have hs : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  have h1 : MemLp (fun p : ℝ × ℝ => C * Real.exp (-p.1)) 2 (volume.restrict strip) := by
    refine MemLp.const_mul ?_ C
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have h2 : Integrable (fun s : ℝ => Real.exp (-2 * s)) (volume.restrict (Ioi 0)) := integrableOn_exp_mul_Ioi (by norm_num) 0
    have h3 := h2.mul_prod (ν := volume.restrict (Ioo 0 Real.pi)) (g := fun _ : ℝ => (1 : ℝ)) (integrable_const _)
    rw [Measure.prod_restrict] at h3
    refine h3.congr (Eventually.of_forall fun p => ?_)
    simp only [mul_one]
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨h1.mono ((P.cF.mono strip_sub).aestronglyMeasurable hs) ?_, h1.mono ((P.cG.mono strip_sub).aestronglyMeasurable hs) ?_⟩
  all_goals
    filter_upwards [ae_restrict_mem hs] with p hp
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  · exact (h p (strip_sub hp)).1
  · exact (h p (strip_sub hp)).2

end Prof

end PhaseRule.LinearTest
