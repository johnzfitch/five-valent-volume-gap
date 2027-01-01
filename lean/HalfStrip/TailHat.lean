/-
Functions of `s` and `t` as functions of `X = cosh s` and `Y = cos t`, and the smoothed products as test functions.
-/
import HalfStrip.TailRot
import HalfStrip.TailCut
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff

/-- A smooth function that vanishes for `s ≤ a`, `a > 0`, as a function of `cosh s`. -/
theorem exists_hat {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ s ≤ a, f s = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ s, 0 < s → g (Real.cosh s) = f s) ∧ (∀ s, 0 < s → deriv f s = deriv g (Real.cosh s) * Real.sinh s) ∧
      ∀ x < Real.cosh a, g x = 0 ∧ deriv g x = 0 := by
  classical
  let g : ℝ → ℝ := fun x => if 1 < x then f (Real.arcosh x) else 0
  have hca : 1 < Real.cosh a := Real.one_lt_cosh.2 ha.ne'
  have g1 : ∀ s, 0 < s → g (Real.cosh s) = f s := fun s hs => by
    simp only [g]; rw [ite_eq_left (Real.one_lt_cosh.2 hs.ne'), Real.arcosh_cosh hs.le]
  have g2 : ∀ x < Real.cosh a, g x = 0 := fun x hx => by
    simp only [g]
    split_ifs with h
    · refine h0 _ ?_
      rw [← Real.arcosh_cosh ha.le]
      exact (Real.arcosh_le_arcosh (by linarith) (by linarith)).2 hx.le
    · rfl
  have g3 : ∀ x < Real.cosh a, g =ᶠ[𝓝 x] fun _ => 0 := fun x hx => (eventually_lt_nhds hx).mono g2
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun x => by
    rcases lt_or_ge x (Real.cosh a) with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (g3 x h)
    · have hx : 1 < x := hca.trans_le h
      refine (hf.contDiffAt.comp x (Real.contDiffAt_arcosh hx)).congr_of_eventuallyEq ?_
      exact (eventually_gt_nhds hx).mono fun y hy => ite_eq_left hy
  refine ⟨g, hg, g1, fun s hs => ?_, fun x hx => ⟨g2 x hx, by rw [(g3 x hx).deriv_eq]; simp⟩⟩
  have h1 := (hg.differentiable (by simp) (Real.cosh s)).hasDerivAt.comp s (Real.hasDerivAt_cosh s)
  have h2 : f =ᶠ[𝓝 s] g ∘ Real.cosh := (eventually_gt_nhds hs).mono fun y hy => (g1 y hy).symm
  rw [h2.deriv_eq]; exact h1.deriv

/-- A smooth function with compact support in `(0, π)`, as a function of `cos t`. -/
theorem exists_hat_cos {f : ℝ → ℝ} (hf : IsBump (Ioo 0 Real.pi) f) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t ∈ Ioo 0 Real.pi, g (Real.cos t) = f t) ∧
      (∀ t ∈ Ioo 0 Real.pi, deriv f t = -(deriv g (Real.cos t) * Real.sin t)) ∧ ∀ y, 1 ≤ |y| → g y = 0 ∧ deriv g y = 0 := by
  have hpi := Real.pi_pos
  let g : ℝ → ℝ := fun y => f (Real.arccos y)
  have g1 : ∀ t ∈ Ioo 0 Real.pi, g (Real.cos t) = f t := fun t ht => by simp only [g]; rw [Real.arccos_cos ht.1.le ht.2.le]
  have g3 : ∀ y, 1 ≤ |y| → g =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    have h : Real.arccos y ∉ tsupport f := fun h => by
      have h' := hf.2.2 h
      rcases le_abs.1 hy with h1 | h1
      · rw [Real.arccos_eq_zero.2 h1] at h'; exact lt_irrefl _ h'.1
      · rw [Real.arccos_eq_pi.2 (by linarith)] at h'; exact lt_irrefl _ h'.2
    exact Real.continuous_arccos.continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.1 h)
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun y => by
    rcases le_or_gt 1 |y| with h | h
    · exact contDiffAt_const.congr_of_eventuallyEq (g3 y h)
    · have := abs_lt.1 h
      exact hf.1.contDiffAt.comp y (Real.contDiffAt_arccos (by linarith) (by linarith))
  refine ⟨g, hg, g1, fun t ht => ?_, fun y hy => ⟨(g3 y hy).self_of_nhds, by rw [(g3 y hy).deriv_eq]; simp⟩⟩
  have h1 := (hg.differentiable (by simp) (Real.cos t)).hasDerivAt.comp t (Real.hasDerivAt_cos t)
  have h2 : f =ᶠ[𝓝 t] g ∘ Real.cos := (isOpen_Ioo.eventually_mem ht).mono fun y hy => (g1 y hy).symm
  rw [h2.deriv_eq, h1.deriv]; ring

/-- The primitive of a function with integral zero has compact support. -/
theorem prim_bump {f : ℝ → ℝ} (hf : IsBump (Ioo 0 Real.pi) f) (h0 : ∫ t in Ioo 0 Real.pi, f t = 0) : IsBump (Ioo 0 Real.pi) (prim f) := by
  have hpi := Real.pi_pos
  -- the support lies in `[x, π - x]`
  obtain ⟨x, hx0, hx1, hx⟩ : ∃ x > 0, x ≤ Real.pi / 2 ∧ ∀ t, t ∉ Icc x (Real.pi - x) → f t = 0 := by
    have h1 : ∀ᶠ t in 𝓝 0, f t = 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => lt_irrefl _ (hf.2.2 h).1
    have h2 : ∀ᶠ t in 𝓝 Real.pi, f t = 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => lt_irrefl _ (hf.2.2 h).2
    obtain ⟨e1, h1p, h1⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨e2, h2p, h2⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨min (min e1 e2) (Real.pi / 2), by positivity, min_le_right _ _, fun t ht => ?_⟩
    by_cases h3 : t ∈ Ioo 0 Real.pi
    · have h4 : min (min e1 e2) (Real.pi / 2) ≤ e1 := (min_le_left _ _).trans (min_le_left _ _)
      have h5 : min (min e1 e2) (Real.pi / 2) ≤ e2 := (min_le_left _ _).trans (min_le_right _ _)
      rcases lt_or_ge t (min (min e1 e2) (Real.pi / 2)) with h6 | h6
      · refine h1 ?_
        rw [Real.dist_eq, sub_zero, abs_of_pos h3.1]; linarith
      · refine h2 ?_
        have : Real.pi - min (min e1 e2) (Real.pi / 2) < t := not_le.1 fun h7 => ht ⟨h6, h7⟩
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith [h3.2])]; linarith
    · exact hf.zero h3
  have h1 : ∀ t, t ∉ Icc x (Real.pi - x) → prim f t = 0 := fun t ht => by
    rcases lt_or_ge t x with h | h
    · refine (intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => hx y fun h' => ?_).trans (by simp)
      exact absurd h'.1 (not_le.2 (lt_of_le_of_lt hy.2 (max_lt hx0 h)))
    · have h2 : Real.pi - x < t := not_le.1 fun h' => ht ⟨h, h'⟩
      have h3 : prim f Real.pi = 0 := by rw [prim_eq hpi.le, integral_Ioc_eq_integral_Ioo, h0]
      have h4 : prim f t - prim f Real.pi = ∫ y in Real.pi..t, f y :=
        intervalIntegral.integral_interval_sub_left (hf.1.continuous.intervalIntegrable _ _) (hf.1.continuous.intervalIntegrable _ _)
      rw [h3, sub_zero] at h4
      rw [h4]
      refine (intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => hx y fun h' => ?_).trans (by simp)
      exact absurd h'.2 (not_le.2 (lt_of_lt_of_le (lt_min (by linarith) h2) hy.1))
  have h2 : tsupport (prim f) ⊆ Icc x (Real.pi - x) := closure_minimal (fun t ht => by_contra fun h => ht (h1 t h)) isClosed_Icc
  exact ⟨contDiff_prim hf.1, HasCompactSupport.intro isCompact_Icc h1, h2.trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- The test functions that vanish at both walls and for `s ≤ a`. -/
def IsFar (a : ℝ) (F : ℝ × ℝ → ℝ) : Prop := IsCore True F ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ a → F p = 0

theorem isFar_ave {a S δ : ℝ} (ha : 0 < a) (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) (μ : ℝ) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf0 : ∀ x < Real.cosh a, f x = 0) (hfS : ∀ x, Real.cosh S ≤ x → f x = 0) (hg0 : ∀ y, 1 ≤ |y| → g y = 0) :
    IsFar a fun p => f ((1 - 2 * δ) * Real.cosh p.1) * ave disc δ g (μ * Real.cosh p.1) (Real.cos p.2) := by
  have hr : 0 < 1 - 2 * δ := by linarith
  have k1 : ∀ s, 0 ≤ s → s ≤ a → f ((1 - 2 * δ) * Real.cosh s) = 0 := fun s hs h => by
    have h3 : Real.cosh s ≤ Real.cosh a := by rw [Real.cosh_le_cosh, abs_of_nonneg hs, abs_of_pos ha]; exact h
    have := Real.cosh_pos s
    exact hf0 _ (by nlinarith)
  have k2 : ∀ κ Y : ℝ, 1 ≤ |Y| → ave disc δ g κ Y = 0 := fun κ Y hY => by
    refine integral_eq_zero_of_ae (.of_forall fun w => ?_)
    by_cases hw : w ∈ sq
    · have h3 : 1 ≤ |(Y + δ * w.2) / (1 - 2 * δ)| := by
        rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]
        have h4 : |w.2| ≤ 1 := abs_le.2 hw.2
        have h5 : |Y| ≤ |Y + δ * w.2| + |δ * w.2| := by
          have := abs_sub (Y + δ * w.2) (δ * w.2); rwa [add_sub_cancel_right] at this
        rw [abs_mul, abs_of_pos h1] at h5
        nlinarith
      simp only; rw [hg0 _ h3]; simp
    · simp only; rw [isDisc_disc.off hw]; simp
  refine ⟨⟨?_, ?_, ⟨a, ha, fun p hp h => ?_⟩, fun t _ => ?_, fun s _ => ?_, fun _ s _ => ?_⟩, fun p hp h => ?_⟩
  · have c0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cosh p.1 := Real.contDiff_cosh.comp contDiff_fst
    have c0' : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.cos p.2 := Real.contDiff_cos.comp contDiff_snd
    have c1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - 2 * δ) * Real.cosh p.1 := contDiff_const.mul c0
    have c2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (μ * Real.cosh p.1, Real.cos p.2) := (contDiff_const.mul c0).prodMk c0'
    have c3 := ContDiff.comp (g := fun x : ℝ × ℝ => ave disc δ g x.1 x.2) (contDiff_ave hg δ) c2
    have c4 := ContDiff.mul (ContDiff.comp (g := f) hf c1) c3
    exact c4
  · have h3 : 1 ≤ 2 * Real.cosh S := by linarith [Real.one_le_cosh S]
    refine ⟨Real.arcosh (2 * Real.cosh S), fun p _ hp => ?_⟩
    have h0 := Real.arcosh_nonneg h3
    have h4 : Real.cosh (Real.arcosh (2 * Real.cosh S)) ≤ Real.cosh p.1 := by
      rw [Real.cosh_le_cosh, abs_of_nonneg h0]; exact hp.trans (le_abs_self _)
    rw [Real.cosh_arcosh h3] at h4
    simp only
    rw [hfS _ (by nlinarith [Real.cosh_pos p.1]), zero_mul]
  · have h4 : ∀ q : ℝ, dist p (0, q) < a → p.1 ≤ a := fun q hq => by
      have : |p.1 - 0| ≤ dist p (0, q) := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have := (abs_lt.1 (this.trans_lt hq)).2
      linarith
    simp only; rw [k1 _ hp.1 (h.elim (h4 _) (h4 _)), zero_mul]
  · simp only; rw [k1 0 le_rfl ha.le, zero_mul]
  · simp only; rw [k2 _ _ (by simp), mul_zero]
  · simp only; rw [k2 _ _ (by simp), mul_zero]
  · simp only; rw [k1 _ hp h, zero_mul]

end HalfStrip.Tail
