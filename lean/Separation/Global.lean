/-
Global analytic branches from local ones: a function `N t σ` (a multiplicity) that is given near each point by finitely many analytic functions, with a bound for the logarithmic derivative, has for each
local branch a continuation to the whole line. No Hilbert space occurs here.
-/
import Mathlib

namespace Separation.Global

open Filter Topology Set

/-- The multiplicity `N` is given near `(t₀, σ₀)` by `N t₀ σ₀` analytic functions. -/
def Loc (N : ℝ → ℝ → ℕ) (t₀ σ₀ : ℝ) : Prop :=
  ∃ e : Fin (N t₀ σ₀) → ℝ → ℝ, (∀ i, AnalyticAt ℝ (e i) t₀ ∧ e i t₀ = σ₀) ∧ ∃ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ σ, |σ - σ₀| < ε → N t σ = (Finset.univ.filter fun i => e i t = σ).card

/-- `g` is a branch near `t`. -/
def Is (N : ℝ → ℝ → ℕ) (g : ℝ → ℝ) (t : ℝ) : Prop := AnalyticAt ℝ g t ∧ 0 < g t ∧ ∀ᶠ s in 𝓝 t, N s (g s) ≠ 0

/-- The assumptions: local branches, and on each interval a bound for the logarithmic derivative. -/
structure Fam (N : ℝ → ℝ → ℕ) : Prop where
  loc : ∀ t σ, 0 < σ → Loc N t σ
  bound : ∀ a b : ℝ, ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ g, Is N g t → |deriv g t| ≤ C * g t

variable {N : ℝ → ℝ → ℕ} {f g : ℝ → ℝ} {a t : ℝ}

lemma Is.congr (h : Is N f t) (e : g =ᶠ[𝓝 t] f) : Is N g t := by
  refine ⟨h.1.congr e.symm, by rw [e.self_of_nhds]; exact h.2.1, ?_⟩
  filter_upwards [e, h.2.2] with s h1 h2
  rwa [h1]

/-- A branch that takes the value `σ₀` coincides with one of the local functions. -/
lemma pick {σ₀ : ℝ} {e : Fin (N a σ₀) → ℝ → ℝ} {ε b c : ℝ} (hbc : b < c) (he : ∀ i, ∀ t ∈ Ioo b c, AnalyticAt ℝ (e i) t) (hg : ∀ t ∈ Ioo b c, AnalyticAt ℝ g t)
    (h1 : ∀ t ∈ Ioo b c, ∀ σ, |σ - σ₀| < ε → N t σ = (Finset.univ.filter fun i => e i t = σ).card) (h2 : ∀ t ∈ Ioo b c, |g t - σ₀| < ε) (h3 : ∀ t ∈ Ioo b c, N t (g t) ≠ 0) :
    ∃ i, EqOn g (e i) (Ioo b c) := by
  have h4 : ∀ t ∈ Ioo b c, ∃ i, g t = e i t := fun t ht => by
    have := h3 t ht
    rw [h1 t ht _ (h2 t ht)] at this
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 this
    exact ⟨i, by simpa using (Finset.mem_filter.1 hi).2.symm⟩
  obtain ⟨t₁, ht₁⟩ := nonempty_Ioo.2 hbc
  have h5 : ∃ i, ∃ᶠ t in 𝓝[≠] t₁, g t = e i t := by
    by_contra! hn
    have h6 : ∀ᶠ t in 𝓝[≠] t₁, ∀ i, g t ≠ e i t := eventually_all.2 hn
    obtain ⟨t, a1, a2⟩ := (h6.and (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ht₁))).exists
    obtain ⟨i, hi⟩ := h4 t a2
    exact a1 i hi
  obtain ⟨i, hi⟩ := h5
  exact ⟨i, AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hg (he i) isPreconnected_Ioo ht₁ hi⟩

/-- The local functions are branches. -/
lemma Loc.near {σ₀ : ℝ} (h0 : 0 < σ₀) {e : Fin (N a σ₀) → ℝ → ℝ} (h1 : ∀ i, AnalyticAt ℝ (e i) a ∧ e i a = σ₀) {ε : ℝ} (hε : 0 < ε)
    (h2 : ∀ᶠ t in 𝓝 a, ∀ σ, |σ - σ₀| < ε → N t σ = (Finset.univ.filter fun i => e i t = σ).card) (i : Fin (N a σ₀)) : ∀ᶠ t in 𝓝 a, Is N (e i) t := by
  have a1 := (h1 i).1.eventually_analyticAt
  have a2 : ∀ᶠ t in 𝓝 a, 0 < e i t := (h1 i).1.continuousAt.eventually_const_lt (by rw [(h1 i).2]; exact h0)
  have a3 : ∀ᶠ t in 𝓝 a, N t (e i t) ≠ 0 := by
    have := Metric.continuousAt_iff'.1 (h1 i).1.continuousAt ε hε
    filter_upwards [this, h2] with t b1 b2
    rw [Real.dist_eq, (h1 i).2] at b1
    rw [b2 _ b1]
    exact Finset.card_ne_zero.2 ⟨i, by simp⟩
  filter_upwards [a1, a2, a3.eventually_nhds] with t b1 b2 b3 using ⟨b1, b2, b3⟩

/-- `f` continues to `[a, x)`. -/
def P (N : ℝ → ℝ → ℕ) (f : ℝ → ℝ) (a x : ℝ) : Prop := ∃ g, (∀ t ∈ Ico a x, Is N g t) ∧ g =ᶠ[𝓝 a] f

/-- Continuations fit together. -/
lemma glue {T : Set ℝ} (ha : a ∈ T) (hT : ∀ t ∈ T, a ≤ t) (hO : ∀ t ∈ T, ∀ᶠ s in 𝓝 t, a ≤ s → s ∈ T) (h : ∀ t ∈ T, ∃ x > t, P N f a x) : ∃ g, (∀ t ∈ T, Is N g t) ∧ g =ᶠ[𝓝 a] f := by
  classical
  choose! x hx G hG hf using h
  let g : ℝ → ℝ := fun t => if t < a then G a t else G t t
  have agree : ∀ s ∈ T, ∀ t ∈ T, ∀ r, a ≤ r → r < x s → r < x t → G s r = G t r := fun s hs t ht r h0 h1 h2 => by
    have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := G s) (g := G t) (U := Ico a (min (x s) (x t))) (fun u hu => (hG s hs u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩).1)
      (fun u hu => (hG t ht u ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩).1) isPreconnected_Ico (z₀ := a) ⟨le_rfl, h0.trans_lt (lt_min h1 h2)⟩ ((hf s hs).trans (hf t ht).symm)
    exact this ⟨h0, lt_min h1 h2⟩
  have key : ∀ t ∈ T, g =ᶠ[𝓝 t] G t := fun t ht => by
    have h1 : ∀ᶠ s in 𝓝 t, s < x t := Iio_mem_nhds (hx t ht)
    rcases (hT t ht).eq_or_lt with rfl | hlt
    · filter_upwards [h1, hO _ ht] with s b1 b2
      by_cases hs : s < a
      · simp only [g, hs, ite_true]
      · have hs' := not_lt.1 hs
        simp only [g, hs, ite_false]
        exact agree s (b2 hs') _ ht s hs' (hx s (b2 hs')) b1
    · filter_upwards [h1, hO _ ht, Ioi_mem_nhds hlt] with s b1 b2 b3
      have hs' : a ≤ s := (mem_Ioi.1 b3).le
      simp only [g, not_lt.2 hs', ite_false]
      exact agree s (b2 hs') _ ht s hs' (hx s (b2 hs')) b1
  exact ⟨g, fun t ht => (hG t ht t ⟨hT t ht, hx t ht⟩).congr (key t ht), (key a ha).trans (hf a ha)⟩

lemma Is.near (h : Is N g t) : ∀ᶠ s in 𝓝 t, Is N g s := by
  filter_upwards [h.1.eventually_analyticAt, h.1.continuousAt.eventually_const_lt h.2.1, h.2.2.eventually_nhds] with s b1 b2 b3 using ⟨b1, b2, b3⟩

/-- **No branch ends at a finite point.** -/
lemma step (F : Fam N) {x : ℝ} (hx : a < x) (h : P N f a x) : ∃ y > x, P N f a y := by
  classical
  obtain ⟨g, hg, hf⟩ := h
  obtain ⟨C, hC⟩ := F.bound a x
  have pos : ∀ t ∈ Ico a x, 0 < g t := fun t ht => (hg t ht).2.1
  have dl : ∀ t ∈ Ico a x, HasDerivWithinAt (fun t => Real.log (g t)) (deriv g t / g t) (Ico a x) t := fun t ht =>
    ((hg t ht).1.differentiableAt.hasDerivAt.log (pos t ht).ne').hasDerivWithinAt
  have hl : LipschitzOnWith (Real.toNNReal C) (fun t => Real.log (g t)) (Ico a x) := (convex_Ico a x).lipschitzOnWith_of_nnnorm_hasDerivWithin_le dl fun t ht => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_div, abs_of_pos (pos t ht), div_le_iff₀ (pos t ht)]
    exact (hC t ⟨ht.1, ht.2.le⟩ g (hg t ht)).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (pos t ht).le)
  obtain ⟨G, hG, he⟩ := hl.extend_real
  have lim : Tendsto g (𝓝[<] x) (𝓝 (Real.exp (G x))) := by
    have h1 : Tendsto (fun t => Real.exp (G t)) (𝓝[<] x) (𝓝 (Real.exp (G x))) := ((Real.continuous_exp.comp hG.continuous).tendsto x).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hx] with t ht
    rw [← he ht, Real.exp_log (pos t ht)]
  obtain ⟨e, h1, ε, hε, h2⟩ := F.loc x _ (Real.exp_pos (G x))
  have near := fun i => Loc.near (Real.exp_pos _) h1 hε h2 i
  -- a common interval on both sides
  have both : ∀ᶠ t in 𝓝 x, (∀ i, Is N (e i) t) ∧ ∀ σ, |σ - Real.exp (G x)| < ε → N t σ = (Finset.univ.filter fun i => e i t = σ).card := (eventually_all.2 near).and h2
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 both
  have c1 := (Metric.tendsto_nhds.1 lim ε hε)
  obtain ⟨b, hb1, hb2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (inter_mem c1 (inter_mem (Ico_mem_nhdsLT hx) (Ioo_mem_nhdsLT (show x - r < x by linarith))))
  have hd : ∀ t ∈ Ioo b x, dist t x < r := fun t ht => by
    have := (hb2 ht).2.2
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [this.1, this.2]
  obtain ⟨i, hi⟩ := pick (g := g) hb1 (fun i t ht => ((hb (hd t ht)).1 i).1) (fun t ht => (hg t (hb2 ht).2.1).1) (fun t ht => (hb (hd t ht)).2) (fun t ht => by simpa [Real.dist_eq] using (hb2 ht).1)
    fun t ht => (hg t (hb2 ht).2.1).2.2.self_of_nhds
  let g' : ℝ → ℝ := fun t => if t < x then g t else e i t
  have e1 : ∀ t, t < x → g' =ᶠ[𝓝 t] g := fun t ht => by
    filter_upwards [Iio_mem_nhds ht] with s hs
    simp only [g', mem_Iio.1 hs, ite_true]
  have e2 : ∀ t, b < t → g' =ᶠ[𝓝 t] e i := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    by_cases h3 : s < x
    · simp only [g', h3, ite_true]; exact hi ⟨hs, h3⟩
    · simp only [g', h3, ite_false]
  refine ⟨x + r, by linarith, g', fun t ht => ?_, (e1 a hx).trans hf⟩
  by_cases h3 : t < x
  · exact (hg t ⟨ht.1, h3⟩).congr (e1 t h3)
  · have h4 := not_lt.1 h3
    exact ((hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2])).1 i).congr (e2 t (hb1.trans_le h4))

/-- Continuation to the right. -/
theorem ext_right (F : Fam N) (h : Is N f a) : ∃ g, (∀ t ∈ Ici a, Is N g t) ∧ g =ᶠ[𝓝 a] f := by
  have mono : ∀ {x y}, x ≤ y → P N f a y → P N f a x := fun hxy ⟨g, h1, h2⟩ => ⟨g, fun t ht => h1 t ⟨ht.1, ht.2.trans_le hxy⟩, h2⟩
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 h.near
  have start : P N f a (a + r) := ⟨f, fun t ht => h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]), EventuallyEq.rfl⟩
  have all : ∀ x, P N f a x := by
    by_contra! hn
    obtain ⟨x₀, hx₀⟩ := hn
    have bd : BddAbove {x | P N f a x} := ⟨x₀, fun x hx => by by_contra hc; exact hx₀ (mono (not_le.1 hc).le hx)⟩
    have hs : a < sSup {x | P N f a x} := (by linarith : a < a + r).trans_le (le_csSup bd start)
    have hP : P N f a (sSup {x | P N f a x}) := glue ⟨le_rfl, hs⟩ (fun t ht => ht.1) (fun t ht => by filter_upwards [Iio_mem_nhds ht.2] with s h2 h3 using ⟨h3, h2⟩) fun t ht => by
      obtain ⟨x, h2, h3⟩ := exists_lt_of_lt_csSup (s := {x | P N f a x}) ⟨a + r, start⟩ ht.2
      exact ⟨x, h3, h2⟩
    obtain ⟨y, h2, h3⟩ := step F hs hP
    exact absurd (le_csSup bd h3) (not_le.2 h2)
  exact glue self_mem_Ici (fun t ht => ht) (fun t _ => Eventually.of_forall fun s hs => hs) fun t _ => ⟨t + 1, by linarith, all _⟩

end Separation.Global
