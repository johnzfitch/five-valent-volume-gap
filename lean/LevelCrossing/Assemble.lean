/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`): the theorem from its two halves. The first half is a pair of exact branches of levels that
cross, the second half says that at most two levels lie below `0.479`. The multiplicity at the crossing follows by continuity.
-/
import LevelCrossing.Copy
import PhaseRule.RuleExact
import FixedDifferences.Main

namespace LevelCrossing.Assemble

open HalfStrip Set Filter Topology Copy

/-- The levels in the pairing `m = 1`, `n = 1/2`, `λ = 3`, in which the upper corner is an ordinary point. -/
theorem lev_eq (i : ℕ) (L : ℝ) : lev i L = sigma (1 : ℕ) ((1 : ℕ) / 2) (3 : ℤ) (Even 1) (Real.exp (-L / 2)) i := by
  have h := FixedDifferences.pairing_independent (m := 0) (dn := 3) (lam := -1) (m' := 1) (dn' := 1) (lam' := 3) (by norm_num)
    ![4, 4, 3, 6] ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩ (by simp [HasPattern]) (by simp [HasPattern])
    (Real.exp_pos (-L / 2)) i
  rw [← h, lev]
  have e : (Even 3) = False := by simp; decide
  rw [e]
  norm_num

/-- The levels are continuous functions of the length. -/
theorem lev_continuous (i : ℕ) : Continuous (lev i) := by
  have h := FixedDifferences.sigma_continuous (m := 1) (dn := 1) (lam := 3) (by norm_num) i
  have h1 : lev i = (fun c => sigma (1 : ℕ) ((1 : ℕ) / 2) (3 : ℤ) (Even 1) c i) ∘ fun L => Real.exp (-L / 2) := funext fun L => lev_eq i L
  rw [h1]
  exact h.comp_continuous (by fun_prop) fun L => Real.exp_pos _

theorem lev_mono (L : ℝ) : Monotone fun i => lev i L := by
  have h := (sigma_isSingularList (m := 1) (dn := 1) (lam := 3) (by norm_num) (Real.exp_pos (-L / 2))).1
  intro i j hij
  simpa only [lev_eq] using h hij

/-- A singular value of the operator in the second pairing is one of the levels. -/
theorem exists_lev {L s : ℝ} (hs : 0 < s)
    (h : PhaseRule.IsSingular (stripGraph (1 : ℕ) ((1 : ℕ) / 2) (3 : ℤ) (Real.exp (-L / 2)) (Even 1)) s) : ∃ i, lev i L = s := by
  obtain ⟨i, hi⟩ := PhaseRule.Rule.mem_of_isSingular (sigma_isSingularList (m := 1) (dn := 1) (lam := 3) (by norm_num) (Real.exp_pos (-L / 2))) hs h
  exact ⟨i, (lev_eq i L).trans hi⟩

/-- Two different levels below the third one are the two lowest. -/
theorem two_lowest {l : ℕ → ℝ} (hl : Monotone l) {a b : ℝ} (hab : a < b) (hb : b < l 2) (ha : ∃ i, l i = a) (hb' : ∃ i, l i = b) :
    l 0 = a ∧ l 1 = b := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hb'
  have hj : j < 2 := by by_contra h; exact absurd (hl (not_lt.1 h)) (not_le.2 hb)
  have hij : i < j := by by_contra h; exact absurd (hl (not_lt.1 h)) (not_le.2 hab)
  obtain rfl : j = 1 := by omega
  obtain rfl : i = 0 := by omega
  exact ⟨rfl, rfl⟩

/-- **The assembly**: two branches of levels that cross with different slopes below the third level. -/
theorem crossing_of_halves {L : ℝ} {f g : ℝ → ℝ} {f' g' : ℝ} (hf : HasDerivAt f f' L) (hg : HasDerivAt g g' L) (hfg : f L = g L)
    (hs : f' < g') (h3 : f L < lev 2 L) (hfl : ∀ᶠ x in 𝓝 L, ∃ i, lev i x = f x) (hgl : ∀ᶠ x in 𝓝 L, ∃ i, lev i x = g x) :
    lev 0 L = f L ∧ lev 1 L = f L ∧ (∀ᶠ x in 𝓝[<] L, lev 0 x = g x ∧ lev 1 x = f x ∧ g x < f x) ∧
      ∀ᶠ x in 𝓝[>] L, lev 0 x = f x ∧ lev 1 x = g x ∧ f x < g x := by
  have hd : HasDerivAt (fun x => g x - f x) (g' - f') L := hg.fun_sub hf
  have hsl := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds (sub_pos.2 hs))
  have hev : ∀ᶠ x in 𝓝 L, f x < lev 2 x ∧ g x < lev 2 x :=
    (hf.continuousAt.eventually_lt (lev_continuous 2).continuousAt h3).and
      (hg.continuousAt.eventually_lt (lev_continuous 2).continuousAt (hfg ▸ h3))
  have hr : ∀ᶠ x in 𝓝[>] L, lev 0 x = f x ∧ lev 1 x = g x ∧ f x < g x := by
    filter_upwards [hsl.filter_mono (nhdsWithin_mono _ fun x (hx : L < x) => ne_of_gt hx), hev.filter_mono nhdsWithin_le_nhds,
      hfl.filter_mono nhdsWithin_le_nhds, hgl.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2 h4 h5 (h6 : L < x)
    have h7 : f x < g x := by
      rw [slope_def_field, hfg, sub_self, sub_zero] at h1
      have := (div_pos_iff_of_pos_right (sub_pos.2 h6)).1 h1
      linarith
    obtain ⟨h8, h9⟩ := two_lowest (lev_mono x) h7 h2.2 h4 h5
    exact ⟨h8, h9, h7⟩
  have hl : ∀ᶠ x in 𝓝[<] L, lev 0 x = g x ∧ lev 1 x = f x ∧ g x < f x := by
    filter_upwards [hsl.filter_mono (nhdsWithin_mono _ fun x (hx : x < L) => ne_of_lt hx), hev.filter_mono nhdsWithin_le_nhds,
      hfl.filter_mono nhdsWithin_le_nhds, hgl.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2 h4 h5 (h6 : x < L)
    have h7 : g x < f x := by
      rw [slope_def_field, hfg, sub_self, sub_zero] at h1
      have := (div_pos_iff.1 h1).resolve_left fun h => absurd h.2 (by linarith)
      linarith [this.1]
    obtain ⟨h8, h9⟩ := two_lowest (lev_mono x) h7 h2.1 h5 h4
    exact ⟨h8, h9, h7⟩
  have key : ∀ (i : ℕ) (u : ℝ → ℝ), ContinuousAt u L → (∀ᶠ x in 𝓝[>] L, lev i x = u x) → lev i L = u L := fun i u hu h =>
    tendsto_nhds_unique (((lev_continuous i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
      (hu.tendsto.mono_left nhdsWithin_le_nhds)
  exact ⟨key 0 f hf.continuousAt (hr.mono fun _ h => h.1), (key 1 g hg.continuousAt (hr.mono fun _ h => h.2.1)).trans hfg.symm, hl, hr⟩

end LevelCrossing.Assemble
