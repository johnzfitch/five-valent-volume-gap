/-
Global analytic branches: every local branch continues to the whole line, and the global branches count the multiplicity.
-/
import Separation.Global

namespace Separation.Global

open Filter Topology Set

variable {N : ℝ → ℝ → ℕ} {f g h : ℝ → ℝ} {a t : ℝ}

lemma neg_lim (t : ℝ) : Tendsto (fun s : ℝ => -s) (𝓝 (-t)) (𝓝 t) := by
  have := (continuous_neg (G := ℝ)).tendsto (-t); rwa [neg_neg] at this

lemma an_neg (hf : AnalyticAt ℝ f t) : AnalyticAt ℝ (fun s => f (-s)) (-t) := by
  have h1 : AnalyticAt ℝ (fun s : ℝ => -s) (-t) := analyticAt_id.neg
  exact AnalyticAt.comp (g := f) (f := fun s : ℝ => -s) (by rwa [neg_neg]) h1

lemma Is.neg (hg : Is N g t) : Is (fun s => N (-s)) (fun s => g (-s)) (-t) :=
  ⟨an_neg hg.1, by dsimp only; rw [neg_neg]; exact hg.2.1, (neg_lim t).eventually hg.2.2⟩

lemma Is.neg' (hg : Is (fun s => N (-s)) g t) : Is N (fun s => g (-s)) (-t) := by
  have := hg.neg
  simpa only [neg_neg] using this

/-- The reflection of the assumptions. -/
lemma Fam.neg (F : Fam N) : Fam fun s => N (-s) := by
  constructor
  · intro t σ hσ
    obtain ⟨e, h1, ε, hε, h2⟩ := F.loc (-t) σ hσ
    refine ⟨fun i s => e i (-s), fun i => ⟨?_, (h1 i).2⟩, ε, hε, ?_⟩
    · have := an_neg (h1 i).1; rwa [neg_neg] at this
    · have := (neg_lim (-t)).eventually h2
      rwa [neg_neg] at this
  · intro a b
    obtain ⟨C, hC⟩ := F.bound (-b) (-a)
    refine ⟨C, fun t ht g hg => ?_⟩
    have h1 := hC (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ _ hg.neg'
    have h2 : deriv (fun s => g (-s)) (-t) = -deriv g t := by rw [deriv_comp_neg, neg_neg]
    rw [h2, abs_neg, neg_neg] at h1
    exact h1

/-- **Continuation to the whole line.** -/
theorem ext_all (F : Fam N) (hf : Is N f a) : ∃ g, (∀ t, Is N g t) ∧ g =ᶠ[𝓝 a] f := by
  classical
  obtain ⟨g, h1, h2⟩ := ext_right F hf
  obtain ⟨k, k1, k2⟩ := ext_right F.neg hf.neg
  have k3 : (fun s => k (-s)) =ᶠ[𝓝 a] f := by
    have : Tendsto (fun s : ℝ => -s) (𝓝 a) (𝓝 (-a)) := (continuous_neg (G := ℝ)).tendsto a
    filter_upwards [this.eventually k2] with s hs
    rw [hs, neg_neg]
  let G : ℝ → ℝ := fun t => if a ≤ t then g t else k (-t)
  have e0 : G =ᶠ[𝓝 a] f := by
    filter_upwards [h2, k3] with s b1 b2
    by_cases h : a ≤ s
    · simp only [G, h, ite_true]; exact b1
    · simp only [G, h, ite_false]; exact b2
  refine ⟨G, fun t => ?_, e0⟩
  rcases lt_trichotomy t a with h | rfl | h
  · have := (k1 (-t) (by show -a ≤ -t; linarith)).neg'
    rw [neg_neg] at this
    refine this.congr ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    simp only [G, not_le.2 (mem_Iio.1 hs), ite_false]
  · exact hf.congr e0
  · refine (h1 t h.le).congr ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp only [G, (mem_Ioi.1 hs).le, ite_true]

/-- Global branches with one common germ are equal. -/
lemma eq_of_germ (hg : ∀ t, Is N g t) (hh : ∀ t, Is N h t) (e : ∃ᶠ s in 𝓝[≠] t, g s = h s) : g = h :=
  AnalyticOnNhd.eq_of_frequently_eq (fun t _ => (hg t).1) (fun t _ => (hh t).1) e

/-- The multiplicity along a branch, off the point. -/
lemma mult_at (hg : ∀ t, Is N g t) (t : ℝ) {e : Fin (N t (g t)) → ℝ → ℝ} (h1 : ∀ i, AnalyticAt ℝ (e i) t ∧ e i t = g t) {ε : ℝ} (hε : 0 < ε)
    (h2 : ∀ᶠ s in 𝓝 t, ∀ σ, |σ - g t| < ε → N s σ = (Finset.univ.filter fun i => e i s = σ).card) :
    ∀ᶠ s in 𝓝[≠] t, N s (g s) = Nat.card {i // e i =ᶠ[𝓝 t] g} := by
  classical
  have h3 : ∀ᶠ s in 𝓝[≠] t, ∀ i, (e i s = g s ↔ e i =ᶠ[𝓝 t] g) := eventually_all.2 fun i => by
    rcases (h1 i).1.eventually_eq_or_eventually_ne (hg t).1 with h | h
    · filter_upwards [nhdsWithin_le_nhds h] with s hs using ⟨fun _ => h, fun _ => hs⟩
    · filter_upwards [h] with s hs using ⟨fun h' => (hs h').elim, fun h' => by
        have := (h.and (nhdsWithin_le_nhds h')).exists
        obtain ⟨x, a1, a2⟩ := this
        exact (a1 a2).elim⟩
  have h4 := Metric.continuousAt_iff'.1 (hg t).1.continuousAt ε hε
  filter_upwards [h3, nhdsWithin_le_nhds h2, nhdsWithin_le_nhds h4] with s b1 b2 b3
  rw [b2 _ (by rwa [Real.dist_eq] at b3), Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext i; simp [b1 i]

/-- The multiplicity of a global branch. -/
theorem exists_mult (F : Fam N) (hg : ∀ t, Is N g t) : ∃ k, ∀ t, ∀ᶠ s in 𝓝[≠] t, N s (g s) = k := by
  have loc : ∀ t, ∃ k, ∀ᶠ s in 𝓝[≠] t, N s (g s) = k := fun t => by
    obtain ⟨e, h1, ε, hε, h2⟩ := F.loc t (g t) (hg t).2.1
    exact ⟨_, mult_at hg t h1 hε h2⟩
  choose k hk using loc
  have lc : IsLocallyConstant k := by
    refine (IsLocallyConstant.iff_eventually_eq k).2 fun t => ?_
    obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hk t))
    filter_upwards [Metric.ball_mem_nhds t hr] with s hs
    by_cases hst : s = t
    · rw [hst]
    · have h2 : ∀ᶠ u in 𝓝[≠] s, N u (g u) = k t := by
        refine nhdsWithin_le_nhds ?_
        filter_upwards [Metric.isOpen_ball.mem_nhds hs, isOpen_ne.mem_nhds hst] with u a1 a2 using h1 a1 a2
      obtain ⟨u, a1, a2⟩ := ((hk s).and h2).exists
      rw [← a1, a2]
  exact ⟨k 0, fun t => by rw [← lc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t) (mem_univ 0)]; exact hk t⟩

/-- **Global branches**: there is a family of positive real analytic functions on the line such that `N t σ` of them take the value `σ` at `t`, for all `t` and all `σ > 0`. -/
theorem global (F : Fam N) : ∃ (J : Type) (e : J → ℝ → ℝ), (∀ j, AnalyticOnNhd ℝ (e j) univ ∧ (∀ t, 0 < e j t) ∧ ∀ t, Is N (e j) t) ∧
    ∀ t σ, 0 < σ → {j | e j t = σ}.Finite ∧ N t σ = {j | e j t = σ}.ncard := by
  classical
  let Br := {g : ℝ → ℝ // ∀ t, Is N g t}
  choose m hm using fun g : Br => exists_mult F g.2
  refine ⟨Σ g : Br, Fin (m g), fun j => j.1.1, fun j => ⟨fun t _ => (j.1.2 t).1, fun t => (j.1.2 t).2.1, j.1.2⟩, fun t σ hσ => ?_⟩
  obtain ⟨e, h1, ε, hε, h2⟩ := F.loc t σ hσ
  have near := fun i => (Loc.near hσ h1 hε h2 i).self_of_nhds
  choose x hx hxe using fun i => ext_all F (near i)
  let X : Fin (N t σ) → Br := fun i => ⟨x i, hx i⟩
  have xt : ∀ i, x i t = σ := fun i => (hxe i).self_of_nhds.trans (h1 i).2
  -- the fibres
  have fib : ∀ g : Br, g.1 t = σ → Nat.card {i // X i = g} = m g := fun g hgt => by
    subst hgt
    have h3 := mult_at g.2 t h1 hε h2
    obtain ⟨s, a1, a2⟩ := (h3.and (hm g t)).exists
    rw [← a2, a1]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
    constructor
    · intro h; rw [← h]; exact (hxe i).symm
    · intro h
      exact Subtype.ext (eq_of_germ (t := t) (hx i) g.2 (Filter.Eventually.frequently (nhdsWithin_le_nhds ((hxe i).trans h))))
  have tr : ∀ (g : Br) (hj : g.1 t = σ) (i : Fin (N t σ)) (hi : X i = g), (⟨⟨X i, Finite.equivFinOfCardEq (fib (X i) (xt i)) ⟨i, rfl⟩⟩, xt i⟩ : {j : Σ g : Br, Fin (m g) // j.1.1 t = σ}) =
      ⟨⟨g, Finite.equivFinOfCardEq (fib g hj) ⟨i, hi⟩⟩, hj⟩ := fun g hj i hi => by subst hi; rfl
  let E : {j : Σ g : Br, Fin (m g) // j.1.1 t = σ} ≃ Fin (N t σ) :=
    { toFun := fun j => ((Finite.equivFinOfCardEq (fib j.1.1 j.2)).symm j.1.2).1
      invFun := fun i => ⟨⟨X i, Finite.equivFinOfCardEq (fib (X i) (xt i)) ⟨i, rfl⟩⟩, xt i⟩
      left_inv := by
        intro j
        obtain ⟨⟨g, k⟩, hj⟩ := j
        have h := tr g hj ((Finite.equivFinOfCardEq (fib g hj)).symm k).1 ((Finite.equivFinOfCardEq (fib g hj)).symm k).2
        rw [Subtype.coe_eta, Equiv.apply_symm_apply] at h
        exact h
      right_inv := fun i => by simp }
  have fin : Finite {j : Σ g : Br, Fin (m g) // j.1.1 t = σ} := Finite.of_equiv _ E.symm
  exact ⟨fin, by rw [← Nat.card_coe_set_eq]; exact ((Nat.card_congr E).trans (Nat.card_fin _)).symm⟩

end Separation.Global
