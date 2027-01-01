/-
The assembly of the global branches: from the family of multiplicities (`Global.Fam`) and the bound of `L σ(L)` on each branch to the statement with the records of the phase rule.
-/
import Separation.GlobalMain
import Separation.ListDim
import PhaseRule.Main

namespace Separation.Assemble

open HalfStrip PhaseRule FreeEnd Filter Topology Set Separation.Copy Module

/-- The multiplicity of the singular value `σ` at the length `L`. -/
noncomputable def mult (m dn : ℕ) (lam : ℤ) (L σ : ℝ) : ℕ := finrank ℝ (singularSpace (stripGraph m (dn / 2) lam (Real.exp (-L / 2)) (Even dn)) σ)

/-- The level number `i` at the length `L`. -/
noncomputable def lev (m dn : ℕ) (lam : ℤ) (i : ℕ) (L : ℝ) : ℝ := sigma m (dn / 2) lam (Even dn) (Real.exp (-L / 2)) i

/-- A continuous selection of levels follows a simple level. -/
lemma persist {s : ℕ → ℝ → ℝ} (cs : ∀ i, Continuous (s i)) (ms : ∀ L, Monotone fun i => s i L) {e : ℝ → ℝ} (ce : Continuous e) (he : ∀ L, ∃ i, e L = s i L) {i : ℕ} {L₁ : ℝ}
    (hs : ∀ L ≥ L₁, ∀ k ≤ i, s k L < s (k + 1) L) (h1 : e L₁ = s i L₁) : ∀ L ≥ L₁, e L = s i L := by
  intro L hL
  have key : Icc L₁ L ⊆ {x | e x = s i x} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ((isClosed_eq ce (cs i)).inter isClosed_Icc) h1 fun x hx => nhdsWithin_le_nhds ?_
    have hx1 : e x = s i x := hx.1
    have a1 : ∀ᶠ y in 𝓝 x, e y < s (i + 1) y := ce.continuousAt.eventually_lt (cs _).continuousAt (by rw [hx1]; exact hs x hx.2.1 i le_rfl)
    have a2 : ∀ᶠ y in 𝓝 x, ∀ k < i, s k y < e y := (finite_Iio i).eventually_all.2 fun k hk => (cs k).continuousAt.eventually_lt ce.continuousAt (by
      rw [hx1]; exact (hs x hx.2.1 k (le_of_lt hk)).trans_le (ms x hk))
    filter_upwards [a1, a2] with y b1 b2
    obtain ⟨k, hk⟩ := he y
    rcases lt_trichotomy k i with h | rfl | h
    · exact absurd hk (b2 k h).ne'
    · exact hk
    · exact absurd hk (b1.trans_le (ms y h)).ne
  exact key ⟨hL, le_rfl⟩

variable {m dn : ℕ} {lam : ℤ}

lemma exp_lim : Tendsto (fun L : ℝ => Real.exp (-L / 2)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot).atBot_div_const two_pos), Eventually.of_forall fun _ => Real.exp_pos _⟩

lemma len_exp (L : ℝ) : len (Real.exp (-L / 2)) = L := by
  unfold len
  rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg, Real.log_exp]; push_cast; ring

/-- **The assembly.** -/
theorem branches (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (F : Global.Fam (mult m dn lam))
    (B : ∀ e : ℝ → ℝ, (∀ L, Global.Is (mult m dn lam) e L) → ∃ M, ∀ᶠ L in atTop, L * e L ≤ M) :
    ∃ e : ℕ × ℕ → ℝ → ℝ, (∀ q, IsRecord dn q → AnalyticOnNhd ℝ (e q) Set.univ ∧ ∀ L, 0 < e q L) ∧
      (∀ L σ : ℝ, 0 < σ → {q | IsRecord dn q ∧ e q L = σ}.Finite ∧
        finrank ℝ (singularSpace (stripGraph m (dn / 2) lam (Real.exp (-L / 2)) (Even dn)) σ) = {q | IsRecord dn q ∧ e q L = σ}.ncard) ∧
      ∀ q, IsRecord dn q → ∃ (N : ℕ) (C L₀ : ℝ), ∀ L ≥ L₀, ∃ y, IsApprox m dn lam L q y ∧ |e q L - y| ≤ C * L ^ N * Real.exp (-L) := by
  classical
  set s := lev m dn lam with hs
  have sl : ∀ L, IsSingularList (stripGraph m (dn / 2) lam (Real.exp (-L / 2)) (Even dn)) fun i => s i L := fun L => sigma_isSingularList hpar (Real.exp_pos _)
  have ms : ∀ L, Monotone fun i => s i L := fun L => (sl L).1
  have cs : ∀ i, Continuous (s i) := fun i => (sigma_continuousOn hpar i).comp_continuous (by fun_prop) fun L => Real.exp_pos _
  have dim : ∀ L σ, 0 < σ → {i | s i L = σ}.Finite ∧ mult m dn lam L σ = {i | s i L = σ}.ncard := fun L σ hσ => ListDim.finrank_eq (sl L) hσ
  obtain ⟨J, e, he, hc⟩ := Global.global F
  have ce : ∀ j, Continuous (e j) := fun j => continuousOn_univ.1 (he j).1.continuousOn
  have sel : ∀ j L, ∃ i, e j L = s i L := fun j L => by
    have h1 := ((he j).2.2 L).2.2.self_of_nhds
    have h2 := dim L (e j L) ((he j).2.1 L)
    rw [h2.2] at h1
    obtain ⟨i, hi⟩ := nonempty_of_ncard_ne_zero h1
    exact ⟨i, hi.symm⟩
  -- simple levels for large `L`
  have simple : ∀ k, ∀ᶠ L in atTop, ∀ i ≤ k, s i L < s (i + 1) L := fun k => (finite_Iic k).eventually_all.2 fun i _ => by
    obtain ⟨c₀, h0, h1⟩ := levels_simple hpar hmn i
    filter_upwards [exp_lim.eventually (Ioo_mem_nhdsGT h0)] with L hL using h1 _ hL
  have grow : ∀ M : ℝ, ∃ k, ∀ᶠ L in atTop, M < L * s k L := fun M => by
    obtain ⟨r, hr, hm, -⟩ := Rule.exists_levels (m := m) (lam := lam) hpar hmn
    obtain ⟨k, hk⟩ := ((Rule.tendsto_beta hr hm).eventually_gt_atTop M).exists
    refine ⟨k, ?_⟩
    have h1 := (low_levels (m := m) (lam := lam) hpar hmn k).comp exp_lim
    rw [Rule.endLevel_eq hr hm k] at h1
    filter_upwards [h1.eventually_const_lt hk] with L hL
    rw [Function.comp_apply, len_exp] at hL
    exact hL
  have follow : ∀ j, ∃ i, ∀ᶠ L in atTop, e j L = s i L := fun j => by
    obtain ⟨M, hM⟩ := B (e j) (he j).2.2
    obtain ⟨k, hk⟩ := grow M
    obtain ⟨L₁, h1⟩ := eventually_atTop.1 (hM.and (hk.and ((simple k).and (eventually_gt_atTop 0))))
    obtain ⟨b1, b2, -, b4⟩ := h1 L₁ le_rfl
    obtain ⟨i, hi⟩ := sel j L₁
    have hik : i ≤ k := by
      by_contra hn
      have := mul_le_mul_of_nonneg_left (ms L₁ (not_le.1 hn).le) b4.le
      rw [hi] at b1; linarith
    exact ⟨i, eventually_atTop.2 ⟨L₁, persist cs ms (ce j) (sel j) (fun L hL a ha => (h1 L hL).2.2.1 a (ha.trans hik)) hi⟩⟩
  have distinct : ∀ {i i'}, (∀ᶠ L in atTop, s i L = s i' L) → i = i' := fun {i i'} h => by
    by_contra hne
    obtain ⟨L, h1, h2⟩ := (h.and (simple (max i i'))).exists
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ((h2 i (le_max_left _ _)).trans_le (ms L hlt)).ne h1
    · exact ((h2 i' (le_max_right _ _)).trans_le (ms L hlt)).ne h1.symm
  choose ψ hψ using follow
  have ψb : Function.Bijective ψ := by
    constructor
    · intro j j' hjj
      obtain ⟨L, ⟨h1, h2⟩, h3⟩ := (((hψ j).and (hψ j')).and (simple (ψ j))).exists
      have hp := (he j).2.1 L
      have one : {i | s i L = e j L} ⊆ {ψ j} := fun i hi => by
        by_contra hne
        have hi : s i L = s (ψ j) L := hi.trans h1
        rcases lt_or_gt_of_ne (show i ≠ ψ j from hne) with hlt | hlt
        · exact ((h3 i hlt.le).trans_le (ms L hlt)).ne hi
        · exact ((h3 _ le_rfl).trans_le (ms L hlt)).ne hi.symm
      obtain ⟨f1, f2⟩ := hc L _ hp
      rw [(dim L _ hp).2] at f2
      have h4 : {j' | e j' L = e j L}.ncard ≤ 1 := by rw [← f2]; exact (ncard_le_ncard one (finite_singleton _)).trans (ncard_singleton _).le
      exact (ncard_le_one f1).1 h4 j rfl j' (by show e j' L = e j L; rw [h1, h2, hjj])
    · intro i
      obtain ⟨L₁, h1⟩ := eventually_atTop.1 (simple i)
      have hp : 0 < s i L₁ := (sl L₁).2.1 i
      obtain ⟨f1, f2⟩ := hc L₁ _ hp
      obtain ⟨g1, g2⟩ := dim L₁ _ hp
      have : {j | e j L₁ = s i L₁}.Nonempty := nonempty_of_ncard_ne_zero (by rw [← f2, g2]; exact (ncard_pos g1).2 ⟨i, rfl⟩ |>.ne')
      obtain ⟨j, hj⟩ := this
      have h2 := persist cs ms (ce j) (sel j) h1 hj
      refine ⟨j, distinct ?_⟩
      filter_upwards [hψ j, eventually_ge_atTop L₁] with L a1 a2
      rw [← a1, h2 L a2]
  obtain ⟨q, qi, qr, -, hq⟩ := labelled (m := m) (lam := lam) hpar hmn
  let Q : J → ℕ × ℕ := fun j => q (ψ j)
  have Qi : Function.Injective Q := qi.comp ψb.1
  have Qr : ∀ x, IsRecord dn x ↔ ∃ j, Q j = x := fun x => by
    have : x ∈ range q ↔ IsRecord dn x := by rw [qr]; rfl
    rw [← this]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := ψb.2 i
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
  let E : ℕ × ℕ → ℝ → ℝ := Function.extend Q e 0
  have hE : ∀ j, E (Q j) = e j := fun j => Qi.extend_apply _ _ _
  refine ⟨E, fun x hx => ?_, fun L σ hσ => ?_, fun x hx => ?_⟩
  · obtain ⟨j, rfl⟩ := (Qr x).1 hx
    rw [hE]; exact ⟨(he j).1, (he j).2.1⟩
  · obtain ⟨f1, f2⟩ := hc L σ hσ
    have im : {x | IsRecord dn x ∧ E x L = σ} = Q '' {j | e j L = σ} := by
      ext x
      constructor
      · rintro ⟨hx, h1⟩
        obtain ⟨j, rfl⟩ := (Qr x).1 hx
        exact ⟨j, by rwa [hE] at h1, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨(Qr _).2 ⟨j, rfl⟩, by rw [hE]; exact hj⟩
    rw [im]
    exact ⟨f1.image _, by rw [ncard_image_of_injective _ Qi]; exact f2⟩
  · obtain ⟨j, rfl⟩ := (Qr x).1 hx
    obtain ⟨N, C, c₀, h0, h1⟩ := hq (ψ j)
    obtain ⟨L₀, h2⟩ := eventually_atTop.1 ((hψ j).and (exp_lim.eventually (Ioo_mem_nhdsGT h0)))
    refine ⟨N, C, L₀, fun L hL => ?_⟩
    obtain ⟨a1, a2⟩ := h2 L hL
    obtain ⟨y, b1, b2⟩ := h1 _ a2
    rw [len_exp] at b1 b2
    exact ⟨y, b1, by rw [hE, a1]; exact b2⟩

end Separation.Assemble
