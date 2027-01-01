/-
The label of a joint pair, a natural number, and its constancy along a branch.
-/
import Separation.GroTwo

namespace Separation.Lab

open HalfStrip Filter Topology Set Separation.Gro Separation.Assemble Separation.Family

variable {m dn : ℕ} {lam : ℤ}

lemma frequently_iff_ultrafilter {α : Type*} {l : Filter α} {p : α → Prop} : (∃ᶠ x in l, p x) ↔ ∃ 𝒰 : Ultrafilter α, (𝒰 : Filter α) ≤ l ∧ ∀ᶠ x in 𝒰, p x := by
  constructor
  · intro h
    have : NeBot (l ⊓ 𝓟 {x | p x}) := frequently_mem_iff_neBot.1 h
    obtain ⟨𝒰, hU⟩ := Ultrafilter.exists_le (l ⊓ 𝓟 {x | p x})
    exact ⟨𝒰, hU.trans inf_le_left, le_principal_iff.1 (hU.trans inf_le_right)⟩
  · rintro ⟨𝒰, h1, h2⟩
    exact h2.frequently.filter_mono h1

/-- The parameter `E` of the ordinary equation. -/
noncomputable def EE (m dn : ℕ) (lam : ℤ) (L σ μ : ℝ) : ℂ := (((μ - Tst.c0 m (dn / 2) lam (cL L) : ℝ) : ℂ) + Complex.I * σ) / 4

/-- Four times the real part of the root of `E`. -/
noncomputable def xx (m dn : ℕ) (lam : ℤ) (L σ μ : ℝ) : ℝ := 4 * (EE m dn lam L σ μ ^ (1 / 2 : ℂ)).re

/-- There is a joint pair with the label `R`. -/
def Has (m dn : ℕ) (lam : ℤ) (R : ℕ) (L σ : ℝ) : Prop := ∃ μ, |xx m dn lam L σ μ - R| ≤ 1 / 4 ∧ JP m dn lam L σ μ

lemma EE_im (L σ μ : ℝ) : (EE m dn lam L σ μ).im = σ / 4 := by simp [EE]

lemma c0_cont : Continuous fun L => Tst.c0 m (dn / 2) lam (cL L) := by unfold Tst.c0 cL; fun_prop

lemma xx_cont {L₀ σ₀ μ₀ : ℝ} (h : 0 < σ₀) : ContinuousAt (fun p : ℝ × ℝ × ℝ => xx m dn lam p.1 p.2.1 p.2.2) (L₀, σ₀, μ₀) := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => EE m dn lam p.1 p.2.1 p.2.2 := by
    have h2 := (c0_cont (m := m) (dn := dn) (lam := lam)).comp (continuous_fst (X := ℝ) (Y := ℝ × ℝ))
    have h3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 - Tst.c0 m (dn / 2) lam (cL p.1) := (continuous_snd.comp continuous_snd).sub h2
    unfold EE
    exact ((Complex.continuous_ofReal.comp h3).add (by fun_prop)).div_const _
  have h2 : ContinuousAt (fun p : ℝ × ℝ × ℝ => EE m dn lam p.1 p.2.1 p.2.2 ^ (1 / 2 : ℂ)) (L₀, σ₀, μ₀) :=
    h1.continuousAt.cpow continuousAt_const (Or.inr (by show (EE m dn lam L₀ σ₀ μ₀).im ≠ 0; rw [EE_im]; positivity))
  exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp h2)

lemma nat_eq {R R' : ℕ} (h : |(R : ℝ) - R'| < 1) : R = R' := by
  have : |(R : ℤ) - R'| < 1 := by exact_mod_cast h
  have := Int.abs_lt_one_iff.1 this
  omega

lemma bdd_lim {ι : Type*} {𝒰 : Ultrafilter ι} {μ : ι → ℝ} {B : ℝ} (h : ∀ᶠ i in 𝒰, μ i ∈ Icc (-B) B) : ∃ μ₀, Tendsto μ 𝒰 (𝓝 μ₀) := by
  obtain ⟨μ₀, -, h2⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds (𝒰.map μ) (le_principal_iff.2 h)
  exact ⟨μ₀, h2⟩

/-- The values along an ultrafilter: they converge, and the function `xx` too. -/
lemma values (hpar : (lam - dn) % 2 = 0) {e : ℝ → ℝ} {L₀ : ℝ} (he : AnalyticAt ℝ e L₀) (h0 : 0 < e L₀) {𝒰 : Ultrafilter ℝ} (hU : (𝒰 : Filter ℝ) ≤ 𝓝 L₀) {μ : ℝ → ℝ}
    (hμ : ∀ᶠ L in 𝒰, JP m dn lam L (e L) (μ L)) : ∃ μ₀, Tendsto μ 𝒰 (𝓝 μ₀) ∧ Tendsto (fun L => xx m dn lam L (e L) (μ L)) 𝒰 (𝓝 (xx m dn lam L₀ (e L₀) μ₀)) := by
  obtain ⟨-, B, hB⟩ := cross (m := m) hpar he h0
  have h1 : ∀ᶠ L in 𝒰, μ L ∈ Icc (-B) B := by
    filter_upwards [hμ, hB.filter_mono hU] with L a1 a2 using abs_le.1 (a2 _ a1)
  obtain ⟨μ₀, h2⟩ : ∃ μ₀, Tendsto μ 𝒰 (𝓝 μ₀) := bdd_lim h1
  have hL : Tendsto (fun L => (L, e L, μ L)) 𝒰 (𝓝 (L₀, e L₀, μ₀)) := Tendsto.prodMk_nhds hU ((he.continuousAt.tendsto.mono_left hU).prodMk_nhds h2)
  have h3 := (xx_cont (m := m) (dn := dn) (lam := lam) (L₀ := L₀) (μ₀ := μ₀) h0).tendsto
  have h4 := h3.comp hL
  exact ⟨μ₀, h2, h4⟩

/-- A label that occurs frequently near a length occurs for all lengths near it. -/
theorem lab_near (hpar : (lam - dn) % 2 = 0) {e : ℝ → ℝ} {L₀ : ℝ} (he : AnalyticAt ℝ e L₀) (h0 : 0 < e L₀) (hl : ∀ᶠ L in 𝓝 L₀, ∀ μ, JP m dn lam L (e L) μ → ∃ R : ℕ, |xx m dn lam L (e L) μ - R| ≤ 1 / 4) {R : ℕ}
    (hf : ∃ᶠ L in 𝓝[≠] L₀, Has m dn lam R L (e L)) : ∀ᶠ L in 𝓝[≠] L₀, Has m dn lam R L (e L) := by
  obtain ⟨𝒰, u1, u2⟩ := frequently_iff_ultrafilter.1 hf
  have uL : (𝒰 : Filter ℝ) ≤ 𝓝 L₀ := u1.trans nhdsWithin_le_nhds
  have u2' : ∀ᶠ L in 𝒰, ∃ μ, |xx m dn lam L (e L) μ - R| ≤ 1 / 4 ∧ JP m dn lam L (e L) μ := u2
  let μ : ℝ → ℝ := fun L => Classical.epsilon fun μ => |xx m dn lam L (e L) μ - R| ≤ 1 / 4 ∧ JP m dn lam L (e L) μ
  have hμ : ∀ᶠ L in 𝒰, |xx m dn lam L (e L) (μ L) - R| ≤ 1 / 4 ∧ JP m dn lam L (e L) (μ L) := u2'.mono fun L hL => Classical.epsilon_spec hL
  obtain ⟨μ₀, l1, l2⟩ := values hpar he h0 uL (hμ.mono fun L h => h.2)
  have h1 : |xx m dn lam L₀ (e L₀) μ₀ - R| ≤ 1 / 4 := le_of_tendsto (l2.sub_const _).abs (hμ.mono fun L h => h.1)
  have h2 := (cross (m := m) hpar he h0).1 μ₀ fun δ hδ => by
    refine frequently_iff_ultrafilter.2 ⟨𝒰, u1, ?_⟩
    filter_upwards [hμ, Metric.tendsto_nhds.1 l1 δ hδ] with L a1 a2 using ⟨μ L, by rwa [Real.dist_eq] at a2, a1.2⟩
  obtain ⟨δ, hδ, h3⟩ := Metric.continuousAt_iff.1 (xx_cont (m := m) (dn := dn) (lam := lam) (L₀ := L₀) (μ₀ := μ₀) h0) (1 / 4) (by norm_num)
  filter_upwards [h2 δ hδ, hl.filter_mono nhdsWithin_le_nhds, (Metric.tendsto_nhds.1 (tendsto_id (x := 𝓝 L₀)) δ hδ).filter_mono nhdsWithin_le_nhds,
    (Metric.tendsto_nhds.1 he.continuousAt.tendsto δ hδ).filter_mono nhdsWithin_le_nhds] with L ⟨ν, a1, a2⟩ a3 a4 a5
  have h4 := h3 (x := (L, e L, ν)) (by
    rw [Prod.dist_eq, Prod.dist_eq]; exact max_lt a4 (max_lt a5 (by rwa [Real.dist_eq])))
  rw [Real.dist_eq] at h4
  obtain ⟨R', hR'⟩ := a3 ν a2
  have : R = R' := nat_eq (by
    dsimp only at h4
    rw [abs_le] at h1 hR'; rw [abs_lt] at h4 ⊢
    constructor <;> linarith [h1.1, h1.2, hR'.1, hR'.2, h4.1, h4.2])
  subst this
  exact ⟨ν, hR', a2⟩

/-- **The label of a branch.** -/
theorem lab_const (hpar : (lam - dn) % 2 = 0) {e : ℝ → ℝ} (he : ∀ L, Global.Is (mult m dn lam) e L) {L₁ : ℝ}
    (hl : ∀ L > L₁, ∀ μ, JP m dn lam L (e L) μ → ∃ R : ℕ, |xx m dn lam L (e L) μ - R| ≤ 1 / 4) :
    ∃ R : ℕ, ∀ L > L₁, ∀ᶠ L' in 𝓝[≠] L, Has m dn lam R L' (e L') := by
  have hl' : ∀ L > L₁, ∀ᶠ L' in 𝓝 L, ∀ μ, JP m dn lam L' (e L') μ → ∃ R : ℕ, |xx m dn lam L' (e L') μ - R| ≤ 1 / 4 := fun L hL => by
    filter_upwards [Ioi_mem_nhds hL] with L' h using hl L' h
  have jp : ∀ L, ∃ μ, JP m dn lam L (e L) μ := fun L => exists_JP hpar (he L).2.1 (he L).2.2.self_of_nhds
  choose μ hμ using jp
  -- a first label
  have start : ∃ R : ℕ, ∃ᶠ L in 𝓝[≠] (L₁ + 1), Has m dn lam R L (e L) := by
    obtain ⟨𝒰, hU⟩ := Ultrafilter.exists_le (𝓝[≠] (L₁ + 1))
    have uL : (𝒰 : Filter ℝ) ≤ 𝓝 (L₁ + 1) := hU.trans nhdsWithin_le_nhds
    obtain ⟨μ₀, -, l2⟩ := values hpar (he _).1 (he _).2.1 uL (Eventually.of_forall hμ)
    have h1 : ∀ᶠ L in 𝒰, (∃ R : ℕ, |xx m dn lam L (e L) (μ L) - R| ≤ 1 / 4) ∧ dist (xx m dn lam L (e L) (μ L)) (xx m dn lam (L₁ + 1) (e (L₁ + 1)) μ₀) < 1 / 8 := by
      filter_upwards [uL (hl' _ (lt_add_one L₁)), Metric.tendsto_nhds.1 l2 (1 / 8) (by norm_num)] with L a1 a2 using ⟨a1 _ (hμ L), a2⟩
    obtain ⟨L₂, ⟨R, hR⟩, h2⟩ := h1.exists
    refine ⟨R, frequently_iff_ultrafilter.2 ⟨𝒰, hU, ?_⟩⟩
    filter_upwards [h1] with L ⟨⟨R', hR'⟩, h3⟩
    have : R = R' := nat_eq (by
      rw [Real.dist_eq] at h2 h3
      rw [abs_le] at hR hR'; rw [abs_lt] at h2 h3 ⊢
      constructor <;> linarith [hR.1, hR.2, hR'.1, hR'.2, h2.1, h2.2, h3.1, h3.2])
    subst this
    exact ⟨_, hR', hμ L⟩
  obtain ⟨R, hR⟩ := start
  refine ⟨R, ?_⟩
  have op : ∀ P : ℝ → Prop, IsOpen {L | ∀ᶠ L' in 𝓝[≠] L, P L'} := fun P => isOpen_iff_mem_nhds.2 fun L hL => by
    have h1 : ∀ᶠ y in 𝓝 L, ∀ᶠ L' in 𝓝 y, L' ≠ L → P L' := eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 hL)
    filter_upwards [h1] with y hy
    by_cases hyL : y = L
    · subst hyL; exact hL
    · filter_upwards [hy.filter_mono nhdsWithin_le_nhds, (isOpen_ne.mem_nhds hyL : {x | x ≠ L} ∈ 𝓝 y) |> mem_nhdsWithin_of_mem_nhds] with L' a1 a2 using a1 a2
  have sub := (isPreconnected_Ioi (a := L₁)).subset_left_of_subset_union (op fun L => Has m dn lam R L (e L)) (op fun L => ¬ Has m dn lam R L (e L)) (by
      rw [Set.disjoint_left]
      intro L (a1 : ∀ᶠ L' in 𝓝[≠] L, _) (a2 : ∀ᶠ L' in 𝓝[≠] L, _)
      obtain ⟨L', b1, b2⟩ := (a1.and a2).exists
      exact b2 b1) (fun L hL => by
      by_cases h : ∃ᶠ L' in 𝓝[≠] L, Has m dn lam R L' (e L')
      · exact Or.inl (lab_near hpar (he L).1 (he L).2.1 (hl' L hL) h)
      · exact Or.inr (not_frequently.1 h))
    ⟨L₁ + 1, lt_add_one L₁, lab_near hpar (he _).1 (he _).2.1 (hl' _ (lt_add_one L₁)) hR⟩
  exact fun L hL => sub hL

/-- A joint pair in the form of `Obs`. -/
lemma jp_jo {L₀ L σ μ : ℝ} (h : JP m dn lam L σ μ) :
    ∃ z ∈ Jo (Gr m dn lam (L₀ + (L - L₀))) σ (qO Ob) (fun φ => qO Ob (aD m (dn / 2) lam (cL (L₀ + (L - L₀))) Ob φ)) μ, z ≠ 0 := by
  obtain ⟨z, hz, hz0⟩ := h
  rw [add_sub_cancel]
  refine ⟨z, ⟨hz.1, fun φ => ?_⟩, hz0⟩
  have h1 := hz.2 (in2 Ob φ)
  have h2 : aD m (dn / 2) lam (cL L) univ (in2 Ob φ) = in2 Ob (aD m (dn / 2) lam (cL L) Ob φ) :=
    Prod.ext (Subtype.ext ((aT_apply _ _ _ _ _).trans (aT_apply _ _ _ _ _).symm)) (Subtype.ext ((aT_apply _ _ _ _ _).trans (aT_apply _ _ _ _ _).symm))
  rw [h2] at h1
  exact h1

/-- **Two branches with the same label that meet** give two independent joint pairs with this label. -/
theorem meet (hpar : (lam - dn) % 2 = 0) {e f : ℝ → ℝ} {L₀ : ℝ} (he : AnalyticAt ℝ e L₀) (hf : AnalyticAt ℝ f L₀) (h0 : 0 < e L₀) (hef : f L₀ = e L₀) (hne : ∃ᶠ L in 𝓝[≠] L₀, e L ≠ f L) {R : ℕ}
    (h1 : ∀ᶠ L in 𝓝[≠] L₀, Has m dn lam R L (e L)) (h2 : ∀ᶠ L in 𝓝[≠] L₀, Has m dn lam R L (f L)) :
    ∃ μ μ', |xx m dn lam L₀ (e L₀) μ - R| ≤ 1 / 4 ∧ |xx m dn lam L₀ (e L₀) μ' - R| ≤ 1 / 4 ∧
      ∃ z ∈ JS m dn lam (cL L₀) (e L₀) μ, ∃ z' ∈ JS m dn lam (cL L₀) (e L₀) μ', LinearIndependent ℝ ![z, z'] := by
  obtain ⟨𝒰, u1, u2⟩ := frequently_iff_ultrafilter.1 hne
  have uL : (𝒰 : Filter ℝ) ≤ 𝓝 L₀ := u1.trans nhdsWithin_le_nhds
  let μ : (ℝ → ℝ) → ℝ → ℝ := fun e L => Classical.epsilon fun μ => |xx m dn lam L (e L) μ - R| ≤ 1 / 4 ∧ JP m dn lam L (e L) μ
  have a1 : ∀ᶠ L in 𝒰, |xx m dn lam L (e L) (μ e L) - R| ≤ 1 / 4 ∧ JP m dn lam L (e L) (μ e L) := (h1.filter_mono u1).mono fun L hL => Classical.epsilon_spec hL
  have a2 : ∀ᶠ L in 𝒰, |xx m dn lam L (f L) (μ f L) - R| ≤ 1 / 4 ∧ JP m dn lam L (f L) (μ f L) := (h2.filter_mono u1).mono fun L hL => Classical.epsilon_spec hL
  obtain ⟨μ₀, b1, b2⟩ := values hpar he h0 uL (a1.mono fun L h => h.2)
  obtain ⟨ν₀, c1, c2⟩ := values hpar hf (hef ▸ h0) uL (a2.mono fun L h => h.2)
  rw [hef] at c2
  have hη : Tendsto (fun L => L - L₀) 𝒰 (𝓝 0) := by
    have : Tendsto (fun L => L - L₀) (𝓝 L₀) (𝓝 (L₀ - L₀)) := (continuous_id.sub continuous_const).tendsto _
    rw [sub_self] at this; exact this.mono_left uL
  obtain ⟨z, hz, z', hz', hi⟩ := (obs (m := m) hpar L₀ h0).two hη h0 (he.continuousAt.tendsto.mono_left uL) (hef ▸ hf.continuousAt.tendsto.mono_left uL) u2 b1 c1
    (a1.mono fun L h => jp_jo h.2) (a2.mono fun L h => jp_jo h.2)
  rw [add_zero] at hz hz'
  have back := (local_JS (m := m) hpar (cL_pos L₀) h0 isOpen_Ob ne_Ob).2
  exact ⟨μ₀, ν₀, le_of_tendsto (b2.sub_const _).abs (a1.mono fun L h => h.1), le_of_tendsto (c2.sub_const _).abs (a2.mono fun L h => h.1),
    z, back _ z hz.1 hz.2, z', back _ z' hz'.1 hz'.2, hi⟩

end Separation.Lab
