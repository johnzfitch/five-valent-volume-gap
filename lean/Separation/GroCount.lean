/-
The count: if two branches with the same label never meet and there are many levels with each label, then `L e(L)` is bounded on each branch.
-/
import Separation.GroLab

namespace Separation.Lab

open HalfStrip Filter Topology Set Separation.Gro Separation.Assemble Separation.Family FreeEnd PhaseRule

variable {m dn : ℕ} {lam : ℤ}

/-- The facts about the joint pairs of the long strips. -/
structure Facts (m dn : ℕ) (lam : ℤ) : Prop where
  /-- Each joint pair has a label. -/
  lab : ∀ K > 0, ∀ᶠ L in atTop, ∀ σ μ, K ≤ L * σ → JP m dn lam L σ μ → ∃ R : ℕ, (0 < R ∧ R % 2 = dn % 2) ∧ |xx m dn lam L σ μ - R| ≤ 1 / 4
  /-- One joint pair for each level and each label. -/
  one : ∀ K > 0, ∀ R : ℕ, 0 < R ∧ R % 2 = dn % 2 → ∀ᶠ L in atTop, ∀ σ μ μ', K ≤ L * σ → |xx m dn lam L σ μ - R| ≤ 1 / 4 → |xx m dn lam L σ μ' - R| ≤ 1 / 4 →
    ∀ z ∈ JS m dn lam (cL L) σ μ, ∀ z' ∈ JS m dn lam (cL L) σ μ', ¬ LinearIndependent ℝ ![z, z']
  /-- Many levels with each label. -/
  many : ∀ R : ℕ, 0 < R ∧ R % 2 = dn % 2 → ∀ (K : ℝ) (n : ℕ), ∃ K₂ : ℝ, ∀ᶠ L in atTop, ∃ S : Finset ℝ, n ≤ S.card ∧ ∀ σ ∈ S, K ≤ L * σ ∧ L * σ ≤ K₂ ∧ Has m dn lam R L σ

lemma isList (hpar : (lam - dn) % 2 = 0) (L : ℝ) : IsSingularList (Gr m dn lam L) fun i => lev m dn lam i L := sigma_isSingularList hpar (Real.exp_pos _)

lemma of_mult (hpar : (lam - dn) % 2 = 0) {L σ : ℝ} (hσ : 0 < σ) (h : mult m dn lam L σ ≠ 0) : ∃ i, lev m dn lam i L = σ := by
  have h2 := ListDim.finrank_eq (isList (m := m) hpar L) hσ
  exact nonempty_of_ncard_ne_zero (h2.2 ▸ h)

lemma simple (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (k : ℕ) : ∀ᶠ L in atTop, ∀ i ≤ k, lev m dn lam i L < lev m dn lam (i + 1) L :=
  (finite_Iic k).eventually_all.2 fun i _ => by
    obtain ⟨c₀, h0, h1⟩ := levels_simple hpar hmn i
    filter_upwards [exp_lim.eventually (Ioo_mem_nhdsGT h0)] with L hL using h1 _ hL

lemma lev_lim (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (k : ℕ) : Tendsto (fun L => L * lev m dn lam k L) atTop (𝓝 (endLevel m dn lam k)) :=
  ((low_levels (m := m) (lam := lam) hpar hmn k).comp exp_lim).congr fun L => by rw [Function.comp_apply, len_exp]; rfl

lemma grow (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (M : ℝ) : ∃ k, ∀ᶠ L in atTop, M < L * lev m dn lam k L := by
  obtain ⟨r, hr, hm, -⟩ := Rule.exists_levels (m := m) (lam := lam) hpar hmn
  obtain ⟨k, hk⟩ := ((Rule.tendsto_beta hr hm).eventually_gt_atTop M).exists
  refine ⟨k, (lev_lim hpar hmn k).eventually_const_lt ?_⟩
  rw [Rule.endLevel_eq hr hm k]; exact hk

/-- A gap that no level crosses. -/
lemma gap (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (K : ℝ) : ∃ K' > K, ∀ᶠ L in atTop, ∀ σ, 0 < σ → mult m dn lam L σ ≠ 0 → L * σ ≠ K' := by
  obtain ⟨k, hk⟩ := grow (m := m) hpar hmn (K + 1)
  obtain ⟨K', ⟨h1, h2⟩, h3⟩ : ((Ioo K (K + 1)) \ ((fun i => endLevel m dn lam i) '' Iio k)).Nonempty :=
    ((Ioo_infinite (lt_add_one K)).sdiff ((finite_Iio k).image _)).nonempty
  refine ⟨K', h1, ?_⟩
  have h4 : ∀ᶠ L in atTop, ∀ i ∈ Iio k, L * lev m dn lam i L ≠ K' := (finite_Iio k).eventually_all.2 fun i hi =>
    (lev_lim hpar hmn i).eventually_ne fun h => h3 ⟨i, hi, h⟩
  filter_upwards [hk, h4, eventually_gt_atTop 0] with L a1 a2 a3 σ hσ hs
  obtain ⟨i, rfl⟩ := of_mult hpar hσ hs
  rcases lt_or_ge i k with h | h
  · exact a2 i h
  · have := mul_le_mul_of_nonneg_left ((isList (m := m) hpar L).1 h) a3.le
    exact (h2.trans (a1.trans_le this)).ne'

/-- A continuous function that avoids a value stays above it. -/
lemma stay {g h : ℝ → ℝ} (cg : Continuous g) (ch : Continuous h) {L₁ L : ℝ} (hL : L₁ ≤ L) (hne : ∀ x ≥ L₁, g x ≠ h x) (h1 : h L < g L) : ∀ x ≥ L₁, h x < g x := fun x hx => by
  by_contra hn
  obtain ⟨y, hy, h2⟩ := (isPreconnected_Ici (a := L₁)).intermediate_value₂ (show x ∈ Ici L₁ from hx) (show L ∈ Ici L₁ from hL) cg.continuousOn ch.continuousOn (not_lt.1 hn) h1.le
  exact hne y hy h2

/-- Each level lies on a branch. -/
lemma exists_br (hpar : (lam - dn) % 2 = 0) {L σ : ℝ} (hσ : 0 < σ) (h : mult m dn lam L σ ≠ 0) : ∃ f : ℝ → ℝ, (∀ L, Global.Is (mult m dn lam) f L) ∧ f L = σ := by
  obtain ⟨J, f, hf, hc⟩ := Global.global (Family.family (m := m) hpar)
  obtain ⟨j, hj⟩ := nonempty_of_ncard_ne_zero ((hc L σ hσ).2 ▸ h)
  exact ⟨f j, (hf j).2.2, hj⟩

lemma JP.mult (hpar : (lam - dn) % 2 = 0) {L σ μ : ℝ} (hσ : 0 < σ) (h : JP m dn lam L σ μ) : mult m dn lam L σ ≠ 0 := by
  obtain ⟨z, hz, hz0⟩ := h
  have := Forward.finite_dim (m := m) hpar (cL_pos L) hσ
  intro h0
  have h1 : Copy.singularSpace (stripGraph m (dn / 2) lam (cL L) (Even dn)) σ = ⊥ := Submodule.finrank_eq_zero.1 h0
  have h2 := (scale (z := z) hσ).2 hz.1
  rw [h1, Submodule.mem_bot] at h2
  obtain ⟨a, b⟩ := Prod.ext_iff.1 h2
  exact hz0 (Prod.ext a ((smul_eq_zero.1 b).resolve_left (inv_ne_zero hσ.ne')))

/-- Simple levels have one value `μ`. -/
lemma mu_unique {L σ μ μ' : ℝ} (hσ : 0 < σ) (h1 : mult m dn lam L σ = 1) (h : JP m dn lam L σ μ) (h' : JP m dn lam L σ μ') : μ = μ' := by
  obtain ⟨z, hz, hz0⟩ := h
  obtain ⟨z', hz', hz0'⟩ := h'
  have a1 := (scale (z := z) hσ).2 hz.1
  have a2 := (scale (z := z') hσ).2 hz'.1
  have a3 : (⟨_, a1⟩ : Copy.singularSpace (stripGraph m (dn / 2) lam (cL L) (Even dn)) σ) ≠ 0 := fun h => by
    obtain ⟨a, b⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    exact hz0 (Prod.ext a ((smul_eq_zero.1 b).resolve_left (inv_ne_zero hσ.ne')))
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' _ a3).1 h1 ⟨_, a2⟩
  obtain ⟨a, b⟩ := Prod.ext_iff.1 (congrArg Subtype.val hr)
  have e : z' = r • z := Prod.ext a.symm (smul_right_injective H (inv_ne_zero hσ.ne') (by
    have b : r • σ⁻¹ • z.2 = σ⁻¹ • z'.2 := b
    show σ⁻¹ • z'.2 = σ⁻¹ • r • z.2
    rw [← b, smul_comm]))
  have b1 : z' ∈ JS m dn lam (cL L) σ μ := by rw [e]; exact Submodule.smul_mem _ _ hz
  by_contra hne
  refine hz0' (JS.zero (O := univ) hσ isOpen_univ (by rw [inter_univ]; exact ⟨(1, 1), show (0 : ℝ) < 1 from one_pos, one_pos, show (1 : ℝ) < Real.pi by linarith [Real.pi_gt_three]⟩) hz' fun φ => ?_)
  have c1 := b1.2 (in2 univ φ)
  rw [hz'.2] at c1
  exact (mul_eq_zero.1 (by rw [sub_mul, sub_eq_zero]; exact c1 : (μ' - μ) * vv univ z' (in2 univ φ) = 0)).resolve_left (sub_ne_zero.2 (Ne.symm hne))

/-- The label holds at the length itself. -/
lemma lab_at (hpar : (lam - dn) % 2 = 0) {e : ℝ → ℝ} {L₀ : ℝ} (he : AnalyticAt ℝ e L₀) (h0 : 0 < e L₀) {R : ℕ} (h : ∀ᶠ L in 𝓝[≠] L₀, Has m dn lam R L (e L)) : Has m dn lam R L₀ (e L₀) := by
  have hc : ∀ᶠ L in 𝓝[≠] L₀, ∃ μ, |xx m dn lam L (e L) μ - R| ≤ 1 / 4 ∧ JP m dn lam L (e L) μ := h
  obtain ⟨𝒰, u1⟩ := Ultrafilter.exists_le (𝓝[≠] L₀)
  have uL : (𝒰 : Filter ℝ) ≤ 𝓝 L₀ := u1.trans nhdsWithin_le_nhds
  let μ : ℝ → ℝ := fun L => Classical.epsilon fun μ => |xx m dn lam L (e L) μ - R| ≤ 1 / 4 ∧ JP m dn lam L (e L) μ
  have a1 : ∀ᶠ L in 𝒰, |xx m dn lam L (e L) (μ L) - R| ≤ 1 / 4 ∧ JP m dn lam L (e L) (μ L) := (hc.filter_mono u1).mono fun L hL => Classical.epsilon_spec hL
  obtain ⟨μ₀, b1, b2⟩ := values hpar he h0 uL (a1.mono fun L h => h.2)
  have hη : Tendsto (fun L => L - L₀) 𝒰 (𝓝 0) := by
    have : Tendsto (fun L => L - L₀) (𝓝 L₀) (𝓝 (L₀ - L₀)) := (continuous_id.sub continuous_const).tendsto _
    rw [sub_self] at this; exact this.mono_left uL
  obtain ⟨-, z, -, z1, z2, -⟩ := (obs (m := m) hpar L₀ h0).lim hη (he.continuousAt.tendsto.mono_left uL) b1 (a1.mono fun L h => jp_jo h.2)
  rw [add_zero] at z2
  refine ⟨μ₀, le_of_tendsto (b2.sub_const _).abs (a1.mono fun L h => h.1), _, (local_JS (m := m) hpar (cL_pos L₀) h0 isOpen_Ob ne_Ob).2 _ _ z2.1 z2.2, fun hz => ?_⟩
  obtain ⟨c1, c2⟩ := Prod.ext_iff.1 hz
  have c1 : Xc m dn lam L₀ z = 0 := c1
  have c2 : Yc m dn lam L₀ z = 0 := c2
  have := inn L₀ z z
  rw [c1, c2, real_inner_self_eq_norm_sq, z1] at this
  simp at this

end Separation.Lab
