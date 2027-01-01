/-
`L e(L)` is bounded on each branch, from the facts about the joint pairs of the long strips.
-/
import Separation.GroCount

namespace Separation.Lab

open HalfStrip Filter Topology Set Separation.Gro Separation.Assemble Separation.Family FreeEnd PhaseRule

variable {m dn : ℕ} {lam : ℤ}

/-- The low levels are simple. -/
lemma low_simple (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (K : ℝ) : ∀ᶠ L in atTop, ∀ σ, 0 < σ → L * σ ≤ K → mult m dn lam L σ ≠ 0 → mult m dn lam L σ = 1 := by
  obtain ⟨k, hk⟩ := grow (m := m) hpar hmn K
  filter_upwards [hk, simple hpar hmn k, eventually_gt_atTop 0] with L a1 a2 a3 σ hσ hs h
  obtain ⟨i, hi⟩ := of_mult hpar hσ h
  have ms := (isList (m := m) hpar L).1
  have hik : i ≤ k := by
    by_contra hn
    have := mul_le_mul_of_nonneg_left (ms (not_le.1 hn).le) a3.le
    dsimp only at this
    rw [hi] at this; linarith
  have one : {j | lev m dn lam j L = σ} ⊆ {i} := fun j (hj : lev m dn lam j L = σ) => by
    by_contra hne
    rcases lt_or_gt_of_ne (show j ≠ i from hne) with hlt | hlt
    · exact ((a2 j (hlt.le.trans hik)).trans_le (ms hlt)).ne (hj.trans hi.symm)
    · exact ((a2 i hik).trans_le (ms hlt)).ne (hi.trans hj.symm)
  have h2 := (ListDim.finrank_eq (isList (m := m) hpar L) hσ).2
  have h3 : mult m dn lam L σ = {j | lev m dn lam j L = σ}.ncard := h2
  have h4 := (ncard_le_ncard one (finite_singleton _)).trans (ncard_singleton _).le
  omega

/-- **The bound.** -/
theorem growth_of (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (F : Facts m dn lam) (e : ℝ → ℝ) (he : ∀ L, Global.Is (mult m dn lam) e L) : ∃ M, ∀ᶠ L in atTop, L * e L ≤ M := by
  by_contra! hb
  have cont : ∀ f : ℝ → ℝ, (∀ L, Global.Is (mult m dn lam) f L) → Continuous f := fun f hf => continuous_iff_continuousAt.2 fun L => (hf L).1.continuousAt
  have mu0 : ∀ f : ℝ → ℝ, (∀ L, Global.Is (mult m dn lam) f L) → ∀ L, 0 < f L ∧ mult m dn lam L (f L) ≠ 0 := fun f hf L => ⟨(hf L).2.1, (hf L).2.2.self_of_nhds⟩
  -- `L e(L)` tends to infinity
  have up : ∀ K, ∀ᶠ L in atTop, K < L * e L := fun K => by
    obtain ⟨K', hK, h1⟩ := gap (m := m) hpar hmn K
    obtain ⟨L₁, h2⟩ := eventually_atTop.1 h1
    obtain ⟨L, h3, h4⟩ := ((hb K').and_eventually (eventually_ge_atTop L₁)).exists
    have h5 := stay (g := fun L => L * e L) (h := fun _ => K') (continuous_id.mul (cont e he)) continuous_const h4 (fun x hx => h2 x hx _ (mu0 e he x).1 (mu0 e he x).2) h3
    filter_upwards [eventually_ge_atTop L₁] with x hx using hK.trans (h5 x hx)
  obtain ⟨K₁, k1, h1⟩ := gap (m := m) hpar hmn 1
  have k0 : 0 < K₁ := by linarith
  obtain ⟨L₀, h0⟩ := eventually_atTop.1 (h1.and ((F.lab K₁ k0).and ((up K₁).and (eventually_gt_atTop 0))))
  -- the label of a branch above `K₁`
  have label : ∀ L₂ ≥ L₀, ∀ f : ℝ → ℝ, (∀ L, Global.Is (mult m dn lam) f L) → (∀ L ≥ L₂, K₁ < L * f L) → ∃ R : ℕ, (0 < R ∧ R % 2 = dn % 2) ∧ ∀ L > L₂, (∀ᶠ L' in 𝓝[≠] L, Has m dn lam R L' (f L')) ∧ Has m dn lam R L (f L) := fun L₂ h02 f hf hK => by
    obtain ⟨R, hR⟩ := lab_const hpar hf (L₁ := L₂) fun L hL μ hμ => by
      obtain ⟨R, -, h⟩ := (h0 L (h02.trans (le_of_lt hL))).2.1 _ μ (hK L (le_of_lt hL)).le hμ
      exact ⟨R, h⟩
    have h3 : ∀ L > L₂, Has m dn lam R L (f L) := fun L hL => lab_at hpar (hf L).1 (hf L).2.1 (hR L hL)
    obtain ⟨μ, a1, a2⟩ := h3 _ (lt_add_one L₂)
    obtain ⟨R', b1, b2⟩ := (h0 _ (h02.trans (lt_add_one L₂).le)).2.1 _ μ (hK _ (lt_add_one L₂).le).le a2
    have : R = R' := nat_eq (by rw [abs_le] at a1 b2; rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, b2.1, b2.2])
    subst this
    exact ⟨R, b1, fun L hL => ⟨hR L hL, h3 L hL⟩⟩
  obtain ⟨R, hR, le₀⟩ := label L₀ le_rfl e he fun L hL => (h0 L hL).2.2.1
  obtain ⟨L₂', h2'⟩ := eventually_atTop.1 (F.one K₁ k0 R hR)
  set L₂ := max L₀ L₂' with hL₂
  have h02 : L₀ ≤ L₂ := le_max_left _ _
  have h2 : ∀ L ≥ L₂, _ := fun L hL => h0 L (h02.trans hL)
  -- two branches with the same label never meet
  have apart : ∀ f g : ℝ → ℝ, (∀ L, Global.Is (mult m dn lam) f L) → (∀ L, Global.Is (mult m dn lam) g L) → (∀ L ≥ L₂, K₁ < L * f L) →
      (∀ L > L₂, ∀ᶠ L' in 𝓝[≠] L, Has m dn lam R L' (f L')) → (∀ L > L₂, ∀ᶠ L' in 𝓝[≠] L, Has m dn lam R L' (g L')) → ∀ {L₀}, f L₀ ≠ g L₀ → ∀ L > L₂, f L ≠ g L := by
    intro f g hf hg hK l1 l2 L₀ hne L hL heq
    have hfr : ∃ᶠ L' in 𝓝[≠] L, f L' ≠ g L' := fun hn => hne (by
      have h3 : ∀ᶠ L' in 𝓝[≠] L, f L' = g L' := hn.mono fun _ h => not_not.1 h
      have h4 := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (fun x _ => (hf x).1) (fun x _ => (hg x).1) isPreconnected_univ (mem_univ L) h3.frequently
      exact h4 (mem_univ L₀))
    obtain ⟨μ, μ', a1, a2, z, hz, z', hz', hi⟩ := meet hpar (hf L).1 (hg L).1 (hf L).2.1 heq.symm hfr (l1 L hL) (l2 L hL)
    exact h2' L ((le_max_right _ _).trans (le_of_lt hL)) _ μ μ' (hK L (le_of_lt hL)).le a1 a2 z hz z' hz' hi
  have eK : ∀ L ≥ L₂, K₁ < L * e L := fun L hL => (h2 L hL).2.2.1
  have le : ∀ L > L₂, ∀ᶠ L' in 𝓝[≠] L, Has m dn lam R L' (e L') := fun L hL => (le₀ L (h02.trans_lt hL)).1
  -- the levels below the branch at the length `L₂ + 1`
  set L₃ := L₂ + 1 with hL₃
  have h23 : L₂ < L₃ := lt_add_one L₂
  have vf : {σ | ∃ i, lev m dn lam i L₃ = σ ∧ σ < e L₃}.Finite := by
    have h3 := (isList (m := m) hpar L₃).2.2.1.eventually_ge_atTop (e L₃)
    obtain ⟨k, hk⟩ := eventually_atTop.1 h3
    refine ((finite_Iio k).image fun i => lev m dn lam i L₃).subset ?_
    rintro σ ⟨i, hi, hs⟩
    refine ⟨i, ?_, hi⟩
    by_contra hn
    have := hk i (not_lt.1 hn)
    rw [hi] at this; linarith
  obtain ⟨K₂, h3⟩ := F.many R hR (K₁ + 1) (vf.toFinset.card + 1)
  obtain ⟨L₄, ⟨S, hS, h4⟩, h5, h6, h7⟩ := (h3.and ((low_simple (m := m) hpar hmn K₂).and ((up K₂).and (eventually_gt_atTop L₃)))).exists
  have h24 : L₂ < L₄ := h23.trans h7
  have p4 : 0 < L₄ := (h2 L₄ h24.le).2.2.2
  -- the branch through a level of `S`
  have br : ∀ σ ∈ S, ∃ f : ℝ → ℝ, (∀ L, Global.Is (mult m dn lam) f L) ∧ f L₄ = σ ∧ (∀ L ≥ L₂, K₁ < L * f L) ∧ ∀ L > L₂, ∀ᶠ L' in 𝓝[≠] L, Has m dn lam R L' (f L') := fun σ hσ => by
    obtain ⟨a1, a2, a3⟩ := h4 σ hσ
    have p : 0 < σ := by
      by_contra hn
      have := mul_nonpos_of_nonneg_of_nonpos p4.le (not_lt.1 hn)
      linarith
    obtain ⟨μ, a4, a5⟩ := a3
    have m0 := JP.mult hpar p a5
    obtain ⟨f, hf, rfl⟩ := exists_br hpar p m0
    have fK := stay (g := fun L => L * f L) (h := fun _ => K₁) (continuous_id.mul (cont f hf)) continuous_const h24.le (fun x hx => (h2 x hx).1 _ (mu0 f hf x).1 (mu0 f hf x).2) (by linarith)
    obtain ⟨R', -, hR'⟩ := label L₂ h02 f hf fK
    obtain ⟨ν, b1, b2⟩ := (hR' L₄ h24).2
    have : μ = ν := mu_unique p (h5 _ p a2 m0) a5 b2
    subst this
    have : R = R' := nat_eq (by rw [abs_le] at a4 b1; rw [abs_lt]; constructor <;> linarith [a4.1, a4.2, b1.1, b1.2])
    subst this
    exact ⟨f, hf, rfl, fK, fun L hL => (hR' L hL).1⟩
  choose! f f1 f2 f3 f4 using br
  have inj : ∀ σ ∈ S, ∀ τ ∈ S, f σ L₃ = f τ L₃ → σ = τ := fun σ hσ τ hτ h => by
    by_contra hne
    exact apart (f σ) (f τ) (f1 σ hσ) (f1 τ hτ) (f3 σ hσ) (f4 σ hσ) (f4 τ hτ) (L₀ := L₄) (by rw [f2 σ hσ, f2 τ hτ]; exact hne) L₃ h23 h
  have maps : ∀ σ ∈ S, f σ L₃ ∈ vf.toFinset := fun σ hσ => by
    rw [Finite.mem_toFinset]
    refine ⟨_, (of_mult hpar (mu0 _ (f1 σ hσ) L₃).1 (mu0 _ (f1 σ hσ) L₃).2).choose_spec, ?_⟩
    have lt4 : f σ L₄ < e L₄ := by
      rw [f2 σ hσ]; exact lt_of_mul_lt_mul_left ((h4 σ hσ).2.1.trans_lt h6) p4.le
    exact stay (cont e he) (cont _ (f1 σ hσ)) h7.le (fun x hx => (apart (f σ) e (f1 σ hσ) he (f3 σ hσ) (f4 σ hσ) le lt4.ne x (h23.trans_le hx)).symm) lt4 L₃ le_rfl
  have := Finset.card_le_card_of_injOn (fun σ => f σ L₃) maps fun σ hσ τ hτ h => inj σ hσ τ hτ h
  omega

end Separation.Lab
