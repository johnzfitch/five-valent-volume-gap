/-
The corner with two zero traces, part 18: the pairs of `ψ I h`, `ψ(s, t) = θ(s) θ(t) η(s t)`, belong to the graph of the test functions, for every
`h` of the weighted space.
-/
import HalfStrip.CornerEta

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- The coefficients of `ℒ(ψ I h)` in terms of `h` and its primitives. -/
noncomputable def coV (m n lam c : ℝ) (θ η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 2 * psST θ η p + potential m n lam c p * ps0 θ η p

/-- Bounded coefficients that vanish where `s t` is small are admissible. -/
theorem Co.of_bounded {w : ℝ → ℝ} {δ ρ M : ℝ} (hδ : 0 < δ) (hρ1 : ρ ≤ 1) (hw : ∀ p, 0 < p → p ≤ 1 → 1 ≤ w p) {g₁ g₂ g₃ g₄ : ℝ × ℝ → ℝ}
    (m1 : Measurable g₁) (m2 : Measurable g₂) (m3 : Measurable g₃) (m4 : Measurable g₄)
    (hw0 : ∀ p, 0 < p → 0 < w p)
    (hz : ∀ p ∈ strip, ¬(p ∈ box ρ ρ ∧ δ ≤ p.1 * p.2) → g₁ p = 0 ∧ g₂ p = 0 ∧ g₃ p = 0 ∧ g₄ p = 0)
    (hb : ∀ p ∈ box ρ ρ, δ ≤ p.1 * p.2 → |g₁ p| ≤ M ∧ |g₂ p| ≤ M ∧ |g₃ p| ≤ M ∧ |g₄ p| ≤ M) :
    Co w (M ^ 2 / δ) g₁ g₂ g₃ g₄ := by
  have key : ∀ (g : ℝ × ℝ → ℝ) (v : ℝ × ℝ → ℝ), (∀ p ∈ strip, ¬(p ∈ box ρ ρ ∧ δ ≤ p.1 * p.2) → g p = 0) →
      (∀ p ∈ box ρ ρ, δ ≤ p.1 * p.2 → |g p| ≤ M) → (∀ p ∈ strip, 0 ≤ v p) → (∀ p ∈ box ρ ρ, δ ≤ p.1 * p.2 → δ ≤ v p) →
      ∀ p ∈ strip, g p ^ 2 ≤ M ^ 2 / δ * v p := fun g v h1 h2 h3 h4 p hp => by
    by_cases h : p ∈ box ρ ρ ∧ δ ≤ p.1 * p.2
    · have h5 : g p ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h2 p h.1 h.2) 2
      calc g p ^ 2 ≤ M ^ 2 := h5
        _ = M ^ 2 / δ * δ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (h4 p h.1 h.2) (by positivity)
    · rw [h1 p hp h, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (h3 p hp)
  have q1 : ∀ p ∈ strip, 0 < p.1 ∧ 0 < p.2 ∧ 0 < w (p.1 * p.2) := fun p hp => ⟨hp.1, hp.2.1, hw0 _ (mul_pos hp.1 hp.2.1)⟩
  have q2 : ∀ p ∈ box ρ ρ, 0 < p.1 ∧ 0 < p.2 ∧ p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ 1 ≤ w (p.1 * p.2) := fun p hp =>
    ⟨hp.1.1, hp.2.1, hp.1.2.trans hρ1, hp.2.2.trans hρ1, hw _ (mul_pos hp.1.1 hp.2.1)
      ((mul_le_of_le_one_left hp.2.1.le (hp.1.2.trans hρ1)).trans (hp.2.2.trans hρ1))⟩
  refine ⟨m1, m2, m3, m4, key g₁ _ (fun p hp h => (hz p hp h).1) (fun p hp h => (hb p hp h).1) (fun p hp => ?_) (fun p hp h => ?_),
    key g₂ _ (fun p hp h => (hz p hp h).2.1) (fun p hp h => (hb p hp h).2.1) (fun p hp => ?_) (fun p hp h => ?_),
    key g₃ _ (fun p hp h => (hz p hp h).2.2.1) (fun p hp h => (hb p hp h).2.2.1) (fun p hp => ?_) (fun p hp h => ?_),
    key g₄ _ (fun p hp h => (hz p hp h).2.2.2) (fun p hp h => (hb p hp h).2.2.2) (fun p hp => ?_) (fun p hp h => ?_)⟩
  · obtain ⟨a, b, d⟩ := q1 p hp; unfold den; positivity
  · obtain ⟨a, b, a', b', d⟩ := q2 p hp
    exact h.trans (le_mul_of_one_le_left (by positivity) d)
  · obtain ⟨a, b, d⟩ := q1 p hp; positivity
  · obtain ⟨a, b, a', b', d⟩ := q2 p hp
    have : p.1 * p.2 ≤ p.2 / p.1 := by rw [le_div_iff₀ a]; nlinarith [mul_pos a b]
    exact (h.trans this).trans (le_mul_of_one_le_left (by positivity) d)
  · obtain ⟨a, b, d⟩ := q1 p hp; positivity
  · obtain ⟨a, b, a', b', d⟩ := q2 p hp
    have : p.1 * p.2 ≤ p.1 / p.2 := by rw [le_div_iff₀ b]; nlinarith [mul_pos a b]
    exact (h.trans this).trans (le_mul_of_one_le_left (by positivity) d)
  · obtain ⟨a, b, d⟩ := q1 p hp; positivity
  · obtain ⟨a, b, a', b', d⟩ := q2 p hp
    have h1 : p.1 * p.2 ≤ 1 := (mul_le_of_le_one_left b.le a').trans b'
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos a b]

theorem ps_zero {ρ δ : ℝ} (hρ : 0 < ρ) {η : ℝ → ℝ} (hη : ∀ x < δ, η x = 0) {p : ℝ × ℝ} (hp : p ∈ strip)
    (h : ¬(p ∈ box ρ ρ ∧ δ ≤ p.1 * p.2)) :
    ps0 (thr ρ) η p = 0 ∧ psS (thr ρ) η p = 0 ∧ psT (thr ρ) η p = 0 ∧ psST (thr ρ) η p = 0 := by
  have h' : ρ < p.1 ∨ ρ < p.2 ∨ p.1 * p.2 < δ := by
    by_contra h1
    push Not at h1
    exact h ⟨⟨⟨hp.1, h1.1⟩, hp.2.1, h1.2.1⟩, h1.2.2⟩
  have h2 : ∀ x < δ, deriv η x = 0 := fun x hx => deriv_zero_of hη hx
  simp only [ps0, psS, psT, psST]
  rcases h' with h1 | h1 | h1
  · rw [thr_zero hρ h1.le, deriv_thr_zero hρ h1]; simp
  · rw [thr_zero hρ h1.le, deriv_thr_zero hρ h1]; simp
  · rw [hη _ h1, h2 _ h1, deriv_zero_of h2 h1]; simp

theorem continuous_ps {θ η : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hη : ContDiff ℝ ∞ η) :
    Continuous (ps0 θ η) ∧ Continuous (psS θ η) ∧ Continuous (psT θ η) ∧ Continuous (psST θ η) := by
  have h1 := hθ.continuous
  have h2 : Continuous (deriv θ) := hθ.continuous_deriv (by simp)
  have h3 := hη.continuous
  have h4 : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have h5 : Continuous (deriv (deriv η)) := (contDiff_infty_iff_deriv.1 hη).2.continuous_deriv (by simp)
  unfold ps0 psS psT psST
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩

/-- The coefficients of `ψ I h` and of `ℒ(ψ I h)` are admissible. -/
theorem co_ps (m n lam c : ℝ) {w : ℝ → ℝ} {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw : ∀ p, 0 < p → p ≤ 1 → 1 ≤ w p)
    (hw0 : ∀ p, 0 < p → 0 < w p) {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η) (hη : ∀ x < δ, η x = 0) :
    ∃ A, 0 ≤ A ∧ Co w A (fun _ => 0) (fun _ => 0) (fun _ => 0) (ps0 (thr ρ) η) ∧
      Co w A (fun p => 2 * ps0 (thr ρ) η p) (fun p => 2 * psS (thr ρ) η p) (fun p => 2 * psT (thr ρ) η p) (coV m n lam c (thr ρ) η) := by
  have hθ : ContDiff ℝ ∞ (thr ρ) := contDiff_thr ρ (k := ⊤)
  obtain ⟨c0, cS, cT, cST⟩ := continuous_ps hθ hηs
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M0, h0⟩ := hK.exists_bound_of_continuousOn c0.continuousOn
  obtain ⟨MS, hS⟩ := hK.exists_bound_of_continuousOn cS.continuousOn
  obtain ⟨MT, hT⟩ := hK.exists_bound_of_continuousOn cT.continuousOn
  obtain ⟨MM, hM⟩ := hK.exists_bound_of_continuousOn cST.continuousOn
  obtain ⟨D, hD0, hD⟩ := potential_bound m n lam c
  set V₀ := 2 * (D + |4 * m ^ 2 - 1| * (1 / δ)) with hV₀
  have hV0 : 0 ≤ V₀ := by positivity
  have hV : ∀ p ∈ box ρ ρ, δ ≤ p.1 * p.2 → |potential m n lam c p| ≤ V₀ := fun p hp h => by
    have a := hp.1.1
    have b := hp.2.1
    have e := hD p (box_mono hρ1 hρ1 hp)
    have e1 : cw p ≤ 1 / δ := by
      rw [cw, div_le_div_iff₀ (by positivity) hδ]
      have : p.1 * p.2 ≤ p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg (p.1 - p.2)]
      have h12 := mul_pos a b
      nlinarith [mul_le_mul this this h12.le (by positivity)]
    have e2 : |(4 * m ^ 2 - 1) * cw p| ≤ |4 * m ^ 2 - 1| * (1 / δ) := by
      rw [abs_mul, abs_of_nonneg (cw_nonneg a.le b.le)]; gcongr
    have e3 : potential m n lam c p = 2 * ((potential m n lam c p / 2 + (4 * m ^ 2 - 1) * cw p) - (4 * m ^ 2 - 1) * cw p) := by ring
    rw [e3, abs_mul, abs_two, hV₀]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add e e2)) two_pos.le
  set M := 2 * (|M0| + |MS| + |MT| + |MM|) + V₀ * |M0| with hMd
  have hM' : ∀ p ∈ box ρ ρ, |ps0 (thr ρ) η p| ≤ |M0| ∧ |psS (thr ρ) η p| ≤ |MS| ∧ |psT (thr ρ) η p| ≤ |MT| ∧ |psST (thr ρ) η p| ≤ |MM| :=
    fun p hp => by
      have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨⟨hp.1.1.le, hp.1.2.trans hρ1⟩, hp.2.1.le, hp.2.2.trans hρ1⟩
      exact ⟨(h0 p hp').trans (le_abs_self _), (hS p hp').trans (le_abs_self _), (hT p hp').trans (le_abs_self _), (hM p hp').trans (le_abs_self _)⟩
  have b0 := abs_nonneg M0
  have bS := abs_nonneg MS
  have bT := abs_nonneg MT
  have bM := abs_nonneg MM
  have bV := mul_nonneg hV0 b0
  have mV := measurable_potential m n lam c
  have m0 := c0.measurable
  have mM := cST.measurable
  refine ⟨M ^ 2 / δ, by positivity, .of_bounded hδ hρ1 hw measurable_const measurable_const measurable_const m0 hw0
    (fun p hp h => ⟨rfl, rfl, rfl, (ps_zero hρ hη hp h).1⟩) (fun p hp h => ?_),
    .of_bounded hδ hρ1 hw (m0.const_mul 2) (cS.measurable.const_mul 2) (cT.measurable.const_mul 2) (by unfold coV; fun_prop) hw0
    (fun p hp h => ?_) (fun p hp h => ?_)⟩
  · have := (hM' p hp).1
    simp only [abs_zero]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨z0, zS, zT, zM⟩ := ps_zero hρ hη hp h
    simp only [coV, z0, zS, zT, zM, mul_zero, add_zero, and_self]
  · obtain ⟨z0, zS, zT, zM⟩ := hM' p hp
    have hv := hV p hp h
    simp only [abs_mul, abs_two]
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rw [coV]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    have := mul_le_mul hv z0 (abs_nonneg _) hV0
    linarith

/-- The pairs of the products `ψ A(s) B(t)` belong to the graph. -/
theorem test_mem {m n lam c : ℝ} {closed : Prop} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η) {k : ℕ} {s t : ℝ}
    {q : H × H} {u : ℝ × ℝ → ℝ} (hu : ∀ᵐ p ∂volume.restrict quad, u p = bump k s p.1 * bump k t p.2)
    (h1 : q.1 =ᵐ[volume.restrict strip] lin4 (fun _ => 0) (fun _ => 0) (fun _ => 0) (ps0 (thr ρ) η) u)
    (h2 : q.2 =ᵐ[volume.restrict strip] lin4 (fun p => 2 * ps0 (thr ρ) η p) (fun p => 2 * psS (thr ρ) η p) (fun p => 2 * psT (thr ρ) η p)
      (coV m n lam c (thr ρ) η) u) : q ∈ stripGraph m n lam c closed := by
  have hpi := Real.pi_gt_three
  have hθ : ContDiff ℝ ∞ (thr ρ) := contDiff_thr ρ (k := ⊤)
  have hA := contDiff_bumpPrim k s
  have hB := contDiff_bumpPrim k t
  have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
  have hd : ∀ p ∈ quad, dprim u p = bumpPrim k s p.1 * bumpPrim k t p.2 := fun p hp => by rw [dprim_congr_quad hu p, dprim_bump hp]
  have e0 : ∀ p ∈ quad, sprim (fun p => bump k s p.1 * bump k t p.2) p = bumpPrim k s p.1 * bump k t p.2 := fun p hp => by
    rw [bumpPrim, intervalIntegral.integral_of_le (le_of_lt hp.1)]; exact integral_mul_const (bump k t p.2) (bump k s)
  have e1 : ∀ p ∈ quad, tprimC (fun p => bump k s p.1 * bump k t p.2) p = bump k s p.1 * bumpPrim k t p.2 := fun p hp => by
    rw [bumpPrim, intervalIntegral.integral_of_le (le_of_lt hp.2)]; exact integral_const_mul (bump k s p.1) (bump k t)
  have hs : ∀ᵐ p ∂volume.restrict quad, sprim u p = sprim (fun p => bump k s p.1 * bump k t p.2) p := ae_quad fun S T => sprim_congr (ae_box hu S T)
  have ht : ∀ᵐ p ∂volume.restrict quad, tprimC u p = tprimC (fun p => bump k s p.1 * bump k t p.2) p := ae_quad fun S T =>
    (mp_swap_box S T).quasiMeasurePreserving.ae (sprim_congr (h := fun q => u q.swap) (h' := fun q => bump k s q.swap.1 * bump k t q.swap.2)
      ((mp_swap_box T S).quasiMeasurePreserving.ae (ae_box hu S T)))
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨fun p => ps0 (thr ρ) η p * (bumpPrim k s p.1 * bumpPrim k t p.2),
    ⟨?_, ⟨ρ, fun p _ hp => ?_⟩, ⟨1 / (k + 1), hk, fun p _ hp => ?_⟩, fun x _ => ?_, fun x _ => ?_, fun _ x _ => ?_⟩, ?_, ?_⟩)
  · unfold ps0
    exact (((hθ.comp contDiff_fst).mul (hθ.comp contDiff_snd)).mul (hηs.comp (contDiff_fst.mul contDiff_snd))).mul
      ((hA.comp contDiff_fst).mul (hB.comp contDiff_snd))
  · simp only [ps0]; rw [thr_zero hρ hp]; ring
  · have h3 : ∀ x : ℝ, dist p (0, x) < 1 / (k + 1) → p.1 ≤ 1 / (k + 1) := fun x hx => by
      have : |p.1 - 0| ≤ dist p (0, x) := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have := (abs_lt.1 (this.trans_lt hx)).2
      linarith
    simp only; rw [bumpPrim_zero (hp.elim (h3 _) (h3 _))]; ring
  · simp only; rw [bumpPrim_zero (x := 0) hk.le]; ring
  · simp only; rw [bumpPrim_zero (s := t) (x := 0) hk.le]; ring
  · simp only [ps0]; rw [thr_zero (x := Real.pi) hρ (by linarith)]; ring
  · filter_upwards [h1, ae_strip_mem] with p a1 a2
    rw [a1, lin4, hd p (strip_subset_quad a2)]; ring
  · filter_upwards [h2, ae_strip_mem, ae_mono strip_le_quad hu, ae_mono strip_le_quad hs, ae_mono strip_le_quad ht] with p a1 a2 a3 a4 a5
    have hq := strip_subset_quad a2
    rw [a1, lin4, hd p hq, a3, a4, a5, e0 p hq, e1 p hq, stripL, deriv_psi hθ hηs hA hB p, deriv_bumpPrim, deriv_bumpPrim, coV]; ring

/-- **The pairs of `ψ I h` belong to the graph.** -/
theorem graph_psi {m n lam c : ℝ} {closed : Prop} {γ : ℝ} {w : ℝ → ℝ} (hw2 : Wt2 γ w) {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hw : ∀ p, 0 < p → p ≤ 1 → 1 ≤ w p) {η : ℝ → ℝ} (hηs : ContDiff ℝ ∞ η) (hη : ∀ x < δ, η x = 0) {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (nu w)) :
    ∃ q ∈ stripGraph m n lam c closed, q.1 =ᵐ[volume.restrict strip] lin4 (fun _ => 0) (fun _ => 0) (fun _ => 0) (ps0 (thr ρ) η) h ∧
      q.2 =ᵐ[volume.restrict strip] lin4 (fun p => 2 * ps0 (thr ρ) η p) (fun p => 2 * psS (thr ρ) η p) (fun p => 2 * psT (thr ρ) η p)
        (coV m n lam c (thr ρ) η) h := by
  obtain ⟨A, hA, c1, c2⟩ := co_ps m n lam c hδ hρ hρ1 hw hw2.pos' hηs hη
  obtain ⟨Ψ₁, h1⟩ := c1.exists_clm hw2 hA
  obtain ⟨Ψ₂, h2⟩ := c2.exists_clm hw2 hA
  have htop : (stripGraph m n lam c closed).comap (Ψ₁.prod Ψ₂).toLinearMap = ⊤ := by
    refine hw2.top_of_bumps ((Submodule.isClosed_topologicalClosure _).preimage (Ψ₁.prod Ψ₂).continuous) fun k s t => ?_
    exact test_mem hρ hρ1 hηs (hw2.ae_iff.1 (hw2.memLp_bump k s t).coeFn_toLp) (h1 _) (h2 _)
  have hmem : hh.toLp h ∈ (stripGraph m n lam c closed).comap (Ψ₁.prod Ψ₂).toLinearMap := htop ▸ Submodule.mem_top
  exact ⟨(Ψ₁ (hh.toLp h), Ψ₂ (hh.toLp h)), hmem, (h1 _).trans (lin4_congr hw2 hh.coeFn_toLp), (h2 _).trans (lin4_congr hw2 hh.coeFn_toLp)⟩

end HalfStrip.Corner
