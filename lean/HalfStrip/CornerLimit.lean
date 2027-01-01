/-
The corner with two zero traces, part 20: the localised pair belongs to the graph.
-/
import HalfStrip.CornerFinal

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

theorem norm_toLp_le {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict strip)) {A : ℝ} (hA : 0 ≤ A)
    (h : ∫⁻ p in strip, ENNReal.ofReal (f p ^ 2) ≤ ENNReal.ofReal A) : ‖hf.toLp f‖ ≤ √A := by
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) ?_
  rw [← eLpNorm_two_sq hf.aestronglyMeasurable, ← Real.sq_sqrt hA, ENNReal.ofReal_pow (Real.sqrt_nonneg _)] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

theorem memLp_of_lintegral {f : ℝ × ℝ → ℝ} (hm : AEStronglyMeasurable f (volume.restrict strip)) {A : ℝ}
    (h : ∫⁻ p in strip, ENNReal.ofReal (f p ^ 2) ≤ ENNReal.ofReal A) : MemLp f 2 (volume.restrict strip) := by
  rw [← eLpNorm_two_sq hm] at h
  exact ((ENNReal.pow_lt_top_iff (n := 2)).1 (h.trans_lt ENNReal.ofReal_lt_top)).resolve_right (by norm_num)

/-- The coefficients split into those of the localised pair, multiplied by `η`, and the terms with derivatives of `η`. -/
theorem lin4_split (m n lam c : ℝ) {θ η : ℝ → ℝ} (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lin4 (fun p => 2 * ps0 θ η p) (fun p => 2 * psS θ η p) (fun p => 2 * psT θ η p) (coV m n lam c θ η) h p =
      η (p.1 * p.2) * (2 * cutH θ θ h p + potential m n lam c p * (θ p.1 * θ p.2 * dprim h p)) +
        lin4 (fun _ => 0) (rS θ η) (rT θ η) (rST θ η) h p := by
  simp only [lin4, coV, ps0, psS, psT, psST, rS, rT, rST, cutH]; ring

/-- **The localised pair belongs to the graph.** -/
theorem local_mem {m n lam c : ℝ} {closed : Prop} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {h F : ℝ × ℝ → ℝ} (hi : IntegrableOn h (box ρ ρ))
    (hF : ∀ p ∈ box ρ ρ, F p = dprim h p) {γ₁ K : ℝ} (hγ0 : 0 < γ₁) (hγ1 : γ₁ ≤ 1 / 8) (hK : 0 ≤ K)
    (hstar : ∀ N, 8 ≤ N → ∫⁻ p in quad, ENNReal.ofReal (den (wt 0 γ₁ (1 / 2 - 1 / N)) p * (box ρ ρ).indicator h p ^ 2) ≤ ENNReal.ofReal (K * N ^ 2))
    {q₁ : H × H} (h1 : q₁.1 =ᵐ[volume.restrict strip] fun p => thr ρ p.1 * thr ρ p.2 * F p)
    (h2 : q₁.2 =ᵐ[volume.restrict strip] fun p => 2 * cutH (thr ρ) (thr ρ) h p + potential m n lam c p * (thr ρ p.1 * thr ρ p.2 * F p)) :
    q₁ ∈ stripGraph m n lam c closed := by
  set u := (box ρ ρ).indicator h with hu
  have hum : AEStronglyMeasurable u (volume.restrict quad) :=
    ((aestronglyMeasurable_indicator_iff (measurableSet_box _ _)).2 hi.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  obtain ⟨A, hA0, hA⟩ := co_r hρ hρ1
  set C := 4 * A * (1 + 1 / γ₁ ^ 2 + 1 / γ₁ ^ 2 + 1 / γ₁ ^ 4) * K with hC
  have hC0 : 0 ≤ C := by positivity
  -- outside the box the cutoffs vanish
  have hout : ∀ p ∈ strip, p ∉ box ρ ρ → (thr ρ p.1 = 0 ∧ deriv (thr ρ) p.1 = 0) ∨ (thr ρ p.2 = 0 ∧ deriv (thr ρ) p.2 = 0) := fun p hp hB => by
    have : ρ < p.1 ∨ ρ < p.2 := by
      by_contra h'
      push Not at h'
      exact hB ⟨⟨hp.1, h'.1⟩, hp.2.1, h'.2⟩
    exact this.imp (fun h => ⟨thr_zero hρ h.le, deriv_thr_zero hρ h⟩) fun h => ⟨thr_zero hρ h.le, deriv_thr_zero hρ h⟩
  -- the local pair in terms of `u`
  have e2 : ∀ p ∈ strip, 2 * cutH (thr ρ) (thr ρ) u p + potential m n lam c p * (thr ρ p.1 * thr ρ p.2 * dprim u p) =
      2 * cutH (thr ρ) (thr ρ) h p + potential m n lam c p * (thr ρ p.1 * thr ρ p.2 * F p) := fun p hp => by
    by_cases hB : p ∈ box ρ ρ
    · obtain ⟨a1, a2, a3, a4⟩ := prim_indicator h hB
      rw [cutH, cutH, hu, a1, a2, a3, a4, hF p hB]
    · simp only [cutH]
      rcases hout p hp hB with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> ring
  have e1 : ∀ p ∈ strip, thr ρ p.1 * thr ρ p.2 * dprim u p = thr ρ p.1 * thr ρ p.2 * F p := fun p hp => by
    by_cases hB : p ∈ box ρ ρ
    · rw [hu, (prim_indicator h hB).2.2.2, hF p hB]
    · rcases hout p hp hB with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] <;> ring
  -- the approximating pairs
  have key : ∀ k : ℕ, ∃ q ∈ stripGraph m n lam c closed, ‖q.1 - q₁.1‖ ≤ 2 * ‖q₁.1‖ ∧ ‖q.2 - q₁.2‖ ≤ 2 * ‖q₁.2‖ + √C ∧
      ∀ᵐ p ∂volume.restrict strip, Real.exp (-((k : ℝ) + 8)) < p.1 * p.2 → (q.1 - q₁.1 : H) p = 0 ∧ (q.2 - q₁.2 : H) p = 0 := by
    intro k
    set N : ℝ := (k : ℝ) + 8 with hNd
    have hN : 8 ≤ N := by rw [hNd]; linarith [k.cast_nonneg (α := ℝ)]
    have hN0 : 0 < N := by linarith
    have hN8 : 1 / N ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hN
    have hN1 : 0 < 1 / N := by positivity
    have hw := wt_isWt2 (ε := 0) (γ₁ := γ₁) (γ₂ := 1 / 2 - 1 / N) le_rfl hγ0 (by linarith) (by linarith)
    have huL : MemLp u 2 (nu (wt 0 γ₁ (1 / 2 - 1 / N))) := (hw.memLp_iff hum).2 ((hstar N hN).trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨q, hq, a1, a2⟩ := graph_psi (m := m) (n := n) (lam := lam) (c := c) (closed := closed) hw (Real.exp_pos (-(2 * N))) hρ hρ1
      (fun p hp hp1 => one_le_wt (by linarith) hp hp1) (contDiff_eta hN0) (fun x hx => eta_zero hx.le) huL
    have hco := hA N hN γ₁
    have hAN : 0 ≤ A / N ^ 2 := by positivity
    have hrb : ∫⁻ p in strip, ENNReal.ofReal (lin4 (fun _ => 0) (rS (thr ρ) (eta N)) (rT (thr ρ) (eta N)) (rST (thr ρ) (eta N)) u p ^ 2) ≤
        ENNReal.ofReal C := by
      refine (hco.bound hw hAN huL).trans ((mul_le_mul_right (hstar N hN) _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), hC]
      congr 1; field_simp
    have hrL := memLp_of_lintegral (hco.aesm hw huL) hrb
    set R : H := hrL.toLp _ with hR
    have hRn : ‖R‖ ≤ √C := norm_toLp_le hrL hC0 hrb
    have hη1 : ∀ x, |eta N x - 1| ≤ 2 := fun x => (abs_sub _ _).trans (by rw [abs_one]; linarith [abs_eta_le N x])
    have b1 : ∀ᵐ p ∂volume.restrict strip, (q.1 - q₁.1 : H) p = (eta N (p.1 * p.2) - 1) * q₁.1 p := by
      filter_upwards [a1, h1, Lp.coeFn_sub q.1 q₁.1, ae_strip_mem] with p c1 c2 c3 hp
      rw [c3, Pi.sub_apply, c1, c2, ← e1 p hp, lin4, ps0]; ring
    have b2 : ∀ᵐ p ∂volume.restrict strip, (q.2 - q₁.2 - R : H) p = (eta N (p.1 * p.2) - 1) * q₁.2 p := by
      filter_upwards [a2, h2, Lp.coeFn_sub q.2 q₁.2, Lp.coeFn_sub (q.2 - q₁.2) R, hrL.coeFn_toLp, ae_strip_mem] with p c1 c2 c3 c4 c5 hp
      rw [c4, Pi.sub_apply, c3, Pi.sub_apply, c5, c1, c2, lin4_split, e2 p hp]; ring
    refine ⟨q, hq, ?_, ?_, ?_⟩
    · refine Lp.norm_le_mul_norm_of_ae_le_mul (b1.mono fun p hp => ?_)
      rw [hp, norm_mul]; exact mul_le_mul_of_nonneg_right (hη1 _) (norm_nonneg _)
    · have : ‖q.2 - q₁.2 - R‖ ≤ 2 * ‖q₁.2‖ := Lp.norm_le_mul_norm_of_ae_le_mul (b2.mono fun p hp => by
        rw [hp, norm_mul]; exact mul_le_mul_of_nonneg_right (hη1 _) (norm_nonneg _))
      calc ‖q.2 - q₁.2‖ = ‖(q.2 - q₁.2 - R) + R‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add this hRn)
    · have z1 : ∀ x, Real.exp (-N) < x → deriv (eta N) x = 0 := fun x hx => deriv_zero_of' (fun y hy => eta_one hN0 (le_of_lt hy)) hx
      filter_upwards [b1, b2, Lp.coeFn_sub (q.2 - q₁.2) R, hrL.coeFn_toLp] with p c1 c2 c3 c4 hp
      rw [eta_one hN0 hp.le, sub_self, zero_mul] at c1 c2
      refine ⟨c1, ?_⟩
      have hr0 : lin4 (fun _ => 0) (rS (thr ρ) (eta N)) (rT (thr ρ) (eta N)) (rST (thr ρ) (eta N)) u p = 0 := by
        simp only [lin4, rS, rT, rST, z1 _ hp, deriv_zero_of' z1 hp]; ring
      rw [c3, Pi.sub_apply, c4, hr0, sub_zero] at c2
      exact c2
  choose q hq n1 n2 hz using key
  have hEm : ∀ k : ℕ, MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ≤ Real.exp (-((k : ℝ) + 8))} := fun k => measurableSet_le (by fun_prop) measurable_const
  have hEl : ∀ p ∈ strip, ∀ᶠ k : ℕ in atTop, p ∉ {p : ℝ × ℝ | p.1 * p.2 ≤ Real.exp (-((k : ℝ) + 8))} := fun p hp => by
    have : Tendsto (fun k : ℕ => Real.exp (-((k : ℝ) + 8))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (this.eventually_lt_const (mul_pos hp.1 hp.2.1)).mono fun k hk h' => not_le.2 hk h'
  exact mem_of_weak_seq (Submodule.isClosed_topologicalClosure _) hq
    (weak_zero n1 hEm (fun k => (hz k).mono fun p hp h' => (hp (not_le.1 h')).1) hEl)
    (weak_zero n2 hEm (fun k => (hz k).mono fun p hp h' => (hp (not_le.1 h')).2) hEl)

end HalfStrip.Corner
