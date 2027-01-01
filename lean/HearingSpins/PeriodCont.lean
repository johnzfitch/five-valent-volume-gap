/-
For Theorem 3.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the solutions of the ordinary equation with fixed data at the point `1`, and
their derivatives, are continuous functions of the parameters `(ρ, E)` and of the point.
-/
import HearingSpins.PeriodCoef
import PhaseRule.ConnectionTrace

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

variable {m n lam : ℝ}

/-- The coefficient depends uniformly continuously on `(ρ, E)` on compact sets. -/
theorem coeff_near {K : Set ℂ} (hK : IsCompact K) (m n lam : ℝ) (p₀ : ℝ × ℂ) :
    ∃ β : ℝ × ℂ → ℝ, Tendsto β (𝓝 p₀) (𝓝 0) ∧ (∀ p, 0 ≤ β p) ∧ ∀ p, ∀ w ∈ K, ‖qL m n lam p.1 p.2 w - qL m n lam p₀.1 p₀.2 w‖ ≤ β p := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℂ => cosh w) (by fun_prop)
  let β : ℝ × ℂ → ℝ := fun p => |lam| * |p.1 - p₀.1| * |B| + |p.1 ^ 2 - p₀.1 ^ 2| * |B| ^ 2 + ‖p.2 - p₀.2‖
  have hc : Continuous β := by fun_prop
  refine ⟨β, by simpa [β] using hc.tendsto p₀, fun p => by positivity, fun p w hw => ?_⟩
  have h1 : ‖cosh w‖ ≤ |B| := (hB w hw).trans (le_abs_self B)
  have e : qL m n lam p.1 p.2 w - qL m n lam p₀.1 p₀.2 w = ((lam : ℂ) * (p.1 - p₀.1 : ℝ) * cosh w + ((p.1 ^ 2 - p₀.1 ^ 2 : ℝ) : ℂ) * cosh w ^ 2 / 2) / 8 + (p.2 - p₀.2) := by
    unfold qL coeff; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [norm_div]
  have h2 : ‖(lam : ℂ) * (p.1 - p₀.1 : ℝ) * cosh w + ((p.1 ^ 2 - p₀.1 ^ 2 : ℝ) : ℂ) * cosh w ^ 2 / 2‖ ≤ |lam| * |p.1 - p₀.1| * |B| + |p.1 ^ 2 - p₀.1 ^ 2| * |B| ^ 2 := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; gcongr
    · rw [norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
      have h3 : |p.1 ^ 2 - p₀.1 ^ 2| * ‖cosh w‖ ^ 2 ≤ |p.1 ^ 2 - p₀.1 ^ 2| * |B| ^ 2 := by gcongr
      have h4 : 0 ≤ |p.1 ^ 2 - p₀.1 ^ 2| * ‖cosh w‖ ^ 2 := by positivity
      rw [show ‖(2 : ℂ)‖ = 2 by simp]; linarith
  have h5 : (0 : ℝ) ≤ ‖(lam : ℂ) * (p.1 - p₀.1 : ℝ) * cosh w + ((p.1 ^ 2 - p₀.1 ^ 2 : ℝ) : ℂ) * cosh w ^ 2 / 2‖ := norm_nonneg _
  rw [show ‖(8 : ℂ)‖ = 8 by simp]; linarith

/-- The solutions with fixed data at `1` converge uniformly on compact convex sets. -/
theorem fund_near {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K) (hs : K ⊆ RH) (h1 : ((1 : ℝ) : ℂ) ∈ K) (m n lam : ℝ) (a b : ℂ) (p₀ : ℝ × ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, ∀ w ∈ K, dat (fun w => fund m n lam one_pos p.1 p.2 a b w - fund m n lam one_pos p₀.1 p₀.2 a b w) w ≤ ε := by
  obtain ⟨β, hβ, hβ0, hb⟩ := coeff_near hK m n lam p₀
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((qL_diff m n lam p₀.1 p₀.2).continuousOn.mono hs)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (f := fun w : ℂ => w - ((1 : ℝ) : ℂ)) (by fun_prop)
  have spec := fun p : ℝ × ℂ => fund_spec m n lam one_pos p.1 p.2 a b
  set D := dat (fund m n lam one_pos p₀.1 p₀.2 a b) ((1 : ℝ) : ℂ)
  have hD : 0 ≤ D := dat_nonneg _ _
  set G := gc |R| (|M| + 1)
  have hlim : Tendsto (fun p => G ^ 2 * (0 + β p * D)) (𝓝 p₀) (𝓝 0) := by simpa using ((hβ.mul_const D).const_add 0).const_mul (G ^ 2)
  filter_upwards [hβ.eventually (gt_mem_nhds one_pos), hlim.eventually (gt_mem_nhds hε)] with p h2 h3 w hw
  have hseg : segment ℝ ((1 : ℝ) : ℂ) w ⊆ K := hc.segment_subset h1 hw
  have h4 : ∀ z ∈ segment ℝ ((1 : ℝ) : ℂ) w, ‖qL m n lam p₀.1 p₀.2 z‖ ≤ |M| + 1 := fun z hz => (hM z (hseg hz)).trans (by linarith [le_abs_self M])
  have h5 : ∀ z ∈ segment ℝ ((1 : ℝ) : ℂ) w, ‖qL m n lam p.1 p.2 z‖ ≤ |M| + 1 := fun z hz => by
    have := norm_add_le (qL m n lam p.1 p.2 z - qL m n lam p₀.1 p₀.2 z) (qL m n lam p₀.1 p₀.2 z)
    rw [sub_add_cancel] at this
    linarith [hb p z (hseg hz), hM z (hseg hz), le_abs_self M]
  have h6 := sol_diff (spec p).1 (spec p₀).1 (hs h1) (hs hw) (by positivity) (hβ0 p) h5 h4 (fun z hz => hb p z (hseg hz)) (right_mem_segment ℝ _ _)
  have h7 : dat (fun w => fund m n lam one_pos p.1 p.2 a b w - fund m n lam one_pos p₀.1 p₀.2 a b w) ((1 : ℝ) : ℂ) = 0 := by
    unfold dat
    beta_reduce
    rw [deriv_sub' (spec p).1.1 (spec p₀).1.1 (hs h1), (spec p).2.1, (spec p).2.2, (spec p₀).2.1, (spec p₀).2.2]; simp
  rw [h7] at h6
  refine h6.trans (le_trans ?_ h3.le)
  have h8 : gc ‖w - ((1 : ℝ) : ℂ)‖ (|M| + 1) ≤ G := by
    have := (hR w hw).trans (le_abs_self R)
    show (1 + _) * Real.exp _ ≤ (1 + |R|) * Real.exp (|R| * (1 + (|M| + 1)))
    gcongr
  have h9 := (gc_pos (l := ‖w - ((1 : ℝ) : ℂ)‖) (M := |M| + 1) (norm_nonneg _)).le
  have := mul_nonneg (hβ0 p) hD
  gcongr

/-- A family of functions on the right half-plane that is continuous together with its derivative, jointly in the parameter and the point. -/
def Cont {P : Type*} [TopologicalSpace P] (y : P → ℂ → ℂ) : Prop :=
  ContinuousOn (fun q : P × ℂ => y q.1 q.2) (univ ×ˢ RH) ∧ ContinuousOn (fun q : P × ℂ => deriv (y q.1) q.2) (univ ×ˢ RH)

theorem fund_cont (m n lam : ℝ) (a b : ℂ) : Cont fun p : ℝ × ℂ => fund m n lam one_pos p.1 p.2 a b := by
  have spec := fun p : ℝ × ℂ => fund_spec m n lam one_pos p.1 p.2 a b
  have key : ∀ (p₀ : ℝ × ℂ) (w₀ : ℂ), w₀ ∈ RH → ∀ ε > 0, ∀ᶠ q : (ℝ × ℂ) × ℂ in 𝓝 (p₀, w₀),
      dat (fun w => fund m n lam one_pos q.1.1 q.1.2 a b w - fund m n lam one_pos p₀.1 p₀.2 a b w) q.2 ≤ ε := fun p₀ w₀ hw₀ ε hε => by
    have hre : 0 < w₀.re := hw₀
    let K : Set ℂ := Icc (min 1 (w₀.re / 2)) (max 1 (w₀.re + 1)) ×ℂ Icc (-(|w₀.im| + 1)) (|w₀.im| + 1)
    have hK : K ∈ 𝓝 w₀ := by
      have h3 : ∀ᶠ w : ℂ in 𝓝 w₀, w.re ∈ Icc (min 1 (w₀.re / 2)) (max 1 (w₀.re + 1)) :=
        continuous_re.continuousAt.eventually (Icc_mem_nhds ((min_le_right _ _).trans_lt (half_lt_self hre)) ((lt_add_one _).trans_le (le_max_right _ _)))
      have h4 : ∀ᶠ w : ℂ in 𝓝 w₀, w.im ∈ Icc (-(|w₀.im| + 1)) (|w₀.im| + 1) :=
        continuous_im.continuousAt.eventually (Icc_mem_nhds (by linarith [neg_abs_le w₀.im]) (by linarith [le_abs_self w₀.im]))
      filter_upwards [h3, h4] with w h5 h6 using ⟨h5, h6⟩
    have h2 := fund_near (K := K) (isCompact_Icc.reProdIm isCompact_Icc) (((convex_Icc _ _).linear_preimage reLm).inter ((convex_Icc _ _).linear_preimage imLm))
      (fun w hw => (lt_min one_pos (half_pos hre)).trans_le hw.1.1)
      ⟨by simp, by simp; constructor <;> linarith [abs_nonneg w₀.im]⟩ m n lam a b p₀ hε
    rw [nhds_prod_eq]
    filter_upwards [h2.prod_mk hK] with q hq
    exact hq.1 _ hq.2
  have lim : ∀ (X : ℝ × ℂ → ℂ → ℂ), (∀ p, ContinuousOn (X p) RH) → (∀ p₀ : ℝ × ℂ, ∀ w₀ ∈ RH, ∀ ε > 0, ∀ᶠ q : (ℝ × ℂ) × ℂ in 𝓝 (p₀, w₀), ‖X q.1 q.2 - X p₀ q.2‖ ≤ ε) →
      ContinuousOn (fun q : (ℝ × ℂ) × ℂ => X q.1 q.2) (univ ×ˢ RH) := by
    rintro X h1 h2 ⟨p₀, w₀⟩ ⟨-, hw₀⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h3 : Tendsto (fun q : (ℝ × ℂ) × ℂ => X q.1 q.2 - X p₀ q.2) (𝓝 (p₀, w₀)) (𝓝 0) :=
      Metric.tendsto_nhds.2 fun ε hε => (h2 p₀ w₀ hw₀ (ε / 2) (half_pos hε)).mono fun q hq => by rw [dist_zero_right]; linarith
    have h4 : Tendsto (fun q : (ℝ × ℂ) × ℂ => X p₀ q.2) (𝓝 (p₀, w₀)) (𝓝 (X p₀ w₀)) :=
      ((h1 p₀).continuousAt (isOpen_RH.mem_nhds hw₀)).tendsto.comp continuousAt_snd
    have h5 := h3.add h4
    simp only [sub_add_cancel, zero_add] at h5
    exact h5
  refine ⟨lim _ (fun p => (spec p).1.1.continuousOn) fun p₀ w₀ hw₀ ε hε => (key p₀ w₀ hw₀ ε hε).mono fun q hq => (norm_le_dat (fun w => fund m n lam one_pos q.1.1 q.1.2 a b w - fund m n lam one_pos p₀.1 p₀.2 a b w) q.2).trans hq,
    lim (fun p => deriv (fund m n lam one_pos p.1 p.2 a b)) (fun p => ((spec p).1.1.deriv isOpen_RH).continuousOn) fun p₀ w₀ hw₀ ε hε => ?_⟩
  have h6 : ∀ᶠ q : (ℝ × ℂ) × ℂ in 𝓝 (p₀, w₀), q.2 ∈ RH := continuousAt_snd.eventually (isOpen_RH.mem_nhds hw₀)
  filter_upwards [key p₀ w₀ hw₀ ε hε, h6] with q hq hw
  have := (norm_deriv_le_dat _ _).trans hq
  rwa [deriv_sub' (spec q.1).1.1 (spec p₀).1.1 hw] at this

/-! ### Solutions with a multiplier -/

/-- The data at `1` of a solution with the multiplier `ν'`, `ν ν' = 1`: the image of `e` under the propagator minus `ν`. -/
noncomputable def ex (m n lam : ℝ) (e : ℂ × ℂ) (q : (ℝ × ℂ) × ℂ) : ℂ :=
  (fund m n lam one_pos q.1.1 q.1.2 1 0 (((1 : ℝ) : ℂ) + per) - q.2) * e.1 + fund m n lam one_pos q.1.1 q.1.2 0 1 (((1 : ℝ) : ℂ) + per) * e.2
noncomputable def ey (m n lam : ℝ) (e : ℂ × ℂ) (q : (ℝ × ℂ) × ℂ) : ℂ :=
  deriv (fund m n lam one_pos q.1.1 q.1.2 1 0) (((1 : ℝ) : ℂ) + per) * e.1 + (deriv (fund m n lam one_pos q.1.1 q.1.2 0 1) (((1 : ℝ) : ℂ) + per) - q.2) * e.2

/-- The solution with these data. -/
noncomputable def eig (m n lam : ℝ) (e : ℂ × ℂ) (q : (ℝ × ℂ) × ℂ) (w : ℂ) : ℂ :=
  ex m n lam e q * fund m n lam one_pos q.1.1 q.1.2 1 0 w + ey m n lam e q * fund m n lam one_pos q.1.1 q.1.2 0 1 w

theorem Cont.at {P : Type*} [TopologicalSpace P] {y : P → ℂ → ℂ} (h : Cont y) {w : ℂ} (hw : w ∈ RH) : Continuous (fun p => y p w) ∧ Continuous fun p => deriv (y p) w :=
  ⟨h.1.comp_continuous (f := fun p : P => (p, w)) (by fun_prop) fun p => ⟨mem_univ _, hw⟩, h.2.comp_continuous (f := fun p : P => (p, w)) (by fun_prop) fun p => ⟨mem_univ _, hw⟩⟩

variable (m n lam) in
theorem ex_cont (e : ℂ × ℂ) : Continuous (ex m n lam e) ∧ Continuous (ey m n lam e) := by
  have hp := per_mem (real_mem one_pos)
  obtain ⟨a1, a2⟩ := (fund_cont m n lam 1 0).at hp
  obtain ⟨b1, b2⟩ := (fund_cont m n lam 0 1).at hp
  exact ⟨(((a1.comp continuous_fst).sub continuous_snd).mul continuous_const).add ((b1.comp continuous_fst).mul continuous_const),
    ((a2.comp continuous_fst).mul continuous_const).add (((b2.comp continuous_fst).sub continuous_snd).mul continuous_const)⟩

theorem eig_sol (e : ℂ × ℂ) (q : (ℝ × ℂ) × ℂ) : Sol (qL m n lam q.1.1 q.1.2) (eig m n lam e q) :=
  (fund_spec m n lam one_pos q.1.1 q.1.2 1 0).1.comb (fund_spec m n lam one_pos q.1.1 q.1.2 0 1).1 _ _

theorem eig_data (e : ℂ × ℂ) (q : (ℝ × ℂ) × ℂ) : eig m n lam e q ((1 : ℝ) : ℂ) = ex m n lam e q ∧ deriv (eig m n lam e q) ((1 : ℝ) : ℂ) = ey m n lam e q := by
  obtain ⟨h1, h2, h3⟩ := fund_spec m n lam one_pos q.1.1 q.1.2 1 0
  obtain ⟨k1, k2, k3⟩ := fund_spec m n lam one_pos q.1.1 q.1.2 0 1
  constructor
  · unfold eig; rw [h2, k2]; ring
  · unfold eig; rw [deriv_comb h1.1 k1.1 _ _ (real_mem one_pos), h3, k3]; ring

variable (m n lam) in
theorem eig_cont (e : ℂ × ℂ) : Cont (eig m n lam e) := by
  obtain ⟨c1, c2⟩ := ex_cont m n lam e
  have hm : MapsTo (fun q : ((ℝ × ℂ) × ℂ) × ℂ => (q.1.1, q.2)) (univ ×ˢ RH) (univ ×ˢ RH) := fun q hq => ⟨mem_univ _, hq.2⟩
  have hf : Continuous fun q : ((ℝ × ℂ) × ℂ) × ℂ => (q.1.1, q.2) := by fun_prop
  have a := fund_cont m n lam 1 0
  have b := fund_cont m n lam 0 1
  constructor
  · exact ((c1.comp continuous_fst).continuousOn.mul (a.1.comp hf.continuousOn hm)).add ((c2.comp continuous_fst).continuousOn.mul (b.1.comp hf.continuousOn hm))
  · refine (((c1.comp continuous_fst).continuousOn.mul (a.2.comp hf.continuousOn hm)).add ((c2.comp continuous_fst).continuousOn.mul (b.2.comp hf.continuousOn hm))).congr
      fun q hq => ?_
    exact deriv_comb (fund_spec m n lam one_pos q.1.1.1 q.1.1.2 1 0).1.1 (fund_spec m n lam one_pos q.1.1.1 q.1.1.2 0 1).1.1 _ _ hq.2

theorem eig_mult {e : ℂ × ℂ} {ρ : ℝ} {E μ μ' : ℂ} (hμμ : μ * μ' = 1) (h : TR m n lam one_pos ρ E = μ + μ') : HasMultiplier μ (eig m n lam e ((ρ, E), μ')) := by
  have hsm := real_mem one_pos
  obtain ⟨h1, h2, h3⟩ := fund_spec m n lam one_pos ρ E 1 0
  obtain ⟨k1, k2, k3⟩ := fund_spec m n lam one_pos ρ E 0 1
  have hdet := wronskian_const isOpen_RH convex_RH.isPreconnected h1.1 k1.1 h1.2 k1.2 (per_mem hsm) hsm
  rw [h2, h3, k2, k3] at hdet
  have hf := eig_sol (m := m) (n := n) (lam := lam) e ((ρ, E), μ')
  obtain ⟨f1, f2⟩ := eig_data (m := m) (n := n) (lam := lam) e ((ρ, E), μ')
  obtain ⟨a1, a2⟩ := fund_comb one_pos hf
  rw [f1, f2] at a1 a2
  have ht : Sol (qL m n lam ρ E) fun w => eig m n lam e ((ρ, E), μ') (w + per) := by
    have := hf.translate per_re.ge
    simpa only [qL_per] using this
  unfold TR at h
  refine fun w hw => Sol.unique (qL_diff m n lam ρ E) ht (hf.smul μ) hsm ?_ ?_ hw
  · simp only [f1]; rw [a1]
    unfold ex ey
    simp only
    linear_combination (-e.1) * hdet + (fund m n lam one_pos ρ E 1 0 (((1 : ℝ) : ℂ) + per) * e.1 + fund m n lam one_pos ρ E 0 1 (((1 : ℝ) : ℂ) + per) * e.2) * h + e.1 * hμμ
  · rw [deriv_comp_add_const, deriv_smul, f2, a2]
    unfold ex ey
    simp only
    linear_combination (-e.2) * hdet + (deriv (fund m n lam one_pos ρ E 1 0) (((1 : ℝ) : ℂ) + per) * e.1 + deriv (fund m n lam one_pos ρ E 0 1) (((1 : ℝ) : ℂ) + per) * e.2) * h + e.2 * hμμ

/-- The data are not zero for a suitable `e`. -/
theorem exists_dir {ρ : ℝ} {E μ μ' : ℂ} (hne : μ ≠ μ') (h : TR m n lam one_pos ρ E = μ + μ') : ∃ e : ℂ × ℂ, (ex m n lam e ((ρ, E), μ'), ey m n lam e ((ρ, E), μ')) ≠ 0 := by
  by_contra! h0
  have h1 := (Prod.mk_eq_zero.1 (h0 (1, 0))).1
  have h2 := (Prod.mk_eq_zero.1 (h0 (0, 1))).2
  unfold ex at h1
  unfold ey at h2
  unfold TR at h
  simp only at h1 h2
  exact hne (by linear_combination -h + h1 + h2)

end HearingSpins.Period
