/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`): the min-max values over the trial functions converge from above, uniformly
on compact `c`-intervals.
-/
import HalfStrip.TrialsCore
import HalfStrip.TrialsDim

namespace HalfStrip.Trial

open MeasureTheory Set Corner Filter Topology

variable {N D : ℕ} {x : ℕ → ℝ} {P : ℕ → ℝ → ℝ} {lam : ℤ} {c : ℝ}

/-! ### The dependence on `c` -/

theorem hyp_bound {s : ℝ} (hs : 0 ≤ s) : |Real.sinh s| * Real.exp (-s) ≤ 1 ∧ |Real.cosh s| * Real.exp (-s) ≤ 1 := by
  have hx := Real.exp_pos (-s)
  have h1 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : Real.exp (-s) ≤ 1 := (exp_mem hs).2
  rw [abs_of_nonneg (Real.sinh_nonneg_iff.2 hs), abs_of_pos (Real.cosh_pos s), Real.sinh_eq, Real.cosh_eq]
  constructor <;> nlinarith

/-- The change of the potential with `c`, with the weight `x²`. -/
theorem potential_sub (lam c c' : ℝ) {p : ℝ × ℝ} (hp : p ∈ strip) : |(potential 0 (1 / 2) lam c p - potential 0 (1 / 2) lam c' p) *
    Real.exp (-p.1) ^ 2| ≤ |lam| * |c ^ 2 - c' ^ 2| + |c ^ 4 - c' ^ 4| := by
  have hs : 0 ≤ p.1 := le_of_lt hp.1
  obtain ⟨h1, h2⟩ := hyp_bound hs
  have hx := Real.exp_pos (-p.1)
  have h3 : Real.exp (-p.1) ≤ 1 := (exp_mem hs).2
  have e : (potential 0 (1 / 2) lam c p - potential 0 (1 / 2) lam c' p) * Real.exp (-p.1) ^ 2 =
      Real.sinh p.1 * Real.exp (-p.1) * (Real.sin p.2 / 2 * (lam * (c ^ 2 - c' ^ 2) * Real.exp (-p.1) +
        (c ^ 4 - c' ^ 4) * (Real.cosh p.1 * Real.exp (-p.1) * Real.cos p.2))) := by unfold potential; ring
  have a1 : |Real.sinh p.1 * Real.exp (-p.1)| ≤ 1 := by rwa [abs_mul, abs_of_pos hx]
  have a2 : |Real.cosh p.1 * Real.exp (-p.1)| ≤ 1 := by rwa [abs_mul, abs_of_pos hx]
  have a3 : |Real.sin p.2 / 2| ≤ 1 := by rw [abs_div, abs_two]; linarith [Real.abs_sin_le_one p.2]
  have a4 : |lam * (c ^ 2 - c' ^ 2) * Real.exp (-p.1)| ≤ |lam| * |c ^ 2 - c' ^ 2| := by
    rw [abs_mul, abs_mul, abs_of_pos hx]; exact mul_le_of_le_one_right (by positivity) h3
  have a5 : |(c ^ 4 - c' ^ 4) * (Real.cosh p.1 * Real.exp (-p.1) * Real.cos p.2)| ≤ |c ^ 4 - c' ^ 4| := by
    rw [abs_mul, abs_mul (_ * _) (Real.cos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_mul a2 (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  rw [e, abs_mul (_ * _) (_ * _), abs_mul (_ / _)]
  exact (mul_le_of_le_one_left (by positivity) a1).trans ((mul_le_of_le_one_left (abs_nonneg _) a3).trans ((abs_add_le _ _).trans (add_le_add a4 a5)))

/-- For a fixed trial function the graph vector is continuous in `c`. -/
theorem graph_near (hx : Part N x) (hP : Coef N x D P) (lam : ℤ) (c₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ c in 𝓝 c₀, ∀ q q' : H × H,
    q.1 =ᵐ[volume.restrict strip] tr D P → q.2 =ᵐ[volume.restrict strip] stripL 0 (1 / 2) lam c (tr D P) →
      q'.1 =ᵐ[volume.restrict strip] tr D P → q'.2 =ᵐ[volume.restrict strip] stripL 0 (1 / 2) lam c₀ (tr D P) → ‖q - q'‖ ≤ δ := by
  obtain ⟨-, C, hC, hb⟩ := pw_bound orth_sn hx (pw_tr' hP.poly D)
  have hcont : Continuous fun c : ℝ => C * (|(lam : ℝ)| * |c ^ 2 - c₀ ^ 2| + |c ^ 4 - c₀ ^ 4|) := by fun_prop
  have h1 : ∀ᶠ c in 𝓝 c₀, C * (|(lam : ℝ)| * |c ^ 2 - c₀ ^ 2| + |c ^ 4 - c₀ ^ 4|) < δ / 2 :=
    hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [h1] with c hc q q' e1 e2 e3 e4
  have e5 : q.1 = q'.1 := Lp.ext (e1.trans e3.symm)
  set w := C * (|(lam : ℝ)| * |c ^ 2 - c₀ ^ 2| + |c ^ 4 - c₀ ^ 4|) with hw
  have hw0 : 0 ≤ w := by positivity
  refine max_le (by rw [Prod.fst_sub, e5, sub_self, norm_zero]; exact hδ.le) ?_
  have h2 := norm_sq_le (u := q.2 - q'.2) (w := fun _ => w) continuous_const (by
    filter_upwards [Lp.coeFn_sub q.2 q'.2, e2, e4, hb, ae_restrict_mem measurableSet_strip] with p f1 f2 f3 f4 hp
    have hX := Real.exp_pos (-p.1)
    have f5 : (q.2 - q'.2 : H) p = (potential 0 (1 / 2) lam c p - potential 0 (1 / 2) lam c₀ p) * Real.exp (-p.1) ^ 2 *
        ((Real.exp (-p.1) ^ 2)⁻¹ * tr D P p) := by
      refine f1.trans ?_
      rw [Pi.sub_apply, f2, f3, stripL_mixed, stripL_mixed]
      field_simp
      ring
    rw [f5, abs_mul]
    refine (mul_le_mul (potential_sub lam c c₀ hp) f4 (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [hw]; ring)
  have h3 : 1 / 2 * ∫ _ in Ioo 0 Real.pi, w ^ 2 = Real.pi / 2 * w ^ 2 := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le Real.pi_pos.le, sub_zero, smul_eq_mul]; ring
  rw [h3] at h2
  refine abs_le_of_sq_le_sq' (h2.trans ?_) hδ.le |>.2
  have h4 := pow_le_pow_left₀ hw0 hc.le 2
  nlinarith [Real.pi_le_four, sq_nonneg w]

/-! ### Core functions -/

theorem core_zero : IsCore False fun _ => 0 :=
  ⟨contDiff_const, ⟨0, fun _ _ _ => rfl⟩, ⟨1, one_pos, fun _ _ _ => rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun h => h.elim⟩

theorem core_add (F G : ℝ × ℝ → ℝ) (hF : IsCore False F) (hG : IsCore False G) : IsCore False fun p => F p + G p := by
  obtain ⟨a1, ⟨s, a2⟩, ⟨r, hr, a3⟩, a4, a5, -⟩ := hF
  obtain ⟨b1, ⟨t, b2⟩, ⟨r', hr', b3⟩, b4, b5, -⟩ := hG
  refine ⟨a1.add b1, ⟨max s t, fun p hp h => ?_⟩, ⟨min r r', lt_min hr hr', fun p hp h => ?_⟩, fun t ht => ?_, fun s hs => ?_, fun h => h.elim⟩
  · simp only [a2 p hp ((le_max_left _ _).trans h), b2 p hp ((le_max_right _ _).trans h), add_zero]
  · simp only [a3 p hp (h.imp (·.trans_le (min_le_left _ _)) (·.trans_le (min_le_left _ _))),
      b3 p hp (h.imp (·.trans_le (min_le_right _ _)) (·.trans_le (min_le_right _ _))), add_zero]
  · simp only [a4 t ht, b4 t ht, add_zero]
  · simp only [a5 s hs, b5 s hs, add_zero]

theorem core_smul (r : ℝ) (F : ℝ × ℝ → ℝ) (hF : IsCore False F) : IsCore False fun p => r * F p := by
  obtain ⟨a1, ⟨s, a2⟩, ⟨ρ, hρ, a3⟩, a4, a5, -⟩ := hF
  exact ⟨contDiff_const.mul a1, ⟨s, fun p hp h => by simp only [a2 p hp h, mul_zero]⟩, ⟨ρ, hρ, fun p hp h => by simp only [a3 p hp h, mul_zero]⟩,
    fun t ht => by simp only [a4 t ht, mul_zero], fun s hs => by simp only [a5 s hs, mul_zero], fun h => h.elim⟩

/-- The trial functions approximate each vector of the closed graph. -/
theorem graph_dense (N : ℕ) (x : ℕ → ℝ) {q : H × H} (hq : q ∈ stripGraph 0 (1 / 2) lam c False) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℕ → ℝ → ℝ, ∃ D₀, (∀ D ≥ D₀, Coef N x D P) ∧ ∀ D ≥ D₀, ∀ q' : H × H, q'.1 =ᵐ[volume.restrict strip] tr D P →
      q'.2 =ᵐ[volume.restrict strip] stripL 0 (1 / 2) lam c (tr D P) → ‖q' - q‖ ≤ δ := by
  obtain ⟨p, hp, hd⟩ := Metric.mem_closure_iff.1 (show q ∈ closure _ from hq) (δ / 2) (half_pos hδ)
  obtain ⟨F, hF, h1, h2⟩ := (mem_span_testGraph core_zero core_add core_smul fun F hF => contDiff_infty.1 hF.1 2).1 hp
  obtain ⟨P, D₀, h3, h4⟩ := core_near N x hF h1 h2 (half_pos hδ)
  refine ⟨P, D₀, h3, fun D hD q' e1 e2 => ?_⟩
  have h5 := h4 D hD q' e1 e2
  rw [dist_comm, dist_eq_norm] at hd
  calc ‖q' - q‖ = ‖(q' - p) + (p - q)‖ := by rw [sub_add_sub_cancel]
    _ ≤ δ / 2 + δ / 2 := (norm_add_le _ _).trans (add_le_add h5 hd.le)
    _ = δ := add_halves δ

/-! ### The min-max values -/

theorem minMax_strip (hl : Odd lam) (hc : 0 < c) (k : ℕ) :
    minMaxValue (stripGraph 0 (1 / 2) lam c False) k = sigma (0 : ℕ) ((1 : ℕ) / 2) lam (Even 1) c k := by
  have hpar := family_par hl
  have h := (minMaxValue_eq (stripGraph_isClosed _ _ _ _ _) (fun g hg => stripGraph_closable _ _ _ _ _ hg)
    (stripGraph_compactDomain (m := 0) hpar hc) (sigma_isSingularList (m := 0) hpar hc)).2.1 k
  rw [stripGraph_ker hpar hc, zero_add] at h
  rw [← h, ← familyGraph_eq' hc, familyGraph_eq hc]

theorem strip_dim (hl : Odd lam) (hc : 0 < c) (k : ℕ) : ∃ W ≤ stripGraph 0 (1 / 2) lam c False, Module.finrank ℝ W = k := by
  have h := stripGraph_infinite (stripGraph_compactDomain (m := 0) (family_par hl) hc)
  rw [← familyGraph_eq' hc, familyGraph_eq hc] at h
  exact exists_finrank_eq_of_not_finite (fun hfin => h inferInstance) _

/-- The upper bound near one value of `c`. -/
theorem upper_near (hx : Part N x) (hl : Odd lam) {c₀ : ℝ} (hc : 0 < c₀) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀, ∀ᶠ c in 𝓝 c₀, ∀ D ≥ D₀, minMaxValue (trSub hx lam c D) k ≤ minMaxValue (stripGraph 0 (1 / 2) lam c₀ False) k + ε := by
  set G := stripGraph 0 (1 / 2) lam c₀ False with hG
  have h0 : ∀ g, ((0 : H), g) ∈ G → g = 0 := fun g hg => stripGraph_closable _ _ _ _ _ hg
  obtain ⟨y, ⟨hy, W, hW, hd, hb⟩, hy1⟩ := exists_lt_of_csInf_lt (minMaxValue_nonempty h0 (strip_dim hl hc (k + 1)))
    (show minMaxValue G k < minMaxValue G k + ε / 2 by linarith)
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  have h1 : Tendsto (fun η : ℝ => (y + η) / (1 - η)) (𝓝[>] 0) (𝓝 ((y + 0) / (1 - 0))) :=
    ((tendsto_const_nhds.add tendsto_id).div (tendsto_const_nhds.sub tendsto_id) (by norm_num)).mono_left nhdsWithin_le_nhds
  rw [add_zero, sub_zero, div_one] at h1
  obtain ⟨η, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (show y < y + ε / 2 by linarith))).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨δ, hδ, h4⟩ := exists_perturbation (W := W) (fun g hg => h0 g (hW hg)) h3.1 h3.2
  choose P D₁ h5 h6 using fun i => graph_dense N x (hW (Module.finBasis ℝ W i).2) (half_pos hδ)
  set D₀ := Finset.univ.sup D₁ with hD₀
  have hD : ∀ i, D₀ ≥ D₁ i := fun i => Finset.le_sup (Finset.mem_univ i)
  refine ⟨D₀, (eventually_all.2 fun i => graph_near hx (h5 i D₀ (hD i)) lam c₀ (half_pos hδ)).mono fun c hc' D hDD => ?_⟩
  obtain ⟨W', hW', hd', hb'⟩ := h4 (trSub hx lam c D₀) fun i => by
    obtain ⟨q, hq, e1, e2⟩ := exists_graph hx (h5 i D₀ (hD i)) lam c
    obtain ⟨q', -, e3, e4⟩ := exists_graph hx (h5 i D₀ (hD i)) lam c₀
    refine ⟨q, hq, ?_⟩
    have a1 := hc' i q q' e1 e2 e3 e4
    have a2 := h6 i D₀ (hD i) q' e3 e4
    calc ‖q - (Module.finBasis ℝ W i : H × H)‖ = ‖(q - q') + (q' - (Module.finBasis ℝ W i : H × H))‖ := by rw [sub_add_sub_cancel]
      _ ≤ δ / 2 + δ / 2 := (norm_add_le _ _).trans (add_le_add a1 a2)
      _ = δ := add_halves δ
  have h7 := minMaxValue_le (div_nonneg (add_nonneg hy h3.1.le) (by linarith [h3.2])) (hW'.trans (trSub_mono hx hDD)) (hd'.trans hd) (hb' y hy hb)
  linarith

/-- **Proposition 9.1**, in terms of `minMaxValue`. -/
theorem converges (hx : Part N x) (hl : Odd lam) (k : ℕ) :
    (∀ c > 0, ∀ D D' : ℕ, k + 1 ≤ (D + 1) * (N * D) → D ≤ D' →
      minMaxValue (Submodule.span ℝ (testGraph 0 (1 / 2) lam c IsWideCore)) k ≤ minMaxValue (trSub hx lam c D') k ∧
        minMaxValue (trSub hx lam c D') k ≤ minMaxValue (trSub hx lam c D) k) ∧
    ∀ c₀ c₁ : ℝ, 0 < c₀ → ∀ ε > 0, ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ c ∈ Icc c₀ c₁,
      minMaxValue (trSub hx lam c D) k ≤ minMaxValue (Submodule.span ℝ (testGraph 0 (1 / 2) lam c IsWideCore)) k + ε := by
  refine ⟨fun c hc D D' hk hD => ?_, fun c₀ c₁ h0 ε hε => ?_⟩
  · have hcl : ∀ D, ∀ g, ((0 : H), g) ∈ trSub hx lam c D → g = 0 := fun D g hg => stripGraph_closable _ _ _ _ _ (trSub_le hx hc hg)
    obtain ⟨W, hW, hd⟩ := exists_dim hx lam c hk
    have hne := minMaxValue_nonempty (hcl D) ⟨W, hW, hd⟩
    have hne' := minMaxValue_nonempty (hcl D') ⟨W, hW.trans (trSub_mono hx hD), hd⟩
    constructor
    · rw [minMax_family hl hc, ← minMax_strip hl hc]
      refine le_csInf hne' ?_
      rintro y ⟨hy, W, hW, hd, hb⟩
      exact minMaxValue_le hy (hW.trans (trSub_le hx hc)) hd hb
    · refine csInf_le_csInf (minMaxValue_bddBelow _ _) hne ?_
      rintro y ⟨hy, W, hW, hd, hb⟩
      exact ⟨hy, W, hW.trans (trSub_mono hx hD), hd, hb⟩
  · have hloc : ∀ y ∈ Icc c₀ c₁, ∃ U ∈ 𝓝 y, ∃ D₀ : ℕ, ∀ c ∈ U, 0 < c → ∀ D ≥ D₀,
        minMaxValue (trSub hx lam c D) k ≤ minMaxValue (Submodule.span ℝ (testGraph 0 (1 / 2) lam c IsWideCore)) k + ε := fun y hy => by
      have hy0 : 0 < y := h0.trans_le hy.1
      obtain ⟨D₀, h1⟩ := upper_near hx hl hy0 k (half_pos hε)
      have h2 := ((sigma_continuousOn (m := 0) (family_par hl) k).continuousAt (Ioi_mem_nhds hy0)).eventually
        (Metric.ball_mem_nhds _ (half_pos hε))
      refine ⟨_, h1.and h2, D₀, fun c hcU hc D hD => ?_⟩
      have h3 := hcU.1 D hD
      have h4 : |sigma (0 : ℕ) ((1 : ℕ) / 2) lam (Even 1) c k - sigma (0 : ℕ) ((1 : ℕ) / 2) lam (Even 1) y k| < ε / 2 := hcU.2
      rw [minMax_strip hl hy0] at h3
      rw [minMax_family hl hc]
      linarith [(abs_lt.1 h4).1]
    choose! U hU D₁ h1 using hloc
    obtain ⟨T, hT, hcov⟩ := isCompact_Icc.elim_nhds_subcover U hU
    refine ⟨T.sup D₁, fun D hD c hc => ?_⟩
    obtain ⟨y, hy, hyU⟩ := mem_iUnion₂.1 (hcov hc)
    exact h1 y (hT y hy) c hyU (h0.trans_le hc.1) D ((Finset.le_sup hy).trans hD)

end HalfStrip.Trial
