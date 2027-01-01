/-
"Four Outer Spins at Fixed Differences", Lemma 2.1 (`cells`), first part: each test function is a strong graph limit of finite vectors, the
samples `ξ = D⁻¹ u`, `u_{il} = 2 F(s_i, t_l)`. The two theorems `exists_grids` and `sampling` are the
statements of `HalfStrip/Domain.lean`.
-/
import HalfStrip.DomainDefs
import HalfStrip.SamplingExists
import HalfStrip.SamplingLimit

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology

variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}

open Sampling in
/-- There are such sequences for each pattern of the right parity. -/
theorem exists_grids (m dn : ℕ) (lam : ℤ) (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) :
    ∃ (S : ℕ → ℕ) (o : ℕ → Fin 4 → ℕ), Grids m dn lam c S o := by
  obtain ⟨N, hq, hNt⟩ : ∃ N : ℕ → ℕ, (∀ k, m + lam.natAbs + dn + 5 ≤ N k ^ 2) ∧ Tendsto N atTop atTop := by
    generalize m + lam.natAbs + dn + 5 = B
    exact ⟨fun k => k + B, fun k => by nlinarith [Nat.zero_le k, Nat.zero_le B, Nat.le_mul_self B], tendsto_add_atTop_nat B⟩
  have hNr : Tendsto (fun k => (N k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hNt
  have h5 : ∀ k, ∃ r : ℕ, 2 * (r : ℤ) = 2 * ((N k ^ 2 : ℕ) : ℤ) - 2 - lam - dn ∧ 1 ≤ r := fun k => by
    have h1 := hq k
    generalize N k ^ 2 = q at *
    exact ⟨((2 * (q : ℤ) - 2 - lam - dn) / 2).toNat, by omega, by omega⟩
  choose r hr hr' using h5
  refine ⟨fun k => 2 * ⌊c * N k⌋₊ + 2 - dn % 2, fun k => ![N k ^ 2 + m - 1, N k ^ 2 - m - 1, r k + dn, r k],
    ⟨fun k => family_aux m dn lam hpar _ _ _ (hq k) (hr k) (hr' k), ?_, ?_⟩⟩
  · refine ((tendsto_pow_atTop two_ne_zero).comp hNr).congr fun k => ?_
    refine Eq.trans ?_ (pairSum_aux (m := m) (q := N k ^ 2) (by have := hq k; omega)).symm
    simp
  · have h1 := (tendsto_nat_floor_mul_div_atTop hc.le).comp hNr
    have h2 := h1.add ((tendsto_const_nhds (x := (3 - ((dn % 2 : ℕ) : ℝ)) / 2)).div_atTop hNr)
    rw [add_zero] at h2
    exact h2.congr fun k => (ratio_aux (m := m) (by have := hq k; omega)).symm

namespace Sampling

open SquareRootGrowth.Trial UniformGap

/-- The bounds for a test function. -/
lemma test_of_core {F : ℝ × ℝ → ℝ} {closed : Prop} (h : IsCore closed F) : ∃ δ X B M, Test F closed δ X B M := by
  obtain ⟨h1, ⟨s₀, h2⟩, ⟨r, hr, h3⟩, h4, h5, h6⟩ := h
  have hF : ContDiff ℝ 2 F := by exact_mod_cast contDiff_infty.1 h1 2
  have hsupp : ∀ s t, 0 ≤ s → 0 ≤ t → t ≤ Real.pi → F (s, t) ≠ 0 → s < s₀ := fun s t a b c hne => by
    by_contra hcon
    exact hne (h2 (s, t) ⟨a, b, c⟩ (not_lt.1 hcon))
  set ρ := min r 1 with hρ
  have hρ0 : 0 < ρ := lt_min hr one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  have hpi := Real.pi_gt_three
  have e1 : 1 < Real.cosh ρ := Real.one_lt_cosh.2 hρ0.ne'
  have e2 : Real.cos ρ < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : ρ ≤ Real.pi) hρ0
    rwa [Real.cos_zero] at this
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) s₀ ×ˢ Icc 0 Real.pi)).exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨M, hM⟩ := trial_bound_exists hF (Real.cosh s₀ + 2)
  refine ⟨min (Real.cosh ρ - 1) (1 - Real.cos ρ), Real.cosh s₀, max B 0, M, hF, ?_, ?_, ?_, ?_, Real.one_le_cosh _⟩
  · intro s t hs h0 hp hne
    have hp1 : (s, t) ∈ closedStrip := ⟨hs, h0, hp⟩
    have hlt := hsupp s t hs h0 hp hne
    have g1 := Real.one_le_cosh s
    have g2 := Real.cos_le_one t
    have g3 := Real.neg_one_le_cos t
    have big : ρ ≤ s → Real.cosh ρ ≤ Real.cosh s := fun hh => by
      rw [Real.cosh_le_cosh, abs_of_pos hρ0, abs_of_nonneg hs]; exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Real.cosh_le_cosh, abs_of_nonneg hs]; exact hlt.le.trans (le_abs_self _)
    · have hd : r ≤ dist (s, t) ((0 : ℝ), (0 : ℝ)) := by
        by_contra hcon; exact hne (h3 _ hp1 (Or.inl (not_le.1 hcon)))
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hs, abs_of_nonneg h0] at hd
      rcases le_max_iff.1 hd with hd | hd
      · exact (min_le_left _ _).trans (by linarith [big ((min_le_left _ _).trans hd)])
      · have := Real.cos_le_cos_of_nonneg_of_le_pi hρ0.le hp ((min_le_left _ _).trans hd)
        exact (min_le_right _ _).trans (by linarith)
    · have hd : r ≤ dist (s, t) ((0 : ℝ), Real.pi) := by
        by_contra hcon; exact hne (h3 _ hp1 (Or.inr (not_le.1 hcon)))
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hp)] at hd
      rcases le_max_iff.1 hd with hd | hd
      · exact (min_le_left _ _).trans (by linarith [big ((min_le_left _ _).trans hd)])
      · have := Real.cos_le_cos_of_nonneg_of_le_pi hρ0.le (by linarith : Real.pi - t ≤ Real.pi) ((min_le_left _ _).trans hd)
        rw [Real.cos_pi_sub] at this
        exact (min_le_right _ _).trans (by linarith)
    · rintro rfl; exact hne (h4 t ⟨h0, hp⟩)
    · rintro rfl; exact hne (h5 s hs)
    · rintro hcl rfl; exact hne (h6 hcl s hs)
  · intro s t hs h0 hp
    by_cases hne : F (s, t) = 0
    · rw [hne, abs_zero]; exact le_max_right _ _
    · exact (hB (s, t) ⟨⟨hs, (hsupp s t hs h0 hp hne).le⟩, h0, hp⟩).trans (le_max_left _ _)
  · intro s t hs hX h0 hp
    exact hM s t hs (((Real.self_le_sinh_iff.2 hs).trans (Real.sinh_lt_cosh s).le).trans hX) h0 hp
  · exact lt_min (by linarith) (by linarith)

/-- The spins of a sequence of one pattern. -/
def spk (S : ℕ → ℕ) (o : ℕ → Fin 4 → ℕ) (k : ℕ) : Spins := sp (S k) (o k 0) (o k 1) (o k 2) (o k 3)

lemma sq_of_grids (hc : 0 < c) (h : Grids m dn lam c S o) : Sq (spk S o) m (dn / 2) lam c := by
  have hsq : Tendsto (fun k => √(pairSum (o k 0) (o k 1))) atTop atTop := Real.tendsto_sqrt_atTop.comp h.large
  have hK : Tendsto (fun k => kk (S k)) atTop atTop := by
    refine (h.ratio.pos_mul_atTop hc hsq).congr' ?_
    filter_upwards [hsq.eventually_gt_atTop 0] with k hk
    unfold HalfStrip.ratio kk; field_simp
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, hc, ?_, h.large, ?_⟩
  · obtain ⟨-, -, h1, -, -⟩ := h.family k
    change (o k 0 + o k 1) % 2 = 0
    rcases abs_cases ((o k 0 : ℤ) - o k 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  · exact (h.family k).2.1
  · obtain ⟨-, -, h1, -, -⟩ := h.family k
    have h1' : |(o k 0 : ℝ) - o k 1| = 2 * m := by exact_mod_cast h1
    change |(o k 0 : ℝ) - o k 1| / 2 = m
    rw [h1']; ring
  · obtain ⟨-, -, -, h1, -⟩ := h.family k
    have h1' : |(o k 2 : ℝ) - o k 3| = dn := by exact_mod_cast h1
    change |(o k 2 : ℝ) - o k 3| / 2 = dn / 2
    rw [h1']
  · obtain ⟨-, -, -, -, h1⟩ := h.family k
    have h1' : (o k 0 : ℝ) + o k 1 - (o k 2 + o k 3) = lam := by exact_mod_cast h1
    change ((o k 2 : ℝ) + o k 3) / 2 + 1 = ((o k 0 : ℝ) + o k 1) / 2 + 1 - lam / 2
    linarith
  · refine (tendsto_natCast_atTop_iff (R := ℝ)).1 (tendsto_atTop_mono' _ ?_ hK)
    filter_upwards [hK.eventually_ge_atTop 1] with k hk
    have := kk_two (S k)
    change kk (S k) ≤ (S k : ℝ)
    linarith
  · refine (h.ratio.pow 2).congr fun k => ?_
    have h1 : 0 ≤ pairSum (o k 0) (o k 1) := by unfold pairSum; positivity
    unfold HalfStrip.ratio
    rw [div_pow, Real.sq_sqrt h1]; rfl

/-- A sequence with fixed differences is regular in the end. -/
lemma reg_ev {c : ℕ → Spins} {m n lam γ : ℝ} (hc : Sq c m n lam γ) {δ : ℝ} (hδ : 0 < δ) (X : ℝ) :
    ∃ D Γ, ∀ᶠ k in atTop, Reg (c k) D δ X Γ := by
  have hK := kk_tendsto hc.hS
  have hγ := hc.γ0
  have hm : 0 ≤ m := by rw [← hc.m_eq 0]; unfold Spins.m; positivity
  have hn : 0 ≤ n := by rw [← hc.n_eq 0]; unfold Spins.n; positivity
  have hl := abs_nonneg lam
  refine ⟨m + n + |lam|, γ ^ 2 + 1 + 2 / γ ^ 2, ?_⟩
  filter_upwards [(hK.const_mul_atTop (half_pos hδ)).eventually_ge_atTop (m + n + |lam| + 3), hK.eventually_ge_atTop 1,
    K_small hc (X + 2) (m + n + |lam| + 4 + |lam|), hc.hka.eventually_le_const (show γ ^ 2 < γ ^ 2 + 1 by linarith),
    hc.hka.eventually_const_le (show γ ^ 2 / 2 < γ ^ 2 by linarith [pow_pos hγ 2])] with k h1 h2 h3 h4 h5
  have ha := a_pos (c k)
  have hl1 := le_abs_self lam
  have hl2 := neg_abs_le lam
  rw [div_le_iff₀ ha] at h4
  rw [le_div_iff₀ ha] at h5
  have h6 : 0 ≤ 2 / γ ^ 2 := by positivity
  refine ⟨hc.par23 k, hc.par k, by positivity, by rw [hc.m_eq]; linarith, by rw [hc.n_eq]; linarith, ?_, by linarith, h2, by linarith,
    by rw [hc.b_eq]; linarith, ?_, ?_⟩
  · rw [hc.b_eq, abs_le]; constructor <;> linarith
  · exact h4.trans (by nlinarith [mul_nonneg h6 ha.le])
  · have h7 : (c k).a = 2 / γ ^ 2 * (γ ^ 2 / 2 * (c k).a) := by field_simp
    have h8 : 0 ≤ kk (c k).S ^ 2 := sq_nonneg _
    rw [h7]
    calc _ ≤ 2 / γ ^ 2 * kk (c k).S ^ 2 := by gcongr
      _ ≤ _ := by gcongr; nlinarith [sq_nonneg γ]

end Sampling

open Sampling SquareRootGrowth.Trial UniformGap in
/-- **Lemma 2.1**, sampling: each test function is a strong graph limit of finite vectors. -/
theorem sampling (hc : 0 < c) (h : Grids m dn lam c S o) {q : H × H} (hq : q ∈ testGraph m (dn / 2) lam c (IsCore (Even dn))) :
    ∃ p : ℕ → H × H, (∀ k, p k ∈ finiteGraph (S k) (o k 0) (o k 1) (o k 2) (o k 3)) ∧ Tendsto p atTop (𝓝 q) := by
  obtain ⟨F, hF, hq1, hq2⟩ := hq
  obtain ⟨δ, X, B, M, hT⟩ := test_of_core hF
  have hs := sq_of_grids hc h
  obtain ⟨D, Γ, hR⟩ := reg_ev hs hT.δ0 X
  have hcl : ∀ k, (spk S o k).S % 2 = 0 → Even dn := fun k hk => by
    obtain ⟨-, h1, h2, h3, -⟩ := h.family k
    change S k % 2 = 0 at hk
    rw [Nat.even_iff]
    rcases abs_cases ((o k 0 : ℤ) - o k 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rcases abs_cases ((o k 2 : ℤ) - o k 3) with ⟨e', -⟩ | ⟨e', -⟩ <;> omega
  set ξ : ℕ → ℤ × ℤ → ℝ := fun k => xi F (spk S o k) with hξ
  set f : ℕ → ℝ × ℝ → ℝ := fun k => stepFun (S k) (gridSite (S k) (o k 0) (o k 1) (o k 2) (o k 3)) true (ξ k) with hf
  set g : ℕ → ℝ × ℝ → ℝ := fun k => stepFun (S k) (gridSite (S k) (o k 0) (o k 1) (o k 2) (o k 3)) false
    (finiteOp (S k) (o k 0) (o k 1) (o k 2) (o k 3) (ξ k)) with hg
  have mf : ∀ k, MemLp (f k) 2 (volume.restrict strip) := fun k => stepFun_memLp _ _ _
  have mg : ∀ k, MemLp (g k) 2 (volume.restrict strip) := fun k => stepFun_memLp _ _ _
  have hms : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  have hstrip : ∀ᵐ x ∂(volume.restrict strip), x ∈ strip := ae_restrict_mem hms
  -- the values off the mesh
  have ef : ∀ k, ∀ x ∈ strip, OffMesh (S k) x → f k x = srcV F (spk S o k) (jx (kk (S k)) x.1) (iy (mm (S k)) x.2) :=
    fun k x hx ho => stepFun_eq (hs.par23 k) le_rfl _ hx ho
  have eg : ∀ k, ∀ x ∈ strip, OffMesh (S k) x → g k x = outV F (spk S o k) (jx (kk (S k)) x.1) (iy (mm (S k)) x.2) :=
    fun k x hx ho => stepFun_eq (hs.par23 k) (Nat.zero_le 1) _ hx ho
  have hX0 : ∀ k, ∀ x ∈ strip, ¬ x.1 ≤ X + 2 → 1 ≤ kk (S k) → X < Real.cosh (rs (kk (S k)) (jx (kk (S k)) x.1)) := by
    intro k x hx hn h1
    have hx1 : 0 < x.1 := hx.1
    have h2 := (jx_mem (kk_pos (S k)) hx1).2
    have h3 := cosh_rs_step (kk_pos (S k)) (jx (kk (S k)) x.1)
    have h4 : 2 / kk (S k) ≤ 2 := div_le_self two_pos.le h1
    have h5 := (Real.self_le_sinh_iff.2 (rs_nonneg (kk_pos (S k)) (jx (kk (S k)) x.1 + 1))).trans (Real.sinh_lt_cosh _).le
    linarith
  refine ⟨fun k => ((mf k).toLp (f k), (mg k).toLp (g k)), fun k => ⟨ξ k, (mf k).coeFn_toLp, (mg k).coeFn_toLp⟩, ?_⟩
  refine Tendsto.prodMk_nhds (x := q.1) (y := q.2) ?_ ?_
  · refine tendsto_L2 mf q.1 (X := X + 2) (B := 2 * B) ?_ ?_
    · filter_upwards [hR] with k hr
      filter_upwards [hstrip, offMesh_ae] with x hx ho
      rw [ef k x hx (ho _)]
      split_ifs with hx2
      · exact srcV_bd hT
      · rw [srcV_far (c := spk S o k) hT (hX0 k x hx hx2 hr.K1), abs_zero]
    · filter_upwards [hstrip, offMesh_ae, hq1] with x hx ho e
      rw [e]
      exact (srcV_lim hs hT.smooth hx.1 hx.2.1 hx.2.2).congr fun k => (ef k x hx (ho _)).symm
  · refine tendsto_L2 mg q.2 (X := X + 2) (B := outE D δ X B M Γ) ?_ ?_
    · filter_upwards [hR] with k hr
      filter_upwards [hstrip, offMesh_ae] with x hx ho
      rw [eg k x hx (ho _)]
      split_ifs with hx2
      · by_cases h1 : Real.cosh (rs (kk (S k)) (jx (kk (S k)) x.1)) ≤ X
        · exact outV_bd (c := spk S o k) hT hr (hcl k) h1
        · rw [outV_far (c := spk S o k) hT hr (hcl k) (not_le.1 h1), abs_zero]
          have hE := outV_bd (c := spk S o k) (i := 0) (l := 0) hT hr (hcl k) (by rw [rs_zero, Real.cosh_zero]; exact hT.X1)
          exact (abs_nonneg _).trans hE
      · rw [outV_far (c := spk S o k) hT hr (hcl k) (hX0 k x hx hx2 hr.K1), abs_zero]
    · filter_upwards [hstrip, offMesh_ae, hq2] with x hx ho e
      rw [e]
      exact (outV_lim hs hT.smooth hx.1 hx.2.1 hx.2.2 hT hR hcl).congr fun k => (eg k x hx (ho _)).symm

end HalfStrip
