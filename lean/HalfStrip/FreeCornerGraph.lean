/-
The operator that takes data `u` in `L²` near the free side to the pair of `χ F` and `ℒ(χ F)`, where `F` solves the model equation at the free
corner with the data `θ(t) u`. It is bounded, and all its values are graph limits of test functions (Lemma 4.1 of `patterns.tex`).
-/
import HalfStrip.FreeCornerOp
import HalfStrip.FreeCornerPot
import HalfStrip.FreeCornerSmooth
import HalfStrip.LocalApprox
import HalfStrip.LocalDense

namespace HalfStrip.FreeCorner

open MeasureTheory Set Filter Topology HalfStrip.Corner
open scoped ContDiff

variable (h : ℕ) (m lam c : ℝ)

/-- The cutoff in `t`: zero up to `t = 1/2` and one from `t = 3/2` on. -/
noncomputable def upper (t : ℝ) : ℝ := 1 - cutoff (1 / 2) t

theorem contDiff_upper {n : ℕ∞} : ContDiff ℝ n upper := contDiff_const.sub (contDiff_cutoff _)

theorem upper_zero {t : ℝ} (ht : t ≤ 1 / 2) : upper t = 0 := by rw [upper, cutoff_one ht, sub_self]

theorem upper_one {t : ℝ} (ht : 3 / 2 ≤ t) : upper t = 1 := by rw [upper, cutoff_zero (by linarith), sub_zero]

/-- The bounded rest of half of the potential, away from the side `t = 0`. -/
noncomputable def rest (p : ℝ × ℝ) : ℝ := {p : ℝ × ℝ | 1 / 2 ≤ p.2}.indicator (fun p => potential m (h + 1 / 2) lam c p / 2 - fw h p) p

theorem measurable_rest : Measurable (rest h m lam c) :=
  Measurable.indicator (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))

theorem exists_rest_le (S : ℝ) : ∃ C, 0 ≤ C ∧ ∀ p ∈ box S Real.pi, |rest h m lam c p| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_rest_bound h m lam c S (T := 1 / 2) (by norm_num)
  refine ⟨C, hC0, fun p hp => ?_⟩
  by_cases h1 : 1 / 2 ≤ p.2
  · rw [rest, indicator_of_mem (show p ∈ {p : ℝ × ℝ | 1 / 2 ≤ p.2} from h1)]; exact hC p hp h1
  · rw [rest, indicator_of_notMem (show p ∉ {p : ℝ × ℝ | 1 / 2 ≤ p.2} from h1), abs_zero]; exact hC0

variable {h m lam c}

/-- The second component of the pair. -/
noncomputable def second (h : ℕ) (m lam c : ℝ) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (cutoff 1 p.1 * v p + deriv (cutoff 1) p.1 * (sprim v p - dop h v p) + cutoff 1 p.1 * (rest h m lam c p * rop h v p))

theorem dop_congr {S : ℝ} {u u' : ℝ × ℝ → ℝ} (hu : u =ᵐ[volume.restrict (box S Real.pi)] u') :
    dop h u =ᵐ[volume.restrict (box S Real.pi)] dop h u' :=
  sprim_congr ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp => by simp only [rop_congr h hu hp.1.2 hp.2.2])

theorem second_congr {u u' : ℝ × ℝ → ℝ} (hu : u =ᵐ[volume.restrict (box 2 Real.pi)] u') :
    second h m lam c u =ᵐ[volume.restrict (box 2 Real.pi)] second h m lam c u' := by
  filter_upwards [hu, sprim_congr hu, dop_congr (h := h) hu, ae_restrict_mem (measurableSet_box _ _)] with p h1 h2 h3 h4
  rw [second, second, h1, h2, h3, rop_congr h hu h4.1.2 h4.2.2]

theorem second_zero {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : 2 < p.1) : second h m lam c u p = 0 := by
  rw [second, cutoff_zero (by linarith), deriv_cutoff_zero (by linarith)]; ring

theorem strip_box {P : ℝ × ℝ → Prop} (hP : ∀ᵐ p ∂volume.restrict (box 2 Real.pi), P p) :
    ∀ᵐ p ∂volume.restrict strip, p.1 ≤ 2 → P p := by
  filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' (measurableSet_box _ _)).1 hP), ae_restrict_mem measurableSet_strip] with p h3 h4 h5
  exact h3 ⟨⟨h4.1, h5⟩, h4.2.1, h4.2.2.le⟩

/-- A function on the box, extended by zero, as a function on the strip. -/
theorem ext_ae {E : Lp ℝ 2 (volume.restrict (box 2 Real.pi)) →L[ℝ] H}
    (hE : ∀ u : Lp ℝ 2 (volume.restrict (box 2 Real.pi)), E u =ᵐ[volume.restrict strip] (box 2 Real.pi).indicator u)
    {u : Lp ℝ 2 (volume.restrict (box 2 Real.pi))} {f : ℝ × ℝ → ℝ} (hu : u =ᵐ[volume.restrict (box 2 Real.pi)] f)
    (hf : ∀ p, 2 < p.1 → f p = 0) : E u =ᵐ[volume.restrict strip] f := by
  filter_upwards [hE u, strip_box hu, ae_restrict_mem measurableSet_strip] with p h1 h2 h3
  rw [h1]
  by_cases h4 : p.1 ≤ 2
  · rw [indicator_of_mem (show p ∈ box 2 Real.pi from ⟨⟨h3.1, h4⟩, h3.2.1, h3.2.2.le⟩), h2 h4]
  · rw [indicator_of_notMem fun h' => h4 h'.1.2, hf p (not_le.1 h4)]

/-- The operator `u ↦ (χ F, ℒ(χ F))`, with `F` the solution for the data `θ u`. -/
theorem exists_corner_op (h : ℕ) (m lam c : ℝ) : ∃ Ψ : Lp ℝ 2 (volume.restrict (box 2 Real.pi)) →L[ℝ] H × H,
    ∀ (u : Lp ℝ 2 (volume.restrict (box 2 Real.pi))) (v : ℝ × ℝ → ℝ), (fun p => upper p.2 * u p) =ᵐ[volume.restrict (box 2 Real.pi)] v →
      (Ψ u).1 =ᵐ[volume.restrict strip] (fun p => cutoff 1 p.1 * rop h v p) ∧ (Ψ u).2 =ᵐ[volume.restrict strip] second h m lam c v := by
  have hS : (0 : ℝ) ≤ 2 := by norm_num
  have hχ : ContDiff ℝ 1 (cutoff 1) := contDiff_cutoff 1 (n := 1)
  have hd : Continuous (deriv (cutoff 1)) := hχ.continuous_deriv le_rfl
  have hθ : Continuous upper := (contDiff_upper (n := 1)).continuous
  obtain ⟨C, hC0, hC⟩ := exists_rest_le h m lam c 2
  obtain ⟨D, hD0, hD⟩ := exists_bound_fst hd 2 Real.pi
  obtain ⟨X, hX⟩ := exists_mul_op (S := 2) (T := Real.pi) zero_le_one (g := fun p => cutoff 1 p.1)
    (hχ.continuous.comp continuous_fst).measurable fun p _ => abs_cutoff_le 1 p.1
  obtain ⟨X', hX'⟩ := exists_mul_op (S := 2) (T := Real.pi) hD0 (g := fun p => deriv (cutoff 1) p.1) (hd.comp continuous_fst).measurable hD
  obtain ⟨M, hM⟩ := exists_mul_op (S := 2) (T := Real.pi) zero_le_one (g := fun p => upper p.2) (hθ.comp continuous_snd).measurable
    fun p _ => by
      have h1 := Real.smoothTransition.nonneg (1 / 2 + 1 - p.2)
      have h2 := Real.smoothTransition.le_one (1 / 2 + 1 - p.2)
      rw [upper, cutoff, abs_le]; constructor <;> linarith
  obtain ⟨W, hW⟩ := exists_mul_op hC0 (measurable_rest h m lam c) hC
  obtain ⟨R, hR⟩ := exists_rop_op h hS
  obtain ⟨P, hP⟩ := exists_sprim_op (T := Real.pi) hS
  obtain ⟨Q, hQ⟩ := exists_dop_op h hS
  obtain ⟨E, hE⟩ := exists_ext_op 2
  refine ⟨(E ∘L (X ∘L R ∘L M)).prod (E ∘L ((2 : ℝ) • ((X ∘L M + X' ∘L (P - Q) ∘L M) + X ∘L W ∘L R ∘L M))), fun u v hv => ⟨?_, ?_⟩⟩
  · have hw : M u =ᵐ[volume.restrict (box 2 Real.pi)] v := (hM u).trans hv
    refine ext_ae hE (u := X (R (M u))) ?_ fun p hp => by rw [cutoff_zero (by linarith), zero_mul]
    filter_upwards [hX (R (M u)), hR (M u), ae_restrict_mem (measurableSet_box _ _)] with p h1 h2 h3
    rw [h1, h2, rop_congr h hw h3.1.2 h3.2.2]
  · have hw : M u =ᵐ[volume.restrict (box 2 Real.pi)] v := (hM u).trans hv
    set w := M u with hwd
    refine ext_ae hE (u := (2 : ℝ) • ((X w + X' (P w - Q w)) + X (W (R w)))) (EventuallyEq.trans ?_ (second_congr hw))
      fun p hp => second_zero hp
    filter_upwards [Lp.coeFn_smul (2 : ℝ) ((X w + X' (P w - Q w)) + X (W (R w))), Lp.coeFn_add (X w + X' (P w - Q w)) (X (W (R w))),
      Lp.coeFn_add (X w) (X' (P w - Q w)), hX w, hX' (P w - Q w), Lp.coeFn_sub (P w) (Q w), hP w, hQ w, hX (W (R w)), hW (R w), hR w]
      with p b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
    rw [b1, Pi.smul_apply, b2, Pi.add_apply, b3, Pi.add_apply, b4, b5, b6, Pi.sub_apply, b7, b8, b9, b10, b11, smul_eq_mul, second]

/-- The `t` derivative of the solution. -/
theorem sprim_sub_dop {S : ℝ} {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u (box S Real.pi)) :
    sprim (fun q => u q - fw h q * rop h u q) =ᵐ[volume.restrict (box S Real.pi)] fun p => sprim u p - dop h u p := by
  filter_upwards [ae_snd (S := S) (slice_integrable hu), slice_fw_rop h hu, ae_restrict_mem (measurableSet_box _ _)] with p h1 h2 h3
  exact integral_sub (h1.mono_set (Ioc_subset_Ioc_right h3.1.2)) (h2.mono_set (Ioc_subset_Ioc_right h3.1.2))

theorem memLp_box {f : ℝ × ℝ → ℝ} (hf : Continuous f) (S T : ℝ) : MemLp f 2 (volume.restrict (box S T)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 S ×ˢ Icc 0 T : Set (ℝ × ℝ))).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp =>
    hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩)

/-- Smooth data go to pairs of test functions. -/
theorem corner_op_smooth {δ : ℝ} (hδ : 0 < δ) {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (h1 : ∀ x ≤ δ, φ x = 0)
    (h2 : ∀ x ≤ δ, ψ x = 0) (h2' : ∀ x ≤ 1 / 2, ψ x = 0) {v : ℝ × ℝ → ℝ}
    (hv : v = fun q => (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ h * ψ q.2 * φ q.1) {q : H × H}
    (hq1 : q.1 =ᵐ[volume.restrict strip] fun p => cutoff 1 p.1 * rop h v p) (hq2 : q.2 =ᵐ[volume.restrict strip] second h m lam c v) :
    q ∈ stripGraph m (h + 1 / 2) lam c False := by
  set F := rop h v with hF
  have hFs : ContDiff ℝ ∞ F := by rw [hF, hv]; exact contDiff_rop h hδ hφ hψ h1 h2
  have hz1 : ∀ p : ℝ × ℝ, p.1 ≤ δ → F p = 0 := fun p hp => by rw [hF, hv]; exact rop_zero_fst h h1 hp
  have hz2 : ∀ ε, (∀ x ≤ ε, ψ x = 0) → ∀ p : ℝ × ℝ, p.2 ≤ ε → F p = 0 := fun ε hε p hp => by
    rw [hF, rop, hv, setIntegral_congr_fun (g := fun _ => 0) (measurableSet_box _ _) fun q hq => by
      simp only [hε q.2 (hq.2.2.trans hp)]; ring]
    simp
  have h0 : ∀ t, F (0, t) = 0 := fun t => hz1 _ hδ.le
  have h0' : ∀ s, F (s, 0) = 0 := fun s => hz2 δ h2 _ hδ.le
  have hvc : Continuous v := by
    rw [hv]; exact ((by fun_prop : Continuous fun q : ℝ × ℝ => (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ h).mul
      (hψ.continuous.comp continuous_snd)).mul (hφ.continuous.comp continuous_fst)
  have hmix : dst F =ᵐ[volume.restrict (box 2 Real.pi)] fun p => v p - fw h p * F p := by
    refine ae_box_of_lt fun T hT => ?_
    rcases lt_or_ge T 0 with hT0 | hT0
    · rw [box, Ioc_eq_empty_of_le hT0.le, prod_empty, Measure.restrict_empty]; simp
    · have hi := integrableOn_box hvc 2 T
      refine ae_eq_of_dprim (by norm_num) hT0 (integrableOn_box (continuous_dst hFs) 2 T) (hi.sub (dprim_rop h hT hi).1) fun s hs t ht => ?_
      rw [dprim_dst hFs h0 h0' hs.1 ht.1]
      exact (dprim_rop h (ht.2.trans_lt hT) (integrableOn_box hvc s t)).2.symm
  have hdt : ∀ᵐ p ∂volume.restrict (box 2 Real.pi), dt F p = sprim v p - dop h v p := by
    filter_upwards [sprim_congr hmix, sprim_sub_dop (h := h) (integrableOn_box hvc 2 Real.pi), ae_restrict_mem (measurableSet_box _ _)] with p a1 a2 a3
    rw [← sprim_dst hFs h0 a3.1.1.le, a1, a2]
  have hχ := contDiff_cutoff 1 (n := ⊤)
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨fun p => cutoff 1 p.1 * F p, ⟨(hχ.comp contDiff_fst).mul hFs, ⟨2, fun p _ hp => ?_⟩,
    ⟨δ, hδ, fun p _ hp => ?_⟩, fun t _ => ?_, fun s _ => ?_, fun h => h.elim⟩, hq1, ?_⟩)
  · simp only; rw [cutoff_zero (by linarith), zero_mul]
  · have h3 : ∀ q : ℝ, dist p (0, q) < δ → p.1 ≤ δ := fun q hq => by
      have : |p.1 - 0| ≤ dist p (0, q) := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have := (abs_lt.1 (this.trans_lt hq)).2
      linarith
    simp only; rw [hz1 p (hp.elim (h3 _) (h3 _)), mul_zero]
  · simp only; rw [h0, mul_zero]
  · simp only; rw [h0', mul_zero]
  · filter_upwards [hq2, strip_box hmix, strip_box hdt] with p h3 h4 h5
    have e1 : ∀ s, deriv (fun t => cutoff 1 s * F (s, t)) p.2 = cutoff 1 s * dt F (s, p.2) := fun s => ((hasDerivAt_dt hFs s p.2).const_mul _).deriv
    have e2 : deriv (fun s => cutoff 1 s * dt F (s, p.2)) p.1 = deriv (cutoff 1) p.1 * dt F p + cutoff 1 p.1 * dst F p :=
      ((hχ.differentiable (by simp) _).hasDerivAt.mul (hasDerivAt_dst hFs p.1 p.2)).deriv
    rw [h3, stripL]
    simp only [e1, e2]
    rcases le_or_gt p.1 2 with h6 | h6
    · rw [h5 h6, h4 h6, second]
      have e3 : potential m (h + 1 / 2) lam c p * F p = 2 * (rest h m lam c p * F p + fw h p * F p) := by
        by_cases h7 : 1 / 2 ≤ p.2
        · rw [rest, indicator_of_mem (show p ∈ {p : ℝ × ℝ | 1 / 2 ≤ p.2} from h7)]; ring
        · rw [hz2 (1 / 2) h2' p (not_le.1 h7).le]; ring
      linear_combination -(cutoff 1 p.1) * e3
    · rw [second_zero h6, cutoff_zero (by linarith), deriv_cutoff_zero (by linarith)]; ring

/-- All values of the operator are graph limits of test functions. -/
theorem corner_op_mem {Ψ : Lp ℝ 2 (volume.restrict (box 2 Real.pi)) →L[ℝ] H × H}
    (hΨ : ∀ (u : Lp ℝ 2 (volume.restrict (box 2 Real.pi))) (v : ℝ × ℝ → ℝ), (fun p => upper p.2 * u p) =ᵐ[volume.restrict (box 2 Real.pi)] v →
      (Ψ u).1 =ᵐ[volume.restrict strip] (fun p => cutoff 1 p.1 * rop h v p) ∧ (Ψ u).2 =ᵐ[volume.restrict strip] second h m lam c v)
    (u : Lp ℝ 2 (volume.restrict (box 2 Real.pi))) : Ψ u ∈ stripGraph m (h + 1 / 2) lam c False := by
  set K := (stripGraph m (h + 1 / 2) lam c False).comap Ψ.toLinearMap with hK
  have hcl : IsClosed (K : Set (Lp ℝ 2 (volume.restrict (box 2 Real.pi)))) :=
    (Submodule.isClosed_topologicalClosure _).preimage Ψ.continuous
  have : CompleteSpace K := hcl.completeSpace_coe
  have hbot : Kᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun v hv => (Lp.eq_zero_iff_ae_eq_zero).2 ?_
    have hρ : Continuous fun q : ℝ × ℝ => (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ h := by fun_prop
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 2 ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ))).exists_bound_of_continuousOn
      hρ.continuousOn
    have hvi : IntegrableOn (fun q => (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ h * v q) (box 2 Real.pi) :=
      (memLp_two_of_bound (Lp.memLp v) hρ.aestronglyMeasurable ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp =>
        hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩)).integrable one_le_two
    have h0 := ae_eq_zero_of_products (by norm_num) Real.pi_pos.le hvi fun δ hδ A B hA hB hA0 hB0 => by
      have hd0 : ∀ {f : ℝ → ℝ}, (∀ x ≤ δ, f x = 0) → ∀ x ≤ δ / 2, deriv f x = 0 := fun {f} hf x hx => by
        have : f =ᶠ[𝓝 x] fun _ => 0 := (eventually_lt_nhds (show x < δ by linarith)).mono fun y hy => hf y (le_of_lt hy)
        rw [this.deriv_eq, deriv_const]
      have hA' : ContDiff ℝ ∞ (deriv A) := (contDiff_infty_iff_deriv.1 hA).2
      have hB' : ContDiff ℝ ∞ (deriv B) := (contDiff_infty_iff_deriv.1 hB).2
      have hm := memLp_box ((hρ.mul (hB'.continuous.comp continuous_snd)).mul (hA'.continuous.comp continuous_fst)) 2 Real.pi
      have hψ : ContDiff ℝ ∞ fun x => upper x * deriv B x := (contDiff_upper (n := ⊤)).mul hB'
      have hmem : hm.toLp _ ∈ K := by
        have h3 := hΨ (hm.toLp _) (fun q => (q.1 ^ 2 + (Real.pi - q.2) ^ 2) ^ h * (upper q.2 * deriv B q.2) * deriv A q.1)
          (hm.coeFn_toLp.mono fun p hp => by simp only [hp, Pi.mul_apply, Function.comp_apply]; ring)
        exact corner_op_smooth (half_pos hδ) hA' hψ (hd0 hA0) (fun x hx => by rw [hd0 hB0 x hx, mul_zero])
          (fun x hx => by rw [upper_zero hx, zero_mul]) rfl h3.1 h3.2
      have h4 := (Submodule.mem_orthogonal _ _).1 hv _ hmem
      rw [L2.inner_def] at h4
      rw [← h4]
      refine integral_congr_ae (hm.coeFn_toLp.mono fun p hp => ?_)
      simp only [hp, RCLike.inner_apply, conj_trivial, Pi.mul_apply, Function.comp_apply]; ring
    filter_upwards [h0, ae_restrict_mem (measurableSet_box _ _)] with p h1 h2
    have h3 : 0 < p.1 := h2.1.1
    exact (mul_eq_zero.1 h1).resolve_left (by positivity)
  have htop : K = ⊤ := (Submodule.orthogonal_eq_bot_iff).1 hbot
  have h5 : u ∈ K := htop ▸ Submodule.mem_top
  exact h5

end HalfStrip.FreeCorner
