/-
The joint pairs of the strip: they span each eigenspace, and test functions with support in `s < 1` see all of them.
-/
import Separation.GroAlg
import Separation.GroTest
import Separation.Forward

namespace Separation.Gro

open HalfStrip Filter Topology Set MeasureTheory Separation.Tst Separation.JointLim Separation.Rep Separation.Cauchy Separation.WeakEq PhaseRule PhaseRule.LinearTest

/-- The pairs of test functions. -/
abbrev TT (O : Set (ℝ × ℝ)) : Type := Ts O × Ts O

/-- Their classes. -/
noncomputable def qO (O : Set (ℝ × ℝ)) : TT O →ₗ[ℝ] H × H := (cl O).prodMap (cl O)

/-- The second operator on the pairs. -/
noncomputable def aD (m n lam c : ℝ) (O : Set (ℝ × ℝ)) : TT O →ₗ[ℝ] TT O := (aT m n lam c).prodMap (aT m n lam c)

/-- The pairing with the test pairs. -/
noncomputable def vv (O : Set (ℝ × ℝ)) : H × H →ₗ[ℝ] TT O →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun z φ => Fn (qO O φ) z) (fun z w φ => map_add _ _ _) (fun c z φ => map_smul _ _ _) (fun z φ ψ => by rw [map_add, map_add]; rfl) fun c z φ => by rw [map_smul, map_smul]; rfl

lemma vv_eq {O : Set (ℝ × ℝ)} (z : H × H) (φ : TT O) : vv O z φ = (∫ p in strip, z.1 p * (φ.1 : ℝ × ℝ → ℝ) p) + ∫ p in strip, z.2 p * (φ.2 : ℝ × ℝ → ℝ) p := by
  rw [← inner_cl, ← inner_cl]; rfl

/-- The inclusion of the test functions. -/
def inc (O : Set (ℝ × ℝ)) : Ts O →ₗ[ℝ] Ts univ := Submodule.inclusion fun _ h => ⟨h.1, h.2.1, h.2.2.trans fun _ hp => ⟨hp.1, trivial⟩⟩
def in2 (O : Set (ℝ × ℝ)) : TT O →ₗ[ℝ] TT univ := (inc O).prodMap (inc O)

variable {O : Set (ℝ × ℝ)} {m dn : ℕ} {lam : ℤ} {c σ μ : ℝ}

/-- A class that the test functions in `O` do not see vanishes there. -/
lemma ae_zero (hO : IsOpen O) {x : H} (h : ∀ φ : Ts O, ∫ p in strip, x p * (φ : ℝ × ℝ → ℝ) p = 0) : ∀ᵐ p, p ∈ strip ∩ O → x p = 0 := by
  have h1 : LocallyIntegrableOn x (strip ∩ O) := fun p hp => by
    have := ((Lp.memLp x).locallyIntegrable (by norm_num)) p
    rw [IntegrableAtFilter] at this ⊢
    obtain ⟨s, hs, h3⟩ := this
    refine ⟨s ∩ (strip ∩ O), inter_mem (mem_nhdsWithin_of_mem_nhds hs) self_mem_nhdsWithin, ?_⟩
    rw [IntegrableOn, Measure.restrict_restrict' Tst.isOpen_strip.measurableSet] at h3
    exact IntegrableOn.mono_set h3 fun q hq => ⟨hq.1, hq.2.1⟩
  refine (Tst.isOpen_strip.inter hO).ae_eq_zero_of_integral_contDiff_smul_eq_zero h1 fun g g1 g2 g3 => ?_
  have h4 := h ⟨g, g1, g2, g3⟩
  dsimp only at h4
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [image_eq_zero_of_notMem_tsupport fun h => hp (g3 h).1, mul_zero]] at h4
  rw [← h4]; exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)

/-- The eigenspace of the strip. -/
noncomputable abbrev ES (m dn : ℕ) (lam : ℤ) (c σ : ℝ) : Submodule ℝ (H × H) := Eg (stripGraph m (dn / 2) lam c (Even dn)) σ

/-- The joint pairs of the strip. -/
noncomputable abbrev JS (m dn : ℕ) (lam : ℤ) (c σ μ : ℝ) : Submodule ℝ (H × H) := Js (ES m dn lam c σ) (vv univ) (aD m (dn / 2) lam c univ) μ

/-- The weak equations. -/
lemma JS.weak {z : H × H} (hz : z ∈ JS m dn lam c σ μ) : ∀ φ, IsTst φ → (∫ p in strip, z.1 p * aOp m (dn / 2) lam c φ p = μ * ∫ p in strip, z.1 p * φ p) ∧
    ∫ p in strip, z.2 p * aOp m (dn / 2) lam c φ p = μ * ∫ p in strip, z.2 p * φ p := fun φ hφ => by
  let ψ : Ts univ := ⟨φ, hφ.smooth, hφ.cpt, fun p hp => ⟨hφ.sub hp, trivial⟩⟩
  have h1 := hz.2 (ψ, 0)
  have h2 := hz.2 (0, ψ)
  simp only [vv_eq, aD, LinearMap.prodMap_apply, map_zero, aT_apply, Submodule.coe_zero, Pi.zero_apply, mul_zero, integral_zero, add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

lemma mem_JS {z : H × H} (hz : z ∈ ES m dn lam c σ) (h : ∀ φ, IsTst φ → (∫ p in strip, z.1 p * aOp m (dn / 2) lam c φ p = μ * ∫ p in strip, z.1 p * φ p) ∧
    ∫ p in strip, z.2 p * aOp m (dn / 2) lam c φ p = μ * ∫ p in strip, z.2 p * φ p) : z ∈ JS m dn lam c σ μ := by
  refine ⟨hz, fun ψ => ?_⟩
  simp only [vv_eq, aD, LinearMap.prodMap_apply, aT_apply]
  rw [(h _ (Ts.tst ψ.1.2)).1, (h _ (Ts.tst ψ.2.2)).2]; ring

lemma scale (hσ : 0 < σ) {z : H × H} : (z.1, σ⁻¹ • z.2) ∈ Copy.singularSpace (stripGraph m (dn / 2) lam c (Even dn)) σ ↔ z ∈ ES m dn lam c σ := by
  rw [Converse.mem_singularSpace, mem_Eg]
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]
  refine and_congr_right fun _ => forall₂_congr fun p _ => ?_
  rw [inner_smul_right, inv_mul_eq_iff_eq_mul₀ hσ.ne', ← mul_assoc, pow_two]

lemma fin_ES (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (hσ : 0 < σ) : FiniteDimensional ℝ (ES m dn lam c σ) := by
  have := Forward.finite_dim (m := m) hpar hc hσ
  let g : H × H →ₗ[ℝ] H × H := LinearMap.id.prodMap (σ • LinearMap.id)
  refine Submodule.finiteDimensional_of_le (S₂ := (Copy.singularSpace (stripGraph m (dn / 2) lam c (Even dn)) σ).map g) fun z hz => ⟨_, (scale hσ).2 hz, ?_⟩
  exact Prod.ext rfl (by show σ • σ⁻¹ • z.2 = z.2; rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul])

/-- **The joint pairs span.** -/
theorem span_JS (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (hσ : 0 < σ) : (ES m dn lam c σ : Set (H × H)) ⊆ Submodule.span ℝ (⋃ μ, (JS m dn lam c σ μ : Set (H × H))) := by
  intro q hq
  have := fin_ES (m := m) hpar hc hσ
  set W := Submodule.span ℝ (⋃ μ, (JS m dn lam c σ μ : Set (H × H))) with hW
  have hle : W ≤ ES m dn lam c σ := Submodule.span_le.2 (iUnion_subset fun μ z hz => hz.1)
  have hfW : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le hle
  let P : Submodule ℝ H := W.map (LinearMap.fst ℝ H H)
  obtain ⟨w, hw, hwe⟩ : P.starProjection q.1 ∈ P := P.starProjection_apply_mem q.1
  have hwe : w.1 = P.starProjection q.1 := hwe
  have hd : q - w ∈ ES m dn lam c σ := Submodule.sub_mem _ hq (hle hw)
  have horth : ∀ p ∈ P, inner ℝ p (q - w).1 = 0 := fun p hp => by
    have := P.sub_starProjection_mem_orthogonal q.1
    rw [Prod.fst_sub, hwe]; exact this p hp
  by_cases h0 : (q - w).1 = 0
  · have h1 := hd.1
    rw [show q - w = (0, (q - w).2) from Prod.ext h0 rfl] at h1
    have h2 := stripGraph_closable _ _ _ _ _ h1
    rw [sub_eq_zero.1 (Prod.ext h0 h2 : q - w = 0)]; exact hw
  · exfalso
    obtain ⟨x, y, μ, a1, a2, -, a4, a5⟩ := exists_joint hpar hc h0 ((scale hσ).2 hd)
    exact a4 (horth x ⟨(x, y), Submodule.subset_span (mem_iUnion.2 ⟨μ, mem_JS ⟨a1.mem_stripGraph hc, a2⟩ a5⟩), rfl⟩)

/-- A joint pair that vanishes on an open part of the strip is zero. -/
theorem JS.zero (hσ : 0 < σ) (hO : IsOpen O) (hne : (strip ∩ O).Nonempty) {z : H × H} (hz : z ∈ JS m dn lam c σ μ) (h : ∀ φ, vv univ z (in2 O φ) = 0) : z = 0 := by
  have a1 : ∀ᵐ p, p ∈ strip ∩ O → z.1 p = 0 := ae_zero hO fun φ => by
    have t : (∫ p in strip, z.1 p * (φ : ℝ × ℝ → ℝ) p) + ∫ p in strip, z.2 p * (0 : ℝ × ℝ → ℝ) p = 0 := (vv_eq z _).symm.trans (h (φ, 0))
    simpa using t
  have a2 : ∀ᵐ p, p ∈ strip ∩ O → z.2 p = 0 := ae_zero hO fun φ => by
    have t : (∫ p in strip, z.1 p * (0 : ℝ × ℝ → ℝ) p) + ∫ p in strip, z.2 p * (φ : ℝ × ℝ → ℝ) p = 0 := (vv_eq z _).symm.trans (h (0, φ))
    simpa using t
  set E : ℂ := (((μ - c0 m (dn / 2) lam c : ℝ) : ℂ) + Complex.I * σ) / 4 with hEd
  have hE : 4 * E = ((μ - c0 m (dn / 2) lam c : ℝ) : ℂ) + Complex.I * σ := by rw [hEd]; ring
  obtain ⟨F, hF⟩ := CornerZ.exists_bas m (dn / 2) lam (c ^ 2) E
  obtain ⟨C, C', hC, hC', h1, h2⟩ := Walls.exists_pair hσ hF hE (x := z.1) (y := z.2) hz.1.1 hz.1.2 (JS.weak hz)
  obtain ⟨p₀, hp₀⟩ := hne
  have oS : IsOpen (strip ∩ O) := Tst.isOpen_strip.inter hO
  -- a form that vanishes on the part is zero
  have key : ∀ (B : Matrix (Fin 2) (Fin 2) ℂ) (g : ℝ × ℝ → ℂ), B.IsHermitian → Continuous g → (∀ p ∈ strip, g p ∈ Om) → (∀ U : Set (ℝ × ℝ), IsOpen U → IsOpen (g '' U)) →
      (∀ᵐ p, p ∈ strip ∩ O → (fm B F (g p)).re = 0) → B = 0 := fun B g hB gc gs go hg => by
    have b1 : EqOn (fun p => (fm B F (g p)).re) (fun _ => 0) (strip ∩ O) := by
      refine Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' oS.measurableSet).2 hg) oS ?_ continuousOn_const
      exact Complex.continuous_re.comp_continuousOn ((fm_cont hF B).comp gc.continuousOn fun p hp => gs p hp.1)
    refine fm_zero hF (go _ oS) (image_subset_iff.2 fun p hp => gs p hp.1) (mem_image_of_mem g hp₀) ?_
    rintro _ ⟨p, hp, rfl⟩
    refine Complex.ext (b1 hp) ?_
    have := fm_conj (F := F) B (g p)
    rw [hB.eq] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  have cw : Continuous wc := by unfold wc; fun_prop
  have ow : ∀ U : Set (ℝ × ℝ), IsOpen U → IsOpen (wc '' U) := fun U hU => by
    have : wc = Complex.equivRealProdCLM.symm.toHomeomorph := funext fun p => by
      rw [wc]; exact (Complex.equivRealProdCLM_symm_apply p).symm
    rw [this]; exact Complex.equivRealProdCLM.symm.toHomeomorph.isOpenMap U hU
  have cr : Continuous rf := by unfold rf; fun_prop
  have or : ∀ U : Set (ℝ × ℝ), IsOpen U → IsOpen (rf '' U) := fun U hU => by
    have : rf '' U = rf ⁻¹' U := by
      ext p; constructor
      · rintro ⟨q, hq, rfl⟩; simpa [rf] using hq
      · intro hp; exact ⟨rf p, hp, by simp [rf]⟩
    rw [this]; exact hU.preimage cr
  have rO : ∀ p ∈ strip, wc (rf p) ∈ Om := fun p hp => Rp_sub (by have h : 0 < p.1 := hp.1; simpa [Rp, wc, rf] using h)
  have C0 := key C wc hC cw (fun p hp => strip_sub hp) ow (by
    filter_upwards [a1, a2, h1] with p b1 b2 b3 hp
    rw [← b3 hp.1, b1 hp, b2 hp]; simp)
  have C0' := key C' (fun p => wc (rf p)) hC' (cw.comp cr) rO (fun U hU => by rw [← Function.comp_def, image_comp]; exact ow _ (or U hU)) (by
    filter_upwards [a1, a2, h2] with p b1 b2 b3 hp
    rw [← b3 hp.1, b1 hp, b2 hp]; simp)
  have f0 : ∀ w, fm (0 : Matrix (Fin 2) (Fin 2) ℂ) F w = 0 := fun w => by unfold fm Herm.bf; simp
  have ms := Tst.isOpen_strip.measurableSet
  have b : ∀ᵐ p ∂volume.restrict strip, z.1 p = 0 ∧ z.2 p = 0 := by
    filter_upwards [(ae_restrict_iff' ms).2 h1, (ae_restrict_iff' ms).2 h2] with p b1 b2
    rw [C0, f0, Complex.zero_re] at b1
    rw [C0', f0, Complex.zero_re] at b2
    have b3 : z.1 p = 0 := by linarith
    exact ⟨b3, (mul_eq_zero.1 (by linarith : σ⁻¹ * z.2 p = 0)).resolve_left (inv_ne_zero hσ.ne')⟩
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [b, Lp.coeFn_zero ℝ 2 (volume.restrict strip)] with p b1 b2
    rw [b1.1]; exact b2.symm
  · filter_upwards [b, Lp.coeFn_zero ℝ 2 (volume.restrict strip)] with p b1 b2
    rw [b1.2]; exact b2.symm

/-- **Local test functions see all.** -/
theorem local_JS (hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (hσ : 0 < σ) (hO : IsOpen O) (hne : (strip ∩ O).Nonempty) :
    (∀ z ∈ ES m dn lam c σ, (∀ φ, vv univ z (in2 O φ) = 0) → z = 0) ∧
      ∀ μ, ∀ z ∈ ES m dn lam c σ, (∀ φ, vv univ z (in2 O (aD m (dn / 2) lam c O φ)) = μ * vv univ z (in2 O φ)) → z ∈ JS m dn lam c σ μ := by
  refine local_joint (D' := aD m (dn / 2) lam c O) (fun φ => ?_) (span_JS hpar hc hσ) fun μ z hz h => JS.zero hσ hO hne hz h
  exact Prod.ext (Subtype.ext ((aT_apply _ _ _ _ _).trans (aT_apply _ _ _ _ _).symm)) (Subtype.ext ((aT_apply _ _ _ _ _).trans (aT_apply _ _ _ _ _).symm))

end Separation.Gro
