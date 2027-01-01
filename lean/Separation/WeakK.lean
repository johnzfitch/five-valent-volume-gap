/-
The forward half of "Completeness of Separation": the weak equation of `K` on the upper and on the lower strip.
-/
import Separation.WeakEq

namespace Separation.WeakEq

open MeasureTheory Set Filter Topology HalfStrip Separation.Tst Separation.JointLim PhaseRule PhaseRule.LinearTest Separation.Cauchy Separation.Wirt ComplexConjugate

variable {φ : ℝ × ℝ → ℝ} {m n lam c : ℝ} {E : ℂ}

/-- The reflection `t ↦ -t`. -/
def rf (p : ℝ × ℝ) : ℝ × ℝ := (p.1, -p.2)
/-- The lower strip. -/
def lstrip : Set (ℝ × ℝ) := rf ⁻¹' strip

@[simp] lemma rf_rf (p : ℝ × ℝ) : rf (rf p) = p := by simp [rf]
lemma rf_cont : Continuous rf := by unfold rf; fun_prop
lemma isOpen_lstrip : IsOpen lstrip := Tst.isOpen_strip.preimage rf_cont
lemma rf_mp : MeasurePreserving rf volume volume := by
  have := (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  exact this
lemma rf_emb : MeasurableEmbedding rf := (Homeomorph.mk ⟨rf, rf, rf_rf, rf_rf⟩ rf_cont rf_cont).measurableEmbedding
lemma rf_mps : MeasurePreserving rf (volume.restrict lstrip) (volume.restrict strip) := rf_mp.restrict_preimage Tst.isOpen_strip.measurableSet
lemma wc_rf (p : ℝ × ℝ) : wc (rf p) = conj (wc p) := by simp [wc, rf]
lemma lstrip_sub : lstrip ⊆ wc ⁻¹' Om := fun p hp => Rp_sub (by have h : 0 < p.1 := hp.1; simpa [Rp, wc] using h)

/-- Square integrable functions are locally integrable. -/
lemma loc_of_memLp {S : Set (ℝ × ℝ)} (hS : IsOpen S) {K : ℝ × ℝ → ℝ} (h : MemLp K 2 (volume.restrict S)) : LocallyIntegrableOn K S := fun p hp => by
  obtain ⟨s, hs, h3⟩ := (h.locallyIntegrable (by norm_num)) p
  refine ⟨s ∩ S, inter_mem (mem_nhdsWithin_of_mem_nhds hs) self_mem_nhdsWithin, ?_⟩
  rw [IntegrableOn, Measure.restrict_restrict' hS.measurableSet] at h3
  exact h3

lemma coeff_conj (w : ℂ) : coeff m n lam (c ^ 2) (conj w) = conj (coeff m n lam (c ^ 2) w) := by
  unfold coeff
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal, map_one, map_ofNat, ← Complex.cosh_conj]

/-- Real test functions suffice. -/
lemma weak_of_real {S : Set (ℝ × ℝ)} (hs : S ⊆ wc ⁻¹' Om) {K : ℝ × ℝ → ℝ} (hK : LocallyIntegrableOn K S)
    (h : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ S →
      ∫ p, (K p : ℂ) * (pd (pd fun p => (φ p : ℂ)) p - (coeff m n lam (c ^ 2) (wc p) + E) * φ p) = 0) : Rep.Weak m n lam (c ^ 2) E S K := fun χ h1 h2 h3 => by
  have cr : ContDiff ℝ (⊤ : ℕ∞) fun p => (χ p).re := Complex.reCLM.contDiff.comp h1
  have ci : ContDiff ℝ (⊤ : ℕ∞) fun p => (χ p).im := Complex.imCLM.contDiff.comp h1
  have sr : HasCompactSupport fun p => (χ p).re := h2.comp_left (g := Complex.re) rfl
  have si : HasCompactSupport fun p => (χ p).im := h2.comp_left (g := Complex.im) rfl
  have tr' : tsupport (fun p => (χ p).re) ⊆ S := (closure_mono fun p hp => by rw [Function.mem_support] at hp ⊢; exact fun h => hp (by simp [h])).trans h3
  have ti : tsupport (fun p => (χ p).im) ⊆ S := (closure_mono fun p hp => by rw [Function.mem_support] at hp ⊢; exact fun h => hp (by simp [h])).trans h3
  -- integrability
  have int : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ S →
      Integrable fun p => (K p : ℂ) * (pd (pd fun p => (φ p : ℂ)) p - (coeff m n lam (c ^ 2) (wc p) + E) * φ p) := fun φ a1 a2 a3 => by
    have b1 : ContDiff ℝ (⊤ : ℕ∞) fun p => (φ p : ℂ) := Complex.ofRealCLM.contDiff.comp a1
    have b2 : tsupport (fun p => (φ p : ℂ)) ⊆ tsupport φ := closure_mono fun p hp => by rw [Function.mem_support] at hp ⊢; exact fun h => hp (by simp [h])
    have b3 : Continuous (pd (pd fun p => (φ p : ℂ))) := (contDiff_iff_contDiffAt.2 fun p => pd_smooth (pd_smooth b1.contDiffAt)).continuous
    have b4 := (cut_smooth b1 (b2.trans a3) fun p hp => holo_smooth isOpen_Om (differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := c ^ 2) (E := E)) (hs hp)).continuous
    have b5 : Continuous fun p => pd (pd fun p => (φ p : ℂ)) p - (coeff m n lam (c ^ 2) (wc p) + E) * φ p := (b3.sub b4).congr fun p => by
      change _ - (φ p : ℂ) * _ = _; ring
    have k1 : IntegrableOn (fun p => (K p : ℂ)) (tsupport φ) := (hK.integrableOn_compact_subset a3 a2.isCompact).ofReal
    have k2 := k1.mul_continuousOn b5.continuousOn a2.isCompact
    refine (integrableOn_iff_integrable_of_support_subset fun p hp => ?_).1 k2
    by_contra hn
    exact hp (by dsimp only; rw [image_eq_zero_of_notMem_tsupport fun h => hn (b2 (pd_supp (pd_supp h))), image_eq_zero_of_notMem_tsupport hn]; simp)
  have a : ∀ {u : ℝ × ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) u → ∀ p, DifferentiableAt ℝ u p := fun hu p => (hu.differentiable (by simp)) p
  have b1 : ContDiff ℝ (⊤ : ℕ∞) fun p => ((χ p).re : ℂ) := Complex.ofRealCLM.contDiff.comp cr
  have b2 : ContDiff ℝ (⊤ : ℕ∞) fun p => ((χ p).im : ℂ) := Complex.ofRealCLM.contDiff.comp ci
  have b1' : ContDiff ℝ (⊤ : ℕ∞) (pd fun p => ((χ p).re : ℂ)) := contDiff_iff_contDiffAt.2 fun p => pd_smooth b1.contDiffAt
  have b2' : ContDiff ℝ (⊤ : ℕ∞) (pd fun p => ((χ p).im : ℂ)) := contDiff_iff_contDiffAt.2 fun p => pd_smooth b2.contDiffAt
  have hs : ∀ {u v : ℝ × ℝ → ℂ}, ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) v → (pd fun p => u p + Complex.I * v p) = fun p => pd u p + Complex.I * pd v p := fun hu hv => by
    funext p; rw [pd_add (a hu p) ((a hv p).const_mul _), pd_mul (differentiableAt_const _) (a hv p), pd_const]; ring
  have e : ∀ p, (K p : ℂ) * (pd (pd χ) p - (coeff m n lam (c ^ 2) (wc p) + E) * χ p) =
      (K p : ℂ) * (pd (pd fun p => ((χ p).re : ℂ)) p - (coeff m n lam (c ^ 2) (wc p) + E) * ((χ p).re : ℂ)) +
        Complex.I * ((K p : ℂ) * (pd (pd fun p => ((χ p).im : ℂ)) p - (coeff m n lam (c ^ 2) (wc p) + E) * ((χ p).im : ℂ))) := fun p => by
    have e1 : χ = fun p => ((χ p).re : ℂ) + Complex.I * ((χ p).im : ℂ) := funext fun p => by rw [mul_comm]; exact (Complex.re_add_im _).symm
    have e2 : pd (pd χ) p = pd (pd fun p => ((χ p).re : ℂ)) p + Complex.I * pd (pd fun p => ((χ p).im : ℂ)) p := by
      conv_lhs => rw [e1, hs b1 b2, hs b1' b2']
    rw [e2]
    linear_combination -(K p : ℂ) * (coeff m n lam (c ^ 2) (wc p) + E) * congrFun e1 p
  rw [integral_congr_ae (ae_of_all _ e), integral_add (int _ cr sr tr') ((int _ ci si ti).const_mul _), integral_const_mul, h _ cr sr tr', h _ ci si ti]
  ring

/-- The equation for a real test function on the strip. -/
lemma real_eq {k : H} {α μ : ℝ} (hφ : IsTst φ) (h1 : ∫ p in strip, k p * stripL m n lam c φ p = α * ∫ p in strip, k p * φ p)
    (h2 : ∫ p in strip, k p * aOp m n lam c φ p = μ * ∫ p in strip, k p * φ p) (hE : 4 * E = ((μ - c0 m n lam c : ℝ) : ℂ) - Complex.I * α) :
    ∫ p in strip, (k p : ℂ) * (pd (pd fun p => (φ p : ℂ)) p - (coeff m n lam (c ^ 2) (wc p) + E) * φ p) = 0 := by
  have hk : LocallyIntegrable k (volume.restrict strip) := (Lp.memLp k).locallyIntegrable (by norm_num)
  have I : ∀ {g : ℝ × ℝ → ℝ}, Continuous g → HasCompactSupport g → Integrable (fun p => ((k p * g p : ℝ) : ℂ)) (volume.restrict strip) := fun a b =>
    (hk.integrable_smul_right_of_hasCompactSupport a b).ofReal
  have i1 := I hφ.smooth.continuous hφ.cpt
  have i2 := I (stripL_cont (m := m) (n := n) (lam := lam) (c := c) hφ) (stripL_supp hφ)
  have i3 := I (aOp_cont (m := m) (n := n) (lam := lam) (c := c) hφ) (aOp_supp hφ)
  have i4 : Integrable (fun p => (-Complex.I / 4) * ((k p * stripL m n lam c φ p : ℝ) : ℂ) + (-(4 * E + c0 m n lam c) / 4) * ((k p * φ p : ℝ) : ℂ)) (volume.restrict strip) :=
    (i2.const_mul _).add (i1.const_mul _)
  have e : ∀ p ∈ strip, (k p : ℂ) * (pd (pd fun p => (φ p : ℂ)) p - (coeff m n lam (c ^ 2) (wc p) + E) * φ p) =
      (1 / 4 : ℂ) * ((k p * aOp m n lam c φ p : ℝ) : ℂ) + ((-Complex.I / 4) * ((k p * stripL m n lam c φ p : ℝ) : ℂ) + (-(4 * E + c0 m n lam c) / 4) * ((k p * φ p : ℝ) : ℂ)) := fun p hp => by
    rw [pd_pd hφ.smooth, stripL_eq hφ.smooth, pot_im hp]
    unfold aOp rc
    have h3 := Complex.re_add_im (coeff m n lam (c ^ 2) (p.1 + p.2 * Complex.I))
    unfold wc
    push_cast
    linear_combination (k p : ℂ) * φ p * h3
  rw [setIntegral_congr_fun Tst.isOpen_strip.measurableSet e, integral_add (i3.const_mul _) i4, integral_add (i2.const_mul _) (i1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal, h1, h2, hE]
  push_cast
  ring

end Separation.WeakEq
