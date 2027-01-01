/-
The displacement carries the closed graph for `c'` to the closed graph for `c`.
-/
import Separation.FamVal
import Separation.FamMeas

namespace Separation.Pot

open Set Filter Topology HalfStrip MeasureTheory Separation.Alg Separation.Shift

variable {m n lam ρ η c c' : ℝ}

/-- The multiplier `φ'`. -/
noncomputable def aF (η : ℝ) : A := 1 + η • cX'

lemma aF_apply (η : ℝ) (p : ℝ × ℝ) : aF η p = 1 + η * deriv chi p.1 := rfl

/-- The operator after the displacement. -/
theorem move (hg : Good η) (hc : c ^ 2 = ρ) (hc' : c' ^ 2 = ρ * Real.exp (-η)) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) {p : ℝ × ℝ} (hp : p ∈ strip) :
    (1 + η * deriv chi p.1) * (stripL m n lam c' F (ph η p.1, p.2) - ww m n lam ρ η p * F (ph η p.1, p.2)) = stripL m n lam c (fun p => F (ph η p.1, p.2)) p := by
  have h0 : 1 + η * deriv chi p.1 ≠ 0 := by linarith [(ph'_mem hg.small p.1).1]
  rw [ww_apply m n lam hg hc hc' hp.1]
  unfold stripL
  rw [mixed hF]
  field_simp
  ring

/-- The map of the pairs. -/
noncomputable def J (hg : Good η) (m n lam ρ : ℝ) : H × H →L[ℝ] H × H :=
  (((mv hg.small : H →L[ℝ] H)).comp (ContinuousLinearMap.fst ℝ H H)).prod
    ((M (aF η)).comp ((mv hg.small : H →L[ℝ] H).comp (ContinuousLinearMap.snd ℝ H H) - (M (ww m n lam ρ η)).comp ((mv hg.small : H →L[ℝ] H).comp (ContinuousLinearMap.fst ℝ H H))))

lemma J_apply (hg : Good η) (q : H × H) : J hg m n lam ρ q = (mv hg.small q.1, M (aF η) (mv hg.small q.2 - M (ww m n lam ρ η) (mv hg.small q.1))) := rfl

/-- The inverse map of the pairs. -/
noncomputable def J' (hg : Good η) (m n lam ρ : ℝ) : H × H →L[ℝ] H × H :=
  (((mv hg.small).symm : H →L[ℝ] H).comp (ContinuousLinearMap.fst ℝ H H)).prod
    (((mv hg.small).symm : H →L[ℝ] H).comp ((M (bI η)).comp (ContinuousLinearMap.snd ℝ H H) + (M (ww m n lam ρ η)).comp (ContinuousLinearMap.fst ℝ H H)))

lemma J'_apply (hg : Good η) (q : H × H) : J' hg m n lam ρ q = ((mv hg.small).symm q.1, (mv hg.small).symm (M (bI η) q.2 + M (ww m n lam ρ η) q.1)) := rfl

lemma ab (hg : Good η) (x : H) : M (aF η) (M (bI η) x) = x := by
  rw [M_mul, show aF η * bI η = 1 from Ring.mul_inverse_cancel _ hg.one, M_one]; rfl

lemma ba (hg : Good η) (x : H) : M (bI η) (M (aF η) x) = x := by
  rw [M_mul, show bI η * aF η = 1 from Ring.inverse_mul_cancel _ hg.one, M_one]; rfl

lemma J'_J (hg : Good η) (q : H × H) : J' hg m n lam ρ (J hg m n lam ρ q) = q := by
  rw [J_apply, J'_apply]
  dsimp only
  rw [ba hg, sub_add_cancel, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]

variable {closed : Prop}

lemma test_J (hg : Good η) (hc : c ^ 2 = ρ) (hc' : c' ^ 2 = ρ * Real.exp (-η)) {q : H × H} (hq : q ∈ testGraph m n lam c' (IsCore closed)) :
    J hg m n lam ρ q ∈ testGraph m n lam c (IsCore closed) := by
  obtain ⟨F, hF, h1, h2⟩ := hq
  have k1 := (qmp hg.small).ae h1
  have k2 := (qmp hg.small).ae h2
  refine ⟨_, (keep_ph hg.small).core hF, ?_, ?_⟩
  · filter_upwards [mv_ae hg.small q.1, k1] with p a1 a2
    rw [J_apply]; exact a1.trans a2
  · rw [J_apply]
    filter_upwards [M_ae (aF η) (mv hg.small q.2 - M (ww m n lam ρ η) (mv hg.small q.1)), Lp.coeFn_sub (mv hg.small q.2) (M (ww m n lam ρ η) (mv hg.small q.1)),
      M_ae (ww m n lam ρ η) (mv hg.small q.1), mv_ae hg.small q.1, mv_ae hg.small q.2, k1, k2, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p a1 a2 a3 a4 a5 a6 a7 a8
    rw [a1, a2, Pi.sub_apply, a3, a4, a5]
    rw [pl_apply] at a6 a7
    rw [a6, a7, aF_apply]
    exact move hg hc hc' hF.1 a8

lemma test_J' (hg : Good η) (hc : c ^ 2 = ρ) (hc' : c' ^ 2 = ρ * Real.exp (-η)) {q : H × H} (hq : q ∈ testGraph m n lam c (IsCore closed)) :
    J' hg m n lam ρ q ∈ testGraph m n lam c' (IsCore closed) := by
  obtain ⟨F, hF, h1, h2⟩ := hq
  have hF' := (keep_symm hg.small).core hF
  have k1 := (qmp' hg.small).ae h1
  have k2 := (qmp' hg.small).ae h2
  refine ⟨_, hF', ?_, ?_⟩
  · filter_upwards [mv_symm_ae hg.small q.1, k1] with p a1 a2
    rw [J'_apply]; exact a1.trans a2
  · rw [J'_apply]
    have k3 := (qmp' hg.small).ae (Lp.coeFn_add (M (bI η) q.2) (M (ww m n lam ρ η) q.1))
    have k4 := (qmp' hg.small).ae (M_ae (bI η) q.2)
    have k5 := (qmp' hg.small).ae (M_ae (ww m n lam ρ η) q.1)
    have k6 := (qmp' hg.small).ae (ae_restrict_mem (μ := volume) (s := strip) (measurableSet_Ioi.prod measurableSet_Ioo))
    filter_upwards [mv_symm_ae hg.small (M (bI η) q.2 + M (ww m n lam ρ η) q.1), k1, k2, k3, k4, k5, k6] with p a1 a2 a3 a4 a5 a6 a7
    rw [a1]
    rw [pl_symm] at a2 a3 a4 a5 a6 a7
    rw [a4, Pi.add_apply, a5, a6, a2, a3]
    have b1 := move (m := m) (n := n) (lam := lam) hg hc hc' hF'.1 a7
    have b2 : ph η ((hom hg.small).symm p.1) = p.1 := (hom hg.small).apply_symm_apply _
    have b3 : (fun p : ℝ × ℝ => F ((hom hg.small).symm (ph η p.1), p.2)) = F := funext fun p => by
      rw [show (hom hg.small).symm (ph η p.1) = p.1 from (hom hg.small).symm_apply_apply _]
    dsimp only at b1
    rw [b2, b3] at b1
    rw [← b1, bI_apply hg.one]
    have h0 : 1 + η * deriv chi ((hom hg.small).symm p.1) ≠ 0 := by linarith [(ph'_mem hg.small ((hom hg.small).symm p.1)).1]
    dsimp only
    field_simp
    ring

/-- **The closed graphs correspond.** -/
theorem mem_iff (hg : Good η) (hc : c ^ 2 = ρ) (hc' : c' ^ 2 = ρ * Real.exp (-η)) (q : H × H) :
    q ∈ stripGraph m n lam c' closed ↔ J hg m n lam ρ q ∈ stripGraph m n lam c closed := by
  have gen : ∀ {c₁ c₂ : ℝ} (T : H × H →L[ℝ] H × H), (∀ q ∈ testGraph m n lam c₁ (IsCore closed), T q ∈ testGraph m n lam c₂ (IsCore closed)) →
      ∀ q ∈ stripGraph m n lam c₁ closed, T q ∈ stripGraph m n lam c₂ closed := fun {c₁ c₂} T hT => by
    have h1 : stripGraph m n lam c₁ closed ≤ (stripGraph m n lam c₂ closed).comap (T : H × H →ₗ[ℝ] H × H) := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun q hq => ?_) ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (hT q hq))
    exact fun q hq => h1 hq
  constructor
  · exact gen _ (fun q hq => test_J hg hc hc' hq) q
  · intro h
    have := gen (J' hg m n lam ρ) (fun q hq => test_J' hg hc hc' hq) _ h
    rwa [J'_J] at this

end Separation.Pot
