/-
The forward half of "Completeness of Separation": from the joint limit to weak solutions of `∂_w² K = (P / 8 + E) K` on the two strips.
-/
import Separation.WeakH
import Separation.RepStrip

namespace Separation.WeakEq

open MeasureTheory Set Filter Topology HalfStrip Separation.Tst Separation.JointLim PhaseRule PhaseRule.LinearTest Separation.Cauchy Separation.Wirt ComplexConjugate

variable {φ : ℝ × ℝ → ℝ} {m n lam c : ℝ}

/-- The equation for a pair of the graph. -/
theorem graph_eq {cl : Prop} {x y : H} (h : (x, y) ∈ stripGraph m n lam c cl) (hφ : IsTst φ) :
    ∫ p in strip, x p * stripL m n lam c φ p = ∫ p in strip, y p * φ p := by
  obtain ⟨q₀, h0⟩ := exists_cls hφ.smooth.continuous hφ.cpt
  obtain ⟨q₁, h1⟩ := exists_cls (stripL_cont (m := m) (n := n) (lam := lam) (c := c) hφ) (stripL_supp hφ)
  rw [← inner_eq x q₁ EventuallyEq.rfl h1, ← inner_eq y q₀ EventuallyEq.rfl h0]
  let K : Submodule ℝ (H × H) :=
    { carrier := {p | inner ℝ p.1 q₁ = inner ℝ p.2 q₀}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, inner_add_left] at ha hb ⊢
        rw [ha, hb]
      zero_mem' := by simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, inner_zero_left]
      smul_mem' := fun a p hp => by
        simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left] at hp ⊢
        rw [hp] }
  have hK : IsClosed (K : Set (H × H)) := isClosed_eq (by fun_prop) (by fun_prop)
  refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun q hq => ?_) hK : stripGraph m n lam c cl ≤ K) h
  obtain ⟨F, hF, a1, a2⟩ := hq
  show inner ℝ q.1 q₁ = inner ℝ q.2 q₀
  rw [inner_eq _ _ a1 h1, inner_eq _ _ a2 h0]
  have z : ∀ p, p ∉ strip → φ p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp (hφ.sub h)
  have z2 : ∀ p, p ∉ strip → stripL m n lam c φ p = 0 := fun p hp => by
    rw [stripL_eq hφ.smooth, image_eq_zero_of_notMem_tsupport fun h => hp (hφ.sub (d2_supp _ (d1_supp _ h))), z p hp]; ring
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [z2 p hp, mul_zero], setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [z p hp, mul_zero]]
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F := hF.1
  have c12 : HasCompactSupport (d1 (d2 φ)) := hφ.cpt.mono' (subset_closure.trans ((d1_supp _).trans (d2_supp φ)))
  have i1 : Integrable fun p => F p * d1 (d2 φ) p := (hFs.continuous.mul (d1_smooth (d2_smooth hφ.smooth)).continuous).integrable_of_hasCompactSupport c12.mul_left
  have i2 : Integrable fun p => d1 (d2 F) p * φ p := ((d1_smooth (d2_smooth hFs)).continuous.mul hφ.smooth.continuous).integrable_of_hasCompactSupport hφ.cpt.mul_left
  have i3 : Integrable fun p => F p * stripL m n lam c φ p := (hFs.continuous.mul (stripL_cont hφ)).integrable_of_hasCompactSupport (stripL_supp hφ).mul_left
  have i4 : Integrable fun p => F p * stripL m n lam c φ p - 2 * (F p * d1 (d2 φ) p) := i3.sub (i1.const_mul 2)
  calc ∫ p, F p * stripL m n lam c φ p = ∫ p, (F p * stripL m n lam c φ p - 2 * (F p * d1 (d2 φ) p)) + 2 * (F p * d1 (d2 φ) p) := integral_congr_ae (ae_of_all _ fun p => by ring)
    _ = (∫ p, F p * stripL m n lam c φ p - 2 * (F p * d1 (d2 φ) p)) + ∫ p, 2 * (d1 (d2 F) p * φ p) := by
        rw [integral_add i4 (i1.const_mul 2), integral_const_mul, parts hFs hφ.smooth hφ.cpt, ← integral_const_mul]
    _ = _ := by
        rw [← integral_add i4 (i2.const_mul 2)]
        exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [stripL_eq hφ.smooth, stripL_eq hFs]; ring)

/-- The equation for a pair of the adjoint graph. -/
theorem adj_eq {cl : Prop} {x y : H} {r : ℝ} (h : ∀ p ∈ stripGraph m n lam c cl, inner ℝ p.2 y = r * inner ℝ p.1 x) (hφ : IsTst φ) :
    ∫ p in strip, y p * stripL m n lam c φ p = r * ∫ p in strip, x p * φ p := by
  obtain ⟨q₀, h0⟩ := exists_cls hφ.smooth.continuous hφ.cpt
  obtain ⟨q₁, h1⟩ := exists_cls (stripL_cont (m := m) (n := n) (lam := lam) (c := c) hφ) (stripL_supp hφ)
  rw [← inner_eq y q₁ EventuallyEq.rfl h1, ← inner_eq x q₀ EventuallyEq.rfl h0, real_inner_comm, real_inner_comm q₀ x]
  exact h (q₀, q₁) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨φ, tst_core hφ _, h0, h1⟩))

/-- `∂_w²` of a real function. -/
lemma pd_pd (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (p : ℝ × ℝ) :
    pd (pd fun p => (φ p : ℂ)) p = (((d1 (d1 φ) p - d2 (d2 φ) p : ℝ) : ℂ) - 2 * Complex.I * (d1 (d2 φ) p : ℝ)) / 4 := by
  have h : ∀ {u : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u → ∀ p, pd (fun p => (u p : ℂ)) p = ((d1 u p : ℂ) - Complex.I * (d2 u p : ℂ)) / 2 := fun {u} hu p => by
    have h1 := (Complex.ofRealCLM.hasFDerivAt (x := u p)).comp p (((hu.differentiable (by simp)) p).hasFDerivAt)
    unfold pd
    rw [show fderiv ℝ (fun p => (u p : ℂ)) p = _ from h1.fderiv]
    rfl
  have h1 := d1_smooth hφ
  have h2 := d2_smooth hφ
  have a : ∀ {u : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u → DifferentiableAt ℝ (fun p => (u p : ℂ)) p := fun hu => ((Complex.ofRealCLM.contDiff.comp hu).differentiable (by simp)) p
  have e : (pd fun p => (φ p : ℂ)) = fun p => (1 / 2 : ℂ) * (d1 φ p : ℂ) - (Complex.I / 2) * (d2 φ p : ℂ) := by funext q; rw [h hφ]; ring
  rw [e, pd_sub ((a h1).const_mul _) ((a h2).const_mul _), pd_mul (differentiableAt_const _) (a h1), pd_mul (differentiableAt_const _) (a h2), pd_const, pd_const, h h1, h h2, symm12 hφ]
  push_cast
  linear_combination (d2 (d2 φ) p : ℂ) / 4 * Complex.I_sq

end Separation.WeakEq
