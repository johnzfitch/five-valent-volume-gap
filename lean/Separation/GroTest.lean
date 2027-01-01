/-
Test pairs with support in `O`, the classes of their components, and the operator `aOp` on them.
-/
import Separation.GroMove
import Separation.JointLim
import Separation.FamMeas

namespace Separation.Gro

open HalfStrip Filter Topology Set MeasureTheory Separation.Tst Separation.JointLim PhaseRule PhaseRule.LinearTest

/-- The test functions with support in `strip ∩ O`. -/
def Ts (O : Set (ℝ × ℝ)) : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ strip ∩ O}
  add_mem' := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => ⟨a1.add b1, a2.add b2, (tsupport_add _ _).trans (union_subset a3 b3)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' := fun c φ ⟨a1, a2, a3⟩ => ⟨contDiff_const.smul a1, a2.smul_left (f := fun _ => c), (tsupport_smul_subset_right (fun _ => c) φ).trans a3⟩

variable {O : Set (ℝ × ℝ)}

lemma Ts.tst {φ : ℝ × ℝ → ℝ} (h : φ ∈ Ts O) : IsTst φ := ⟨h.1, h.2.1, h.2.2.trans inter_subset_left⟩

lemma Ts.mem (φ : Ts O) : MemLp (φ : ℝ × ℝ → ℝ) 2 (volume.restrict strip) := (φ.2.1.continuous.memLp_of_hasCompactSupport φ.2.2.1)

/-- The class in `L²`. -/
noncomputable def cl (O : Set (ℝ × ℝ)) : Ts O →ₗ[ℝ] H where
  toFun φ := (Ts.mem φ).toLp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cl_ae (φ : Ts O) : cl O φ =ᵐ[volume.restrict strip] φ := (Ts.mem φ).coeFn_toLp

lemma inner_cl (φ : Ts O) (x : H) : inner ℝ x (cl O φ) = ∫ p in strip, x p * (φ : ℝ × ℝ → ℝ) p := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cl_ae φ] with p hp
  rw [hp]; simp [mul_comm]

/-- The product of a test function with a real part of a holomorphic function. -/
lemma mul_mem {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Om) (φ : Ts O) : (fun p => (h (Cauchy.wc p)).re * (φ : ℝ × ℝ → ℝ) p) ∈ Ts O := by
  obtain ⟨φ, a1, a2, a3⟩ := φ
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => (φ p : ℂ) * h (Cauchy.wc p) := by
    refine Wirt.cut_smooth (U := strip) (Complex.ofRealCLM.contDiff.comp a1) ?_ fun p hp => Wirt.holo_smooth isOpen_Om hh (strip_sub hp)
    exact (closure_mono fun p hp => by rw [Function.mem_support] at hp ⊢; exact fun h => hp (by simp [h])).trans (a3.trans inter_subset_left)
  have h2 : (fun p => (h (Cauchy.wc p)).re * φ p) = fun p => ((φ p : ℂ) * h (Cauchy.wc p)).re := by
    funext p; rw [Complex.re_ofReal_mul, mul_comm]
  refine ⟨?_, a2.mul_left, (tsupport_mul_subset_right).trans a3⟩
  dsimp only
  rw [h2]
  exact Complex.reCLM.contDiff.comp h1

/-- The multiplication as a linear map. -/
noncomputable def mulT {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Om) : Ts O →ₗ[ℝ] Ts O where
  toFun φ := ⟨_, mul_mem hh φ⟩
  map_add' φ ψ := Subtype.ext (funext fun p => mul_add _ _ _)
  map_smul' c φ := Subtype.ext (funext fun p => by simp; ring)

lemma dd_add {φ ψ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) φ) (h2 : ContDiff ℝ (⊤ : ℕ∞) ψ) : d1 (φ + ψ) = d1 φ + d1 ψ ∧ d2 (φ + ψ) = d2 φ + d2 ψ := by
  constructor <;>
  · funext p
    simp only [d1, d2, Pi.add_apply]
    rw [fderiv_add ((h1.differentiable (by simp)) p) ((h2.differentiable (by simp)) p)]; rfl

lemma dd_smul {φ : ℝ × ℝ → ℝ} (c : ℝ) : d1 (c • φ) = c • d1 φ ∧ d2 (c • φ) = c • d2 φ := by
  constructor <;>
  · funext p
    simp only [d1, d2, Pi.smul_apply]
    rw [fderiv_const_smul_field]; rfl

/-- The derivatives. -/
noncomputable def lapT : Ts O →ₗ[ℝ] Ts O where
  toFun φ := ⟨fun p => d1 (d1 φ) p - d2 (d2 φ) p, (d1_smooth (d1_smooth φ.2.1)).sub (d2_smooth (d2_smooth φ.2.1)), by
    have k1 : tsupport (d1 (d1 (φ : ℝ × ℝ → ℝ))) ⊆ tsupport (φ : ℝ × ℝ → ℝ) := (d1_supp _).trans (d1_supp _)
    have k2 : tsupport (d2 (d2 (φ : ℝ × ℝ → ℝ))) ⊆ tsupport (φ : ℝ × ℝ → ℝ) := (d2_supp _).trans (d2_supp _)
    have k3 := (tsupport_sub (d1 (d1 (φ : ℝ × ℝ → ℝ))) (d2 (d2 (φ : ℝ × ℝ → ℝ)))).trans (union_subset k1 k2)
    exact ⟨φ.2.2.1.of_isClosed_subset (isClosed_tsupport _) k3, k3.trans φ.2.2.2⟩⟩
  map_add' φ ψ := Subtype.ext (funext fun p => by
    simp only [Submodule.coe_add, (dd_add φ.2.1 ψ.2.1).1, (dd_add φ.2.1 ψ.2.1).2, (dd_add (d1_smooth φ.2.1) (d1_smooth ψ.2.1)).1, (dd_add (d2_smooth φ.2.1) (d2_smooth ψ.2.1)).2, Pi.add_apply]
    ring)
  map_smul' c φ := Subtype.ext (funext fun p => by
    simp only [Submodule.coe_smul, (dd_smul (φ := (φ : ℝ × ℝ → ℝ)) c).1, (dd_smul (φ := (φ : ℝ × ℝ → ℝ)) c).2, (dd_smul c).1, (dd_smul c).2, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring)

lemma diff_c (m n lam c : ℝ) : DifferentiableOn ℂ (fun w => -4 * coeff m n lam (c ^ 2) w + c0 m n lam c) Om := by
  have h : DifferentiableOn ℂ (coeff m n lam (c ^ 2)) Om := by simpa using differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := c ^ 2) (E := 0)
  exact (h.const_mul (-4)).add_const _

/-- `aOp` on the test functions. -/
noncomputable def aT (m n lam c : ℝ) : Ts O →ₗ[ℝ] Ts O := lapT + mulT (h := fun w => -4 * coeff m n lam (c ^ 2) w + c0 m n lam c) (diff_c m n lam c)

lemma aT_apply (m n lam c : ℝ) (φ : Ts O) : (aT m n lam c φ : ℝ × ℝ → ℝ) = aOp m n lam c φ := by
  funext p
  show d1 (d1 (φ : ℝ × ℝ → ℝ)) p - d2 (d2 (φ : ℝ × ℝ → ℝ)) p + (-4 * coeff m n lam (c ^ 2) (Cauchy.wc p) + c0 m n lam c : ℂ).re * (φ : ℝ × ℝ → ℝ) p = _
  have h1 : (-4 * coeff m n lam (c ^ 2) (Cauchy.wc p) + c0 m n lam c : ℂ).re = -rc m n lam c p + c0 m n lam c := by
    rw [Complex.add_re, Complex.ofReal_re, show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]; unfold rc Cauchy.wc; ring
  rw [h1, aOp]; ring

/-- The dependence on `c`. -/
lemma aT_poly (m n lam c : ℝ) : (aT m n lam c : Ts O →ₗ[ℝ] Ts O) = aT m n lam 0 + c ^ 2 • mulT (h := fun w => -lam * Complex.cosh w / 2 + lam / 2) (by fun_prop) +
    c ^ 4 • mulT (h := fun w => -Complex.cosh w ^ 2 / 4 + 1 / 4) (by fun_prop) := by
  refine LinearMap.ext fun φ => Subtype.ext (funext fun p => ?_)
  show d1 (d1 (φ : ℝ × ℝ → ℝ)) p - d2 (d2 (φ : ℝ × ℝ → ℝ)) p + (-4 * coeff m n lam (c ^ 2) (Cauchy.wc p) + c0 m n lam c : ℂ).re * (φ : ℝ × ℝ → ℝ) p =
    d1 (d1 (φ : ℝ × ℝ → ℝ)) p - d2 (d2 (φ : ℝ × ℝ → ℝ)) p + (-4 * coeff m n lam (0 ^ 2) (Cauchy.wc p) + c0 m n lam 0 : ℂ).re * (φ : ℝ × ℝ → ℝ) p +
      c ^ 2 * ((-lam * Complex.cosh (Cauchy.wc p) / 2 + lam / 2 : ℂ).re * (φ : ℝ × ℝ → ℝ) p) + c ^ 4 * ((-Complex.cosh (Cauchy.wc p) ^ 2 / 4 + 1 / 4 : ℂ).re * (φ : ℝ × ℝ → ℝ) p)
  have h1 : (-4 * coeff m n lam (c ^ 2) (Cauchy.wc p) + c0 m n lam c : ℂ) = (-4 * coeff m n lam (0 ^ 2) (Cauchy.wc p) + c0 m n lam 0) +
      ((c ^ 2 : ℝ) : ℂ) * (-lam * Complex.cosh (Cauchy.wc p) / 2 + lam / 2) + ((c ^ 4 : ℝ) : ℂ) * (-Complex.cosh (Cauchy.wc p) ^ 2 / 4 + 1 / 4) := by
    unfold coeff c0; push_cast; ring
  rw [h1, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring

end Separation.Gro
