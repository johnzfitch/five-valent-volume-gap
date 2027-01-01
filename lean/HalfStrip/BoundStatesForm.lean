/-
The ladder operators on the class `D` and the induction on `m`. See section 1 of `CORNER.md`.
-/
import HalfStrip.BoundStatesStep
import HalfStrip.BoundStatesPrim

namespace HalfStrip.BoundStates

open MeasureTheory Set
open scoped ContDiff

/-- `A = d/dx + μ tanh x`. -/
noncomputable def opA (μ : ℝ) : D →ₗ[ℝ] D := dd + μ • tt

/-- `A* = -d/dx + μ tanh x`. -/
noncomputable def opB (μ : ℝ) : D →ₗ[ℝ] D := -dd + μ • tt

/-- `-d²/dx² - c / cosh² x`, with `1 / cosh² = 1 - tanh²`. -/
noncomputable def opH (c : ℝ) : D →ₗ[ℝ] D := -(dd ∘ₗ dd) - c • (LinearMap.id - tt ∘ₗ tt)

theorem opA_apply (μ : ℝ) (f : D) : opA μ f = dd f + μ • tt f := rfl

theorem opB_apply (μ : ℝ) (f : D) : opB μ f = -dd f + μ • tt f := rfl

theorem opH_apply (c : ℝ) (f : D) : opH c f = -dd (dd f) - c • (f - tt (tt f)) := rfl

theorem opA_opB (μ : ℝ) (f : D) : opA μ (opB μ f) = opH (μ ^ 2 - μ) f + μ ^ 2 • f := by
  simp only [opA_apply, opB_apply, opH_apply, map_add, map_neg, map_smul, dd_tt]
  module

theorem opB_opA (μ : ℝ) (f : D) : opB μ (opA μ f) = opH (μ ^ 2 + μ) f + μ ^ 2 • f := by
  simp only [opA_apply, opB_apply, opH_apply, map_add, map_smul, dd_tt]
  module

theorem ip_opB (μ : ℝ) (f g : D) : ip (opB μ f) g = ip f (opA μ g) := by
  simp [opA_apply, opB_apply, ip_dd, ip_tt]

/-- The quadratic form of `-d²/dx² - c / cosh² x`. -/
theorem ip_opH (c : ℝ) (f : D) :
    ip (opH c f) f = (∫ x, deriv (f : ℝ → ℝ) x ^ 2) - c * ∫ x, (f : ℝ → ℝ) x ^ 2 / Real.cosh x ^ 2 := by
  have h1 : ip (dd f) (dd f) = ∫ x, deriv (f : ℝ → ℝ) x ^ 2 :=
    integral_congr_ae (.of_forall fun x => (sq (deriv (f : ℝ → ℝ) x)).symm)
  have h2 : ip (f - tt (tt f)) f = ∫ x, (f : ℝ → ℝ) x ^ 2 / Real.cosh x ^ 2 :=
    integral_congr_ae (.of_forall fun x => by
      change ((f : ℝ → ℝ) x - Real.tanh x * (Real.tanh x * (f : ℝ → ℝ) x)) * (f : ℝ → ℝ) x = (f : ℝ → ℝ) x ^ 2 / Real.cosh x ^ 2
      rw [div_eq_mul_one_div, ← one_sub_tanh_sq]; ring)
  have h3 : ip (dd (dd f)) f = -ip (dd f) (dd f) := ip_dd _ _
  rw [opH_apply, map_sub, map_neg, map_smul, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, h3, h1, h2, neg_neg,
    smul_eq_mul]

/-- The bound states of `H_m`, and the positivity of `H_m` on their complement, on the class `D`. -/
theorem exists_good (m : ℕ) : ∃ u : Fin m → D, Good ip (opH ((m : ℝ) ^ 2 - 1 / 4)) (fun j => (j : ℝ) + 1 / 2) u := by
  induction m with
  | zero =>
    refine ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0, fun f => ?_⟩
    rw [ip_opH]
    have h1 : 0 ≤ ∫ x, deriv (f : ℝ → ℝ) x ^ 2 := integral_nonneg fun x => sq_nonneg _
    have h2 : 0 ≤ ∫ x, (f : ℝ → ℝ) x ^ 2 / Real.cosh x ^ 2 := integral_nonneg fun x => by positivity
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero]
    linarith
  | succ m ih =>
    obtain ⟨u, hu⟩ := ih
    set μ : ℝ := (m : ℝ) + 1 / 2 with hμ
    have hμ2 : 1 / 2 ≤ μ := by rw [hμ]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [show (m : ℝ) ^ 2 - 1 / 4 = μ ^ 2 - μ by rw [hμ]; ring] at hu
    rw [show ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 = μ ^ 2 + μ by rw [hμ]; push_cast; ring]
    let s : D := ⟨_, cosh_rpow_mem hμ2⟩
    have hs : opA μ s = 0 := by
      apply Subtype.ext
      funext x
      change deriv (fun x => Real.cosh x ^ (-μ)) x + μ * (Real.tanh x * Real.cosh x ^ (-μ)) = 0
      rw [(hasDerivAt_cosh_rpow (-μ) x).deriv]; ring
    have hN : 0 < ip s s := by
      have hcont : Continuous fun x => Real.cosh x ^ (-μ) * Real.cosh x ^ (-μ) :=
        (contDiff_cosh_rpow _).continuous.mul (contDiff_cosh_rpow _).continuous
      have hp : ∀ x, 0 < Real.cosh x ^ (-μ) * Real.cosh x ^ (-μ) := fun x =>
        mul_pos (Real.rpow_pos_of_pos (Real.cosh_pos x) _) (Real.rpow_pos_of_pos (Real.cosh_pos x) _)
      exact integral_pos_of_integrable_nonneg_nonzero (x := 0) hcont (D.integrable s s) (fun x => (hp x).le) (hp 0).ne'
    refine ⟨_, hu.step (B := opB μ) (s := (√(ip s s))⁻¹ • s) ip_symm ip_nonneg (opA_opB μ) (opB_opA μ) (ip_opB μ) (fun j hj => ?_)
      (by rw [map_smul, hs, smul_zero]) ?_ fun f hf => ?_⟩
    · have : (j : ℝ) < m := by exact_mod_cast hj
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      nlinarith
    · rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hN.le,
        inv_mul_cancel₀ hN.ne']
    · rw [map_smul, smul_eq_mul] at hf
      have hf' := (mul_eq_zero.1 hf).resolve_left (inv_pos.2 (Real.sqrt_pos.2 hN)).ne'
      obtain ⟨g, hg, hgf⟩ := exists_primitive hμ2 f.2 hf'
      exact ⟨⟨g, hg⟩, Subtype.ext (funext hgf)⟩

end HalfStrip.BoundStates
