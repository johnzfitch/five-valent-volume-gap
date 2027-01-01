/-
The forward half of "Completeness of Separation": the two weak equations give one Hermitian matrix, and the walls `t = 0`, `s = 0` and the closed wall `t = π` give its relations.
-/
import Separation.WeakTwo
import Separation.TestThree
import Separation.JointMain

namespace Separation.Walls

open MeasureTheory Set Filter Topology HalfStrip Separation.Tst Separation.JointLim Separation.WeakEq PhaseRule PhaseRule.LinearTest Separation.Rep Separation.Cauchy Separation.Ext ComplexConjugate Matrix Complex Separation.Copy

variable {m n lam c σ μ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {cl : Prop} {x y : H}

lemma fm_im {C : Matrix (Fin 2) (Fin 2) ℂ} (hC : C.IsHermitian) (w : ℂ) : (fm C F w).im = 0 := by
  have := fm_conj (F := F) C w
  rw [hC.eq] at this
  exact conj_eq_iff_im.1 this.symm

lemma strip_conn : IsPreconnected strip := ((convex_Ioi 0).prod (convex_Ioo 0 Real.pi)).isPreconnected
lemma lstrip_eq : lstrip = Ioi 0 ×ˢ Ioo (-Real.pi) 0 := by
  ext p; simp only [lstrip, strip, rf, mem_preimage, mem_prod, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨a, b, d⟩; exact ⟨a, by linarith, by linarith⟩
  · rintro ⟨a, b, d⟩; exact ⟨a, by linarith, by linarith⟩
lemma lstrip_conn : IsPreconnected lstrip := by rw [lstrip_eq]; exact ((convex_Ioi 0).prod (convex_Ioo _ _)).isPreconnected
lemma one_strip : ((1, 1) : ℝ × ℝ) ∈ strip := ⟨mem_Ioi.2 one_pos, one_pos, by linarith [Real.pi_gt_three]⟩

lemma int_comb (a b : ℝ) {g : ℝ × ℝ → ℝ} (h1 : IntegrableOn (fun p => y p * g p) strip) (h2 : IntegrableOn (fun p => x p * g p) strip) :
    ∫ p in strip, (a • y + b • x : H) p * g p = a * (∫ p in strip, y p * g p) + b * ∫ p in strip, x p * g p := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul a) (h2.const_mul b)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (a • y) (b • x), Lp.coeFn_smul a y, Lp.coeFn_smul b x] with p e1 e2 e3
  rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

lemma int_mul (k : H) {g : ℝ × ℝ → ℝ} (h1 : Continuous g) (h2 : HasCompactSupport g) : IntegrableOn (fun p => k p * g p) strip := by
  have hk : LocallyIntegrable k (volume.restrict strip) := (Lp.memLp k).locallyIntegrable (by norm_num)
  refine (hk.integrable_smul_left_of_hasCompactSupport h1 h2).congr (Eventually.of_forall fun p => ?_)
  simp only [smul_eq_mul]; ring

/-- The two matrices. -/
theorem exists_pair (hσ : 0 < σ) (hF : Basis m n lam (c ^ 2) E F) (hE : 4 * E = ((μ - c0 m n lam c : ℝ) : ℂ) + I * σ) (hg : (x, y) ∈ stripGraph m n lam c cl)
    (ha : ∀ p ∈ stripGraph m n lam c cl, inner ℝ p.2 y = σ ^ 2 * inner ℝ p.1 x)
    (h : ∀ φ, IsTst φ → (∫ p in strip, x p * aOp m n lam c φ p = μ * ∫ p in strip, x p * φ p) ∧ ∫ p in strip, y p * aOp m n lam c φ p = μ * ∫ p in strip, y p * φ p) :
    ∃ C C' : Matrix (Fin 2) (Fin 2) ℂ, C.IsHermitian ∧ C'.IsHermitian ∧ (∀ᵐ p, p ∈ strip → σ⁻¹ * y p - x p = (fm C F (wc p)).re) ∧
      ∀ᵐ p, p ∈ strip → σ⁻¹ * y p + x p = (fm C' F (wc (rf p))).re := by
  have key : ∀ e : ℝ, e ^ 2 = 1 → (∀ φ, IsTst φ → ∫ p in strip, (σ⁻¹ • y + e • x : H) p * stripL m n lam c φ p = (e * σ) * ∫ p in strip, (σ⁻¹ • y + e • x : H) p * φ p) ∧
      ∀ φ, IsTst φ → ∫ p in strip, (σ⁻¹ • y + e • x : H) p * aOp m n lam c φ p = μ * ∫ p in strip, (σ⁻¹ • y + e • x : H) p * φ p := fun e he => by
    constructor
    · intro φ hφ
      rw [int_comb _ _ (int_mul y (stripL_cont hφ) (stripL_supp hφ)) (int_mul x (stripL_cont hφ) (stripL_supp hφ)), int_comb _ _ (int_mul y hφ.smooth.continuous hφ.cpt) (int_mul x hφ.smooth.continuous hφ.cpt),
        adj_eq ha hφ, graph_eq hg hφ]
      field_simp
      linear_combination (-(∫ p in strip, x p * φ p) * σ) * he
    · intro φ hφ
      rw [int_comb _ _ (int_mul y (aOp_cont hφ) (aOp_supp hφ)) (int_mul x (aOp_cont hφ) (aOp_supp hφ)), int_comb _ _ (int_mul y hφ.smooth.continuous hφ.cpt) (int_mul x hφ.smooth.continuous hφ.cpt),
        (h φ hφ).1, (h φ hφ).2]
      ring
  have ev : ∀ e : ℝ, ∀ᵐ p, p ∈ strip → (σ⁻¹ • y + e • x : H) p = σ⁻¹ * y p + e * x p := fun e => by
    rw [← ae_restrict_iff' Tst.isOpen_strip.measurableSet]
    filter_upwards [Lp.coeFn_add (σ⁻¹ • y) (e • x), Lp.coeFn_smul σ⁻¹ y, Lp.coeFn_smul e x] with p e1 e2 e3
    rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  obtain ⟨u1, u2⟩ := key (-1) (by norm_num)
  obtain ⟨v1, v2⟩ := key 1 (by norm_num)
  have w1 := weak_up (E := E) u1 u2 (by rw [hE]; push_cast; ring)
  have w2 := weak_down (E := E) v1 v2 (by rw [hE]; push_cast; ring)
  obtain ⟨C, hC, h1⟩ := exists_matrix hF Tst.isOpen_strip strip_conn one_strip strip_sub (loc_of_memLp Tst.isOpen_strip (Lp.memLp _)) w1
  obtain ⟨C', hC', h2⟩ := exists_matrix hF isOpen_lstrip lstrip_conn (p₀ := rf (1, 1)) (by rw [lstrip, mem_preimage, rf_rf]; exact one_strip) lstrip_sub
    (loc_of_memLp isOpen_lstrip ((Lp.memLp _).comp_measurePreserving rf_mps)) w2
  refine ⟨C, C', hC, hC', ?_, ?_⟩
  · filter_upwards [h1, ev (-1)] with p e1 e2 hp
    rw [← e1 hp, ofReal_re, e2 hp]; ring
  · filter_upwards [rf_mp.quasiMeasurePreserving.ae h2, ev 1] with p e1 e2 hp
    rw [← e1 (by rw [lstrip, mem_preimage, rf_rf]; exact hp), Function.comp_apply, rf_rf, ofReal_re, e2 hp]; ring

end Separation.Walls
