/-
"Completeness of Separation" (`complete.tex`) with Proposition 2.2 of `phase.tex`: a matrix that passes the test, seen on the half-plane with both strips. The half-turn and the
translation act on the extended solutions, and `K = v* C v` has the size `O(|w|^(1/2))` at both corners.
-/
import Separation.CornerBound
import PhaseRule.LinearTestTurn
import PhaseRule.LinearTest

namespace Separation.Ext

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm HalfStrip

variable {m n lam ρ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}

/-- `F` is a pair of independent solutions on the half-plane with both strips. -/
structure Basis (m n lam ρ : ℝ) (E : ℂ) (F : Fin 2 → ℂ → ℂ) : Prop where
  sol : ∀ a, Sol Om (fun w => coeff m n lam ρ w + E) (F a)
  zero : ∀ a, ∀ w ∉ Om, F a w = 0
  wr : ∀ w ∈ Om, wr (F 0) (F 1) w ≠ 0

theorem one_mem : (1 : ℂ) ∈ Om := Or.inl (by simp [Rp])

/-- The extension of an independent pair. -/
theorem exists_basis {f : Fin 2 → ℂ → ℂ} (hf : ∀ a, IsSol m n lam ρ E (f a)) (hi : ∀ u : Fin 2 → ℂ, (∀ w : ℂ, 0 < w.re → ∑ a, u a * f a w = 0) → u = 0) :
    ∃ F, Basis m n lam ρ E F ∧ ∀ a, EqOn (F a) (f a) Rp := by
  have hq := differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)
  choose F sF eF zF using fun a => exists_extension hq (show Sol Rp _ (f a) from hf a)
  refine ⟨F, ⟨sF, zF, fun w hw h => ?_⟩, eF⟩
  by_cases h1 : ∃ w ∈ Om, F 1 w ≠ 0
  · obtain ⟨w₁, hw₁, h1⟩ := h1
    rw [(sF 0).wr_const (sF 1) isOpen_Om preconnected_Om hw hw₁] at h
    have h2 := (sF 0).prop_of_wr (sF 1) isOpen_Om preconnected_Om hq hw₁ h1 h
    have := congrFun (hi ![1, -(F 0 w₁ / F 1 w₁)] fun w hw => by
      have h3 := h2 (Rp_sub hw)
      simp only at h3
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← eF 0 hw, ← eF 1 hw]
      rw [h3]; ring) 0
    simp at this
  · push Not at h1
    have := congrFun (hi ![0, 1] fun w hw => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← eF 1 hw, h1 w (Rp_sub hw)]; ring) 1
    simp at this

/-- A combination that vanishes on an open part of `Om` is trivial. -/
theorem Basis.indep (hF : Basis m n lam ρ E F) {w : ℂ} (hw : w ∈ Om) {x y : ℂ} (h0 : x * F 0 w + y * F 1 w = 0) (h1 : x * deriv (F 0) w + y * deriv (F 1) w = 0) :
    x = 0 ∧ y = 0 := by
  have hW := hF.wr w hw
  unfold LinearTest.wr at hW
  exact ⟨(mul_eq_zero.1 (show x * (F 0 w * deriv (F 1) w - deriv (F 0) w * F 1 w) = 0 by linear_combination deriv (F 1) w * h0 - F 1 w * h1)).resolve_right hW,
    (mul_eq_zero.1 (show y * (F 0 w * deriv (F 1) w - deriv (F 0) w * F 1 w) = 0 by linear_combination -deriv (F 0) w * h0 + F 0 w * h1)).resolve_right hW⟩

/-- Every solution on a connected part is a combination. -/
theorem Basis.matrix (hF : Basis m n lam ρ E F) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) (hs : Ω ⊆ Om) {w₀ : ℂ} (h0 : w₀ ∈ Ω) {y : Fin 2 → ℂ → ℂ}
    (hy : ∀ a, Sol Ω (fun w => coeff m n lam ρ w + E) (y a)) : ∃ A : Matrix (Fin 2) (Fin 2) ℂ, ∀ w ∈ Ω, ∀ a, y a w = A.mulVec (fun b => F b w) a := by
  have hq := (differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)).mono hs
  choose A B h using fun a => ((hF.sol 0).mono hs).exists_comb ((hF.sol 1).mono hs) (hy a) hΩ hc hq h0 (hF.wr _ (hs h0))
  refine ⟨fun a b => if b = 0 then A a else B a, fun w hw a => ?_⟩
  rw [h a hw]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The half-turn, known on the imaginary axis, holds on the whole strip. -/
theorem Basis.turn (hF : Basis m n lam ρ E F) {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : ∀ t ∈ Ioo 0 Real.pi, ∀ a, F a (t * I) = R.mulVec (fun b => F b (-(t * I))) a) :
    ∀ w ∈ Lo, ∀ a, F a (-w) = R.mulVec (fun b => F b w) a := by
  obtain ⟨A, hA⟩ := hF.matrix isOpen_Lo convex_Lo.isPreconnected Lo_sub lo_pt.2 fun a => (hF.sol a).turn fun w => by simp only [coeff_neg]
  suffices A = R by subst this; exact hA
  have hmem : ∀ t ∈ Ioo 0 Real.pi, (-(t * I) : ℂ) ∈ Lo := fun t ht => by simp only [Lo, mem_ofPred_eq]; simp; exact ⟨ht.2, ht.1⟩
  ext a b
  have h1 : ∀ t ∈ Ioo 0 Real.pi, (A a 0 - R a 0) * F 0 (-(t * I)) + (A a 1 - R a 1) * F 1 (-(t * I)) = 0 := fun t ht => by
    have a1 := hA _ (hmem t ht) a
    rw [neg_neg, hR t ht a] at a1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a1
    linear_combination -a1
  have h2 : (1 : ℝ) ∈ Ioo 0 Real.pi := ⟨one_pos, by linarith [Real.pi_gt_three]⟩
  have hd : ∀ b, HasDerivAt (fun t : ℝ => F b (-(t * I))) (deriv (F b) (-((1 : ℝ) * I)) * -I) 1 := fun b => by
    have e : HasDerivAt (fun t : ℝ => (-(t * I) : ℂ)) (-I) 1 := by
      have h : HasDerivAt (fun t : ℝ => (t * I : ℂ)) I 1 := by simpa using (ofRealCLM.hasDerivAt (x := (1 : ℝ))).mul_const I
      exact h.fun_neg
    exact ((hF.sol b).hasDerivAt isOpen_Om (Lo_sub (hmem 1 h2))).comp (1 : ℝ) e
  have h3 := (((hd 0).const_mul (A a 0 - R a 0)).add ((hd 1).const_mul (A a 1 - R a 1))).unique
    ((hasDerivAt_const (1 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (by filter_upwards [Ioo_mem_nhds h2.1 h2.2] with t ht using h1 t ht))
  obtain ⟨e1, e2⟩ := hF.indep (Lo_sub (hmem 1 h2)) (h1 1 h2) (mul_right_cancel₀ (neg_ne_zero.2 I_ne_zero) (by linear_combination h3))
  fin_cases b
  · exact sub_eq_zero.1 e1
  · exact sub_eq_zero.1 e2

/-- The solutions in the coordinate of the second corner. -/
theorem Basis.sharp (hF : Basis m n lam ρ E F) (hM : ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec (fun b => F b w) a) :
    ∃ G, Basis n m (-lam) ρ E G ∧ (∀ w ∈ Rp ∪ Lo, ∀ a, G a w = F a (w + Real.pi * I)) ∧
      ∀ w ∈ Rp ∪ Up, ∀ a, G a w = M.mulVec (fun b => F b (w - Real.pi * I)) a := by
  have hq := differentiableOn_coeff (m := n) (n := m) (lam := -lam) (ρ := ρ) (E := E)
  have s1 : ∀ a, ∀ Ω : Set ℂ, (∀ w ∈ Ω, w + Real.pi * I ∈ Om) → Sol Ω (fun w => coeff n m (-lam) ρ w + E) fun w => F a (w + Real.pi * I) := fun a Ω h =>
    (((hF.sol a).shift (Real.pi * I)).mono h).congr_coeff fun w _ => by rw [coeff_pi]
  have s2 : ∀ a, ∀ Ω : Set ℂ, (∀ w ∈ Ω, w - Real.pi * I ∈ Om) → Sol Ω (fun w => coeff n m (-lam) ρ w + E) fun w => F a (w - Real.pi * I) := fun a Ω h =>
    (((hF.sol a).shift (-(Real.pi * I))).mono h).congr_coeff fun w _ => by
      have := coeff_pi (m := n) (n := m) (lam := -lam) (ρ := ρ) (w + -(Real.pi * I))
      rw [neg_add_cancel_right, neg_neg] at this
      simp only [this]
  choose G a1 a2 a3 using fun a => exists_extension hq (s1 a Rp fun w hw => Rp_sub (add_pi_mem_Rp.2 hw))
  have hlo : ∀ w ∈ Rp ∪ Lo, ∀ a, G a w = F a (w + Real.pi * I) := fun w hw a => by
    rcases hw with hw | hw
    · exact a2 a hw
    · exact ((a1 a).mono Lo_sub).eqOn_of_open (s1 a Lo fun w hw => Up_sub (add_pi_mem_Up hw)) isOpen_Lo convex_Lo.isPreconnected (hq.mono Lo_sub)
        (isOpen_Rp.inter isOpen_Lo) inter_subset_right ⟨_, lo_pt⟩ (fun w hw => a2 a hw.1) hw
  refine ⟨G, ⟨a1, a3, fun w hw => ?_⟩, hlo, fun w hw a => ?_⟩
  · rw [(a1 0).wr_const (a1 1) isOpen_Om preconnected_Om hw (Lo_sub lo_pt.2)]
    have h1 := fun a => deriv_eqOn isOpen_Lo (fun w hw => hlo w (Or.inr hw) a) lo_pt.2
    simp only [deriv_comp_add_const] at h1
    unfold LinearTest.wr
    rw [h1, h1, hlo _ (Or.inr lo_pt.2), hlo _ (Or.inr lo_pt.2)]
    exact hF.wr _ (Up_sub (add_pi_mem_Up lo_pt.2))
  · have e : ∀ w ∈ Rp, G a w = M.mulVec (fun b => F b (w - Real.pi * I)) a := fun w hw => by
      rw [a2 a hw, ← hM _ (sub_pi_mem_Rp.2 hw)]; ring_nf
    rcases hw with hw | hw
    · exact e w hw
    · have s3 := (s2 0 Up fun w hw => Lo_sub (sub_pi_mem_Lo hw)).comb (s2 1 Up fun w hw => Lo_sub (sub_pi_mem_Lo hw)) isOpen_Up (M a 0) (M a 1)
      have h1 := ((a1 a).mono Up_sub).eqOn_of_open s3 isOpen_Up convex_Up.isPreconnected
        (hq.mono Up_sub) (isOpen_Rp.inter isOpen_Up) inter_subset_right ⟨_, up_pt⟩ (fun w hw => by
          simp only [e w hw.1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]) hw
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

end Separation.Ext
