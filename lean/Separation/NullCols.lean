/-
The forward half of "Completeness of Separation": the four columns of coefficients exist and are null.
-/
import Separation.CornerTurn
import Separation.CornerL2
import Separation.InfNull
import Separation.TestThree

namespace Separation.NullCols

open Complex Filter Topology Set MeasureTheory PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm Separation.Rep Separation.Ext Separation.CornerZ ComplexConjugate Matrix HalfStrip

variable {m n lam c ρ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ}

/-- The size of the form on the strip. -/
def Sq (C : Matrix (Fin 2) (Fin 2) ℂ) (F : Fin 2 → ℂ → ℂ) : Prop := IntegrableOn (fun p : ℝ × ℝ => ‖fm C F (p.1 + p.2 * I)‖ ^ 2) strip

/-- One corner. -/
theorem corner (hm : 0 ≤ m) (hF : Basis m n lam ρ E F)
    (h : (∃ (R : Matrix (Fin 2) (Fin 2) ℂ) (ε : ℂ), (∀ w ∈ Lo, ∀ a, F a (-w) = R.mulVec (fun b => F b w) a) ∧ R.conjTranspose * C * R = ε • C ∧ (ε = -1 ∨ ε = 1 ∧ m = 0)) ∨
      (1 ≤ m ∧ ∃ ε : ℝ, |ε| = 1 ∧ IntegrableOn (fun p : ℝ × ℝ => ‖fm C F (p.1 + (ε * p.2 : ℝ) * I)‖ ^ 2) (Ioo 0 1 ×ˢ Ioo 0 1))) :
    ∃ b, (∀ a, SingularCoeff m (fun x => F a x) (b a)) ∧ IsNull C b := by
  obtain ⟨Y, k, Z, δ, L, T⟩ := exists_pair hm n lam ρ E
  have hq := differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)
  choose P Q hPQ using fun a => T.sol.exists_comb T.reg.sol (hF.sol a) isOpen_Om preconnected_Om hq one_mem (by
    have := T.wr 1 one_mem
    unfold LinearTest.wr at this ⊢
    intro h; exact one_ne_zero (α := ℂ) (by linear_combination -this - h))
  have hP : bf C P P = 0 := by
    rcases h with ⟨R, ε, hR, hC, hc⟩ | ⟨h1, ε, he, hi⟩
    · exact null_of_turn T hq (fun w => by simp only [coeff_neg]) (fun a w hw => hPQ a hw) hR hC hc
    · exact null_of_L2 T h1 (fun a w hw => hPQ a hw) he one_pos hi
  refine ⟨fun a => P a * bz m, fun a => ?_, ?_⟩
  · have h1 := ((coeff_Z T hm).const_mul (P a)).add ((coeff_Y T hm).const_mul (Q a))
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hPQ a (Rp_sub (by simpa [Rp] using hx) : (x : ℂ) ∈ Om)]
    ring
  · show bf C _ _ = 0
    have : bf C (fun a => P a * bz m) (fun a => P a * bz m) = conj (bz m) * bz m * bf C P P := by simp only [bf_eq, map_mul]; ring
    rw [this, hP, mul_zero]

lemma unit_sub : Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ⊆ strip := prod_mono Ioo_subset_Ioi_self (Ioo_subset_Ioo_right (by linarith [Real.pi_gt_three]))

/-- The corner `w = 0`. -/
theorem zero_col {d : ℕ} (hF : Basis d n lam ρ E F) {R : Matrix (Fin 2) (Fin 2) ℂ} (hR : ∀ w ∈ Lo, ∀ a, F a (-w) = R.mulVec (fun b => F b w) a) (hC : R.conjTranspose * C * R = C)
    (hi : Sq C F) : ∃ b, (∀ a, SingularCoeff d (fun x => F a x) (b a)) ∧ IsNull C b := by
  refine corner d.cast_nonneg hF ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Or.inl ⟨R, 1, hR, by rw [hC, one_smul], Or.inr ⟨rfl, Nat.cast_zero⟩⟩
  · refine Or.inr ⟨Nat.one_le_cast.2 hd, 1, abs_one, ?_⟩
    simp only [one_mul]
    exact hi.mono_set unit_sub

/-- The corner `w = πi`. -/
theorem pi_col {dn : ℕ} (hF : Basis m (dn / 2) lam (c ^ 2) E F) {R M : Matrix (Fin 2) (Fin 2) ℂ} (hR : ∀ w ∈ Lo, ∀ a, F a (-w) = R.mulVec (fun b => F b w) a) (hC : R.conjTranspose * C * R = C)
    (hM : ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec (fun b => F b w) a) (hMC : M.conjTranspose * C * M = (-1 : ℂ) ^ dn • C)
    (hi : Sq C F) : ∃ b, (∀ a, SingularCoeff (dn / 2) (fun x => F a (x + Real.pi * I)) (b a)) ∧ IsNull C b := by
  obtain ⟨G, hG, g1, g2⟩ := hF.sharp hM
  obtain ⟨S, hS⟩ := TestLine.exists_turn hG
  have key : S.conjTranspose * C * S = (-1 : ℂ) ^ dn • C := by
    refine sub_eq_zero.1 (fm_zero hG isOpen_Lo Lo_sub lo_pt.2 fun w hw => ?_)
    have hu : w + Real.pi * I ∈ Up := add_pi_mem_Up hw
    have e1 : fm C G (-w) = fm (M.conjTranspose * C * M) F (-w - Real.pi * I) := TestLine.fm_map (F := fun a z => if z = -w then G a z else F a z) (w := -w - Real.pi * I) (w' := -w) (fun a => by
      have hne : -w - Real.pi * I ≠ -w := fun h => by simp [Real.pi_ne_zero] at h
      simp only [ite_true, ite_eq_right hne]
      exact g2 _ (Or.inr (neg_mem_Up hw)) a) |> fun h => by
        have hne : -w - Real.pi * I ≠ -w := fun h => by simp [Real.pi_ne_zero] at h
        simpa only [fm, ite_true, ite_eq_right hne] using h
    have e2 : fm C F (w + Real.pi * I) = fm C F (-(w + Real.pi * I)) := by
      have hl : -(w + Real.pi * I) ∈ Lo := by simp only [Lo, Up, mem_ofPred_eq, neg_im] at hu ⊢; constructor <;> linarith [hu.1, hu.2]
      have := TestLine.fm_map (C := C) (hR _ hl)
      rwa [hC, neg_neg] at this
    have e3 : fm C G w = fm C F (w + Real.pi * I) := by unfold fm; rw [funext fun a => g1 w (Or.inr hw) a]
    rw [fm_sub, ← TestLine.fm_map (hS w hw), e1, hMC]
    unfold fm at e2 e3 ⊢
    rw [bf_smul, bf_smul, e3, e2, show -(w + Real.pi * I) = -w - Real.pi * I by ring, sub_self]
  obtain ⟨b, b1, b2⟩ := corner (m := (dn : ℝ) / 2) (C := C) (by positivity) hG (by
    rcases Nat.even_or_odd dn with he | ho
    · rcases Nat.eq_zero_or_pos dn with rfl | hd
      · exact Or.inl ⟨S, 1, hS, by rw [key, pow_zero], Or.inr ⟨rfl, by simp⟩⟩
      · refine Or.inr ⟨?_, -1, by simp, ?_⟩
        · obtain ⟨j, rfl⟩ := he
          have : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
          push_cast; linarith
        · -- the reflection `t ↦ π - t`
          have hr : MeasurePreserving (fun p : ℝ × ℝ => (p.1, Real.pi - p.2)) volume volume := (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_sub_left volume Real.pi)
          have he : MeasurableEmbedding fun p : ℝ × ℝ => (p.1, Real.pi - p.2) :=
            (Homeomorph.mk ⟨fun p : ℝ × ℝ => (p.1, Real.pi - p.2), fun p => (p.1, Real.pi - p.2), fun p => by simp, fun p => by simp⟩ (by fun_prop) (by fun_prop)).measurableEmbedding
          have h1 := (hr.integrableOn_comp_preimage he).2 hi
          refine (h1.mono_set fun p hp => ?_).congr_fun (fun p hp => ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
          · have := Real.pi_gt_three
            exact ⟨hp.1.1, by show 0 < Real.pi - p.2; linarith [hp.2.2], by show Real.pi - p.2 < Real.pi; linarith [hp.2.1]⟩
          · have hw : (p.1 + (-1 * p.2 : ℝ) * I : ℂ) ∈ Rp ∪ Lo := Or.inl (by have := hp.1.1; simpa [Rp] using this)
            have e : (p.1 + ((Real.pi - p.2 : ℝ) : ℂ) * I : ℂ) = p.1 + (-1 * p.2 : ℝ) * I + Real.pi * I := by push_cast; ring
            show ‖fm C F (p.1 + ((Real.pi - p.2 : ℝ) : ℂ) * I)‖ ^ 2 = _
            rw [e]
            unfold fm
            rw [funext fun a => g1 _ hw a]
    · exact Or.inl ⟨S, -1, hS, by rw [key, ho.neg_one_pow], Or.inl rfl⟩)
  refine ⟨b, fun a => (b1 a).congr' ?_, b2⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [g1 _ (Or.inl (by simpa [Rp] using hx)) a]

/-- Infinity. -/
theorem inf_cols (hρ : 0 < ρ) (hF : Basis m n lam ρ E F) (hi : Sq C F) :
    (∃ B, (∀ a, GrowsLike lam ρ (F a) (B a)) ∧ IsNull C B) ∧ ∃ A, (∀ a, UpperCoeff lam ρ (F a) (A a)) ∧ IsNull C A := by
  obtain ⟨U, V, T⟩ := InfZ.exists_two hρ m n lam E
  obtain ⟨w₀, h0, hW⟩ := T.wr
  have hs : Hp ⊆ Om := Hp_sub.trans Rp_sub
  have hq := (differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)).mono hs
  choose P Q hPQ using fun a => T.sV.exists_comb T.sU ((hF.sol a).mono hs) isOpen_Hp convex_Hp.isPreconnected hq h0 hW
  obtain ⟨n1, n2⟩ := InfZ.null_inf T hρ (fun a w hw => hPQ a hw) (X := 0) hi
  obtain ⟨g1, g2⟩ := InfZ.grows T hρ
  obtain ⟨u1, u2⟩ := InfZ.uppers T hρ
  refine ⟨⟨fun a => P a * InfZ.kv lam, fun a => ?_, ?_⟩, ⟨Q, fun a => ?_, n2⟩⟩
  · have h1 := (g1.const_mul (P a)).add (g2.const_mul (Q a))
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [hPQ a (by simpa [Hp] using hx : (x : ℂ) ∈ Hp)]
    ring
  · show bf C _ _ = 0
    have : bf C (fun a => P a * InfZ.kv lam) (fun a => P a * InfZ.kv lam) = conj (InfZ.kv lam) * InfZ.kv lam * bf C P P := by simp only [bf_eq, map_mul]; ring
    rw [this, n1, mul_zero]
  · have h1 := (u2.const_mul (P a)).add (u1.const_mul (Q a))
    rw [mul_zero, zero_add, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [hPQ a (by simpa [Hp] using hx : (x + Real.pi * I : ℂ) ∈ Hp)]
    ring

end Separation.NullCols
