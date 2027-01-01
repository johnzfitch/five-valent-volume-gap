/-
"Two Reflections at Fixed Common Spin", the high end: the eigenvector `e` of `Cᵀ C` with the eigenvalue `R²` (`CAP.md`, Section 5).
-/
import TwoReflections.RightCap
import TwoReflections.RightBase

namespace TwoReflections.Right.Vec

open Complex Polynomial Alg Sph Matrix

variable {S al be : ℕ}

theorem xe_eigen (hS : S = al + be) (n : ℕ) : sR S (fun m => (xe al be m : ℂ)) n = ((al : ℂ) - be) * xe al be n := by
  have h : (fun m => (xe al be m : ℂ)) = ((X + 1 : ℂ[X]) ^ al * (X - 1) ^ be).coeff := funext fun m => (xe_eq al be m).symm
  rw [h, ← coeff_sR, ← xe_eq]
  have p1 : ∀ (f : ℂ[X]) (m : ℕ), (m : ℂ[X]) * f ^ (m - 1) * f = m * f ^ m := fun f m => by
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; ring
  have key : opR S ((X + 1 : ℂ[X]) ^ al * (X - 1) ^ be) = C ((al : ℂ) - be) * ((X + 1 : ℂ[X]) ^ al * (X - 1) ^ be) := by
    have a1 := p1 (X + 1) al
    have a2 := p1 (X - 1) be
    simp only [opR, dV, derivative_mul, derivative_pow, derivative_add, derivative_sub, derivative_X, derivative_one, C_sub, hS]
    push_cast
    simp only [map_natCast]
    linear_combination (-(X - 1 : ℂ[X]) * (X - 1) ^ be) * a1 - ((X + 1 : ℂ[X]) * (X + 1) ^ al) * a2
  rw [key, coeff_C_mul]

theorem xe_zero (hS : S = al + be) {n : ℕ} (h : S < n) : xe al be n = 0 := by
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ h)
  rw [hS]
  refine natDegree_mul_le.trans (add_le_add ?_ ?_)
  · exact natDegree_pow_le.trans (by nlinarith [show (X + 1 : ℤ[X]).natDegree ≤ 1 by compute_degree])
  · exact natDegree_pow_le.trans (by nlinarith [show (X - 1 : ℤ[X]).natDegree ≤ 1 by compute_degree])

theorem xe_top (hS : S = al + be) : xe al be S = 1 := by
  have m1 : (X + 1 : ℤ[X]).Monic := by simpa using monic_X_add_C (1 : ℤ)
  have m2 : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  have h : (((X + 1 : ℤ[X]) ^ al) * (X - 1) ^ be).Monic := (m1.pow al).mul (m2.pow be)
  have d : (((X + 1 : ℤ[X]) ^ al) * (X - 1) ^ be).natDegree = S := by
    rw [(m1.pow al).natDegree_mul (m2.pow be), m1.natDegree_pow, m2.natDegree_pow, show (X + 1 : ℤ[X]).natDegree = 1 by simpa using natDegree_X_add_C (1 : ℤ),
      show (X - 1 : ℤ[X]).natDegree = 1 by simpa using natDegree_X_sub_C (1 : ℤ), hS]; ring
  rw [xe]
  have := h.coeff_natDegree
  rwa [d] at this

/-- The eigenvector. -/
noncomputable def ev (S al be : ℕ) (l : ℕ) : ℝ := (-1) ^ l * ww S (2 * l + 1) * xe al be (2 * l + 1)
noncomputable def eo (S al be : ℕ) (j : ℕ) : ℝ := (-1) ^ j * ww S (2 * j) * xe al be (2 * j)

theorem down (hS : S = al + be) (n : ℕ) : (rr S n : ℂ) * (ww S (n + 1) * xe al be (n + 1)) = (n + 1) * ww S n * xe al be (n + 1) := by
  rcases lt_or_ge n S with h | h
  · rw [← mul_assoc, ← ofReal_mul, rr_down h]; push_cast; ring
  · rw [xe_zero hS (by omega)]; simp

theorem up (hS : S = al + be) (n : ℕ) : (rr S n : ℂ) * (ww S n * xe al be n) = (S - n) * ww S (n + 1) * xe al be n := by
  rcases le_or_gt n S with h | h
  · rw [← mul_assoc, ← ofReal_mul, rr_up h]; push_cast; ring
  · rw [xe_zero hS h]; simp

theorem mul_ev (hS : S = al + be) (j : Out S) : ((capC S).map ofReal *ᵥ fun l => ((ev S al be l : ℝ) : ℂ)) j = ((al : ℂ) - be) * ((eo S al be j : ℝ) : ℂ) := by
  rw [mul_src (fun l => rr S (2 * l)) (fun l => -rr S (2 * l + 1)) (fun l => ((ev S al be l : ℝ) : ℂ)) j (fun h => by rw [← h, rr_end]) _ (capC_eq j)]
  obtain ⟨j, hj⟩ := j
  have e0 := xe_eigen hS (2 * j)
  have e1 := down hS (2 * j)
  dsimp only
  rcases j with _ | j
  · simp only [sh, ev, eo, sR, sU] at e0 e1 ⊢
    push_cast at e0 e1 ⊢
    simp only [zero_add, pow_zero, one_mul, add_zero] at e0 e1 ⊢
    linear_combination e1 + (ww S 0 : ℂ) * e0
  · have e3 := up hS (2 * j + 1)
    simp only [sh, ev, eo, sR, sU, sV, show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at e0 e1 e3 ⊢
    push_cast at e0 e1 e3 ⊢
    rw [pow_succ]
    linear_combination (-1) ^ (j + 1) * e1 - (-1) ^ j * e3 + (-1) ^ (j + 1) * (ww S (2 * j + 1 + 1) : ℂ) * e0

theorem mul_eo (hS : S = al + be) (l : Src S) : (((capC S).map ofReal)ᵀ *ᵥ fun j => ((eo S al be j : ℝ) : ℂ)) l = ((al : ℂ) - be) * ((ev S al be l : ℝ) : ℂ) := by
  rw [mul_out (fun l => rr S (2 * l)) (fun l => -rr S (2 * l + 1)) (fun j => ((eo S al be j : ℝ) : ℂ)) l (fun h => by rw [← h, rr_end, neg_zero]) _ (fun j => capC_eq j l)]
  have e0 := xe_eigen hS (2 * l + 1)
  have e1 := down hS (2 * l + 1)
  have e3 := up hS (2 * l)
  simp only [sh, ev, eo, sR, sU, sV, show 2 * ((l : ℕ) + 1) = 2 * l + 1 + 1 by ring] at e0 e1 e3 ⊢
  push_cast at e0 e1 e3 ⊢
  rw [pow_succ]
  linear_combination (-1) ^ (l : ℕ) * e1 + (-1) ^ (l : ℕ) * e3 + (-1) ^ (l : ℕ) * (ww S (2 * l + 1) : ℂ) * e0

theorem ev_eigen (hS : S = al + be) {R : ℕ} (hR : al = R + be) : (capC S)ᵀ *ᵥ (capC S *ᵥ fun l => ev S al be l) = (R : ℝ) ^ 2 • fun l : Src S => ev S al be l := by
  have hr : ((al : ℂ) - be) = ((R : ℝ) : ℂ) := by rw [hR]; push_cast; ring
  have h1 : (capC S *ᵥ fun l => ev S al be l) = fun j : Out S => (R : ℝ) * eo S al be j := funext fun j => by
    have h := mul_ev hS j
    have h' := RingHom.map_mulVec ofRealHom (capC S) (fun l : Src S => ev S al be l) j
    refine ofReal_injective ?_
    rw [ofReal_mul, ← hr, ← h]; exact h'
  rw [h1]
  funext l
  have h := mul_eo hS l
  have h' := RingHom.map_mulVec ofRealHom (capC S)ᵀ (fun j : Out S => eo S al be j) l
  have h2 : ((capC S)ᵀ *ᵥ fun j : Out S => eo S al be j) l = R * ev S al be l := by
    refine ofReal_injective ?_
    rw [ofReal_mul, ← hr, ← h]; exact h'
  rw [show (fun j : Out S => (R : ℝ) * eo S al be j) = (R : ℝ) • fun j : Out S => eo S al be j from rfl, mulVec_smul, Pi.smul_apply, h2, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem ww_pos {n : ℕ} (h : n ≤ S) : 0 < ww S n := by
  have : (0 : ℝ) < S.choose n := by exact_mod_cast Nat.choose_pos h
  unfold ww; positivity

theorem ww_le (n : ℕ) : 0 ≤ ww S n ∧ ww S n ≤ 1 := by
  refine ⟨by unfold ww; positivity, ?_⟩
  rcases le_or_gt n S with h | h
  · have : (1 : ℝ) ≤ S.choose n := by exact_mod_cast Nat.choose_pos h
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 this)
  · rw [ww, Nat.choose_eq_zero_of_lt h]; simp

theorem ev_ne (hS : S = al + be) {R : ℕ} (hR : al = R + be) (hR0 : 0 < R) : (fun l : Src S => ev S al be l) ≠ 0 := fun h => by
  have odd : ∀ l, 2 * l + 1 ≤ S → xe al be (2 * l + 1) = 0 := fun l hl => by
    have h1 := congrFun h (⟨l, by omega⟩ : Src S)
    simp only [Pi.zero_apply, ev] at h1
    have h2 : ((-1 : ℝ) ^ l * ww S (2 * l + 1)) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (ww_pos hl).ne'
    exact_mod_cast (mul_eq_zero.1 h1).resolve_left h2
  have top := xe_top hS
  rcases Nat.even_or_odd' S with ⟨m, hm | hm⟩
  · have e := xe_eigen hS S
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have o := odd m (by omega)
    obtain ⟨S', hS'⟩ : ∃ S', S = S' + 1 := ⟨S - 1, by omega⟩
    have o' : xe al be S' = 0 := by rw [← o]; congr 1; omega
    have o2 : xe al be (S + 1) = 0 := xe_zero hS (by omega)
    simp only [sR, sU, o2, top] at e
    rw [hS'] at e
    simp only [sh, sV, o'] at e
    have : ((R : ℕ) : ℂ) = 0 := by rw [hR] at e; push_cast at e; linear_combination -e
    exact hR0.ne' (by exact_mod_cast this)
  · have := odd m hm.ge
    rw [← hm, top] at this
    exact one_ne_zero this

end TwoReflections.Right.Vec
