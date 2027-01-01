/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: for the common spin one the squares of the norms of the three parts of a vector in the sectors `H = -2, 0, 2`, from the
mean and the square of `(J₁ + J₅)²` (`sector_moments`).
-/
import PairingMeasurements.StateOrder
import ConservedQuantity.MeanSum
import ConservedQuantity.DigammaState

namespace PairingMeasurements.Prof

open Matrix Finset VolumeGap ConservedQuantity ThreePairings PairingMeasurements.State PairingMeasurements.StateSite

variable {a : Fin 5 → ℕ}

open Classical in
/-- The projections on the sectors in one form. -/
noncomputable def sq (a : Fin 5 → ℕ) (y : ℝ) : Op a := pairFun a 0 4 fun l => if 2 * l = y then 1 else 0

lemma sector_eq (a : Fin 5 → ℕ) (H : ℤ) : sector a H = sq a (a 4 + H) := rfl

lemma sq_mul (y z : ℝ) (h : y ≠ z) : sq a y * sq a z = 0 := by
  unfold sq
  rw [pairFun_mul]
  have : (fun l : ℝ => (if 2 * l = y then (1 : ℂ) else 0) * (if 2 * l = z then 1 else 0)) = fun _ => 0 := by
    funext l
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    all_goals simp
  rw [this, pairFun_const, zero_smul]

lemma sq_idem (y : ℝ) : sq a y * sq a y = sq a y := by
  unfold sq
  rw [pairFun_mul]
  congr 1; funext l; split_ifs <;> simp

lemma sq_star (y : ℝ) : (sq a y)ᴴ = sq a y := by
  unfold sq
  rw [pairFun_conjTranspose]; congr 1; funext l; split_ifs <;> simp

lemma sq_cas (y : ℝ) : pairCas a 0 4 * sq a y = ((y / 2 * (y / 2 + 1) : ℝ) : ℂ) • sq a y := by
  unfold sq
  have h3 : ((y / 2 * (y / 2 + 1) : ℝ) : ℂ) • (pairFun a 0 4 fun l => if 2 * l = y then 1 else 0) = pairFun a 0 4 (fun _ => ((y / 2 * (y / 2 + 1) : ℝ) : ℂ)) * pairFun a 0 4 fun l => if 2 * l = y then 1 else 0 := by
    rw [pairFun_const, Matrix.smul_mul, Matrix.one_mul]
  rw [h3, ← pairFun_cas (a := a) (I := 0) (K := 4) (by decide), pairFun_mul, pairFun_mul]
  congr 1; funext l
  split_ifs with h4
  · have : l = y / 2 := by linarith
    rw [this]; push_cast; ring
  · simp

lemma sq_inner (y : ℝ) (u v : EuclideanSpace ℂ (SpinIndex a)) : inner ℂ (act (sq a y) u) (act (sq a y) v) = inner ℂ (act (sq a y) u) v := by
  unfold act
  rw [inner_adjoint, sq_star]
  change inner ℂ (act (sq a y) (act (sq a y) u)) v = _
  rw [← MeanC.act_comp, sq_idem]

lemma sq_ortho {y z : ℝ} (h : y ≠ z) (u v : EuclideanSpace ℂ (SpinIndex a)) : inner ℂ (act (sq a y) u) (act (sq a z) v) = (0 : ℂ) := by
  unfold act
  rw [inner_adjoint, sq_star]
  change inner ℂ (act (sq a z) (act (sq a y) u)) v = _
  rw [← MeanC.act_comp, sq_mul _ _ h.symm]
  unfold act; simp

/-- For the common spin one a vector has three parts. -/
lemma three_parts {b : ℕ} (hb : 2 ≤ b) (u : EuclideanSpace ℂ (SpinIndex (spins 2 0 b))) :
    act (sq (spins 2 0 b) (b + 2)) u + act (sq (spins 2 0 b) b) u + act (sq (spins 2 0 b) (b - 2)) u = u := by
  classical
  have h := StateSite.pr_sum (S := 2) 0 hb u
  have hs : sectors 2 = {2, 0, -2} := by decide
  have e : ∀ H ∈ sectors 2, pr (spins 2 0 b) (SectorRow.yy 0 b H) u = act (sq (spins 2 0 b) (b + H)) u := fun H hH => by
    have hy := yy_val (S := 2) 0 hb hH
    have hy' : ((SectorRow.yy 0 b H : ℕ) : ℝ) = b + H := by
      have : ((SectorRow.yy 0 b H : ℕ) : ℤ) = (b : ℤ) + H := hy
      exact_mod_cast this
    rw [hy']
    unfold pr op Form.fn sq act
    congr 3; funext l
    dsimp only
    by_cases hl : 2 * l = b + H
    · rw [ite_eq_left hl, ite_eq_left hl, Complex.ofReal_one]
    · rw [ite_eq_right hl, ite_eq_right hl, Complex.ofReal_zero]
  rw [sum_congr rfl e, hs, sum_insert (by decide), sum_insert (by decide), sum_singleton] at h
  push_cast at h
  rw [add_zero, ← sub_eq_add_neg, ← add_assoc] at h
  exact h

/-- **The masses of the sectors from two moments.** -/
theorem sector_moments {b : ℕ} (hb : 2 ≤ b) (u : EuclideanSpace ℂ (SpinIndex (spins 2 0 b))) : ∃ m₁ m₀ m₂ : ℝ,
    ‖act (sq (spins 2 0 b) (b + 2)) u‖ ^ 2 = m₁ ∧ ‖act (sq (spins 2 0 b) b) u‖ ^ 2 = m₀ ∧ ‖act (sq (spins 2 0 b) (b - 2)) u‖ ^ 2 = m₂ ∧ m₁ + m₀ + m₂ = ‖u‖ ^ 2 ∧
      (inner ℂ u (act (pairCas (spins 2 0 b) 0 4) u - (casR b : ℂ) • u)).re = (b + 2) * m₁ - b * m₂ ∧
      ‖act (pairCas (spins 2 0 b) 0 4) u - (casR b : ℂ) • u‖ ^ 2 = (b + 2) ^ 2 * m₁ + b ^ 2 * m₂ := by
  have h := three_parts hb u
  have c := fun y => congrArg (fun A => act A u) (sq_cas (a := spins 2 0 b) y)
  have c1 := c (b + 2); have c0 := c b; have c2 := c (b - 2)
  rw [MeanC.act_comp] at c1 c0 c2
  have o1 := sq_ortho (a := spins 2 0 b) (show (b + 2 : ℝ) ≠ b by linarith) u u
  have o2 := sq_ortho (a := spins 2 0 b) (show (b + 2 : ℝ) ≠ b - 2 by linarith) u u
  have o3 := sq_ortho (a := spins 2 0 b) (show (b : ℝ) ≠ b - 2 by linarith) u u
  generalize hx1 : act (sq (spins 2 0 b) (b + 2)) u = x₁ at *
  generalize hx0 : act (sq (spins 2 0 b) b) u = x₀ at *
  generalize hx2 : act (sq (spins 2 0 b) (b - 2)) u = x₂ at *
  have s1 : ∀ (r : ℝ) y, act ((r : ℂ) • sq (spins 2 0 b) y) u = (r : ℂ) • act (sq (spins 2 0 b) y) u := fun r y => by unfold act; rw [map_smul]; rfl
  rw [s1, hx1] at c1
  rw [s1, hx0] at c0
  rw [s1, hx2] at c2
  have hC : act (pairCas (spins 2 0 b) 0 4) u - (casR b : ℂ) • u = ((b + 2 : ℝ) : ℂ) • x₁ - ((b : ℝ) : ℂ) • x₂ := by
    conv_lhs => rw [← h]
    unfold act at c1 c0 c2 ⊢
    rw [map_add, map_add, c1, c0, c2]
    unfold casR
    module
  have o1' : inner ℂ x₀ x₁ = (0 : ℂ) := by rw [← inner_conj_symm, o1, map_zero]
  have o2' : inner ℂ x₂ x₁ = (0 : ℂ) := by rw [← inner_conj_symm, o2, map_zero]
  have o3' : inner ℂ x₂ x₀ = (0 : ℂ) := by rw [← inner_conj_symm, o3, map_zero]
  have sq : ∀ x : EuclideanSpace ℂ (SpinIndex (spins 2 0 b)), ‖x‖ ^ 2 = (inner ℂ x x : ℂ).re := fun x => by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  refine ⟨_, _, _, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · conv_rhs => rw [← h, sq]
    simp only [inner_add_left, inner_add_right, o1, o2, o3, o1', o2', o3', sq]
    simp
  · rw [hC]
    conv_lhs => rw [← h]
    simp only [inner_add_left, inner_sub_right, inner_smul_right, o2, o3, o1', o2', sq, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
    simp
  · rw [hC, sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, o2, o2', sq, Complex.sub_re, Complex.conj_ofReal, Complex.re_ofReal_mul]
    simp
    ring

end PairingMeasurements.Prof
