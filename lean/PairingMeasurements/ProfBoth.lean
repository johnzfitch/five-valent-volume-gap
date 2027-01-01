/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: the two ends. The reflection carries the second end to the first one (`second_eq`), and the product of the two
ends is of lower order, because a state cannot have small spins in the pairs `23` and `34` at the same time (`cross_lim`).
-/
import PairingMeasurements.ProfTwo
import PairingMeasurements.ProfTurn
import PairingMeasurements.StateBand

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology Finset PairingMeasurements.StateSite

variable {i : ℕ}

/-- The part of `D` minus half the digamma sum that belongs to the pairs `34` and `52`. -/
noncomputable def endTwo (a : Fin 5 → ℕ) : Op a := pairFun a 2 3 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) - (1 / 2 : ℂ) • (pairFun a 2 3 (fun l => (psi (1 + l) : ℂ)) + pairFun a 4 1 (fun l => (psi (1 + l) : ℂ)))

/-- `D` is half the digamma sum and the two ends. -/
lemma opD_ends (a : Fin 5 → ℕ) (L : ℝ) : opD a L 0 = (1 / 2 : ℂ) • digammaSum a - (L : ℂ) • (1 : Op a) + (endOp a + endTwo a) := by
  have h : opD a L 0 = pairFun a 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) + pairFun a 2 3 (fun l => ((Real.log (1 + l) - L : ℝ) : ℂ)) := by
    simp only [opD, funX, funY, logFun, cons_val_zero]
  have h2 : pairFun a 2 3 (fun l => ((Real.log (1 + l) - L : ℝ) : ℂ)) = pairFun a 2 3 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) - (L : ℂ) • (1 : Op a) := by
    rw [← pairFun_const (a := a) (I := 2) (K := 3), eq_sub_iff_add_eq, pairFun_add]; congr 1; funext l; push_cast; ring
  rw [h, h2]
  unfold endOp endTwo digammaSum
  module

/-- The reflection for the outer spins `b / 2`. -/
noncomputable def mir (b : ℕ) : Op (spins 2 0 b) := (reflect 2 b).choose

lemma mir_moving (b : ℕ) : Moving (spins 2 0 b) refl (mir b) := (reflect 2 b).choose_spec.1

/-- The reflected state. -/
noncomputable def mirS (x : St i) : St i := ⟨x.1, act (mir x.1) x.2.1, (reflect 2 x.1).choose_spec.2 i _ x.2.2⟩

lemma mirS_tendsto : Tendsto (mirS (i := i)) (Fl i) (Fl i) := tendsto_comap_iff.2 tendsto_comap

lemma mir_mid (b : ℕ) (f : ℝ → ℂ) : mir b * pairFun (spins 2 0 b) 2 3 f = pairFun (spins 2 0 b) 1 2 f * mir b := by
  have h := (mir_moving b).fn 1 2 f
  rw [show refl 1 = 3 by decide, show refl 2 = 2 by decide, Word.pairFun_symm] at h
  exact h

lemma mir_far (b : ℕ) (f : ℝ → ℂ) : mir b * pairFun (spins 2 0 b) 4 1 f = pairFun (spins 2 0 b) 3 4 f * mir b := by
  have h := (mir_moving b).fn 3 4 f
  rw [show refl 3 = 1 by decide, show refl 4 = 4 by decide, Word.pairFun_symm] at h
  exact h

lemma mir_end (b : ℕ) : mir b * endTwo (spins 2 0 b) = endOp (spins 2 0 b) * mir b := by
  unfold endTwo endOp
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, mir_mid, mir_mid, mir_far]

lemma mir_sector (b : ℕ) (H : ℤ) : mir b * sector (spins 2 0 b) H = sector (spins 2 0 b) H * mir b := by
  unfold sector
  exact (mir_moving b).fn 0 4 _

lemma second_eq (x : St i) : act (mir x.1) (act (endTwo (spins 2 0 x.1)) x.2.1) = act (endOp (spins 2 0 x.1)) (mirS x).2.1 := by
  rw [← MeanC.act_comp, mir_end, MeanC.act_comp]; rfl

variable {Q : (b : ℕ) → Op (spins 2 0 b)}

lemma second_square (hm : ∀ b, mir b * Q b = Q b * mir b) {S : ℝ} (h : Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)‖ ^ 2) (Fl i) (𝓝 S)) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (Q x.1) (act (endTwo (spins 2 0 x.1)) x.2.1)‖ ^ 2) (Fl i) (𝓝 S) := by
  refine (h.comp mirS_tendsto).congr fun x => ?_
  have e : act (Q x.1) (act (endOp (spins 2 0 x.1)) (mirS x).2.1) = act (mir x.1) (act (Q x.1) (act (endTwo (spins 2 0 x.1)) x.2.1)) := by
    rw [← second_eq, ← MeanC.act_comp, ← hm, MeanC.act_comp]
  change rt x.1 ^ 2 * ‖act (Q x.1) (act (endOp (spins 2 0 x.1)) (mirS x).2.1)‖ ^ 2 = _
  rw [e, (mir_moving x.1).norm]

lemma second_mean (hm : ∀ b, mir b * Q b = Q b * mir b) {S : ℝ}
    (h : Tendsto (fun x : St i => rt x.1 ^ 2 * (inner ℂ (act (Q x.1) x.2.1) (act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)) : ℂ).re) (Fl i) (𝓝 S)) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * (inner ℂ (act (Q x.1) x.2.1) (act (Q x.1) (act (endTwo (spins 2 0 x.1)) x.2.1)) : ℂ).re) (Fl i) (𝓝 S) := by
  refine (h.comp mirS_tendsto).congr fun x => ?_
  have e : act (Q x.1) (act (endOp (spins 2 0 x.1)) (mirS x).2.1) = act (mir x.1) (act (Q x.1) (act (endTwo (spins 2 0 x.1)) x.2.1)) := by
    rw [← second_eq, ← MeanC.act_comp, ← hm, MeanC.act_comp]
  have e' : act (Q x.1) (mirS x).2.1 = act (mir x.1) (act (Q x.1) x.2.1) := by rw [← MeanC.act_comp, hm, MeanC.act_comp]; rfl
  change rt x.1 ^ 2 * (inner ℂ (act (Q x.1) (mirS x).2.1) (act (Q x.1) (act (endOp (spins 2 0 x.1)) (mirS x).2.1)) : ℂ).re = _
  rw [e, e', (mir_moving x.1).inner]

/-- The part of a vector with small spins in a pair. -/
noncomputable def cutP (b T : ℕ) (I K : Fin 5) : Op (spins 2 0 b) := pairFun (spins 2 0 b) I K (fun l => (ind T l : ℂ))

lemma ind_abs (T : ℕ) (l : ℝ) : |ind T l| ≤ 1 := by unfold ind; split_ifs <;> simp

lemma cutP_le (b T : ℕ) {I K : Fin 5} (h : I ≠ K) (v : EuclideanSpace ℂ (SpinIndex (spins 2 0 b))) : ‖act (cutP b T I K) v‖ ≤ ‖v‖ := by
  have := State.op_le_const (a := spins 2 0 b) h zero_le_one (fun l _ => ind_abs T l) v
  rwa [one_mul] at this

lemma cutP_idem (b T : ℕ) (I K : Fin 5) : cutP b T I K * cutP b T I K = cutP b T I K := by
  unfold cutP; rw [pairFun_mul]; congr 1; funext l; unfold ind; split_ifs <;> simp

/-- **The two ends do not overlap.** -/
lemma overlap (b T : ℕ) (v : EuclideanSpace ℂ (SpinIndex (spins 2 0 b))) : ‖act (cutP b T 2 3) (act (cutP b T 1 2) v)‖ ≤ 4 * ((1 + T) ^ 2 / (b + 1)) * ‖v‖ := by
  have hb : (0 : ℝ) < b + 1 := by positivity
  have hT : (0 : ℝ) < 1 + T := by positivity
  have h0 : ∀ l, 0 ≤ l → ind T l ≠ 0 → 1 + l ≤ Real.exp (Real.log (1 + T)) := fun l _ h => by
    rw [Real.exp_log hT]
    unfold ind at h
    split_ifs at h with h1
    · linarith
    · exact absurd rfl h
  have h := State.step_low (a := spins 2 0 b) (I := 1) (K := 2) (L := 3) (by decide) (by decide) (by decide) (x := Real.log (1 + T)) (y := Real.log (1 + T)) (X := Real.log (b + 1))
    (Real.log_nonneg (by linarith [T.cast_nonneg (α := ℝ)])) (Real.log_nonneg (by linarith [T.cast_nonneg (α := ℝ)])) (by
      rw [Real.exp_log hb, pow_two]; exact le_rfl) (f := ind T) (g := ind T) (ind_abs T) (ind_abs T) h0 h0 v
  rwa [Real.exp_sub, Real.exp_add, Real.exp_log hT, Real.exp_log hb, ← pow_two] at h

lemma tail_first {C : ℝ} {T : ℕ} {x : St i} (hx : rt x.1 ^ 2 * ‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖ ^ 2 ≤ C / (1 + T)) :
    rt x.1 * ‖act (endOp (spins 2 0 x.1)) x.2.1 - act (cutP x.1 T 1 2) (act (endOp (spins 2 0 x.1)) x.2.1)‖ ≤ 2 * √(C / (1 + T)) := by
  have e : act (endOp (spins 2 0 x.1)) x.2.1 - act (cutP x.1 T 1 2) (act (endOp (spins 2 0 x.1)) x.2.1) = iso x.1 (cut (highK T gg) x) := by
    have h1 : act (cutP x.1 T 1 2) (iso x.1 (cut (lowK T gg) x) + iso x.1 (cut (highK T gg) x)) = iso x.1 (cut (lowK T gg) x) := by
      have h2 : act (cutP x.1 T 1 2) (iso x.1 (cut (lowK T gg) x) + iso x.1 (cut (highK T gg) x)) = act (cutP x.1 T 1 2) (iso x.1 (cut (lowK T gg) x)) + act (cutP x.1 T 1 2) (iso x.1 (cut (highK T gg) x)) := map_add _ _ _
      rw [h2]; unfold cutP; rw [low_ind, high_ind, add_zero]
    rw [end_eq, cut_split T gg x, h1, add_sub_cancel_left]
  rw [e]
  have h5 := Real.sqrt_le_sqrt hx
  rw [sqrt_two (rt_nonneg _) (norm_nonneg _)] at h5
  have := mul_le_mul_of_nonneg_left (high_le T x) (rt_nonneg x.1)
  linarith

lemma tail_second {C : ℝ} {T : ℕ} {x : St i} (hx : rt (mirS x).1 ^ 2 * ‖act (pairFun (spins 2 0 (mirS x).1) 1 2 (fun l => (wt T l : ℂ))) (mirS x).2.1‖ ^ 2 ≤ C / (1 + T)) :
    rt x.1 * ‖act (endTwo (spins 2 0 x.1)) x.2.1 - act (cutP x.1 T 2 3) (act (endTwo (spins 2 0 x.1)) x.2.1)‖ ≤ 2 * √(C / (1 + T)) := by
  have h := tail_first hx
  refine le_trans (le_of_eq ?_) h
  change _ = rt x.1 * ‖act (endOp (spins 2 0 x.1)) (mirS x).2.1 - act (cutP x.1 T 1 2) (act (endOp (spins 2 0 x.1)) (mirS x).2.1)‖
  rw [← second_eq, ← MeanC.act_comp (cutP x.1 T 1 2)]
  have e : cutP x.1 T 1 2 * mir x.1 = mir x.1 * cutP x.1 T 2 3 := by unfold cutP; rw [mir_mid]
  rw [e, MeanC.act_comp]
  have e2 : act (mir x.1) (act (endTwo (spins 2 0 x.1)) x.2.1) - act (mir x.1) (act (cutP x.1 T 2 3) (act (endTwo (spins 2 0 x.1)) x.2.1)) =
      act (mir x.1) (act (endTwo (spins 2 0 x.1)) x.2.1 - act (cutP x.1 T 2 3) (act (endTwo (spins 2 0 x.1)) x.2.1)) := (map_sub _ _ _).symm
  rw [e2, (mir_moving x.1).norm]

end PairingMeasurements.Prof
