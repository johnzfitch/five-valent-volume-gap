/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: in the middle rows a column of the wave is a positive multiple of the basis vector of its sector, up to one
phase for all rows (`col_frame`), and it is almost orthogonal to the other sectors (`col_other`).
-/
import PairingMeasurements.StateSign

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings.Wave PairingMeasurements.State Form SectorRow Radial

variable {a : Fin 5 → ℕ} {y : ℕ} {D : Dat} {e : ℕ → SpinIndex a → ℂ}

lemma pr_self {z : ℝ} {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ secSp a z) : pr a z v = v := by
  have h1 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hv).2
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, act_one] at h1
  have hf : (fun l : ℝ => (((if 2 * l = z then 1 else 0 : ℝ)) : ℂ)) = fun l => if 2 * l = z then 1 else 0 := by funext l; split_ifs <;> simp
  unfold pr op fn
  rw [hf]; exact h1.symm

lemma inner_op (I K : Fin 5) (f : ℝ → ℝ) (v w : EuclideanSpace ℂ (SpinIndex a)) : (inner ℂ v (op a I K f w) : ℂ) = inner ℂ (op a I K f v) w := by
  unfold op; rw [inner_act, fn_conj]

/-- The rest of a vector is orthogonal to the sector. -/
lemma rest_ortho {z : ℝ} {v w : EuclideanSpace ℂ (SpinIndex a)} (hw : w ∈ secSp a z) : (inner ℂ (v - pr a z v) w : ℂ) = 0 := by
  have h1 : (inner ℂ (pr a z v) w : ℂ) = inner ℂ v w := by
    conv_rhs => rw [← pr_self hw]
    exact (inner_op 0 4 _ v w).symm
  rw [inner_sub_left, h1, sub_self]

lemma co_pr {Y : Op a} (h : Frame a y (pairCas a 1 2) Y D e) (v : EuclideanSpace ℂ (SpinIndex a)) {i : ℕ} (hi : i < D.n) : co e (pr a y v) i = co e v i := by
  have h1 := rest_ortho (v := v) (eb_mem h hi)
  rw [inner_sub_left, sub_eq_zero] at h1
  rw [co_inner, co_inner, ← inner_conj_symm, ← h1, inner_conj_symm]

lemma pr_cas (z : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : toEuclideanLin (pairCas a 0 4) (pr a z v) = ((rcas z : ℝ) : ℂ) • pr a z v := by
  have h1 : ∀ w, toEuclideanLin (pairCas a 0 4) w = op a 0 4 (fun l => l * (l + 1)) w := fun w => by
    unfold op fn
    rw [show (fun l : ℝ => ((l * (l + 1) : ℝ) : ℂ)) = fun l : ℝ => (l : ℂ) * (l + 1) by funext l; push_cast; ring]
    exact congrArg (fun B => toEuclideanLin B w) (pairFun_cas a (by decide)).symm
  rw [h1]
  unfold pr
  rw [op_mul, ← op_const (a := a) (I := 0) (K := 4), op_mul]
  congr 1
  funext l
  split_ifs with h
  · unfold rcas; rw [← h]; ring
  · simp

/-- **A column is almost orthogonal to the other sectors.** -/
theorem col_other {Y : Op a} (h : Frame a y (pairCas a 1 2) Y D e) {z ρ : ℝ} (hz : (y : ℝ) ≠ z) {f : EuclideanSpace ℂ (SpinIndex a)} (hf : f ∈ invariantSpace a) (hρ : ‖f - pr a z f‖ ≤ ρ) {i : ℕ} (hi : i < D.n) :
    ‖co e f i‖ ≤ ρ := by
  have h1 : (inner ℂ (eb e i) (pr a z f) : ℂ) = 0 := by
    have m1 := (mem_secSp.1 (eb_mem h hi)).2
    have m2 : pairCas a 0 4 *ᵥ WithLp.ofLp (pr a z f) = ((rcas z : ℝ) : ℂ) • WithLp.ofLp (pr a z f) := congrArg WithLp.ofLp (pr_cas z f)
    have hne : rcas (y : ℝ) ≠ rcas z ∨ pr a z f = 0 := by
      by_cases h0 : rcas (y : ℝ) = rcas z
      · right
        have hy0 : (0 : ℝ) ≤ y := y.cast_nonneg
        have h3 : z = -y - 2 := by
          have : ((y : ℝ) - z) * (y + z + 2) = 0 := by unfold rcas at h0; linear_combination 4 * h0
          rcases mul_eq_zero.1 this with h4 | h4
          · exact absurd (by linarith) hz
          · linarith
        unfold pr
        rw [op_congr (by decide) (g := fun _ => 0) (fun l hl _ => ite_eq_right (by intro h5; linarith)), op_const]; simp
      · exact Or.inl h0
    rcases hne with h0 | h0
    · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact eigen_ortho (pairCas_isHermitian a 0 4) m1 m2 h0
    · rw [h0, inner_zero_right]
  have h2 : co e f i = inner ℂ (eb e i) (f - pr a z f) := by rw [inner_sub_right, h1, sub_zero, co_inner]
  have h3 : ‖eb e i‖ = 1 := by
    have h4 : (inner ℂ (eb e i) (eb e i) : ℂ) = 1 := by rw [← co_inner]; exact (h.orth i hi i hi).trans (ite_eq_left rfl)
    rw [inner_self_eq_norm_sq_to_K] at h4
    have h5 : ‖eb e i‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact h4)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h5
  rw [h2]
  calc _ ≤ ‖eb e i‖ * ‖f - pr a z f‖ := norm_inner_le_norm _ _
    _ ≤ ρ := by rw [h3, one_mul]; exact hρ

/-- One basis vector only. -/
lemma pr_one {Y : Op a} (h : Frame a y (pairCas a 1 2) Y D e) {f : EuclideanSpace ℂ (SpinIndex a)} (hf : f ∈ invariantSpace a) {i : ℕ} (hi : i < D.n) (h0 : ∀ j < D.n, j ≠ i → co e f j = 0) :
    pr a y f = co e f i • eb e i := by
  have h1 := vec_co h (pr_mem (y := y) hf)
  rw [← h1]
  refine WithLp.ofLp_injective 2 ?_
  change ∑ j ∈ range D.n, co e (pr a y f) j • e j = co e f i • e i
  rw [sum_eq_single_of_mem i (mem_range.2 hi) fun j hj hne => ?_, co_pr h f hi]
  rw [co_pr h f (mem_range.1 hj), h0 j (mem_range.1 hj) hne, zero_smul]

/-- The pair `(2, 3)` between two vectors, up to the parts in the other sectors. -/
lemma link_split (hpres : ∀ v ∈ secSp a y, toEuclideanLin (pairCas a 2 3) v ∈ secSp a y) (f f' : EuclideanSpace ℂ (SpinIndex a)) (hf : f ∈ invariantSpace a) (hf' : f' ∈ invariantSpace a) :
    (inner ℂ f (toEuclideanLin (pairCas a 2 3) f') : ℂ) = inner ℂ (pr a y f) (toEuclideanLin (pairCas a 2 3) (pr a y f')) + inner ℂ (f - pr a y f) (toEuclideanLin (pairCas a 2 3) (f' - pr a y f')) := by
  obtain ⟨r, hr⟩ : ∃ r, r = f - pr a y f := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = f' - pr a y f' := ⟨_, rfl⟩
  have e1 : f = pr a y f + r := by rw [hr]; abel
  have e2 : f' = pr a y f' + r' := by rw [hr']; abel
  have h1 : (inner ℂ r (toEuclideanLin (pairCas a 2 3) (pr a y f')) : ℂ) = 0 := by rw [hr]; exact rest_ortho (hpres _ (pr_mem hf'))
  have h2 : (inner ℂ (pr a y f) (toEuclideanLin (pairCas a 2 3) r') : ℂ) = 0 := by
    rw [inner_act, (pairCas_isHermitian a 2 3).eq, ← inner_conj_symm, hr', rest_ortho (hpres _ (pr_mem hf)), map_zero]
  rw [← hr, ← hr']
  conv_lhs => rw [e1, e2, map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2]
  ring

lemma cas_norm (v : EuclideanSpace ℂ (SpinIndex a)) : ‖toEuclideanLin (pairCas a 2 3) v‖ ≤ (((a 2 : ℝ) + a 3) / 2 * (((a 2 : ℝ) + a 3) / 2 + 1)) * ‖v‖ := by
  have h1 : toEuclideanLin (pairCas a 2 3) v = op a 2 3 (fun l => l * (l + 1)) v := by
    unfold op fn
    rw [show (fun l : ℝ => ((l * (l + 1) : ℝ) : ℂ)) = fun l : ℝ => (l : ℂ) * (l + 1) by funext l; push_cast; ring]
    exact congrArg (fun B => toEuclideanLin B v) (pairFun_cas a (by decide)).symm
  have hA : (0 : ℝ) ≤ ((a 2 : ℝ) + a 3) / 2 := by positivity
  rw [h1, op_congr (by decide) (g := fun l => if l ≤ ((a 2 : ℝ) + a 3) / 2 then l * (l + 1) else 0) (fun l _ h2 => (ite_eq_left h2).symm)]
  refine op_le_const (by decide) (by positivity) (fun l hl => ?_) v
  split_ifs with h2
  · rw [abs_of_nonneg (by positivity)]; gcongr
  · rw [abs_zero]; positivity

end PairingMeasurements.StateSite
