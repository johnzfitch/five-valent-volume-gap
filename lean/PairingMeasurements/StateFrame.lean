/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: functions of the two pair spins on the vectors of one sector, in the coordinates of a frame, and
the energy of a vector that is cut off (`ims`).
-/
import PairingMeasurements.StateSum
import PairingMeasurements.StateLadder
import PairingMeasurements.WavePhys

namespace PairingMeasurements.State

open Matrix Finset VolumeGap ConservedQuantity Radial Wave SectorRow
open Box (sg sg_lt)

section Frame

variable {a : Fin 5 → ℕ} {y : ℕ} {Y : Op a} {I K K' L' : Fin 5} {D : Dat} {e : ℕ → SpinIndex a → ℂ} {P : ℕ → ℕ → ℝ}

/-- The action of a complex function of a pair spin. -/
noncomputable def opc (a : Fin 5 → ℕ) (I K : Fin 5) (f : ℝ → ℂ) (v : EuclideanSpace ℂ (SpinIndex a)) : EuclideanSpace ℂ (SpinIndex a) := toEuclideanLin (pairFun a I K f) v

lemma opc_real (f : ℝ → ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : opc a I K (fun l => (f l : ℂ)) v = op a I K f v := rfl

lemma act_vec (B : Op a) (u : ℕ → ℂ) (z : ℕ → ℂ) (h : ∀ i < D.n, B *ᵥ e i = z i • e i) : toEuclideanLin B (SectorRow.vec D e u) = SectorRow.vec D e fun i => z i * u i := by
  refine (WithLp.ofLp_injective 2) ?_
  change B *ᵥ (∑ i ∈ range D.n, u i • e i) = ∑ i ∈ range D.n, (z i * u i) • e i
  rw [mulVec_sum]
  exact sum_congr rfl fun i hi => by rw [mulVec_smul, h i (mem_range.1 hi), smul_smul, mul_comm]

/-- The first pair is diagonal. -/
theorem opA_vec (h : Frame a y (pairCas a I K) Y D e) (f : ℝ → ℂ) (u : ℕ → ℂ) : opc a I K f (SectorRow.vec D e u) = SectorRow.vec D e fun i => f (D.ell i) * u i :=
  act_vec _ u _ fun i hi => pairFun_mulVec_of_spin a I K (D.ell_nonneg i) (h.diag i hi) f

lemma vec_add (u w : ℕ → ℂ) : SectorRow.vec D e (fun i => u i + w i) = SectorRow.vec D e u + SectorRow.vec D e w := by
  refine (WithLp.ofLp_injective 2) ?_
  change ∑ i ∈ range D.n, (u i + w i) • e i = ∑ i ∈ range D.n, u i • e i + ∑ i ∈ range D.n, w i • e i
  rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => add_smul _ _ _

lemma vec_smul (c : ℂ) (u : ℕ → ℂ) : SectorRow.vec D e (fun i => c * u i) = c • SectorRow.vec D e u := by
  refine (WithLp.ofLp_injective 2) ?_
  change ∑ i ∈ range D.n, (c * u i) • e i = c • ∑ i ∈ range D.n, u i • e i
  rw [smul_sum]; exact sum_congr rfl fun i _ => mul_smul _ _ _

lemma vec_congr {u w : ℕ → ℂ} (h : ∀ i < D.n, u i = w i) : SectorRow.vec D e u = SectorRow.vec D e w := by
  unfold SectorRow.vec; rw [sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]]

lemma vec_sum (u : ℕ → ℕ → ℂ) (n : ℕ) : SectorRow.vec D e (fun i => ∑ κ ∈ range n, u κ i) = ∑ κ ∈ range n, SectorRow.vec D e (u κ) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty]
    have := vec_smul (D := D) (e := e) 0 (fun _ => 0)
    simpa using this
  | succ n ih => simp only [sum_range_succ]; rw [vec_add, ih]

lemma norm_vec (h : Frame a y (pairCas a I K) Y D e) (u : ℕ → ℂ) : ‖SectorRow.vec D e u‖ ^ 2 = ∑ i ∈ range D.n, ‖u i‖ ^ 2 := by
  rw [norm_co h (vec_mem h u)]; exact sum_congr rfl fun i hi => by rw [co_vec h _ (mem_range.1 hi)]

/-- The vectors of the second basis are eigenvectors of the second Casimir. -/
lemma second_eig (h : Frame a y (pairCas a I K) (pairCas a K' L') D e) (hY : ∀ v ∈ secSp a y, toEuclideanLin (pairCas a K' L') v ∈ secSp a y) (hs : D.Sys (wgt D) P) {κ : ℕ} (hκ : κ < D.n) :
    toEuclideanLin (pairCas a K' L') (SectorRow.vec D e fun i => (om D P i κ : ℂ)) = ((D.kay κ * (D.kay κ + 1) : ℝ) : ℂ) • SectorRow.vec D e fun i => (om D P i κ : ℂ) := by
  rw [← vec_co h (hY _ (vec_mem h _)), ← vec_smul]
  refine vec_congr fun i hi => ?_
  change star (e i) ⬝ᵥ (pairCas a K' L' *ᵥ WithLp.ofLp (SectorRow.vec D e fun i => (om D P i κ : ℂ))) = _
  rw [h.trid i hi]
  have h1 : ∀ j ∈ range D.n, (tri D i j : ℂ) * (star (e j) ⬝ᵥ WithLp.ofLp (SectorRow.vec D e fun i => (om D P i κ : ℂ))) = (tri D i j : ℂ) * ((√(wgt D j) : ℂ) * (P κ j : ℂ)) := fun j hj => by
    have := co_vec h (fun i => (om D P i κ : ℂ)) (mem_range.1 hj)
    unfold co at this
    rw [this]; unfold om; push_cast; ring
  rw [sum_congr rfl h1, tri_weight (fun j => (P κ j : ℂ)) hi]
  have h2 := (hs.eig κ hκ).eq i hi
  unfold Dat.opV at h2
  have h3 := congrArg (fun t : ℝ => (t : ℂ)) h2
  push_cast at h3
  rw [h3]; unfold om; push_cast; ring

/-- The second pair, by the transform. -/
theorem opB_vec (h : Frame a y (pairCas a I K) (pairCas a K' L') D e) (hY : ∀ v ∈ secSp a y, toEuclideanLin (pairCas a K' L') v ∈ secSp a y) (hs : D.Sys (wgt D) P)
    (hk : ∀ κ < D.n, 0 ≤ D.kay κ) (f : ℝ → ℂ) (u : ℕ → ℂ) :
    opc a K' L' f (SectorRow.vec D e u) = SectorRow.vec D e fun i => ∑ κ ∈ range D.n, (om D P i κ : ℂ) * (f (D.kay κ) * tv D P u κ) := by
  have h1 : SectorRow.vec D e u = ∑ κ ∈ range D.n, tv D P u κ • SectorRow.vec D e fun i => (om D P i κ : ℂ) := by
    simp only [← vec_smul]
    rw [← vec_sum]
    refine vec_congr fun i hi => ?_
    unfold tv
    simp only [sum_mul]
    rw [sum_comm]
    have h2 : ∀ j ∈ range D.n, ∑ κ ∈ range D.n, (om D P j κ : ℂ) * u j * (om D P i κ : ℂ) = if i = j then u j else 0 := fun j hj => by
      have h3 := congrArg (fun t : ℝ => (t : ℂ)) (om_row hs hi (mem_range.1 hj))
      push_cast at h3
      rw [show ∑ κ ∈ range D.n, (om D P j κ : ℂ) * u j * (om D P i κ : ℂ) = (∑ κ ∈ range D.n, (om D P i κ : ℂ) * (om D P j κ : ℂ)) * u j by
        rw [sum_mul]; exact sum_congr rfl fun κ _ => by ring, h3]
      split_ifs <;> simp
    rw [sum_congr rfl h2, sum_ite_eq, ite_eq_left (mem_range.2 hi)]
  have h4 : ∀ κ < D.n, opc a K' L' f (SectorRow.vec D e fun i => (om D P i κ : ℂ)) = f (D.kay κ) • SectorRow.vec D e fun i => (om D P i κ : ℂ) := fun κ hκ => by
    refine (WithLp.ofLp_injective 2) ?_
    exact pairFun_mulVec_of_spin a K' L' (hk κ hκ) (congrArg WithLp.ofLp (second_eig h hY hs hκ)) f
  rw [h1]
  unfold opc at h4 ⊢
  rw [map_sum, vec_sum]
  refine sum_congr rfl fun κ hκ => ?_
  rw [map_smul, h4 κ (mem_range.1 hκ), smul_smul, ← vec_smul]
  exact vec_congr fun i _ => by ring

/-- The norm of the action of the first power of the spin, by the form of the Casimir. -/
lemma energy_form (h : Frame a y (pairCas a I K) (pairCas a K' L') D e) (hKL : K' ≠ L') (u : ℕ → ℂ) :
    ‖op a K' L' (fun l => 1 + l) (SectorRow.vec D e u)‖ ^ 2 ≤ ∑ i ∈ range D.n, ‖u i‖ ^ 2 + 2 * (∑ i ∈ range D.n, star (u i) * ∑ j ∈ range D.n, (tri D i j : ℂ) * u j).re := by
  set v := SectorRow.vec D e u with hv
  have h1 : ‖op a K' L' (fun l => 1 + l) v‖ ^ 2 ≤ Form.form a K' L' (fun l => 1 + 2 * (l * (l + 1))) v := by
    unfold op
    rw [← Form.form_sq]
    exact Form.form_mono hKL (fun x _ _ _ => by have : (0 : ℝ) ≤ (x : ℝ) / 2 := by positivity
                                                nlinarith) v
  have h2 : Form.form a K' L' (fun l => 1 + 2 * (l * (l + 1))) v = ‖v‖ ^ 2 + 2 * (inner ℂ v (toEuclideanLin (pairCas a K' L') v)).re := by
    have e2 : pairFun a K' L' (fun l => (l : ℂ) * (l + 1)) = pairCas a K' L' := pairFun_cas a hKL
    have e1 : Form.fn a K' L' (fun l => 1 + 2 * (l * (l + 1))) = 1 + (2 : ℂ) • pairCas a K' L' := by
      rw [← e2, ← one_smul ℂ (1 : Op a), ← pairFun_const a K' L' 1, ← one_mul (pairFun a K' L' fun l => (l : ℂ) * (l + 1)), ← smul_mul_assoc, ← pairFun_const a K' L' 2,
        pairFun_mul, pairFun_add]
      unfold Form.fn
      congr 1; funext l; push_cast; ring
    unfold Form.form
    rw [e1, map_add, LinearMap.add_apply, Form.act_one, map_smul, LinearMap.smul_apply, inner_add_right, inner_smul_right, Complex.add_re, inner_self_eq_norm_sq_to_K]
    have e3 : (((‖v‖ : ℝ) : ℂ) ^ 2).re = ‖v‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have e4 : ((2 : ℂ) * inner ℂ v (toEuclideanLin (pairCas a K' L') v)).re = 2 * (inner ℂ v (toEuclideanLin (pairCas a K' L') v)).re := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [e4]; exact congrArg (· + _) e3
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  rw [hv, norm_vec h]
  have h3 : inner ℂ (SectorRow.vec D e u) (toEuclideanLin (pairCas a K' L') (SectorRow.vec D e u)) = ∑ i ∈ range D.n, star (u i) * ∑ j ∈ range D.n, (tri D i j : ℂ) * u j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star (∑ i ∈ range D.n, u i • e i) ⬝ᵥ (pairCas a K' L' *ᵥ WithLp.ofLp (SectorRow.vec D e u)) = _
    rw [star_sum, sum_dotProduct]
    refine sum_congr rfl fun i hi => ?_
    rw [star_smul, smul_dotProduct, smul_eq_mul, h.trid i (mem_range.1 hi)]
    congr 1
    exact sum_congr rfl fun j hj => congrArg _ (co_vec h u (mem_range.1 hj))
  rw [h3]

end Frame

end PairingMeasurements.State
