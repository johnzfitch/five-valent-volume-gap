/-
Helpers for `ThreeSpin.Intercept`: the matrix printed in the proof of Theorem A.1, `2 i ℒ(5/2)` at the spins
`(B, C, A) = (1, 1, 1/2)` and the weight `1/2`, in the basis of the monomials.
-/
import ThreeSpin.InterceptDefs

namespace ThreeSpin

open Matrix Finset Module VolumeGap VolumeGap.PencilAux VolumeGap.Racah

/-- The product `e_{k₀}(B) ⊗ e_{k₁}(C) ⊗ e_{k₂}(A)` of the monomials of the appendix, normalised by
`J₊ e_j = j e_{j-1}` and `J₋ e_j = (2t - j) e_{j+1}` (`monoVec_plus`, `monoVec_minus`): the state with the indices `k`
times `∏ √(k! (2t - k)!)`. It is zero if an index is too large. -/
noncomputable def monoVec (a k : Fin 3 → ℕ) : EuclideanSpace ℂ (SpinIndex a) :=
  WithLp.toLp 2 fun p => if ∀ I, (p I : ℕ) = k I then
    ((∏ I, √(((k I).factorial : ℝ) * ((a I - k I).factorial : ℝ)) : ℝ) : ℂ) else 0

/-- The index triples `(0,2,0)`, `(1,1,0)`, `(2,0,0)`, `(0,1,1)`, `(1,0,1)`. -/
def exampleIndex : Fin 5 → Fin 3 → ℕ := ![![0, 2, 0], ![1, 1, 0], ![2, 0, 0], ![0, 1, 1], ![1, 0, 1]]

/-- The matrix printed in the proof of Theorem A.1. -/
def exampleMatrix : Matrix (Fin 5) (Fin 5) ℂ :=
  !![-2, -3, 0, 2, 0;
     12, 4, -4, 4, 4;
     0, 5, 6, 0, 2;
     -10, -3, 0, -8, -6;
     0, -3, -2, 2, 0]

namespace Icpt

local notation "op" => toEuclideanLin

variable {a k : Fin 3 → ℕ}

lemma monoVec_zero {I : Fin 3} (h : a I < k I) : monoVec a k = 0 := by
  ext p
  change (if _ then _ else _) = (0 : ℂ)
  rw [ite_eq_right fun hp => by have := hp I; have := (p I).2; omega]

/-- An operator of one edge on a monomial. -/
lemma onEdge_mono (hk : ∀ I, k I ≤ a I) (I : Fin 3) {A : Matrix (Fin (a I + 1)) (Fin (a I + 1)) ℂ} {l : ℕ} {c : ℂ}
    (hA : ∀ i : Fin (a I + 1), A i ⟨k I, Nat.lt_succ_of_le (hk I)⟩ *
      ((√(((k I).factorial : ℝ) * ((a I - k I).factorial : ℝ)) : ℝ) : ℂ) =
        if (i : ℕ) = l then c * ((√((l.factorial : ℝ) * ((a I - l).factorial : ℝ)) : ℝ) : ℂ) else 0) :
    op (onEdge a I A) (monoVec a k) = c • monoVec a (Function.update k I l) := by
  ext p
  change ∑ q, onEdge a I A p q * (if ∀ J, (q J : ℕ) = k J then _ else (0 : ℂ)) =
    c * (if ∀ J, (p J : ℕ) = Function.update k I l J then _ else (0 : ℂ))
  let q₀ : SpinIndex a := fun J => ⟨k J, Nat.lt_succ_of_le (hk J)⟩
  rw [sum_eq_single q₀ (fun q _ hq => by
    rw [ite_eq_right fun h => hq (funext fun J => Fin.ext (h J)), mul_zero]) (fun h => absurd (mem_univ _) h),
    ite_eq_left fun _ => rfl]
  by_cases h1 : ∀ L, L ≠ I → p L = q₀ L
  · have e1 : onEdge a I A p q₀ = A (p I) ⟨k I, Nat.lt_succ_of_le (hk I)⟩ := ite_eq_left h1
    have e2 : (∀ J, (p J : ℕ) = Function.update k I l J) ↔ (p I : ℕ) = l := by
      constructor
      · intro h; have := h I; rwa [Function.update_self] at this
      · intro h J
        by_cases hJ : J = I
        · subst hJ; rw [Function.update_self]; exact h
        · rw [Function.update_of_ne hJ, h1 J hJ]
    rw [e1, ← mul_prod_erase univ _ (mem_univ I), Complex.ofReal_mul, ← mul_assoc, hA]
    by_cases h2 : (p I : ℕ) = l
    · rw [ite_eq_left h2, ite_eq_left (e2.2 h2), ← mul_prod_erase univ _ (mem_univ I), Function.update_self,
        Complex.ofReal_mul, ← mul_assoc]
      congr 2
      refine prod_congr rfl fun J hJ => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hJ)]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 (e2.1 h), zero_mul, mul_zero]
  · have e1 : onEdge a I A p q₀ = 0 := ite_eq_right h1
    rw [e1, zero_mul, ite_eq_right, mul_zero]
    intro h
    refine h1 fun L hL => Fin.ext ?_
    have := h L
    rwa [Function.update_of_ne hL] at this

lemma jPlus_edge (I : Fin 3) : jPlus (spinOn a I) = onEdge a I (spinPlus (a I)) := by
  rw [← jPlus_spinMat, jPlus, jPlus, onEdge_add, onEdge_smul]; rfl

lemma jMinus_edge (I : Fin 3) : jMinus (spinOn a I) = onEdge a I (spinPlus (a I))ᴴ := by
  rw [← jMinus_spinMat, jMinus, jMinus, onEdge_sub, onEdge_smul]; rfl

/-- `J₊ e_j = j e_{j-1}`. -/
theorem monoVec_plus (I : Fin 3) (hk : ∀ I, k I ≤ a I) :
    op (jPlus (spinOn a I)) (monoVec a k) = (k I : ℂ) • monoVec a (Function.update k I (k I - 1)) := by
  rw [jPlus_edge]
  refine onEdge_mono hk I fun i => ?_
  rw [spinPlus_apply]
  by_cases h0 : k I = 0
  · rw [ite_eq_right (by simp [h0]), zero_mul]; simp [h0]
  obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hkI := hk I
  by_cases h : (i : ℕ) + 1 = k I
  · rw [ite_eq_left h, ite_eq_left (by omega), ← Complex.ofReal_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    obtain ⟨v, hv⟩ : ∃ v, a I = u + 1 + v := ⟨a I - (u + 1), by omega⟩
    have h1 := PForm.Wt_plus v u
    unfold PForm.Wt at h1
    simp only [hu, hv]
    rw [show u + 1 + v - (u + 1) = v by omega, show u + 1 - 1 = u by omega, show u + 1 + v - u = v + 1 by omega]
    rw [mul_comm ((v.factorial : ℝ)), mul_comm (((v + 1).factorial : ℝ))] at h1
    push_cast
    rw [show ((u : ℝ) + 1) * ((u : ℝ) + 1 + v + 1 - (u + 1)) = ((v : ℝ) + 1) * (u + 1) by ring]
    exact h1
  · rw [ite_eq_right h, ite_eq_right (by omega), zero_mul]

/-- `J₋ e_j = (2t - j) e_{j+1}`. -/
theorem monoVec_minus (I : Fin 3) (hk : ∀ I, k I ≤ a I) :
    op (jMinus (spinOn a I)) (monoVec a k) = ((a I : ℂ) - k I) • monoVec a (Function.update k I (k I + 1)) := by
  rw [jMinus_edge]
  refine onEdge_mono hk I fun i => ?_
  rw [spinPlus_conjTranspose_apply]
  have hkI := hk I
  by_cases h : k I + 1 = (i : ℕ)
  · rw [ite_eq_left h, ite_eq_left h.symm]
    have hi := i.2
    obtain ⟨v, hv⟩ : ∃ v, a I = k I + v + 1 := ⟨a I - k I - 1, by omega⟩
    have e : ((a I : ℂ) - k I) = ((v + 1 : ℝ) : ℂ) := by rw [hv]; push_cast; ring
    rw [e, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    have h1 := PForm.Wt_plus (k I) v
    unfold PForm.Wt at h1
    rw [← h, hv]
    rw [show k I + v + 1 - k I = v + 1 by omega, show k I + v + 1 - (k I + 1) = v by omega]
    push_cast
    rw [show ((k I : ℝ) + 1) * ((k I : ℝ) + v + 1 + 1 - (k I + 1)) = ((k I : ℝ) + 1) * (v + 1) by ring]
    exact h1
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul]

lemma monoVec_z (I : Fin 3) (hk : ∀ I, k I ≤ a I) :
    op (spinOn a I 2) (monoVec a k) = ((a I : ℂ) / 2 - k I) • monoVec a k := by
  have h := onEdge_mono hk I (A := spinMat (a I) 2) (l := k I) (c := (a I : ℂ) / 2 - k I) fun i => by
    rw [spinMat_two, diagonal_apply]
    by_cases h : (i : ℕ) = k I
    · rw [ite_eq_left h, ite_eq_left (Fin.ext h), spinWeight, h]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (congrArg Fin.val h'), zero_mul]
  rwa [Function.update_eq_self] at h

/-! ### The example -/

/-- The monomials of the spins `1, 1, 1/2`. -/
noncomputable abbrev mv (x y z : ℕ) : PForm.E ![2, 2, 1] := monoVec ![2, 2, 1] ![x, y, z]

lemma range_ok {x y z : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 1) :
    ∀ I, (![x, y, z] : Fin 3 → ℕ) I ≤ (![2, 2, 1] : Fin 3 → ℕ) I := by
  intro I; fin_cases I <;> assumption

lemma up0 (x y z l : ℕ) : Function.update ![x, y, z] 0 l = ![l, y, z] := by ext I; fin_cases I <;> rfl
lemma up1 (x y z l : ℕ) : Function.update ![x, y, z] 1 l = ![x, l, z] := by ext I; fin_cases I <;> rfl
lemma up2 (x y z l : ℕ) : Function.update ![x, y, z] 2 l = ![x, y, l] := by ext I; fin_cases I <;> rfl

section Rules

variable {x y z : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 1)
include hx hy hz

lemma p0 : op (jPlus (spinOn ![2, 2, 1] 0)) (mv x y z) = (x : ℂ) • mv (x - 1) y z :=
  (monoVec_plus 0 (range_ok hx hy hz)).trans (by rw [up0]; rfl)
lemma p1 : op (jPlus (spinOn ![2, 2, 1] 1)) (mv x y z) = (y : ℂ) • mv x (y - 1) z :=
  (monoVec_plus 1 (range_ok hx hy hz)).trans (by rw [up1]; rfl)
lemma p2 : op (jPlus (spinOn ![2, 2, 1] 2)) (mv x y z) = (z : ℂ) • mv x y (z - 1) :=
  (monoVec_plus 2 (range_ok hx hy hz)).trans (by rw [up2]; rfl)
lemma m0 : op (jMinus (spinOn ![2, 2, 1] 0)) (mv x y z) = (2 - x : ℂ) • mv (x + 1) y z :=
  (monoVec_minus 0 (range_ok hx hy hz)).trans (by rw [up0]; rfl)
lemma m1 : op (jMinus (spinOn ![2, 2, 1] 1)) (mv x y z) = (2 - y : ℂ) • mv x (y + 1) z :=
  (monoVec_minus 1 (range_ok hx hy hz)).trans (by rw [up1]; rfl)
lemma m2 : op (jMinus (spinOn ![2, 2, 1] 2)) (mv x y z) = (1 - z : ℂ) • mv x y (z + 1) :=
  (monoVec_minus 2 (range_ok hx hy hz)).trans (by rw [up2]; simp)
lemma z0 : op (spinOn ![2, 2, 1] 0 2) (mv x y z) = (1 - x : ℂ) • mv x y z :=
  (monoVec_z 0 (range_ok hx hy hz)).trans (by congr 1; simp)
lemma z1 : op (spinOn ![2, 2, 1] 1 2) (mv x y z) = (1 - y : ℂ) • mv x y z :=
  (monoVec_z 1 (range_ok hx hy hz)).trans (by congr 1; simp)
lemma z2 : op (spinOn ![2, 2, 1] 2 2) (mv x y z) = (1 / 2 - z : ℂ) • mv x y z :=
  (monoVec_z 2 (range_ok hx hy hz)).trans (by congr 1; simp)

end Rules

lemma cross_ladder {n : Type*} [Fintype n] [DecidableEq n] (x y : Fin 3 → Matrix n n ℂ) :
    cross x y 2 = (Complex.I / 2) • (jPlus x * jMinus y - jMinus x * jPlus y) := by
  rw [cross_two, jPlus, jPlus, jMinus, jMinus]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)

lemma cross_raise {n : Type*} [Fintype n] [DecidableEq n] (x y : Fin 3 → Matrix n n ℂ) :
    jPlus (cross x y) = Complex.I • (x 2 * jPlus y - jPlus x * y 2) := by
  rw [jPlus, cross_zero, cross_one, jPlus, jPlus]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)

/-- `2 i ℒ(5/2) = 2 i (2 U_z + U₊ G₋)` in ladder operators, on the weight `1/2`. -/
lemma ladder_form {v : PForm.E ![2, 2, 1]} (hv : v ∈ PForm.V ![2, 2, 1] 1) :
    op ((2 * Complex.I) • PForm.lM ![2, 2, 1] (5 / 2)) v =
      (-2 : ℂ) • (op (jPlus (spinOn ![2, 2, 1] 0)) (op (jMinus (spinOn ![2, 2, 1] 1)) v) -
        op (jMinus (spinOn ![2, 2, 1] 0)) (op (jPlus (spinOn ![2, 2, 1] 1)) v) +
        op (jPlus (spinOn ![2, 2, 1] 0)) (op (jMinus (spinOn ![2, 2, 1] 2)) v) -
        op (jMinus (spinOn ![2, 2, 1] 0)) (op (jPlus (spinOn ![2, 2, 1] 2)) v) +
        op (jPlus (spinOn ![2, 2, 1] 1)) (op (jMinus (spinOn ![2, 2, 1] 2)) v) -
        op (jMinus (spinOn ![2, 2, 1] 1)) (op (jPlus (spinOn ![2, 2, 1] 2)) v)) -
      (2 : ℂ) • (fun w => op (spinOn ![2, 2, 1] 0 2) (op (jPlus (spinOn ![2, 2, 1] 1)) w) -
        op (jPlus (spinOn ![2, 2, 1] 0)) (op (spinOn ![2, 2, 1] 1 2) w) +
        op (spinOn ![2, 2, 1] 0 2) (op (jPlus (spinOn ![2, 2, 1] 2)) w) -
        op (jPlus (spinOn ![2, 2, 1] 0)) (op (spinOn ![2, 2, 1] 2 2) w) +
        op (spinOn ![2, 2, 1] 1 2) (op (jPlus (spinOn ![2, 2, 1] 2)) w) -
        op (jPlus (spinOn ![2, 2, 1] 1)) (op (spinOn ![2, 2, 1] 2 2) w))
        (op (jMinus (spinOn ![2, 2, 1] 0)) v + op (jMinus (spinOn ![2, 2, 1] 1)) v +
          op (jMinus (spinOn ![2, 2, 1] 2)) v) := by
  generalize (![2, 2, 1] : Fin 3 → ℕ) = a at *
  have hj : ∀ x y : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ, jPlus (x + y) = jPlus x + jPlus y := fun x y => by
    simp only [jPlus, Pi.add_apply, smul_add]; abel
  have hj' : ∀ x y : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ, jMinus (x + y) = jMinus x + jMinus y := fun x y => by
    simp only [jMinus, Pi.add_apply, smul_add]; abel
  rw [map_smul, LinearMap.smul_apply, PForm.lM_ladder _ hv, gT_eq, uT, hj, hj, hj', hj', cross_raise, cross_raise,
    cross_raise]
  simp only [Pi.add_apply, cross_ladder, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, op_mul, smul_add, smul_sub, smul_smul]
  match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)

lemma mv_mem {x y z : ℕ} (hx : x ≤ 2) (hy : y ≤ 2) (hz : z ≤ 1) (h : x + y + z = 2) :
    mv x y z ∈ PForm.V ![2, 2, 1] 1 := by
  rw [PForm.mem_V, gT_eq]
  simp only [Pi.add_apply, map_add, LinearMap.add_apply, z0 hx hy hz, z1 hx hy hz, z2 hx hy hz]
  have h' : (x : ℂ) + y + z = 2 := by exact_mod_cast h
  match_scalars
  linear_combination -h'

lemma idx_eq (i : Fin 5) : monoVec ![2, 2, 1] (exampleIndex i) =
    ![mv 0 2 0, mv 1 1 0, mv 2 0 0, mv 0 1 1, mv 1 0 1] i := by fin_cases i <;> rfl

lemma idx_mem (i : Fin 5) : monoVec ![2, 2, 1] (exampleIndex i) ∈ PForm.V ![2, 2, 1] 1 := by
  rw [idx_eq]
  fin_cases i <;> exact mv_mem (by norm_num) (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 800000 in
/-- The columns of the printed matrix. -/
lemma example_columns (j : Fin 5) : op ((2 * Complex.I) • PForm.lM ![2, 2, 1] (5 / 2)) (monoVec ![2, 2, 1] (exampleIndex j)) =
    ∑ i, exampleMatrix i j • monoVec ![2, 2, 1] (exampleIndex i) := by
  have h := idx_mem j
  rw [ladder_form h]
  simp only [idx_eq, Fin.sum_univ_five]
  fin_cases j <;>
  · simp [p0, p1, p2, m0, m1, m2, z0, z1, z2, exampleMatrix, map_add, map_smul]
    match_scalars <;> norm_num

lemma example_indep : LinearIndependent ℂ fun i => monoVec ![2, 2, 1] (exampleIndex i) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hr : ∀ i I, exampleIndex i I < (![2, 2, 1] : Fin 3 → ℕ) I + 1 := by decide
  have hinj : ∀ i j, (∀ I, exampleIndex i I = exampleIndex j I) → i = j := by decide
  have h := congrArg (fun v : PForm.E ![2, 2, 1] => v fun I => ⟨exampleIndex i I, hr i I⟩) hg
  have h1 : ∀ j, (monoVec ![2, 2, 1] (exampleIndex j)) (fun I => ⟨exampleIndex i I, hr i I⟩) =
      if ∀ I, exampleIndex i I = exampleIndex j I then ((∏ I, √(((exampleIndex j I).factorial : ℝ) *
        (((![2, 2, 1] : Fin 3 → ℕ) I - exampleIndex j I).factorial : ℝ)) : ℝ) : ℂ) else 0 := fun j => rfl
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, h1, smul_eq_mul] at h
  rw [sum_eq_single i (fun j _ hj => by rw [ite_eq_right fun h => hj (hinj i j h).symm, mul_zero])
    (fun h => absurd (mem_univ _) h), ite_eq_left fun _ => rfl] at h
  refine (mul_eq_zero.1 h).resolve_right ?_
  refine Complex.ofReal_ne_zero.2 ?_
  exact prod_ne_zero_iff.2 fun I _ => (Real.sqrt_pos.2 (by positivity)).ne'

lemma example_span : Submodule.span ℂ (Set.range fun i => monoVec ![2, 2, 1] (exampleIndex i)) =
    PForm.V ![2, 2, 1] 1 := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact idx_mem i
  · rw [finrank_span_eq_card example_indep, PForm.finrank_V]
    decide +kernel

lemma example_rank : exampleMatrix.rank = 3 := by
  refine le_antisymm ?_ ?_
  · have e : exampleMatrix = (!![-2, -3, 0; 12, 4, -4; 0, 5, 6; -10, -3, 0; 0, -3, -2] : Matrix (Fin 5) (Fin 3) ℂ) *
        (!![1, 0, 0, 5 / 4, 3 / 4; 0, 1, 0, -3 / 2, -1 / 2; 0, 0, 1, 5 / 4, 3 / 4] : Matrix (Fin 3) (Fin 5) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [exampleMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    rw [e]
    exact (rank_mul_le_left _ _).trans (rank_le_width _)
  · refine PForm.rank_ge_of_det exampleMatrix ![0, 1, 2] ![0, 1, 2] ?_
    rw [det_fin_three]
    simp [exampleMatrix]
    norm_num

end Icpt

end ThreeSpin
