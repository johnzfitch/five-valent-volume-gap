/-
"The Three Pairings on One State": the size of the spins against `M`, and the six observables on the spectrum of their pairs.
-/
import ThreePairings.WordOp

namespace ThreePairings.Word

open Matrix VolumeGap ConservedQuantity Set Filter Topology

variable (S : ℕ) (d : Fin 4 → ℕ)

/-- The sum of the differences. -/
def dsum : ℕ := d 0 + d 1 + d 2 + d 3

lemma bigM_bounds (b : ℕ) : (b : ℝ) + 1 ≤ bigM d b ∧ bigM d b ≤ b + dsum d + 1 := by
  have h : b ≤ HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) ∧
      HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) ≤ b + dsum d := by
    unfold HalfStrip.secondSmallest
    set l := [b + d 0, b + d 1, b + d 2, b + d 3].mergeSort (· ≤ ·) with hl
    have h1 : 1 < l.length := by rw [hl, List.length_mergeSort]; simp
    have h2 : l.getD 1 0 ∈ l := by rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
    have h3 : l.getD 1 0 ∈ [b + d 0, b + d 1, b + d 2, b + d 3] := List.mem_mergeSort.1 h2
    unfold dsum
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    omega
  unfold bigM
  constructor
  · have : (b : ℝ) ≤ HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) := by exact_mod_cast h.1
    linarith
  · have : (HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) : ℝ) ≤ b + dsum d := by exact_mod_cast h.2
    linarith

lemma bigM_tendsto : Tendsto (bigM d) atTop atTop :=
  tendsto_atTop_mono (fun b => (bigM_bounds d b).1) (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma outer_bounds (b : ℕ) {j : Fin 5} (hj : j ≠ 0) : b ≤ spins S d b j ∧ spins S d b j ≤ b + dsum d := by
  unfold dsum
  fin_cases j
  · exact absurd rfl hj
  · change b ≤ b + d 0 ∧ b + d 0 ≤ _; omega
  · change b ≤ b + d 1 ∧ b + d 1 ≤ _; omega
  · change b ≤ b + d 2 ∧ b + d 2 ≤ _; omega
  · change b ≤ b + d 3 ∧ b + d 3 ≤ _; omega

lemma outer_real (b : ℕ) {j : Fin 5} (hj : j ≠ 0) :
    bigM d b - dsum d - 1 ≤ spins S d b j ∧ (spins S d b j : ℝ) ≤ bigM d b + dsum d := by
  have h := outer_bounds S d b hj
  have h1 : (b : ℝ) ≤ spins S d b j := by exact_mod_cast h.1
  have h2 : (spins S d b j : ℝ) ≤ b + dsum d := by exact_mod_cast h.2
  have h3 := bigM_bounds d b
  constructor <;> linarith

lemma pairOf_ne (k : Fin 6) : (pairOf k).1 ≠ (pairOf k).2 ∧ (pairOf k).1 ≠ 0 ∧ (pairOf k).2 ≠ 0 := by
  fin_cases k <;> decide

/-- Half the sum of the doubled spins of the pair, its largest spin. -/
noncomputable def top (b : ℕ) (k : Fin 6) : ℝ := ((spins S d b (pairOf k).1 : ℝ) + spins S d b (pairOf k).2) / 2

lemma top_bounds (b : ℕ) (k : Fin 6) : bigM d b - dsum d - 1 ≤ top S d b k ∧ top S d b k ≤ bigM d b + dsum d := by
  have h1 := outer_real S d b (pairOf_ne k).2.1
  have h2 := outer_real S d b (pairOf_ne k).2.2
  unfold top
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The function `f` of the observable `k`. -/
noncomputable def F (b : ℕ) (k : Fin 6) (f : ℝ → ℂ) : Op (spins S d b) :=
  pairFun (spins S d b) (pairOf k).1 (pairOf k).2 fun l => f (observable (spins S d b) (bigM d b) k l)

/-- Its action on a state. -/
noncomputable abbrev G (b : ℕ) (k : Fin 6) (f : ℝ → ℂ) : Sp (spins S d b) →ₗ[ℂ] Sp (spins S d b) := toEuclideanLin (F S d b k f)

/-- The value of an observable on a vector of the eigenbasis. -/
noncomputable def oval (b : ℕ) (k : Fin 6) (i : SpinIndex (spins S d b)) : ℝ :=
  observable (spins S d b) (bigM d b) k (sval (spins S d b) (pairOf k).1 (pairOf k).2 i)

/-- `1 + l` or `1 + j_a + j_b - l`. -/
noncomputable def arg (b : ℕ) (k : Fin 6) (l : ℝ) : ℝ := if (k : ℕ) < 4 then 1 + l else 1 + top S d b k - l

lemma observable_eq (b : ℕ) (k : Fin 6) (l : ℝ) :
    observable (spins S d b) (bigM d b) k l = Real.log (arg S d b k l) / Real.log (bigM d b) := by
  unfold observable arg top; split_ifs <;> rfl

lemma arg_bounds (b : ℕ) (k : Fin 6) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ top S d b k) : 1 ≤ arg S d b k l ∧ arg S d b k l ≤ 1 + top S d b k := by
  unfold arg; split_ifs <;> constructor <;> linarith

lemma obs_le_iff {b : ℕ} (hM : 1 < bigM d b) (k : Fin 6) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ top S d b k) (u : ℝ) :
    observable (spins S d b) (bigM d b) k l ≤ u ↔ arg S d b k l ≤ bigM d b ^ u := by
  have h2 := (arg_bounds S d b k h0 h1).1
  rw [observable_eq, div_le_iff₀ (Real.log_pos hM), ← Real.log_rpow (by linarith), Real.log_le_log_iff (by linarith) (Real.rpow_pos_of_pos (by linarith) _)]

lemma sval_mem (b : ℕ) (k : Fin 6) (i : SpinIndex (spins S d b)) :
    0 ≤ sval (spins S d b) (pairOf k).1 (pairOf k).2 i ∧ sval (spins S d b) (pairOf k).1 (pairOf k).2 i ≤ top S d b k :=
  ⟨sval_nonneg (pairOf_ne k).1 i, sval_le (pairOf_ne k).1 i⟩

/-- For large spins the values of the observables lie in `[0, 2]`. -/
lemma oval_mem : ∀ᶠ b in atTop, 1 < bigM d b ∧ ∀ k i, oval S d b k i ∈ Icc (0 : ℝ) 2 := by
  filter_upwards [(bigM_tendsto d).eventually_ge_atTop (dsum d + 2 : ℝ)] with b hb
  have hD : (0 : ℝ) ≤ dsum d := Nat.cast_nonneg _
  have hM : 1 < bigM d b := by linarith
  refine ⟨hM, fun k i => ⟨?_, ?_⟩⟩
  · have h := sval_mem S d b k i
    unfold oval
    rw [observable_eq]
    exact div_nonneg (Real.log_nonneg (arg_bounds S d b k h.1 h.2).1) (Real.log_pos hM).le
  · have h := sval_mem S d b k i
    refine (obs_le_iff S d hM k h.1 h.2 2).2 ?_
    have h1 := (arg_bounds S d b k h.1 h.2).2
    have h2 := (top_bounds S d b k).2
    rw [Real.rpow_two]
    nlinarith

variable {S d}

lemma F_mul (b : ℕ) (k : Fin 6) (f g : ℝ → ℂ) : F S d b k f * F S d b k g = F S d b k fun t => f t * g t := pairFun_mul _ _ _ _ _

lemma G_mul (b : ℕ) (k : Fin 6) (f g : ℝ → ℂ) (v : Sp (spins S d b)) : G S d b k f (G S d b k g v) = G S d b k (fun t => f t * g t) v :=
  (act_mul _ _ v).symm.trans (congrArg (fun B => toEuclideanLin B v) (F_mul b k f g))

lemma G_add (b : ℕ) (k : Fin 6) (f g : ℝ → ℂ) (v : Sp (spins S d b)) : G S d b k (f + g) v = G S d b k f v + G S d b k g v := by
  rw [← act_add]; exact congrArg (fun B => toEuclideanLin B v) (pairFun_add _ _ _ _ _).symm

lemma G_smul (b : ℕ) (k : Fin 6) (c : ℂ) (f : ℝ → ℂ) (v : Sp (spins S d b)) : G S d b k (c • f) v = c • G S d b k f v := by
  rw [← act_smul, ← one_mul (F S d b k f), ← smul_mul_assoc]
  refine congrArg (fun B => toEuclideanLin B v) ?_
  unfold F
  rw [← pairFun_const (spins S d b) (pairOf k).1 (pairOf k).2, pairFun_mul]; rfl

lemma G_sub (b : ℕ) (k : Fin 6) (f g : ℝ → ℂ) (v : Sp (spins S d b)) : G S d b k (f - g) v = G S d b k f v - G S d b k g v := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g, G_add, G_smul, neg_one_smul, sub_eq_add_neg]

lemma G_one (b : ℕ) (k : Fin 6) (v : Sp (spins S d b)) : G S d b k 1 v = v := by
  have : F S d b k 1 = 1 := (pairFun_const (spins S d b) (pairOf k).1 (pairOf k).2 1).trans (one_smul _ _)
  rw [G, this, act_one]

lemma G_mem (b : ℕ) (k : Fin 6) (f : ℝ → ℂ) {v : Sp (spins S d b)} (hv : v ∈ invariantSpace (spins S d b)) : G S d b k f v ∈ invariantSpace (spins S d b) :=
  (isScalar_pairFun _ _ _).mem hv

/-- The spectral estimates, on the interval `[0, 2]` alone. -/
def Fine (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) : Prop := 1 < bigM d b ∧ ∀ k i, oval S d b k i ∈ Icc (0 : ℝ) 2

lemma Fine.le {b : ℕ} (h : Fine S d b) {k : Fin 6} {f g : ℝ → ℂ} (hfg : ∀ t ∈ Icc (0 : ℝ) 2, ‖f t‖ ≤ ‖g t‖) (v : Sp (spins S d b)) :
    ‖G S d b k f v‖ ≤ ‖G S d b k g v‖ := norm_pairFun_le (spins S d b) (pairOf k).1 (pairOf k).2 (f := fun l => f (observable (spins S d b) (bigM d b) k l))
    (g := fun l => g (observable (spins S d b) (bigM d b) k l)) (fun i => hfg _ (h.2 k i)) v

lemma Fine.le_const {b : ℕ} (h : Fine S d b) {k : Fin 6} {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ t ∈ Icc (0 : ℝ) 2, ‖f t‖ ≤ C) (v : Sp (spins S d b)) :
    ‖G S d b k f v‖ ≤ C * ‖v‖ := norm_pairFun_le_const (spins S d b) (pairOf k).1 (pairOf k).2
    (f := fun l => f (observable (spins S d b) (bigM d b) k l)) (fun i => hf _ (h.2 k i)) hC v

lemma Fine.congr {b : ℕ} (h : Fine S d b) {k : Fin 6} {f g : ℝ → ℂ} (hfg : ∀ t ∈ Icc (0 : ℝ) 2, f t = g t) (v : Sp (spins S d b)) :
    G S d b k f v = G S d b k g v :=
  congrArg (fun B => toEuclideanLin B v) (pairFun_congr (spins S d b) (pairOf k).1 (pairOf k).2
    (f := fun l => f (observable (spins S d b) (bigM d b) k l)) (g := fun l => g (observable (spins S d b) (bigM d b) k l)) fun i => hfg _ (h.2 k i))

/-- An operator `f(l)` depends on `f` on the possible spins only. -/
lemma pairFun_cut {n : ℕ} {a : Fin n → ℕ} {I K : Fin n} (hIK : I ≠ K) (f : ℝ → ℂ) :
    pairFun a I K f = pairFun a I K fun l => if 0 ≤ l ∧ l ≤ ((a I : ℝ) + a K) / 2 then f l else 0 :=
  pairFun_congr a I K fun i => (ite_eq_left ⟨sval_nonneg hIK i, sval_le hIK i⟩).symm

end ThreePairings.Word
