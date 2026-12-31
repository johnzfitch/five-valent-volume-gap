/-
Section 3.1: the transfer keeps the polynomial on the diagonal; the two forms of the polynomial test.
-/
import SharpSlope.ExtPair

namespace SharpSlope

open Finset Polynomial ThreeSpin

/-- The solution of the triangular system. -/
theorem stepZ_eq {D E o : ℕ → ℝ} (hD : ∀ i, D i ≠ 0) (i : ℕ) :
    o (i + 1) = D (i + 1) * stepZ D E o (i + 1) - E (i + 1) * stepZ D E o i := by
  simp only [stepZ]; field_simp [hD (i + 1)]; ring

theorem stepZ_eq_zero {D E o : ℕ → ℝ} (hD : ∀ i, D i ≠ 0) : o 0 = D 0 * stepZ D E o 0 := by
  simp only [stepZ]; field_simp [hD 0]

/-- The diagonal polynomial is unchanged by one transfer, in terms of the pair (3.1). `P'`, `Q'` are the
new and the old partners with the index moved by one. -/
theorem transfer_sum {r : ℕ} {t s : ℝ} (hs : s ≠ 0) (A A' B B' p P' q Q' z : ℕ → ℝ) (hP0 : P' 0 = 0)
    (hQ0 : Q' 0 = 0)
    (hP1 : ∀ i ≤ r, A (i + 1) * P' (i + 1) - t * (A' i * P' i) = A i * p i / s)
    (hP2 : ∀ i ≤ r, t * (A (i + 1) * P' (i + 1)) - A' i * P' i = A' (i + 1) * p (i + 1) / s)
    (hQ1 : ∀ i ≤ r, B (i + 1) * Q' (i + 1) - t * (B' i * Q' i) = B i * q i / s)
    (hQ2 : ∀ i ≤ r, t * (B (i + 1) * Q' (i + 1)) - B' i * Q' i = B' (i + 1) * q (i + 1) / s)
    (o n : ℕ → ℝ) (ho0 : o 0 = A 0 * B (r + 1) * z 0)
    (ho : ∀ i < r, o (i + 1) = A (i + 1) * B (r - i) * z (i + 1) - A' (i + 1) * B' (r - i) * z i)
    (hn : ∀ i < r, n i = A (i + 1) * B (r - i) * z i - A' (i + 1) * B' (r - i) * z (i + 1))
    (hnr : n r = A (r + 1) * B 0 * z r) :
    ∑ i ∈ range (r + 1), o i * p i * Q' (r - i + 1) =
      ∑ i ∈ range (r + 1), n i * P' (i + 1) * q (r - i) := by
  have key : ∀ i ≤ r, z i * (A i * B (r - i + 1) * p i * Q' (r - i + 1) -
      A' (i + 1) * B' (r - i) * p (i + 1) * Q' (r - i)) =
      z i * (A (i + 1) * B (r - i) * P' (i + 1) * q (r - i) -
        A' i * B' (r - i + 1) * P' i * q (r - i + 1)) := by
    intro i hi
    have a1 := hP1 i hi
    have a2 := hP2 i hi
    have b1 := hQ1 (r - i) (Nat.sub_le r i)
    have b2 := hQ2 (r - i) (Nat.sub_le r i)
    rw [eq_div_iff hs] at a1 a2 b1 b2
    congr 1
    linear_combination -(B (r - i + 1) * Q' (r - i + 1)) * a1 + (B' (r - i) * Q' (r - i)) * a2 +
      (A (i + 1) * P' (i + 1)) * b1 - (A' i * P' i) * b2
  have hk := sum_congr rfl fun i (hi : i ∈ range (r + 1)) => key i (by rw [mem_range] at hi; omega)
  simp only [mul_sub, sum_sub_distrib] at hk
  have l : ∑ i ∈ range (r + 1), o i * p i * Q' (r - i + 1) =
      ∑ i ∈ range (r + 1), z i * (A i * B (r - i + 1) * p i * Q' (r - i + 1)) -
        ∑ i ∈ range (r + 1), z i * (A' (i + 1) * B' (r - i) * p (i + 1) * Q' (r - i)) := by
    rw [sum_range_succ', sum_range_succ' (fun i => z i * (A i * B (r - i + 1) * p i * Q' (r - i + 1))),
      sum_range_succ (fun i => z i * (A' (i + 1) * B' (r - i) * p (i + 1) * Q' (r - i))), ho0,
      Nat.sub_self, hQ0]
    have : ∑ i ∈ range r, o (i + 1) * p (i + 1) * Q' (r - (i + 1) + 1) =
        ∑ i ∈ range r, z (i + 1) * (A (i + 1) * B (r - (i + 1) + 1) * p (i + 1) *
          Q' (r - (i + 1) + 1)) -
        ∑ i ∈ range r, z i * (A' (i + 1) * B' (r - i) * p (i + 1) * Q' (r - i)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [ho i hi, show r - (i + 1) + 1 = r - i by omega]; ring
    rw [this]; simp only [Nat.sub_zero]; ring
  have l2 : ∑ i ∈ range (r + 1), n i * P' (i + 1) * q (r - i) =
      ∑ i ∈ range (r + 1), z i * (A (i + 1) * B (r - i) * P' (i + 1) * q (r - i)) -
        ∑ i ∈ range (r + 1), z i * (A' i * B' (r - i + 1) * P' i * q (r - i + 1)) := by
    rw [sum_range_succ, sum_range_succ (fun i => z i * (A (i + 1) * B (r - i) * P' (i + 1) * q (r - i))),
      sum_range_succ' (fun i => z i * (A' i * B' (r - i + 1) * P' i * q (r - i + 1))), hnr,
      Nat.sub_self, hP0]
    have : ∑ i ∈ range r, n i * P' (i + 1) * q (r - i) =
        ∑ i ∈ range r, z i * (A (i + 1) * B (r - i) * P' (i + 1) * q (r - i)) -
        ∑ i ∈ range r, z (i + 1) * (A' (i + 1) * B' (r - (i + 1) + 1) * P' (i + 1) *
          q (r - (i + 1) + 1)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [hn i hi, show r - (i + 1) + 1 = r - i by omega]; ring
    rw [this]; ring
  rw [l, l2]; exact hk

section
variable {a b m : ℕ}

theorem rayW_succ (b k : ℕ) (y : ℤ) :
    rayW b (k + 1) y = (((b : ℚ) + 2 * (k + 1)) ^ 2 - (y : ℚ) ^ 2) * rayW b k y := by
  unfold rayW
  rw [prod_Icc_succ_top (by omega), mul_comm]; push_cast; rfl

theorem quadStep_ray (hb : 1 ≤ b) (k : ℕ) :
    QuadStep (nodes b) (rayW b k) (rayW b (k + 1)) (b + 2 * (k + 1)) := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  refine ⟨evenW_rayW b k, evenW_rayW b (k + 1), by positivity,
    lt_of_mem_nodes (by have : (0 : ℚ) ≤ k := by positivity
                        linarith), fun y _ => rayW_succ b k y⟩

theorem restWeight_pred {k : ℕ} (hk : k < m) (y : ℤ) : restWeight b m a k y =
    (((b : ℚ) + 2 * (k + 1)) ^ 2 - (y : ℚ) ^ 2) * restWeight b m a (k + 1) y := by
  unfold restWeight
  rw [← Finset.insert_Ioc_add_one_left_eq_Ioc hk, prod_insert (by simp)]
  push_cast; ring

theorem quadStep_rest (hb : 1 ≤ b) (hab : a ≤ b) {k : ℕ} (hk : k < m) :
    QuadStep (nodes a) (restWeight b m a (k + 1)) (restWeight b m a k) (b + 2 * (k + 1)) := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have h : (a : ℚ) ≤ b := by exact_mod_cast hab
  refine ⟨evenW_restWeight hab m _, evenW_restWeight hab m _, by positivity,
    lt_of_mem_nodes (by have : (0 : ℚ) ≤ k := by positivity
                        linarith), fun y _ => restWeight_pred hk y⟩

theorem stepA_eq (b k i : ℕ) : stepA b (k + 1) i =
    ((rat (nodes b) (rayW b k) (b + 2 * (k + 1)) i / (b + 2 * (k + 1)) : ℚ) : ℝ) := by
  unfold stepA; rw [ratioOP_eq, Nat.add_sub_cancel]; push_cast; rfl

theorem stepB_eq' (b m a k i : ℕ) : stepB b m a (k + 1) i =
    ((rat (nodes a) (restWeight b m a (k + 1)) (b + 2 * (k + 1)) i / (b + 2 * (k + 1)) : ℚ) : ℝ) := by
  unfold stepB; rw [ratioOP_eq]; push_cast; rfl

theorem stepA_bounds (hb : 1 ≤ b) (k i : ℕ) : 0 < stepA b (k + 1) i ∧ stepA b (k + 1) i ≤ 1 := by
  have h := quadStep_ray hb k
  rw [stepA_eq]
  exact ⟨by exact_mod_cast div_pos (h.rat_pos i) h.spos,
    by exact_mod_cast (div_le_one h.spos).2 (h.rat_le i)⟩

theorem stepB_bounds (hb : 1 ≤ b) (hab : a ≤ b) {k : ℕ} (hk : k < m) (i : ℕ) :
    0 < stepB b m a (k + 1) i ∧ stepB b m a (k + 1) i ≤ 1 := by
  have h := quadStep_rest hb hab hk
  rw [stepB_eq']
  exact ⟨by exact_mod_cast div_pos (h.rat_pos i) h.spos,
    by exact_mod_cast (div_le_one h.spos).2 (h.rat_le i)⟩

theorem stepA_zero (hb : 1 ≤ b) (k : ℕ) : stepA b (k + 1) 0 = 1 := by
  rw [stepA_eq, rat_zero, div_self (quadStep_ray hb k).spos.ne']; simp

theorem stepB_zero (hb : 1 ≤ b) (k : ℕ) : stepB b m a (k + 1) 0 = 1 := by
  rw [stepB_eq', rat_zero, div_self (quadStep_ray hb k).spos.ne']; simp

theorem stepD_pos (hb : 1 ≤ b) (hab : a ≤ b) {k : ℕ} (hk : k < m) (r i : ℕ) :
    0 < stepD b m a r (k + 1) i :=
  Real.sqrt_pos.2 (mul_pos (stepA_bounds hb k i).1 (stepB_bounds hb hab hk _).1)

/-- One transfer in terms of the auxiliary variables. -/
theorem transfer_succ (b m a r k : ℕ) {i : ℕ} (hi : i ≤ r) : transfer b m a r (k + 1) i =
    stepD b m a r (k + 1) (i + 1) *
        stepZ (stepD b m a r (k + 1)) (stepE b m a r (k + 1)) (transfer b m a r k) i -
      if i + 1 ≤ r then stepE b m a r (k + 1) (i + 1) *
        stepZ (stepD b m a r (k + 1)) (stepE b m a r (k + 1)) (transfer b m a r k) (i + 1) else 0 := by
  rw [transfer]; exact ite_eq_left hi

/-- The diagonal polynomial after `k` transfers. -/
theorem transfer_diag (hb : 1 ≤ b) (hab : a < b) (hpar : a % 2 = b % 2) {r : ℕ} (hr : r ≤ a) {y : ℤ}
    (hy : y ∈ nodes a) {k : ℕ} (hk : k < m) :
    ∑ i ∈ range (r + 1), transfer b m a r k i * onP (nodes b) (rayW b k) i y *
        onP (nodes a) (restWeight b m a k) (r - i) y =
      ∑ i ∈ range (r + 1), transfer b m a r (k + 1) i * onP (nodes b) (rayW b (k + 1)) i y *
        onP (nodes a) (restWeight b m a (k + 1)) (r - i) y := by
  have hA := quadStep_ray hb k
  have hB := quadStep_rest hb hab.le hk
  have hyb := nodes_subset hab.le hpar hy
  have hs : (((b : ℚ) + 2 * (k + 1) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hA.spos.ne'
  have pA := fun i (hi : i ≤ r) => hA.pair (i := i) (by rw [card_nodes]; omega) hyb
    (stepA b (k + 1)) (stepA_eq b k)
  have pB := fun i (hi : i ≤ r) => hB.pair (i := i) (by rw [card_nodes]; omega) hy
    (stepB b m a (k + 1)) (stepB_eq' b m a k)
  have hD : ∀ i, stepD b m a r (k + 1) i = √(stepA b (k + 1) i) * √(stepB b m a (k + 1) (r + 1 - i)) :=
    fun i => Real.sqrt_mul (stepA_bounds hb k i).1.le _
  have hE : ∀ i, stepE b m a r (k + 1) i =
      √(1 - stepA b (k + 1) i) * √(1 - stepB b m a (k + 1) (r + 1 - i)) :=
    fun i => Real.sqrt_mul (by linarith [(stepA_bounds hb k i).2]) _
  have hD0 := fun i => (stepD_pos (r := r) hb hab.le hk i).ne'
  exact transfer_sum hs (fun i => √(stepA b (k + 1) i)) (fun i => √(1 - stepA b (k + 1) i))
    (fun i => √(stepB b m a (k + 1) i)) (fun i => √(1 - stepB b m a (k + 1) i))
    (fun i => onP (nodes b) (rayW b k) i y) (fun i => onS (nodes b) (rayW b (k + 1)) i y)
    (fun i => onP (nodes a) (restWeight b m a (k + 1)) i y)
    (fun i => onS (nodes a) (restWeight b m a k) i y)
    (stepZ (stepD b m a r (k + 1)) (stepE b m a r (k + 1)) (transfer b m a r k)) rfl rfl
    (fun i hi => (pA i hi).1) (fun i hi => (pA i hi).2) (fun i hi => (pB i hi).1)
    (fun i hi => (pB i hi).2) (transfer b m a r k) (transfer b m a r (k + 1))
    (by rw [stepZ_eq_zero (E := stepE b m a r (k + 1)) (o := transfer b m a r k) hD0, hD]; simp)
    (fun i hi => by
      rw [stepZ_eq (E := stepE b m a r (k + 1)) (o := transfer b m a r k) hD0, hD, hE,
        show r + 1 - (i + 1) = r - i by omega])
    (fun i hi => by
      rw [transfer_succ b m a r k hi.le, ite_eq_left (by omega), hD, hE,
        show r + 1 - (i + 1) = r - i by omega])
    (by rw [transfer_succ b m a r k le_rfl, ite_eq_right (by omega), hD, Nat.sub_self]; ring)

theorem opPoly_congr {N : Finset ℤ} {W W' : ℤ → ℚ} (h : ∀ y ∈ N, W y = W' y) (y : ℤ) (i : ℕ) :
    onP N W i y = onP N W' i y := by
  have key : ∀ i, opPoly N W i = opPoly N W' i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      match i with
      | 0 => rfl
      | 1 => rfl
      | i + 2 =>
        rw [opPoly_succ, opPoly_succ, normOP_eq_ip, normOP_eq_ip, normOP_eq_ip, normOP_eq_ip,
          ih i (by omega), ih (i + 1) (by omega), ip_congr h, ip_congr h]
  unfold onP
  rw [monicOP_eq_eval, monicOP_eq_eval, normOP_eq_ip, normOP_eq_ip, key, ip_congr h]

/-- `transfer_represents`. -/
theorem represents_aux {r : ℕ} (hb : 1 ≤ b) (hab : a < b) (hpar : a % 2 = b % 2) (hr : r ≤ a) :
    Represents b m a r (transfer b m a r m) := by
  intro y hy
  have h : ∀ k ≤ m, ∑ i ∈ range (r + 1), transfer b m a r 0 i * onP (nodes b) (rayW b 0) i y *
        onP (nodes a) (restWeight b m a 0) (r - i) y =
      ∑ i ∈ range (r + 1), transfer b m a r k i * onP (nodes b) (rayW b k) i y *
        onP (nodes a) (restWeight b m a k) (r - i) y := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [ih (by omega), transfer_diag hb hab hpar hr hy hk]
  have h0 : ∑ i ∈ range (r + 1), transfer b m a r 0 i * onP (nodes b) (rayW b 0) i y *
      onP (nodes a) (restWeight b m a 0) (r - i) y =
      1 / √((b : ℝ) + 1) * onP (nodes a) (fun x => rayW b m x * rayZ a x) r y := by
    rw [sum_eq_single 0]
    · rw [opPoly_congr (W := restWeight b m a 0) (W' := fun x => rayW b m x * rayZ a x)
        (fun x _ => by
          unfold restWeight rayW
          rw [mul_comm, show Ioc 0 m = Icc 1 m by ext; simp [Nat.lt_iff_add_one_le]])]
      have : normOP (nodes b) (rayW b 0) 0 = b + 1 := by
        simp [normOP, monicOP, rayW, card_nodes]
      rw [Nat.sub_zero, onP.eq_def (nodes b), this]
      simp [transfer, monicOP]
    · intro i _ hi; simp [transfer, hi]
    · intro h; simp at h
  have h1 := h m le_rfl
  rw [h0] at h1
  have hq : (0 : ℝ) < √((b : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h2 : onP (nodes a) (fun x => rayW b m x * rayZ a x) r y = √((b : ℝ) + 1) *
      ∑ i ∈ range (r + 1), transfer b m a r m i * onP (nodes b) (rayW b m) i y *
        onP (nodes a) (restWeight b m a m) (r - i) y := by
    rw [← h1]; field_simp
  have h3 := h2
  unfold onP at h3
  rw [h3, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := opPoly_congr (N := nodes a) (W := restWeight b m a m) (W' := rayZ a)
    (fun x _ => restWeight_self x) y (r - i)
  unfold onP at this
  rw [this]; ring

/-- `shellTestFull_of_represents`. -/
theorem shellTest_aux {r : ℕ} (hab : a < b) (hr : r ≤ a) {x : ℕ → ℝ} (h : Represents b m a r x)
    (hc : ((b : ℝ) + 1) * shellCost m r x ≤ ((m : ℝ) * (b + m + 1)) ^ ((5 : ℝ) / 4) * √m) :
    ∃ t : ℕ → ℝ, ShellTestFull b m a r t := by
  have hF : EvenW (nodes a) (fun x => rayW b m x * rayZ a x) := by
    have := evenW_restWeight hab.le m 0
    have e : ∀ x, restWeight b m a 0 x = rayW b m x * rayZ a x := fun x => by
      unfold restWeight rayW
      rw [mul_comm, show Ioc 0 m = Icc 1 m by ext; simp [Nat.lt_iff_add_one_le]]
    exact ⟨this.neg_mem, fun y hy => by rw [← e, ← e]; exact this.even y hy,
      fun y hy => by rw [← e]; exact this.pos y hy⟩
  have hZ : EvenW (nodes a) (rayZ a) := by
    have := evenW_restWeight hab.le m m
    exact ⟨this.neg_mem, fun y hy => by have := this.even y hy; rwa [restWeight_self,
      restWeight_self] at this, fun y hy => by have := this.pos y hy; rwa [restWeight_self] at this⟩
  set f : ℝ := ((normOP (nodes a) (fun x => rayW b m x * rayZ a x) r : ℚ) : ℝ) with hf
  set P : ℕ → ℝ := fun i => ((normOP (nodes b) (rayW b m) i : ℚ) : ℝ) with hP
  set Q : ℕ → ℝ := fun i => ((normOP (nodes a) (rayZ a) i : ℚ) : ℝ) with hQ
  have f0 : 0 < f := Rat.cast_pos.2 (hF.norm_pos (by rw [card_nodes]; omega))
  have P0 : ∀ i ≤ r, 0 < P i := fun i hi =>
    Rat.cast_pos.2 ((evenW_rayW b m).norm_pos (by rw [card_nodes]; omega))
  have Q0 : ∀ i ≤ r, 0 < Q i := fun i hi =>
    Rat.cast_pos.2 (hZ.norm_pos (by rw [card_nodes]; omega))
  have hb : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
  refine ⟨fun i => √f * (√((b : ℝ) + 1) * x i / (√(P i) * √(Q (r - i)))), fun y hy => ?_, ?_⟩
  · have := h y hy
    rw [div_eq_iff (Real.sqrt_pos.2 f0).ne', sum_mul] at this
    rw [this]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
  · have e : ∑ i ∈ range (r + 1), ((m : ℝ) + i) * (m + i + 1) *
        (√f * (√((b : ℝ) + 1) * x i / (√(P i) * √(Q (r - i))))) ^ 2 *
        ((normOP (nodes b) (rayW b m) i * normOP (nodes a) (rayZ a) (r - i) : ℚ) : ℝ) =
        f * (((b : ℝ) + 1) * shellCost m r x) := by
      unfold shellCost
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have p := P0 i (by omega)
      have q := Q0 (r - i) (by omega)
      rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt f0.le, Real.sq_sqrt hb, Real.sq_sqrt p.le,
        Real.sq_sqrt q.le, Rat.cast_mul]
      change _ * (P i * Q (r - i)) = _
      field_simp
    rw [e, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs : 0 ≤ ((b : ℝ) + 1) * shellCost m r x := by
      unfold shellCost; positivity
    refine (pow_le_pow_left₀ hs hc 4).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show √(m : ℝ) ^ 4 = (√(m : ℝ) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
    norm_num

end

end SharpSlope
