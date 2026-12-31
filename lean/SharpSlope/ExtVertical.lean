/-
Lemma 2.1: the two half-unit shifts identify the vertical ratios with the scalar recursions of
`ExtBarrier`.
-/
import SharpSlope.ExtNodes
import SharpSlope.ExtBarrier

namespace SharpSlope

open Finset Polynomial ThreeSpin

/-- `R_j(d) = M_{j+1}(d)/M_j(d)`. -/
noncomputable def rat (N : Finset ℤ) (W : ℤ → ℚ) (d : ℚ) (j : ℕ) : ℚ :=
  (opPoly N W (j + 1)).eval d / (opPoly N W j).eval d

/-- `q_j = (d Z_j - e Y_j)/(Y_j + Z_j)`. -/
noncomputable def kap (N : Finset ℤ) (W : ℤ → ℚ) (d e : ℚ) (j : ℕ) : ℚ :=
  (d * rat N W e j - e * rat N W d j) / (rat N W d j + rat N W e j)

theorem ratioOP_eq (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) (s : ℤ) :
    ratioOP N W i s = ((rat N W s i / s : ℚ) : ℝ) := by
  unfold ratioOP rat
  rw [monicOP_eq_eval, monicOP_eq_eval, div_div, mul_comm (s : ℚ)]

theorem rat_zero (N : Finset ℤ) (W : ℤ → ℚ) (d : ℚ) : rat N W d 0 = d := by simp [rat, opPoly]

theorem rat_succ {N : Finset ℤ} {W : ℤ → ℚ} {d : ℚ} {j : ℕ} (h1 : (opPoly N W (j + 1)).eval d ≠ 0) :
    rat N W d (j + 1) = d - normOP N W (j + 1) / normOP N W j / rat N W d j := by
  unfold rat
  rw [EvenW.eval_succ, sub_div, mul_div_assoc, div_self h1, mul_one, div_div_eq_mul_div]

theorem kap_zero (N : Finset ℤ) (W : ℤ → ℚ) (d e : ℚ) : kap N W d e 0 = 0 := by
  simp only [kap, rat_zero]; rw [show d * e - e * d = 0 by ring, zero_div]

section
variable {N : Finset ℤ} {W : ℤ → ℚ}

theorem kap_quadratic (h : EvenW N W) {j : ℕ} {d e : ℚ} (hde : d + e ≠ 0)
    (d0 : 0 < (opPoly N W j).eval d) (d1 : 0 ≤ (opPoly N W (j + 1)).eval d)
    (e0 : 0 < (opPoly N W j).eval e) (e1 : 0 < (opPoly N W (j + 1)).eval e) :
    ∃ q : ℚ[X], IsOP N (fun y => (d + y) * (e - y) * W y) j q ∧
      ∀ i, j = i + 1 → q.coeff i = -kap N W d e j := by
  have hY : (opPoly N W (j + 1)).eval d = rat N W d j * (opPoly N W j).eval d :=
    (div_mul_cancel₀ _ d0.ne').symm
  have hZ : (opPoly N W (j + 1)).eval e = rat N W e j * (opPoly N W j).eval e :=
    (div_mul_cancel₀ _ e0.ne').symm
  have hY0 : 0 ≤ rat N W d j := div_nonneg d1 d0.le
  have hZ0 : 0 < rat N W e j := div_pos e1 e0
  have hk : kap N W d e j * (rat N W d j + rat N W e j) = d * rat N W e j - e * rat N W d j :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨q, -, hq, hc⟩ := h.quadratic j (κ := kap N W d e j)
    (b := normOP N W (j + 1) / normOP N W j - (e + kap N W d e j) * rat N W d j) hde
    (by rw [EvenW.eval_succ, hY]; ring)
    (by rw [EvenW.eval_succ, hZ]; linear_combination (-(opPoly N W j).eval e) * hk)
  exact ⟨q, hq, hc⟩

theorem kap_succ {j : ℕ} {d e : ℚ}
    (d0 : 0 < (opPoly N W j).eval d) (d1 : 0 < (opPoly N W (j + 1)).eval d)
    (d2 : 0 ≤ (opPoly N W (j + 2)).eval d) (e0 : 0 < (opPoly N W j).eval e)
    (e1 : 0 < (opPoly N W (j + 1)).eval e) (e2 : 0 < (opPoly N W (j + 2)).eval e) (_hde : 0 < d + e) :
    kap N W d e (j + 1) = (e - d + kap N W d e j) * (d - rat N W d (j + 1)) /
      (e + kap N W d e j - (d - rat N W d (j + 1))) := by
  have hY0 : 0 < rat N W d j := div_pos d1 d0
  have hZ0 : 0 < rat N W e j := div_pos e1 e0
  have hY1 : 0 ≤ rat N W d (j + 1) := div_nonneg d2 d1.le
  have hZ1 : 0 < rat N W e (j + 1) := div_pos e2 e1
  have eY := rat_succ (N := N) (W := W) d1.ne'
  have eZ := rat_succ (N := N) (W := W) e1.ne'
  unfold kap
  set u := normOP N W (j + 1) / normOP N W j
  generalize rat N W d j = Y at *
  generalize rat N W e j = Z at *
  have hs : 0 < d - u / Y + (e - u / Z) := by rw [← eY, ← eZ]; linarith
  rw [eY, eZ]
  have hs' : 0 < (d + e) * Y * Z - u * (Y + Z) := by
    have : (d - u / Y + (e - u / Z)) * (Y * Z) = (d + e) * Y * Z - u * (Y + Z) := by
      field_simp; ring
    rw [← this]; positivity
  have hYZ : Y + Z ≠ 0 := by positivity
  have e3 : e + (d * Z - e * Y) / (Y + Z) - (d - (d - u / Y)) =
      ((d + e) * Y * Z - u * (Y + Z)) / (Y * (Y + Z)) := by field_simp; ring
  have e4 : d - u / Y + (e - u / Z) = ((d + e) * Y * Z - u * (Y + Z)) / (Y * Z) := by
    field_simp; ring
  rw [e3, e4]
  field_simp
  ring

end

/-! ### The two identities between the weights -/

section
variable {a b k : ℕ}

theorem weight_up (hb : 1 ≤ b) {m : ℕ} (hkm : k ≤ m) {x : ℤ} (hx : x ∈ nodes a) :
    ((a : ℚ) + 1 + (x + 1)) * ((b : ℚ) + 2 * m + 1 - (x + 1)) *
        restWeight (b - 1) m (a + 1) k (x + 1) =
      2 * (a + 1) * (((b : ℚ) + 2 * k - x) * restWeight b m a k x) := by
  induction m, hkm using Nat.le_induction with
  | base =>
    rw [restWeight_self, restWeight_self]
    linear_combination ((b : ℚ) + 2 * k - x) * rayZ_up hx
  | succ m hkm ih =>
    rw [restWeight_succ hkm, restWeight_succ hkm]
    rw [Nat.cast_pred hb] at *
    push_cast at ih ⊢
    linear_combination (((b : ℚ) + 2 * (m + 1)) ^ 2 - x ^ 2) * ih

theorem weight_down_base (_hb : 1 ≤ b) {x : ℤ} (hx : x ∈ nodes a) :
    ((a : ℚ) + 1 - (x + -1)) * restWeight (b - 1) k (a + 1) k (x + -1) =
      2 * (a + 1) * restWeight b k a k x := by
  rw [restWeight_self, restWeight_self]; exact rayZ_down hx

theorem weight_down_step (a b k m x P Q : ℚ)
    (ih : (a + 1 - (x + -1)) * P = 2 * (a + 1) * ((b + 2 * k + x) * (b + 2 * (m + 1) - x) * Q)) :
    (a + 1 - (x + -1)) * (P * ((b - 1 + 2 * (m + 1 + 1)) ^ 2 - (x + -1) ^ 2)) =
      2 * (a + 1) * ((b + 2 * k + x) * (b + 2 * (m + 1 + 1) - x) *
        (Q * ((b + 2 * (m + 1)) ^ 2 - x ^ 2))) := by
  have e : (b - 1 + 2 * (m + 1 + 1)) ^ 2 - (x + -1) ^ 2 =
      (b + 2 * (m + 1 + 1) - x) * (b + 2 * (m + 1) + x) := by ring
  rw [e, ← mul_assoc, ih]; ring

theorem weight_down (hb : 1 ≤ b) {m : ℕ} (hkm : k ≤ m) {x : ℤ} (hx : x ∈ nodes a) :
    ((a : ℚ) + 1 - (x + -1)) * restWeight (b - 1) (m + 1) (a + 1) k (x + -1) =
      2 * (a + 1) * (((b : ℚ) + 2 * k + x) * ((b : ℚ) + 2 * (m + 1) - x) * restWeight b m a k x) := by
  induction m, hkm using Nat.le_induction with
  | base =>
    rw [restWeight_succ le_rfl]
    have := weight_down_base (a := a) (k := k) hb hx
    rw [Nat.cast_pred hb] at *
    push_cast at this ⊢
    linear_combination (((b : ℚ) - 1 + 2 * (k + 1)) ^ 2 - (x + -1) ^ 2) * this
  | succ m hkm ih =>
    rw [restWeight_succ (hkm.trans (Nat.le_succ m)), restWeight_succ (b := b) hkm]
    rw [Nat.cast_pred hb] at *
    push_cast at ih ⊢
    generalize restWeight (b - 1) (m + 1) (a + 1) k (x + -1) = P at *
    generalize restWeight b m a k x = Q at *
    exact weight_down_step _ _ _ _ _ _ _ ih

end

/-! ### The scalar system -/

section
variable {a b k : ℕ}

/-- The grid at radius `a + 1` and the grid at radius `a`: positivity of the polynomials used. -/
theorem rho_pos (hab : a + 2 ≤ b) (m : ℕ) {j : ℕ} (hj : j ≤ a + 1) :
    0 < (opPoly (nodes (a + 1)) (restWeight (b - 1) m (a + 1) k) j).eval ((a : ℚ) + 1) := by
  refine (evenW_restWeight (by omega) m k).eval_pos (le_of_mem_nodes (by push_cast; rfl)) ?_
  have := card_filter_nodes (a + 1)
  push_cast at this
  omega

theorem rho_nonneg (hab : a + 2 ≤ b) (m : ℕ) {j : ℕ} (hj : j ≤ a + 2) :
    0 ≤ (opPoly (nodes (a + 1)) (restWeight (b - 1) m (a + 1) k) j).eval ((a : ℚ) + 1) := by
  rcases Nat.lt_or_ge j (a + 2) with h | h
  · exact (rho_pos hab m (by omega)).le
  · have := (evenW_restWeight (a := a + 1) (b := b - 1) (by omega) m k).eval_zero (i := j)
      (by rw [card_nodes]; omega) (y := (a : ℤ) + 1) (by rw [mem_nodes]; push_cast; omega)
    push_cast at this
    exact this.ge

theorem rho_pos' (hab : a + 2 ≤ b) (m : ℕ) (j : ℕ) :
    0 < (opPoly (nodes (a + 1)) (restWeight (b - 1) m (a + 1) k) j).eval ((b : ℚ) + 2 * m + 1) := by
  have h : (a : ℚ) + 2 ≤ b := by exact_mod_cast hab
  exact (evenW_restWeight (by omega) m k).eval_pos' (by have : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
                                                        positivity)
    (lt_of_mem_nodes (by push_cast; have : (0 : ℚ) ≤ m := by positivity
                         linarith)) j

theorem nu_pos (hab : a + 2 ≤ b) (m l : ℕ) (j : ℕ) :
    0 < (opPoly (nodes a) (restWeight b m a k) j).eval ((b : ℚ) + 2 * l) := by
  have h : (a : ℚ) + 2 ≤ b := by exact_mod_cast hab
  exact (evenW_restWeight (by omega) m k).eval_pos' (by have : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
                                                        positivity)
    (lt_of_mem_nodes (by have : (0 : ℚ) ≤ l := by positivity
                         linarith)) j

/-- `g_j` of (2.5), doubled. -/
noncomputable def gSeq (a b k m j : ℕ) : ℚ :=
  kap (nodes (a + 1)) (restWeight (b - 1) m (a + 1) k) (a + 1) (b + 2 * m + 1) j

/-- `h_j` of (2.5), doubled, for `C - s = i`. -/
noncomputable def hSeq (a b k : ℕ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | i + 1, j => kap (nodes a) (restWeight b (k + i) a k) (b + 2 * k) (b + 2 * ((k + i : ℕ) + 1)) j

/-- `p_j(s) = s - j + 2 g_j`. -/
theorem rat_nu (hab : a + 2 ≤ b) {m : ℕ} (hkm : k ≤ m) {j : ℕ} (hj : j ≤ a + 1) :
    rat (nodes a) (restWeight b m a k) (b + 2 * k) j = b + 2 * k - j + gSeq a b k m j := by
  cases j with
  | zero => rw [rat_zero, gSeq, kap_zero]; simp
  | succ i =>
    have hE := evenW_restWeight (a := a) (b := b) (by omega) m k
    have hF := evenW_restWeight (a := a + 1) (b := b - 1) (by omega) m k
    have h2 : (a : ℚ) + 2 ≤ b := by exact_mod_cast hab
    have ha : (0 : ℚ) ≤ a := by positivity
    have hm : (0 : ℚ) ≤ m := by positivity
    have hk : (0 : ℚ) ≤ k := by positivity
    obtain ⟨p, -, hp, hpc⟩ := hE.linear (i + 1) (d := (b : ℚ) + 2 * k)
      (R := rat (nodes a) (restWeight b m a k) (b + 2 * k) (i + 1))
      (div_mul_cancel₀ _ (nu_pos hab m k (i + 1)).ne').symm
    obtain ⟨r, hr, hrc⟩ := kap_quadratic hF (j := i + 1) (d := (a : ℚ) + 1)
      (e := (b : ℚ) + 2 * m + 1) (by positivity) (rho_pos hab m hj) (rho_nonneg hab m (by omega))
      (rho_pos' hab m _) (rho_pos' hab m _)
    have := shift_coeff (fun y hy => mul_pos (sub_pos.2 (lt_of_mem_nodes (by linarith) y hy))
      (hE.pos y hy)) (by rwa [card_nodes]) hp hr (c := 2 * ((a : ℚ) + 1)) (by positivity) 1
      (fun f => by
        rw [sum_shift_up a _ (by push_cast; ring), mul_sum]
        refine sum_congr rfl fun x hx => ?_
        have := weight_up (b := b) (by omega) hkm hx
        push_cast at this ⊢
        linear_combination (f (x + 1)) * this) rfl
    rw [hpc i rfl, hrc i rfl] at this
    unfold gSeq
    push_cast at this ⊢
    linarith

/-- `X_j = a - R_j^ρ(a) = j/2 - h_j`. -/
theorem rat_rho (hab : a + 2 ≤ b) (i : ℕ) {j : ℕ} (hj : j ≤ a + 1) :
    (a : ℚ) + 1 - rat (nodes (a + 1)) (restWeight (b - 1) (k + i) (a + 1) k) (a + 1) j =
      j - hSeq a b k i j := by
  cases j with
  | zero =>
    rw [rat_zero]
    cases i with
    | zero => simp [hSeq]
    | succ i => rw [hSeq, kap_zero]; simp
  | succ l =>
    have hF := evenW_restWeight (a := a + 1) (b := b - 1) (by omega) (k + i) k
    have h2 : (a : ℚ) + 2 ≤ b := by exact_mod_cast hab
    have ha : (0 : ℚ) ≤ a := by positivity
    have hk : (0 : ℚ) ≤ k := by positivity
    obtain ⟨r, -, hr, hrc⟩ := hF.linear (l + 1) (d := (a : ℚ) + 1)
      (R := rat (nodes (a + 1)) (restWeight (b - 1) (k + i) (a + 1) k) (a + 1) (l + 1))
      (div_mul_cancel₀ _ (rho_pos hab (k + i) hj).ne').symm
    cases i with
    | zero =>
      have hE := evenW_restWeight (a := a) (b := b) (by omega) k k
      have := shift_coeff hE.pos (by rwa [card_nodes]) (hE.isOP (l + 1)) hr
        (c := 2 * ((a : ℚ) + 1)) (by positivity) (-1)
        (fun f => by
          rw [sum_shift_down a _ (by push_cast; ring), mul_sum]
          refine sum_congr rfl fun x hx => ?_
          have := weight_down_base (b := b) (k := k) (by omega) hx
          simp only [add_zero]
          push_cast at this ⊢
          linear_combination (f (x + -1)) * this) rfl
      rw [opPoly_coeff, hrc l rfl] at this
      simp only [hSeq]
      push_cast at this ⊢
      linarith
    | succ i =>
      have hE := evenW_restWeight (a := a) (b := b) (by omega) (k + i) k
      have hi : (0 : ℚ) ≤ i := by positivity
      have hC := nu_pos (k := k) hab (k + i) (k + i + 1)
      push_cast at hC
      obtain ⟨p, hp, hpc⟩ := kap_quadratic hE (j := l + 1) (d := (b : ℚ) + 2 * k)
        (e := (b : ℚ) + 2 * ((k + i : ℕ) + 1)) (by positivity) (nu_pos hab (k + i) k _)
        (nu_pos hab (k + i) k _).le (by push_cast; exact hC _) (by push_cast; exact hC _)
      have := shift_coeff (fun y hy => mul_pos (mul_pos ?_
        (sub_pos.2 (lt_of_mem_nodes (by push_cast; linarith) y hy))) (hE.pos y hy))
        (by rwa [card_nodes]) hp hr (c := 2 * ((a : ℚ) + 1)) (by positivity) (-1)
        (fun f => by
          rw [sum_shift_down a _ (by push_cast; ring), mul_sum]
          refine sum_congr rfl fun x hx => ?_
          have := weight_down (b := b) (by omega) (Nat.le_add_right k i) hx
          rw [show k + (i + 1) = k + i + 1 by ring]
          push_cast at this ⊢
          linear_combination (f (x + -1)) * this) rfl
      · rw [hpc l rfl, hrc l rfl] at this
        simp only [hSeq]
        push_cast at this ⊢
        linarith
      · have := lt_of_mem_nodes (d := (b : ℚ) + 2 * k) (by linarith) (-y) (hE.neg_mem y hy)
        push_cast at this; linarith

theorem gSeq_succ (hab : a + 2 ≤ b) (i : ℕ) {j : ℕ} (hj : j < a + 1) :
    gSeq a b k (k + i) (j + 1) = ((b + 2 * (k + i : ℕ) + 1) - (a + 1) + gSeq a b k (k + i) j) *
      ((j + 1 : ℕ) - hSeq a b k i (j + 1)) /
        ((b + 2 * (k + i : ℕ) + 1) + gSeq a b k (k + i) j - ((j + 1 : ℕ) - hSeq a b k i (j + 1))) := by
  rw [← rat_rho hab i (by omega : j + 1 ≤ a + 1)]
  exact kap_succ (rho_pos hab _ (by omega)) (rho_pos hab _ (by omega)) (rho_nonneg hab _ (by omega))
    (rho_pos' hab _ _) (rho_pos' hab _ _) (rho_pos' hab _ _) (by positivity)

theorem hSeq_succ (hab : a + 2 ≤ b) (i : ℕ) {j : ℕ} (hj : j < a + 1) :
    hSeq a b k (i + 1) (j + 1) =
      ((b + 2 * (k + (i + 1) : ℕ)) - (b + 2 * k) + hSeq a b k (i + 1) j) *
      ((j + 1 : ℕ) - gSeq a b k (k + i) (j + 1)) /
        ((b + 2 * (k + (i + 1) : ℕ)) + hSeq a b k (i + 1) j -
          ((j + 1 : ℕ) - gSeq a b k (k + i) (j + 1))) := by
  have e : ((j + 1 : ℕ) : ℚ) - gSeq a b k (k + i) (j + 1) =
      b + 2 * k - rat (nodes a) (restWeight b (k + i) a k) (b + 2 * k) (j + 1) := by
    rw [rat_nu hab (Nat.le_add_right k i) (by omega)]; ring
  have hC := nu_pos (k := k) hab (k + i) (k + i + 1)
  have e2 : (b : ℚ) + 2 * ((k + (i + 1) : ℕ) : ℚ) = b + 2 * ((k + i : ℕ) + 1) := by push_cast; ring
  have hb : (0 : ℚ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [e, e2]
  push_cast at hC
  simp only [hSeq]
  exact kap_succ (nu_pos hab _ _ _) (nu_pos hab _ _ _) (nu_pos hab _ _ _).le
    (by push_cast; exact hC _) (by push_cast; exact hC _) (by push_cast; exact hC _) (by positivity)

end

/-- Lemma 2.1 for the unscaled ratios. -/
theorem vertical_rat {a b m k : ℕ} (hab : a + 2 ≤ b) (hkm : k ≤ m) :
    (∀ j ≤ a + 1, √(((b : ℝ) + 2 * k) ^ 2 - ((a : ℝ) + 1) ^ 2) ≤
        2 * (rat (nodes a) (restWeight b m a k) (b + 2 * k) j : ℝ) - (b + 2 * k) ∧
      (rat (nodes a) (restWeight b m a k) (b + 2 * k) j : ℝ) ≤ b + 2 * k) ∧
    ∀ j < a + 1, (rat (nodes a) (restWeight b m a k) (b + 2 * k) j : ℝ) - 1 ≤
      rat (nodes a) (restWeight b m a k) (b + 2 * k) (j + 1) := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := by positivity
  have hk : (0 : ℝ) ≤ k := by positivity
  have hle : ∀ m j, rat (nodes a) (restWeight b m a k) (b + 2 * k) j ≤ b + 2 * k := fun m j =>
    (div_le_iff₀ (nu_pos hab m k j)).2 ((evenW_restWeight (by omega) m k).eval_le j
      (nu_pos hab m k _).le)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have key := barrier (α := (a : ℝ) + 1) (S := (b : ℝ) + 2 * k) (by positivity) (by linarith)
    (n := a + 1) (fun i => (b : ℝ) + 2 * ((k + i : ℕ) : ℝ))
    (fun i => by push_cast; have : (0 : ℝ) ≤ i := by positivity
                 linarith)
    (fun i j => (gSeq a b k (k + i) j : ℝ)) (fun i j => (hSeq a b k i j : ℝ))
    (fun j _ => by simp [hSeq]) (fun i => by simp only [gSeq, kap_zero, Rat.cast_zero])
    (fun i => by cases i <;> simp [hSeq, kap_zero])
    (fun i j hj => by
      have := congrArg (Rat.cast (K := ℝ)) (gSeq_succ (k := k) hab i hj)
      unfold fmap; push_cast at this ⊢; exact this)
    (fun i j hj => by
      have := congrArg (Rat.cast (K := ℝ)) (hSeq_succ (k := k) hab i hj)
      unfold fmap; push_cast at this ⊢; exact this)
    (fun i j hj => by
      have e := rat_rho (k := k) hab i hj
      have p0 : 0 ≤ rat (nodes (a + 1)) (restWeight (b - 1) (k + i) (a + 1) k) (a + 1) j :=
        div_nonneg (rho_nonneg hab _ (by omega)) (rho_pos hab _ hj).le
      have p1 : rat (nodes (a + 1)) (restWeight (b - 1) (k + i) (a + 1) k) (a + 1) j ≤ a + 1 :=
        (div_le_iff₀ (rho_pos hab _ hj)).2 ((evenW_restWeight (by omega) _ k).eval_le j
          (rho_nonneg hab _ (by omega)))
      have q0 : 0 ≤ (j : ℚ) - hSeq a b k i j := by linarith
      have q1 : (j : ℚ) - hSeq a b k i j ≤ a + 1 := by linarith
      exact ⟨by exact_mod_cast q0, by exact_mod_cast q1⟩)
    (fun i j hj => by
      have e := rat_nu (k := k) hab (Nat.le_add_right k i) hj
      have := hle (k + i) j
      have q0 : 0 ≤ (j : ℚ) - gSeq a b k (k + i) j := by linarith
      exact_mod_cast q0) i
  have er : ∀ j ≤ a + 1, (rat (nodes a) (restWeight b (k + i) a k) (b + 2 * k) j : ℝ) =
      b + 2 * k - j + gSeq a b k (k + i) j := fun j hj => by
    rw [rat_nu hab (Nat.le_add_right k i) hj]; push_cast; ring
  refine ⟨fun j hj => ⟨?_, by exact_mod_cast hle (k + i) j⟩, fun j hj => ?_⟩
  · have := (key.1 j hj).2
    rw [er j hj]; unfold barV at this
    linarith
  · have := key.2 j hj
    rw [er j hj.le, er (j + 1) hj]
    push_cast; linarith

theorem stepB_eq (b m a k j : ℕ) : stepB b m a k j =
    (rat (nodes a) (restWeight b m a k) (b + 2 * k) j : ℝ) / (b + 2 * k) := by
  unfold stepB; rw [ratioOP_eq]; push_cast; rfl

/-- Lemma 2.1, the frozen statement `vertical`. -/
theorem vertical_aux {a b m k : ℕ} (hab : a + 2 ≤ b) (hkm : k ≤ m) :
    (∀ j ≤ a + 1, √(1 - ((a : ℝ) + 1) ^ 2 / ((b : ℝ) + 2 * k) ^ 2) ≤ stepP b m a k j ∧
      stepP b m a k j ≤ 1) ∧
    ∀ j < a + 1, -(2 / ((b : ℝ) + 2 * k)) ≤ stepP b m a k (j + 1) - stepP b m a k j := by
  obtain ⟨h1, h2⟩ := vertical_rat (k := k) hab hkm
  have hS : (0 : ℝ) < b + 2 * k := by
    have : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    positivity
  have e : √(1 - ((a : ℝ) + 1) ^ 2 / ((b : ℝ) + 2 * k) ^ 2) =
      √(((b : ℝ) + 2 * k) ^ 2 - ((a : ℝ) + 1) ^ 2) / (b + 2 * k) := by
    rw [← Real.sqrt_sq hS.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hS.le]
    congr 1; field_simp
  unfold stepP
  simp only [stepB_eq]
  set r := fun j => (rat (nodes a) (restWeight b m a k) (b + 2 * k) j : ℝ)
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun j hj => ?_⟩
  · rw [e, show 2 * (r j / (b + 2 * k)) - 1 = (2 * r j - (b + 2 * k)) / (b + 2 * k) by field_simp]
    exact div_le_div_of_nonneg_right (h1 j hj).1 hS.le
  · have := (div_le_one hS).2 (h1 j hj).2
    linarith
  · rw [show 2 * (r (j + 1) / (b + 2 * k)) - 1 - (2 * (r j / (b + 2 * k)) - 1) =
      2 * (r (j + 1) - r j) / (b + 2 * k) by field_simp; ring, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [h2 j hj]) hS.le

end SharpSlope
