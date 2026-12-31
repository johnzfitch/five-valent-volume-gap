/-
Sections 3.2, 3.3 and 5: the energy, and its monotonicity from the step `k - 1` to the step `k ≥ 2`.
-/
import SharpSlope.ExtStep
import SharpSlope.ExtLink

namespace SharpSlope

open Finset VolumeGap ThreeSpin

/-- (3.9) without the factor `√(B+1)`. -/
noncomputable def eW (k s t V : ℝ) : ℝ := (wX k t / V + wY k s t) / √s

theorem q4_ratio {k : ℝ} (hk : 1 < k) (p : ℕ) :
    (1 - 1 / k) ^ (-(p : ℝ) / 4) = √√k ^ p / √√(k - 1) ^ p := by
  obtain ⟨a1, -, a3⟩ := q4 (by linarith : 0 < k)
  obtain ⟨b1, -, b3⟩ := q4 (by linarith : 0 < k - 1)
  have e : 1 - 1 / k = (√√(k - 1) / √√k) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, a3, b3]
    have : k ≠ 0 := by linarith
    field_simp
  have h0 : 0 < √√(k - 1) / √√k := by positivity
  rw [e, ← Real.rpow_mul h0.le, show (4 : ℝ) * (-(p : ℝ) / 4) = -(p : ℝ) by ring,
    Real.rpow_neg h0.le, Real.rpow_natCast, div_pow, inv_div]

/-- The old weight is at least `b/V`. -/
theorem eW_old {k s t V V' : ℝ} (hk : 1 < k) (hs : 1 < s) (hV : 0 < V)
    (hβ : wβ s t < V) (hV' : 0 < V') (h : (s - 1) * V' ≤ s * (V - wβ s t)) :
    wb k s t V / V / √s ≤ eW (k - 1) (s - 1) t V' := by
  have hs0 : 0 < s - 1 := by linarith
  have hk0 : 0 < k - 1 := by linarith
  have r1 := Real.sqrt_pos.2 hs0
  have r2 := Real.sqrt_pos.2 (by linarith : 0 < s)
  have hβ' : 0 < V - wβ s t := by linarith
  have e1 : wb k s t V / V / √s =
      wl k s * wX k t / √s / (V - wβ s t) + wq k s * wY k s t / √s := by
    unfold wb
    have : 1 - wβ s t / V = (V - wβ s t) / V := by field_simp
    rw [this]; field_simp
  have e2 : wl k s * wX k t / √s = wX (k - 1) t * (√(s - 1) / s) := by
    unfold wl wX
    rw [show (1 - 1 / s) / (1 - 1 / k) = (s - 1) / s * (k / (k - 1)) by
      have : k ≠ 0 := by linarith
      have : s ≠ 0 := by linarith
      field_simp]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div' _ (by linarith),
      Real.sqrt_div' _ hk0.le, Real.sqrt_div' _ (by linarith), Real.sqrt_div' _ hk0.le]
    have r3 := Real.sqrt_pos.2 (by linarith : 0 < k)
    have r4 := Real.sqrt_pos.2 hk0
    have r5 := Real.sq_sqrt (by linarith : 0 ≤ s)
    field_simp
    rw [r5]
  have e3 : wq k s * wY k s t / √s = wY (k - 1) (s - 1) t / √(s - 1) := by
    unfold wq wY
    have a := q4_ratio hk 7
    have b := q4_ratio hs 3
    push_cast at a b
    rw [a, b]
    obtain ⟨a1, -, -⟩ := q4 (by linarith : 0 < k)
    obtain ⟨b1, -, -⟩ := q4 hk0
    obtain ⟨c1, c2, -⟩ := q4 (by linarith : 0 < s)
    obtain ⟨d1, d2, -⟩ := q4 hs0
    generalize √√s = σ at *
    generalize √√(s - 1) = σ' at *
    rw [← c2, ← d2]
    field_simp
  rw [e1, e2, e3]
  unfold eW
  rw [add_div]
  refine add_le_add ?_ le_rfl
  have hX : 0 ≤ wX (k - 1) t := by unfold wX; positivity
  rw [mul_div_assoc, div_div, div_div (wX (k - 1) t), div_eq_mul_one_div (wX (k - 1) t)]
  refine mul_le_mul_of_nonneg_left ?_ hX
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := Real.mul_self_sqrt hs0.le
  calc √(s - 1) * (V' * √(s - 1)) = (s - 1) * V' := by linear_combination V' * this
    _ ≤ _ := by rw [one_mul]; exact h

theorem wH_le_wb {k s t V : ℝ} (hY : 0 ≤ wY k s t) (hX : 0 ≤ wX k t) (hq : 1 ≤ wq k s)
    (hβ0 : 0 ≤ wβ s t) (hβ : wβ s t < V) (hV1 : V ≤ 1) : wH k s t V ≤ wb k s t V := by
  have hl : 0 ≤ wl k s := Real.sqrt_nonneg _
  have hV : 0 < V := by linarith
  unfold wH wb
  have h1 : wl k s * wX k t / (1 - wβ s t) ≤ wl k s * wX k t / (1 - wβ s t / V) := by
    have e : 0 < 1 - wβ s t / V := by rw [sub_pos, div_lt_one hV]; exact hβ
    refine div_le_div_of_nonneg_left (mul_nonneg hl hX) e ?_
    have : wβ s t ≤ wβ s t / V := by rw [le_div_iff₀ hV]; nlinarith
    linarith
  have h2 : wY k s t * V * (1 + (wq k s - 1) / 2 * (1 + V)) ≤ wq k s * wY k s t * V := by
    have h3 : 1 + (wq k s - 1) / 2 * (1 + V) ≤ wq k s := by
      nlinarith [mul_nonneg (sub_nonneg.2 hq) (sub_nonneg.2 hV1)]
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hY hV.le)
    linarith
  linarith

theorem wβ_lt {k s t : ℝ} (hk : 2 ≤ k) (hs : 0 < s) (ht : k ≤ t) : 2 * wβ s t < wA k s t := by
  have e : 2 * wβ s t = (2 * s - 1) / (s * (2 * t - 1)) := by
    unfold wβ
    have : 0 < 2 * t - 1 := by linarith
    field_simp
  rw [e]
  unfold wA
  refine div_lt_div_of_pos_right ?_ (mul_pos hs (by linarith))
  nlinarith

theorem wA_step {k s t : ℝ} (hs : 1 < s) (ht : 1 ≤ t) :
    (s - 1) * wA (k - 1) (s - 1) t = s * wA k s t - 2 * s * wβ s t := by
  have h1 : 0 < s - 1 := by linarith
  have h2 : 0 < 2 * t - 1 := by linarith
  unfold wA wβ
  field_simp; ring

/-! ### The physical values -/

section
variable {a b m r : ℕ}

/-- `V_i` at the step `k`. -/
noncomputable def vV (b m a r k i : ℕ) : ℝ :=
  (wA k (b / 2 + k) (k + i) + stepP b m a k (r + 1 - i)) / 2

/-- The energy at the step `k`. -/
noncomputable def energy (b m a r k : ℕ) : ℝ := ∑ i ∈ range (r + 1),
  eW k (b / 2 + k) (k + (i + 1 : ℕ)) (vV b m a r k (i + 1)) * transfer b m a r k i ^ 2

theorem wA_closed (hb : 1 ≤ b) (K : ℕ) {i : ℕ} (hi : i ≤ b + 1) :
    wA (K + 1 : ℕ) (b / 2 + (K + 1 : ℕ)) ((K + 1 : ℕ) + i) = 2 * stepA b (K + 1) i - 1 := by
  rw [stepA_closed hb K hi]
  unfold wA
  have : (0 : ℝ) < b := by exact_mod_cast hb
  push_cast
  have h1 : (2 : ℝ) * (K + 1 + i) - 1 = 2 * K + 2 * i + 1 := by ring
  rw [h1]
  have h2 : (b : ℝ) / 2 + (K + 1) = (b + 2 * (K + 1)) / 2 := by ring
  rw [h2]
  field_simp; ring

/-- The bounds of Lemma 2.1 for `Z_i`. -/
theorem stepP_bounds (hab : a + 2 ≤ b) {K : ℕ} (hK : K < m) {j : ℕ} (hj : j ≤ a + 1) :
    √(1 - ((b / 2 + (K + 1 : ℕ) : ℝ) - (K + 1 : ℕ) - 1 / 2) ^ 2 / (b / 2 + (K + 1 : ℕ)) ^ 2) ≤
      stepP b m a (K + 1) j ∧ stepP b m a (K + 1) j ≤ 1 := by
  obtain ⟨h1, h2⟩ := (vertical_aux (m := m) (k := K + 1) hab hK).1 j hj
  refine ⟨le_trans (Real.sqrt_le_sqrt ?_) h1, h2⟩
  have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hab' : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have e : ((b / 2 + (K + 1 : ℕ) : ℝ) - (K + 1 : ℕ) - 1 / 2) ^ 2 / (b / 2 + (K + 1 : ℕ)) ^ 2 =
      ((b : ℝ) - 1) ^ 2 / (b + 2 * (K + 1 : ℕ)) ^ 2 := by
    push_cast; field_simp; ring
  rw [e]
  have : ((a : ℝ) + 1) ^ 2 ≤ ((b : ℝ) - 1) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have := div_le_div_of_nonneg_right this (sq_nonneg ((b : ℝ) + 2 * (K + 1 : ℕ)))
  linarith

theorem stepP_incr (hab : a + 2 ≤ b) {K : ℕ} (hK : K < m) {j : ℕ} (hj : j < a + 1) :
    stepP b m a (K + 1) j - 1 / (b / 2 + (K + 1 : ℕ)) ≤ stepP b m a (K + 1) (j + 1) := by
  have := (vertical_aux (m := m) (k := K + 1) hab hK).2 j hj
  have hb : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have e : (1 : ℝ) / (b / 2 + (K + 1 : ℕ)) = 2 / (b + 2 * (K + 1 : ℕ)) := by field_simp
  rw [e]; linarith

theorem stepD_sq (hb : 1 ≤ b) (hab : a ≤ b) {K : ℕ} (hK : K < m) (i : ℕ) (hi : i ≤ b + 1) :
    stepD b m a r (K + 1) i ^ 2 = (1 + wA (K + 1 : ℕ) (b / 2 + (K + 1 : ℕ)) ((K + 1 : ℕ) + i)) *
      (1 + stepP b m a (K + 1) (r + 1 - i)) / 4 := by
  rw [wA_closed hb K hi]
  unfold stepD stepP
  rw [Real.sq_sqrt (mul_nonneg (stepA_bounds hb K i).1.le (stepB_bounds hb hab hK _).1.le)]
  ring

theorem stepE_sq (hb : 1 ≤ b) (hab : a ≤ b) {K : ℕ} (hK : K < m) (i : ℕ) (hi : i ≤ b + 1) :
    stepE b m a r (K + 1) i ^ 2 = (1 - wA (K + 1 : ℕ) (b / 2 + (K + 1 : ℕ)) ((K + 1 : ℕ) + i)) *
      (1 - stepP b m a (K + 1) (r + 1 - i)) / 4 := by
  rw [wA_closed hb K hi]
  unfold stepE stepP
  rw [Real.sq_sqrt (mul_nonneg (sub_nonneg.2 (stepA_bounds hb K i).2)
    (sub_nonneg.2 (stepB_bounds hb hab hK _).2))]
  ring

theorem mul_stepP (hb : 1 ≤ b) (k j : ℕ) : ((b : ℝ) / 2 + k) * stepP b m a k j =
    ((rat (nodes a) (restWeight b m a k) (b + 2 * k) j : ℚ) : ℝ) - (b / 2 + k) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold stepP
  rw [stepB_eq]
  field_simp

/-- The auxiliary variables with the exterior value `0`. -/
noncomputable def zz (b m a r k i : ℕ) : ℝ := if i ≤ r then
  stepZ (stepD b m a r (k + 1)) (stepE b m a r (k + 1)) (transfer b m a r k) i else 0

theorem transfer_zz {k i : ℕ} (hi : i ≤ r) : transfer b m a r (k + 1) i =
    stepD b m a r (k + 1) (i + 1) * zz b m a r k i -
      stepE b m a r (k + 1) (i + 1) * zz b m a r k (i + 1) := by
  rw [transfer_succ b m a r k hi, zz, ite_eq_left hi, zz]
  by_cases h : i + 1 ≤ r
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem old_zz (hb : 1 ≤ b) (hab : a ≤ b) {k : ℕ} (hk : k < m) {i : ℕ} (hi : i < r) :
    transfer b m a r k (i + 1) = stepD b m a r (k + 1) (i + 1) * zz b m a r k (i + 1) -
      stepE b m a r (k + 1) (i + 1) * zz b m a r k i := by
  rw [zz, zz, ite_eq_left (by omega), ite_eq_left (by omega)]
  exact stepZ_eq (fun i => (stepD_pos hb hab hk r i).ne') i

theorem old_zz_zero (hb : 1 ≤ b) (hab : a ≤ b) {k : ℕ} (hk : k < m) :
    transfer b m a r k 0 = stepD b m a r (k + 1) 0 * zz b m a r k 0 := by
  rw [zz, ite_eq_left (by omega)]
  exact stepZ_eq_zero (fun i => (stepD_pos hb hab hk r i).ne')

theorem old_zz_last (hb : 1 ≤ b) (k : ℕ) :
    stepD b m a r (k + 1) (r + 1) * zz b m a r k (r + 1) -
      stepE b m a r (k + 1) (r + 1) * zz b m a r k r = 0 := by
  have : stepE b m a r (k + 1) (r + 1) = 0 := by
    unfold stepE; rw [Nat.sub_self, stepB_zero hb]; simp
  rw [this, zz, ite_eq_right (by omega)]; ring

theorem wA_lt_one (hab : a + 2 ≤ b) (hr : r ≤ a) (K : ℕ) {i : ℕ} (hi : i ≤ r) :
    wA (K + 1 : ℕ) (b / 2 + (K + 1 : ℕ)) ((K + 1 : ℕ) + (i + 1 : ℕ)) < 1 := by
  rw [wA_closed (by omega) K (by omega), stepA_closed (by omega) K (by omega)]
  have h1 : ((i + 1 : ℕ) : ℝ) < b + 1 := by exact_mod_cast (by omega : i + 1 < b + 1)
  have : 0 < ((i + 1 : ℕ) : ℝ) * (b + 1 - (i + 1 : ℕ)) /
      ((b + 2 * (K + 1)) * (2 * K + 2 * (i + 1 : ℕ) + 1)) := by
    refine div_pos (mul_pos (by positivity) (by linarith)) (by positivity)
  linarith

theorem tele_aux {A B C h f : ℝ} (h1 : A + B ≤ C + (B + h)) (h2 : h ≤ f) : A ≤ C + f := by
  linarith

set_option maxHeartbeats 800000 in
-- one long bookkeeping proof over the arrays of one step
/-- **(3.10), second part**: `ℰ_k ≤ ℰ_{k-1}` for `2 ≤ k ≤ m`, here `k = K + 2`. -/
theorem energy_step (h2 : LaterStepsCheck) (hab : a + 2 ≤ b) (hb : 43 ≤ b) (hmb : m < b) (hr : r ≤ a)
    {K : ℕ} (hK : K + 1 < m) : energy b m a r (K + 2) ≤ energy b m a r (K + 1) := by
  have hb1 : 1 ≤ b := by omega
  have hba : a ≤ b := by omega
  set k := K + 2 with hk
  set s : ℝ := b / 2 + (k : ℕ) with hs
  have hbR : (43 : ℝ) ≤ b := by exact_mod_cast hb
  have hkR : (2 : ℝ) ≤ (k : ℕ) := by exact_mod_cast (by omega : 2 ≤ k)
  have hkb : ((k : ℕ) : ℝ) < b := by exact_mod_cast (by omega : k < b)
  have hs1 : 1 < s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hrs := Real.sqrt_pos.2 hs0
  have hq1 : 1 ≤ wq k s := by
    have hu : (0 : ℝ) < k := by linarith
    have hr := range_phys (s := s) hkR (le_refl (k : ℝ)) (by rw [hs]; linarith)
    have := hr.q_bound
    rw [wzw hu hs0 hu, show 1 / (k : ℝ) * (k / s) = 1 / s by field_simp] at this
    have := hr.n0
    unfold wq; linarith
  have hV : ∀ i, vV b m a r k i = (wA k s (k + i) + stepP b m a k (r + 1 - i)) / 2 := fun i => rfl
  set z := zz b m a r (K + 1) with hz
  -- positivity of `V`
  have hVβ : ∀ i ≤ r, wβ s (k + i) < vV b m a r k i ∧ 0 ≤ stepP b m a k (r + 1 - i) ∧
      0 < vV b m a r k i ∧ vV b m a r k i ≤ 1 ∧ 0 ≤ wβ s (k + i) := by
    intro i hi
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have h1 := wβ_lt hkR hs0 (by linarith : (k : ℝ) ≤ k + i)
    obtain ⟨p0, p1⟩ := stepP_bounds (m := m) hab hK (j := r + 1 - i) (by omega)
    have p2 := (Real.sqrt_nonneg _).trans p0
    have hβ0 : 0 ≤ wβ s (k + i) := by
      unfold wβ
      refine div_nonneg ?_ (by linarith)
      have : 1 / (2 * s) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have h3 : wA k s (k + i) ≤ 1 := by
      have := wA_closed hb1 (K + 1) (i := i) (by omega)
      have h4 := (stepA_bounds hb1 (K + 1) i).2
      change wA k s (k + i) = _ at this
      rw [this]; linarith
    have p2' : 0 ≤ stepP b m a k (r + 1 - i) := p2
    have p1' : stepP b m a k (r + 1 - i) ≤ 1 := p1
    refine ⟨by rw [hV]; linarith, p2', by rw [hV]; linarith, by rw [hV]; linarith, hβ0⟩
  -- the local inequalities
  have loc : ∀ i ≤ r, wa k s (k + (i + 1 : ℕ)) (vV b m a r k (i + 1)) / vV b m a r k (i + 1) *
        transfer b m a r k i ^ 2 + wH k s (k + (i + 1 : ℕ)) (vV b m a r k (i + 1)) * z (i + 1) ^ 2 ≤
      wb k s (k + (i + 1 : ℕ)) (vV b m a r k (i + 1)) / vV b m a r k (i + 1) *
        (stepD b m a r k (i + 1) * z (i + 1) - stepE b m a r k (i + 1) * z i) ^ 2 +
        wH k s (k + i) (vV b m a r k i) * z i ^ 2 := by
    intro i hi
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have e : (k : ℝ) + (i + 1 : ℕ) = k + i + 1 := by push_cast; ring
    obtain ⟨p0, p1⟩ := stepP_bounds (m := m) hab hK (j := r + 1 - (i + 1)) (by omega)
    have hinc := stepP_incr (m := m) hab hK (j := r + 1 - (i + 1)) (by omega)
    rw [show r + 1 - (i + 1) + 1 = r + 1 - i by omega] at hinc
    have hA := wA_lt_one hab hr (K + 1) hi
    have hD := stepD_sq (r := r) hb1 hba hK (i + 1) (by omega)
    have hE := stepE_sq (r := r) hb1 hba hK (i + 1) (by omega)
    rw [transfer_zz hi, hV, hV]
    change wA k s (k + (i + 1 : ℕ)) < 1 at hA
    change stepD b m a r k (i + 1) ^ 2 = (1 + wA k s (k + (i + 1 : ℕ))) * _ / 4 at hD
    change stepE b m a r k (i + 1) ^ 2 = (1 - wA k s (k + (i + 1 : ℕ))) * _ / 4 at hE
    rw [e] at hA hD hE ⊢
    exact local_step h2 (by omega : 2 ≤ k) (by linarith) (by rw [hs]; linarith)
      (by rw [hs]; linarith) hA p1 p0 hinc hD hE
  have hsum := sum_le_sum fun i (hi : i ∈ range (r + 1)) => loc i (by rw [mem_range] at hi; omega)
  rw [sum_add_distrib, sum_add_distrib] at hsum
  -- telescoping
  have tel : ∑ i ∈ range (r + 1), wH k s (k + i) (vV b m a r k i) * z i ^ 2 =
      ∑ i ∈ range (r + 1), wH k s (k + (i + 1 : ℕ)) (vV b m a r k (i + 1)) * z (i + 1) ^ 2 +
        wH k s (k + (0 : ℕ)) (vV b m a r k 0) * z 0 ^ 2 := by
    have h1 := sum_range_succ (fun i : ℕ => wH k s (k + i) (vV b m a r k i) * z i ^ 2) (r + 1)
    rw [sum_range_succ' (fun i : ℕ => wH k s (k + i) (vV b m a r k i) * z i ^ 2) (r + 1)] at h1
    have : z (r + 1) = 0 := by rw [hz]; unfold zz; exact ite_eq_right (by omega)
    rw [this] at h1
    linarith
  have first : wH k s (k + (0 : ℕ)) (vV b m a r k 0) * z 0 ^ 2 ≤
      wb k s (k + (0 : ℕ)) (vV b m a r k 0) / vV b m a r k 0 * transfer b m a r (K + 1) 0 ^ 2 := by
    obtain ⟨v1, -, v0, v2, v3⟩ := hVβ 0 (by omega)
    have hD := stepD_sq (r := r) hb1 hba hK 0 (by omega)
    have hA := wA_closed hb1 (K + 1) (i := 0) (by omega)
    rw [stepA_zero hb1] at hA
    change wA k s (k + (0 : ℕ)) = _ at hA
    change stepD b m a r k 0 ^ 2 = (1 + wA k s (k + (0 : ℕ))) * (1 + stepP b m a k (r + 1 - 0)) / 4 at hD
    have hDV : stepD b m a r k 0 ^ 2 = vV b m a r k 0 := by rw [hD, hV, hA]; ring
    have ho := old_zz_zero (r := r) hb1 hba hK
    change _ = stepD b m a r k 0 * z 0 at ho
    rw [ho, mul_pow, hDV]
    have hk0 : (0 : ℝ) < k := by linarith
    have hY : 0 ≤ wY k s (k + (0 : ℕ)) := by
      unfold wY
      have := (q4 hk0).1; have := (q4 hs0).1
      have : (0 : ℝ) ≤ k + (0 : ℕ) - 1 := by push_cast; linarith
      positivity
    have hX : 0 ≤ wX k (k + (0 : ℕ)) := by unfold wX; positivity
    have := mul_le_mul_of_nonneg_right (wH_le_wb hY hX hq1 v3 v1 v2) (sq_nonneg (z 0))
    refine this.trans (le_of_eq ?_)
    field_simp
  have hnew : energy b m a r k = (∑ i ∈ range (r + 1), wa k s (k + (i + 1 : ℕ))
      (vV b m a r k (i + 1)) / vV b m a r k (i + 1) * transfer b m a r k i ^ 2) / √s := by
    unfold energy
    rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hv : 0 < vV b m a r k (i + 1) := by
      rcases Nat.lt_or_ge i r with h | h
      · exact (hVβ (i + 1) h).2.2.1
      · have hi0 : (0 : ℝ) ≤ (i + 1 : ℕ) := by positivity
        have h1 := wA_pos (k := k) (s := s) (u := (k : ℝ) + (i + 1 : ℕ) - 1) hkR (by linarith)
          (by rw [hs]; linarith) (by rw [hs]; linarith)
        rw [sub_add_cancel] at h1
        obtain ⟨p0, -⟩ := stepP_bounds (m := m) hab hK (j := r + 1 - (i + 1)) (by omega)
        have p2 : 0 ≤ stepP b m a k (r + 1 - (i + 1)) := (Real.sqrt_nonneg _).trans p0
        rw [hV]; linarith
    change eW k s _ _ * _ = _
    unfold eW wa; field_simp
  have hold : ∑ i ∈ range (r + 1), wb k s (k + i) (vV b m a r k i) / vV b m a r k i *
      transfer b m a r (K + 1) i ^ 2 / √s ≤ energy b m a r (K + 1) := by
    unfold energy
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    have hi0 : (0 : ℝ) ≤ i := by positivity
    obtain ⟨v1, -, v0, v2, v3⟩ := hVβ i (by omega)
    rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have ek : ((K + 1 : ℕ) : ℝ) = k - 1 := by rw [hk]; push_cast; ring
    have es : (b : ℝ) / 2 + (K + 1 : ℕ) = s - 1 := by rw [ek, hs]; ring
    have et : ((K + 1 : ℕ) : ℝ) + (i + 1 : ℕ) = k + i := by rw [ek]; push_cast; ring
    have hvold : vV b m a r (K + 1) (i + 1) =
        (wA (k - 1) (s - 1) (k + i) + stepP b m a (K + 1) (r - i)) / 2 := by
      unfold vV; rw [es, et, ek, show r + 1 - (i + 1) = r - i by omega]
    rw [es, et, ek, hvold]
    obtain ⟨p0, p1⟩ := stepP_bounds (m := m) hab (by omega : K < m) (j := r - i) (by omega)
    have p2 := (Real.sqrt_nonneg _).trans p0
    have hA1 : 0 < wA (k - 1) (s - 1) (k + i) := by
      unfold wA
      have h3 : 0 < s - 1 := by linarith
      refine div_pos ?_ (mul_pos h3 (by linarith))
      have h4 : (k : ℝ) ≤ s - 1 := by rw [hs]; linarith
      nlinarith [mul_nonneg hi0 (by linarith : (0 : ℝ) ≤ 2 * k + i - 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ k - 2) (by linarith : (0 : ℝ) ≤ s - 1 - k)]
    refine eW_old (by linarith) hs1 v0 v1 (by linarith) ?_
    have hAs := wA_step (k := k) (t := k + i) hs1 (by linarith)
    have hcons := rat_consecutive (m := m) hab hK (r - i) (by omega)
    have hZ : (s - 1) * stepP b m a (K + 1) (r - i) ≤ s * stepP b m a k (r + 1 - i) := by
      have hc : ((rat (nodes a) (restWeight b m a (K + 1)) (b + 2 * (K + 1)) (r - i) : ℚ) : ℝ) + 1 ≤
          ((rat (nodes a) (restWeight b m a (K + 2)) (b + 2 * (K + 2)) (r - i + 1) : ℚ) : ℝ) := by
        exact_mod_cast hcons
      have e1 := mul_stepP (b := b) (m := m) (a := a) hb1 (K + 1) (r - i)
      have e2 := mul_stepP (b := b) (m := m) (a := a) hb1 (K + 2) (r - i + 1)
      rw [es] at e1
      rw [show r - i + 1 = r + 1 - i by omega] at e2 hc
      change s * stepP b m a k (r + 1 - i) = _ - s at e2
      push_cast at e1 e2
      rw [e1, e2]; linarith
    rw [hV]
    linarith
  -- the sum of the old terms
  have split : ∑ i ∈ range (r + 1), wb k s (k + i) (vV b m a r k i) / vV b m a r k i *
      transfer b m a r (K + 1) i ^ 2 =
      ∑ i ∈ range (r + 1), wb k s (k + (i + 1 : ℕ)) (vV b m a r k (i + 1)) / vV b m a r k (i + 1) *
        (stepD b m a r k (i + 1) * z (i + 1) - stepE b m a r k (i + 1) * z i) ^ 2 +
      wb k s (k + (0 : ℕ)) (vV b m a r k 0) / vV b m a r k 0 * transfer b m a r (K + 1) 0 ^ 2 := by
    rw [sum_range_succ', sum_range_succ (fun i : ℕ => wb k s (k + (i + 1 : ℕ)) (vV b m a r k (i + 1)) /
      vV b m a r k (i + 1) *
        (stepD b m a r k (i + 1) * z (i + 1) - stepE b m a r k (i + 1) * z i) ^ 2)]
    have hl := old_zz_last (m := m) (a := a) (r := r) hb1 (K + 1)
    change stepD b m a r k (r + 1) * z (r + 1) - stepE b m a r k (r + 1) * z r = 0 at hl
    rw [hl]
    have : ∀ i ∈ range r, wb k s (k + (i + 1 : ℕ)) (vV b m a r k (i + 1)) / vV b m a r k (i + 1) *
        transfer b m a r (K + 1) (i + 1) ^ 2 = wb k s (k + (i + 1 : ℕ)) (vV b m a r k (i + 1)) /
        vV b m a r k (i + 1) *
        (stepD b m a r k (i + 1) * z (i + 1) - stepE b m a r k (i + 1) * z i) ^ 2 := by
      intro i hi
      rw [mem_range] at hi
      rw [old_zz hb1 hba hK hi]
    rw [sum_congr rfl this]; ring
  rw [hnew]
  refine le_trans ?_ hold
  rw [← sum_div, split]
  refine div_le_div_of_nonneg_right ?_ hrs.le
  rw [tel] at hsum
  exact tele_aux hsum first

end

end SharpSlope
