/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5: every finite polynomial null vector of `Θ` lifts to
exact finite null vectors of the trace equation that tend to it.
-/
import LowerDegrees.LimitWeak
import LowerDegrees.FirstUpper

namespace LowerDegrees

open Finset Filter Topology ThreeSpin

theorem limit_ζ {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : √(fsth m (i + 1)) * fstζ m (i + 1) = fstζ m i := by
  have := Real.sqrt_pos.2 (fsth_pos hm i)
  unfold fstζ
  rw [prod_range_succ]; field_simp

/-- The recurrence of `ℋ_i`, coefficient by coefficient. -/
theorem limitH_rec {m : ℕ} (hm : 1 ≤ m) (i j : ℕ) : √(fsth m (i + 1)) * limitH m (i + 1) j = limitH m i j +
    if 1 ≤ j then limitH m i (j - 1) - (if 1 ≤ i then √(fsth m i) * limitH m (i - 1) (j - 1) else 0) else 0 := by
  have d0 := fun k => Disk.diskD_pos m k
  have l0 : (0 : ℝ) < (i : ℝ) + m + 1 / 2 := by positivity
  have c1 : √(fsth m (i + 1)) * diskC m (i + 1) = diskC m i * ((i + 1) / (i + m + 1 / 2)) := by
    rw [limit_diskC_fst hm, limit_diskC_fst hm, ← limit_diskD_fst, ← limit_diskD_fst, mul_div_assoc', limit_ζ hm,
      Disk.diskD_succ]
    have := d0 i
    have l1 : (m : ℝ) + 1 / 2 + i ≠ 0 := by positivity
    rw [show (i : ℝ) + m + 1 / 2 = m + 1 / 2 + i by ring]
    field_simp
  have c2 : 1 ≤ i → √(fsth m i) * diskC m (i - 1) = diskC m i * ((i + 2 * m) / (i + m + 1 / 2)) := by
    intro hi
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [Nat.add_sub_cancel, limit_diskC_fst hm, limit_diskC_fst hm, ← limit_diskD_fst, ← limit_diskD_fst,
      ← limit_ζ hm k, Disk.diskD_succ]
    have := d0 k
    have q := Real.mul_self_sqrt (fsth_pos hm k).le
    have l1 : (m : ℝ) + 1 / 2 + k ≠ 0 := by positivity
    have e : √(fsth m (k + 1)) * (√(fsth m (k + 1)) * fstζ m (k + 1) / diskD m k) =
        fsth m (k + 1) * (fstζ m (k + 1) / diskD m k) := by linear_combination (fstζ m (k + 1) / diskD m k) * q
    rw [e]
    unfold fsth
    have g : (((k + 1 : ℕ) : ℝ) + m) ^ 2 - 1 / 4 = (m + 1 / 2 + k) * (((k + 1 : ℕ) : ℝ) + m + 1 / 2) := by push_cast; ring
    rw [g]
    have l2 : ((k + 1 : ℕ) : ℝ) + m + 1 / 2 ≠ 0 := by positivity
    field_simp
    push_cast; ring
  have c0 := Disk.diskC_pos m i
  have D : ∀ k : ℕ, diskD m (k + 1) = diskD m k * ((m + 1 / 2 + k) / (k + 1)) := fun k => Disk.diskD_succ m k
  unfold limitH
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), Nat.sub_zero, Nat.sub_zero, ← mul_assoc,
      ← mul_assoc, c1, D]
    have := d0 i
    rw [show (m : ℝ) + 1 / 2 + i = i + m + 1 / 2 by ring]
    field_simp; ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [Nat.add_sub_cancel]
  rw [ite_eq_left (by omega : 1 ≤ j + 1)]
  rcases lt_trichotomy i j with h | rfl | h
  · have i1 : ¬ j + 1 ≤ i + 1 := by omega
    have i2 : ¬ j + 1 ≤ i := by omega
    have i3 : ¬ j ≤ i := by omega
    have i4 : ¬ j ≤ i - 1 := by omega
    simp [i1, i2, i3, i4]
  · rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left le_rfl, Nat.sub_self, Nat.sub_self, ← mul_assoc,
      ← mul_assoc, c1, D]
    have : (if 1 ≤ i then √(fsth m i) * (if i ≤ i - 1 then diskC m (i - 1) * diskD m i * diskD m (i - 1 - i) else 0)
        else 0) = 0 := by
      split_ifs with h1 h2
      · omega
      · ring
      · rfl
    rw [this, show (m : ℝ) + 1 / 2 + i = i + m + 1 / 2 by ring]
    field_simp; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have c2 := c2 (by omega)
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), show j + k + 1 + 1 - (j + 1) = k + 1 by omega, show j + k + 1 - (j + 1) = k by omega,
      show j + k + 1 - j = k + 1 by omega, show j + k + 1 - 1 - j = k by omega, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, c1, c2, D, D]
    have := d0 j; have := d0 k
    push_cast at l0 ⊢
    field_simp
    ring

section
variable {m : ℕ} {b a r : ℕ → ℕ}

theorem LimitSeq.b_lim (h : LimitSeq m b a r) : Tendsto (fun n => 1 / (b n : ℝ)) atTop (𝓝 0) := by
  have := h.ρ_lim.pow 2
  rw [zero_pow two_ne_zero] at this
  exact squeeze_zero (fun n => by positivity) h.b_inv this

theorem limit_P (hm : 1 ≤ m) (h : LimitSeq m b a r) (i : ℕ) :
    Tendsto (fun n => simP (b n) m (i + 1)) atTop (𝓝 √(fsth m (i + 1))) := by
  have u : Tendsto (fun n => fstu (b n) m (i + 1)) atTop (𝓝 0) := by
    have up := (h.b_lim.const_mul (((i + 1 : ℕ) : ℝ) + m)).pow 2
    rw [mul_zero, zero_pow two_ne_zero] at up
    refine squeeze_zero (fun n => by unfold fstu; positivity) (fun n => ?_) up
    unfold fstu
    have b0 : (0 : ℝ) < b n := by exact_mod_cast (by have := h.hab n; omega : 0 < b n)
    rw [mul_one_div]
    refine pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) b0 ?_) 2
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have := ((u.const_sub 1).mul_const (fsth m (i + 1))).sqrt
  rw [sub_zero, one_mul] at this
  refine this.congr' ?_
  have rb : ∀ᶠ n in atTop, i + 1 ≤ r n := h.r_lim.eventually_ge_atTop _
  filter_upwards [rb] with n hn
  have hab := h.hab n
  have hr := h.hr n
  have hl := SharpSlope.linkAt (by omega : 1 ≤ b n) m i (by omega)
  have R0 : (0 : ℝ) < ((b n : ℝ) + m + 1) / 2 := by positivity
  unfold simP
  rw [Nat.add_sub_cancel, hl, SharpSlope.linkU, eq_div_iff R0.ne', ← Real.sqrt_sq R0.le, ← Real.sqrt_mul' _ (sq_nonneg _)]
  congr 1
  unfold fstu fsth
  push_cast
  have e : ((i : ℝ) + 1 + m) ^ 2 - 1 / 4 = (2 * i + 2 * m + 1) * (2 * i + 2 * m + 3) / 4 := by ring
  rw [e]
  field_simp
  ring

theorem limit_Q (hm : 1 ≤ m) (h : LimitSeq m b a r) (d : ℕ) :
    Tendsto (fun n => linkV (rayZ (a n)) (b n) m (a n) (r n - d)) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have up := ((h.ρ_lim.pow 2).const_mul 3).add ((h.b_lim.pow 2).const_mul (8 * (d : ℝ) ^ 2))
  rw [zero_pow two_ne_zero, mul_zero, mul_zero, add_zero] at up
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ up
  filter_upwards [h.r_lim.eventually_ge_atTop (d + 1)] with n hn
  rw [Real.dist_eq]
  refine (fst_linkV hm (h.hab n) (h.hr n) hn).trans (le_of_eq ?_)
  rw [h.ρ_eq, one_div, one_div, inv_pow]; ring

theorem limit_recP (b' i : ℕ) (hi : i < b') (y : ℤ) :
    (y : ℝ) / (((b' : ℝ) + m + 1) / 2) * orthoOP (nodes b') (rayW b' m) i y =
      simP b' m (i + 1) * orthoOP (nodes b') (rayW b' m) (i + 1) y +
        if 1 ≤ i then simP b' m i * orthoOP (nodes b') (rayW b' m) (i - 1) y else 0 := by
  have := sim_rec (SharpSlope.evenW_rayW b' m) (j := i) (by rw [SharpSlope.card_nodes]; omega) y
  rw [div_mul_eq_mul_div, this, add_div]
  congr 1
  · unfold simP; rw [Nat.add_sub_cancel]; ring
  · split_ifs
    · unfold simP; ring
    · simp

theorem limit_recQ (b' a' i : ℕ) (hi : i < a') (y : ℤ) :
    (y : ℝ) / (((b' : ℝ) + m + 1) / 2) * orthoOP (nodes a') (rayZ a') i y =
      linkV (rayZ a') b' m a' (i + 1) * orthoOP (nodes a') (rayZ a') (i + 1) y +
        if 1 ≤ i then linkV (rayZ a') b' m a' i * orthoOP (nodes a') (rayZ a') (i - 1) y else 0 := by
  have := sim_rec (fst_evenW_rayZ a') (j := i) (by rw [SharpSlope.card_nodes]; omega) y
  rw [div_mul_eq_mul_div, this, add_div]
  congr 1
  · unfold linkV; rw [Nat.add_sub_cancel]; ring
  · split_ifs
    · unfold linkV; ring
    · simp

/-- `P_i Q_{r-i-u} = P_0 ∑_j κ_j Q_{r-u-2j}` with `κ_j → [z^j] ℋ_i`. -/
def LimitExp (m : ℕ) (b a r : ℕ → ℕ) (i u : ℕ) : Prop := ∃ κ : ℕ → ℕ → ℝ,
  (∀ j, Tendsto (fun n => κ n j) atTop (𝓝 (limitH m i j))) ∧ ∀ᶠ n in atTop, ∀ y : ℤ,
    orthoOP (nodes (b n)) (rayW (b n) m) i y * orthoOP (nodes (a n)) (rayZ (a n)) (r n - i - u) y =
      orthoOP (nodes (b n)) (rayW (b n) m) 0 y *
        ∑ j ∈ range (i + 1), κ n j * orthoOP (nodes (a n)) (rayZ (a n)) (r n - u - 2 * j) y

theorem limit_exp_step (hm : 1 ≤ m) (h : LimitSeq m b a r) (i u : ℕ) (h1 : LimitExp m b a r i u)
    (h2 : LimitExp m b a r i (u + 2)) (h3 : 1 ≤ i → LimitExp m b a r (i - 1) (u + 2)) : LimitExp m b a r (i + 1) u := by
  obtain ⟨κ₁, l1, e1⟩ := h1
  obtain ⟨κ₂, l2, e2⟩ := h2
  obtain ⟨κ₃, l3, e3⟩ : ∃ κ₃ : ℕ → ℕ → ℝ, (∀ j, Tendsto (fun n => κ₃ n j) atTop
      (𝓝 (if 1 ≤ i then √(fsth m i) * limitH m (i - 1) j else 0))) ∧ ∀ᶠ n in atTop, ∀ y : ℤ,
      (if 1 ≤ i then simP (b n) m i * orthoOP (nodes (b n)) (rayW (b n) m) (i - 1) y else 0) *
        orthoOP (nodes (a n)) (rayZ (a n)) (r n - i - (u + 1)) y = orthoOP (nodes (b n)) (rayW (b n) m) 0 y *
          ∑ j ∈ range (i + 1), κ₃ n j * orthoOP (nodes (a n)) (rayZ (a n)) (r n - (u + 2) - 2 * j) y := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨fun _ _ => 0, fun j => by simp, Eventually.of_forall fun n y => by simp⟩
    · obtain ⟨κ, l, e⟩ := h3 hi
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [Nat.add_sub_cancel] at l e
      refine ⟨fun n j => if j ≤ k then simP (b n) m (k + 1) * κ n j else 0, fun j => ?_, ?_⟩
      · rw [ite_eq_left (by omega), Nat.add_sub_cancel]
        by_cases hj : j ≤ k
        · simp only [ite_eq_left hj]; exact (limit_P hm h k).mul (l j)
        · simp only [ite_eq_right hj]
          rw [limitH, ite_eq_right hj, mul_zero]; exact tendsto_const_nhds
      · filter_upwards [e, h.r_lim.eventually_ge_atTop (2 * k + u + 5)] with n e hn y
        have e := e y
        rw [ite_eq_left (by omega), Nat.add_sub_cancel, sum_range_succ, ite_eq_right (by omega), zero_mul, add_zero,
          mul_assoc, show r n - (k + 1) - (u + 1) = r n - k - (u + 2) by omega, e, mul_left_comm, mul_sum]
        congr 1
        refine sum_congr rfl fun j hj => ?_
        rw [ite_eq_left (by have := mem_range.1 hj; omega)]; ring
  have pl := limit_P hm h i
  have p0 := Real.sqrt_pos.2 (fsth_pos hm i)
  refine ⟨fun n j => ((if j ≤ i then linkV (rayZ (a n)) (b n) m (a n) (r n - (i + u)) * κ₁ n j else 0) +
    if 1 ≤ j then linkV (rayZ (a n)) (b n) m (a n) (r n - (i + u + 1)) * κ₂ n (j - 1) - κ₃ n (j - 1) else 0) /
      simP (b n) m (i + 1), fun j => ?_, ?_⟩
  · have key : limitH m (i + 1) j = (limitH m i j + if 1 ≤ j then limitH m i (j - 1) -
        (if 1 ≤ i then √(fsth m i) * limitH m (i - 1) (j - 1) else 0) else 0) / √(fsth m (i + 1)) := by
      rw [eq_div_iff p0.ne', ← limitH_rec hm]; ring
    rw [key]
    refine Tendsto.div (Tendsto.add ?_ ?_) pl p0.ne'
    · by_cases hj : j ≤ i
      · simp only [ite_eq_left hj]; simpa using (limit_Q hm h (i + u)).mul (l1 j)
      · simp only [ite_eq_right hj]; rw [limitH, ite_eq_right hj]; exact tendsto_const_nhds
    · by_cases hj : 1 ≤ j
      · simp only [ite_eq_left hj]; simpa using ((limit_Q hm h (i + u + 1)).mul (l2 (j - 1))).sub (l3 (j - 1))
      · simp only [ite_eq_right hj]; exact tendsto_const_nhds
  · filter_upwards [e1, e2, e3, h.r_lim.eventually_ge_atTop (2 * i + u + 5), pl.eventually_ne p0.ne'] with n e1 e2 e3 hn pn y
    have hab := h.hab n
    have hr := h.hr n
    have rP := limit_recP (m := m) (b n) i (by omega) y
    have rQ := limit_recQ (m := m) (b n) (a n) (r n - (i + u + 1)) (by omega) y
    have e1 := e1 y
    have e2 := e2 y
    have e3 := e3 y
    rw [ite_eq_left (by omega : 1 ≤ r n - (i + u + 1)), show r n - (i + u + 1) + 1 = r n - (i + u) by omega] at rQ
    rw [show r n - i - u = r n - (i + u) by omega] at e1
    rw [show r n - i - (u + 2) = r n - (i + u + 1) - 1 by omega] at e2
    rw [show r n - i - (u + 1) = r n - (i + u + 1) by omega] at e3
    rw [show r n - (i + 1) - u = r n - (i + u + 1) by omega]
    have s1 : ∑ j ∈ range (i + 1 + 1), ((if j ≤ i then linkV (rayZ (a n)) (b n) m (a n) (r n - (i + u)) * κ₁ n j else 0) +
        if 1 ≤ j then linkV (rayZ (a n)) (b n) m (a n) (r n - (i + u + 1)) * κ₂ n (j - 1) - κ₃ n (j - 1) else 0) /
          simP (b n) m (i + 1) * orthoOP (nodes (a n)) (rayZ (a n)) (r n - u - 2 * j) y =
        (linkV (rayZ (a n)) (b n) m (a n) (r n - (i + u)) *
            ∑ j ∈ range (i + 1), κ₁ n j * orthoOP (nodes (a n)) (rayZ (a n)) (r n - u - 2 * j) y +
          linkV (rayZ (a n)) (b n) m (a n) (r n - (i + u + 1)) *
            ∑ j ∈ range (i + 1), κ₂ n j * orthoOP (nodes (a n)) (rayZ (a n)) (r n - (u + 2) - 2 * j) y -
          ∑ j ∈ range (i + 1), κ₃ n j * orthoOP (nodes (a n)) (rayZ (a n)) (r n - (u + 2) - 2 * j) y) /
          simP (b n) m (i + 1) := by
      simp only [add_div, add_mul, sum_add_distrib]
      rw [sum_range_succ, ite_eq_right (by omega), zero_div, zero_mul, add_zero]
      rw [sum_range_succ' (fun j => (if 1 ≤ j then _ else _) / _ * _), ite_eq_right (by omega), zero_div, zero_mul, add_zero,
        add_sub_assoc, add_div]
      congr 1
      · rw [mul_sum, sum_div]
        refine sum_congr rfl fun j hj => ?_
        rw [ite_eq_left (by have := mem_range.1 hj; omega)]; ring
      · rw [mul_sum, ← sum_sub_distrib, sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [ite_eq_left (by omega), Nat.add_sub_cancel, show r n - u - 2 * (j + 1) = r n - (u + 2) - 2 * j by omega]; ring
    rw [s1, mul_div_assoc', eq_div_iff pn]
    linear_combination (-(orthoOP (nodes (a n)) (rayZ (a n)) (r n - (i + u + 1)) y)) * rP +
      (orthoOP (nodes (b n)) (rayW (b n) m) i y) * rQ + linkV (rayZ (a n)) (b n) m (a n) (r n - (i + u)) * e1 +
      linkV (rayZ (a n)) (b n) m (a n) (r n - (i + u + 1)) * e2 - e3

theorem limit_exp (hm : 1 ≤ m) (h : LimitSeq m b a r) : ∀ i u, LimitExp m b a r i u := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro u
    cases i with
    | zero =>
      refine ⟨fun _ j => if j = 0 then 1 else 0, fun j => ?_, Eventually.of_forall fun n y => by simp⟩
      have : limitH m 0 j = if j = 0 then 1 else 0 := by
        unfold limitH
        by_cases hj : j = 0
        · subst hj; simp [limit_diskC_fst hm, fstζ, fstd_zero, Disk.diskD_zero]
        · rw [ite_eq_right hj, ite_eq_right (by omega)]
      rw [this]; exact tendsto_const_nhds
    | succ i => exact limit_exp_step hm h i u (ih i (by omega) u) (ih i (by omega) _) fun hi => ih (i - 1) (by omega) _

/-- `K` is the limit of exact finite null vectors. -/
def LimitLift (m : ℕ) (b a r : ℕ → ℕ) (K : ℕ × ℕ → ℝ) : Prop := ∃ (k : ℕ → ℕ × ℕ → ℝ) (F : Finset (ℕ × ℕ)),
  (∀ n, ∀ p ∉ F, k n p = 0) ∧ (∀ p, Tendsto (fun n => k n p) atTop (𝓝 (K p))) ∧ ∀ᶠ n in atTop, ∀ y : ℤ,
    ∑ p ∈ F, k n p * (orthoOP (nodes (b n)) (rayW (b n) m) p.1 y *
      orthoOP (nodes (a n)) (rayZ (a n)) (r n - p.1 - 2 * p.2) y / √(omega m p.1)) = 0

theorem limit_lift_single (hm : 1 ≤ m) (h : LimitSeq m b a r) (p : ℕ × ℕ) :
    LimitLift m b a r fun q => limitN m p q := by
  obtain ⟨i, l⟩ := p
  obtain ⟨κ, lim, e⟩ := limit_exp hm h i (2 * l)
  refine ⟨fun n q => (if q = (i, l) then 1 else 0) - ∑ j ∈ range (i + 1), limitK m i * κ n j * if q = (0, l + j) then 1 else 0,
    insert (i, l) ((range (i + 1)).image fun j => (0, l + j)), fun n q hq => ?_, fun q => ?_, ?_⟩
  · rw [mem_insert, not_or] at hq
    simp only
    rw [ite_eq_right hq.1, sum_eq_zero, sub_zero]
    intro j hj
    rw [ite_eq_right fun hh => hq.2 (mem_image.2 ⟨j, hj, hh.symm⟩), mul_zero]
  · have : limitN m (i, l) q = (if q = (i, l) then 1 else 0) -
        ∑ j ∈ range (i + 1), limitK m i * limitH m i j * if q = (0, l + j) then 1 else 0 := by
      unfold limitN
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
    have t : Tendsto (fun n => (if q = (i, l) then (1 : ℝ) else 0) - ∑ j ∈ range (i + 1), limitK m i * κ n j *
        if q = (0, l + j) then 1 else 0) atTop (𝓝 ((if q = (i, l) then 1 else 0) -
        ∑ j ∈ range (i + 1), limitK m i * limitH m i j * if q = (0, l + j) then 1 else 0)) :=
      (tendsto_const_nhds).sub (tendsto_finsetSum _ fun j _ => ((lim j).const_mul _).mul_const _)
    rw [← this] at t
    exact t
  · filter_upwards [e] with n e y
    have e := e y
    obtain ⟨F, hF⟩ : ∃ F, F = insert (i, l) ((range (i + 1)).image fun j => (0, l + j)) := ⟨_, rfl⟩
    rw [← hF]
    simp only [sub_mul, sum_sub_distrib, sum_mul]
    rw [sum_comm]
    simp only [ite_mul, mul_ite, mul_one, mul_zero, one_mul, zero_mul, sum_ite_eq']
    rw [ite_eq_left (by rw [hF]; exact mem_insert_self _ _)]
    have w := Real.sqrt_pos.2 (Disk.omega_pos hm i)
    have w0 := Real.sqrt_pos.2 (Disk.omega_pos hm 0)
    rw [e, sub_eq_zero, mul_sum, sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (by rw [hF]; exact mem_insert_of_mem (mem_image.2 ⟨j, hj, rfl⟩)), limitK, Nat.sub_zero,
      show r n - 2 * (l + j) = r n - 2 * l - 2 * j by omega]
    field_simp

theorem limit_lift (hm : 1 ≤ m) (h : LimitSeq m b a r) {K : Disk.Hil}
    (hK : K ∈ Submodule.span ℝ (Set.range (limitN m))) : LimitLift m b a r fun q => K q := by
  induction hK using Submodule.span_induction with
  | mem x hx => obtain ⟨p, rfl⟩ := hx; exact limit_lift_single hm h p
  | zero => exact ⟨fun _ _ => 0, ∅, fun _ _ _ => rfl, fun p => by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨k₁, F₁, z1, l1, e1⟩ := hx
    obtain ⟨k₂, F₂, z2, l2, e2⟩ := hy
    refine ⟨fun n p => k₁ n p + k₂ n p, F₁ ∪ F₂, fun n p hp => ?_, fun p => ?_, ?_⟩
    · rw [mem_union, not_or] at hp
      simp only; rw [z1 n p hp.1, z2 n p hp.2, add_zero]
    · exact (l1 p).add (l2 p)
    · filter_upwards [e1, e2] with n e1 e2 y
      simp only [add_mul, sum_add_distrib]
      rw [← sum_subset subset_union_left fun p _ hp => by rw [z1 n p hp, zero_mul],
        ← sum_subset subset_union_right fun p _ hp => by rw [z2 n p hp, zero_mul], e1 y, e2 y, add_zero]
  | smul c x _ hx =>
    obtain ⟨k, F, z, l, e⟩ := hx
    refine ⟨fun n p => c * k n p, F, fun n p hp => by simp only; rw [z n p hp, mul_zero], fun p => ?_, ?_⟩
    · exact (l p).const_mul c
    · filter_upwards [e] with n e y
      simp only [mul_assoc, ← mul_sum]; rw [e y, mul_zero]

end

end LowerDegrees
