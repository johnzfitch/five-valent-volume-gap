/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 2: the hypotheses of `FirstStep` for the
binomial weight, and the induction on the steps.
-/
import LowerDegrees.Profile
import LowerDegrees.FirstVertical
import LowerDegrees.FirstNear

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope

theorem transferV_rayZ' (b m a r k i : ℕ) : transferV (rayZ a) b m a r k i = transfer b m a r k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have e : transferV (rayZ a) b m a r k = transfer b m a r k := funext ih
    simp only [transferV, transfer, e]
    rfl

/-- The denominator `2 (η_C + |r - a|)` of the scale. -/
noncomputable def firstDen (b m a r : ℕ) : ℝ :=
  √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) + |2 * (r : ℝ) - (a + 1)|

theorem firstScale_eq (b m a r : ℕ) : layerScale b m a r = b / firstDen b m a r := by
  unfold layerScale firstDen
  have e1 : √(((b : ℝ) / 2 + m) ^ 2 - (((a : ℝ) + 1) / 2) ^ 2) =
      √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) / 2 := by
    rw [show ((b : ℝ) / 2 + m) ^ 2 - (((a : ℝ) + 1) / 2) ^ 2 =
      (((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) / 2 ^ 2 by ring, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq (by norm_num)]
  have e2 : |(r : ℝ) - (a + 1) / 2| = |2 * (r : ℝ) - (a + 1)| / 2 := by
    rw [show (r : ℝ) - (a + 1) / 2 = (2 * r - (a + 1)) / 2 by ring, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  rw [e1, e2, ← add_div, div_div_div_cancel_right₀ two_ne_zero]

section
variable {b m a r : ℕ}

theorem first_eta (hab : a + 2 ≤ b) : (b : ℝ) ≤ √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) ^ 2 ∧
    √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) ^ 2 = ((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2 := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h : (b : ℝ) ≤ ((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2 := by
    nlinarith [mul_nonneg hm (by linarith : (0 : ℝ) ≤ b)]
  rw [Real.sq_sqrt (by linarith)]
  exact ⟨h, rfl⟩

theorem firstDen_pos (hab : a + 2 ≤ b) (r : ℕ) : 0 < firstDen b m a r := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have := (first_eta (m := m) hab).1
  have s : 0 < √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) := by
    by_contra h
    have z : √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) = 0 := le_antisymm (not_lt.1 h) (Real.sqrt_nonneg _)
    rw [z] at this; linarith
  unfold firstDen; positivity

theorem firstDen_sq (hab : a + 2 ≤ b) (r : ℕ) : (b : ℝ) ≤ firstDen b m a r ^ 2 := by
  refine (first_eta (m := m) hab).1.trans ?_
  unfold firstDen
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) 2

theorem firstDen_le (hab : a + 2 ≤ b) (hr : r ≤ a) : firstDen b m a r ≤ (2 * m + 2) * b := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr' : (r : ℝ) ≤ a := by exact_mod_cast hr
  have s : √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) ≤ b + 2 * m :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have t : |2 * (r : ℝ) - (a + 1)| ≤ b := abs_le.2 ⟨by linarith, by linarith⟩
  unfold firstDen
  nlinarith [mul_nonneg hm (by linarith : (0 : ℝ) ≤ b - 1)]

/-- The constant `δ` of the decay. -/
noncomputable def firstδ (m : ℕ) : ℝ := 1 / (2 * (26 * m + 15) * (2 * m + 1))

set_option maxHeartbeats 800000 in
theorem firstStep_binomial (hab : a + 2 ≤ b) (hr : r ≤ a) {k : ℕ} (hk : k < m) :
    FirstStep k r (firstDen b m a r / b) 1 (firstδ m) (stepA b (k + 1))
      (fun i => stepB b m a (k + 1) (r + 1 - i)) := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkm : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hb1 : 1 ≤ b := by omega
  have hb : (0 : ℝ) < b := by linarith
  have Δ0 := firstDen_pos (m := m) hab r
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = firstDen b m a r / b := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρb : 1 / (b : ℝ) ≤ ρ ^ 2 := by
    rw [hρ, div_pow, div_le_div_iff₀ hb (by positivity)]
    nlinarith [firstDen_sq (m := m) hab r]
  obtain ⟨η, hη⟩ : ∃ η, η = √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) := ⟨_, rfl⟩
  have η0 : 0 ≤ η := hη ▸ Real.sqrt_nonneg _
  have ηsq : η ^ 2 = ((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2 := by rw [hη]; exact (first_eta hab).2
  have hΔ : firstDen b m a r = η + |2 * (r : ℝ) - (a + 1)| := by rw [hη]; rfl
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = b + 2 * (k + 1) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have Sb : (b : ℝ) + 2 ≤ S := by rw [hS]; linarith
  have Sb' : S ≤ (2 * m + 1) * b := by rw [hS]; nlinarith
  -- the horizontal argument
  have Aeq : ∀ i ≤ r + 1, stepA b (k + 1) i =
      ((i : ℝ) + (2 * k + 1)) * (S + i) / (S * (2 * i + (2 * k + 1))) ∧
      1 - stepA b (k + 1) i = i * (b + 1 - i) / (S * (2 * i + (2 * k + 1))) := by
    intro i hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [stepA_closed hb1 k (by omega), ← hS]
    constructor
    · rw [show (2 : ℝ) * k + 2 * i + 1 = 2 * i + (2 * k + 1) by ring]
      field_simp
      rw [hS]; ring
    · rw [show (2 : ℝ) * k + 2 * i + 1 = 2 * i + (2 * k + 1) by ring]; ring
  have A1 := fun i => (stepA_bounds hb1 k i).2
  have Adiff : ∀ i ≤ r + 1, stepA b (k + 1) i - ((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1)) =
      i * ((i + (2 * k + 1)) / (2 * i + (2 * k + 1))) / S := by
    intro i hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [(Aeq i hi).1]; field_simp; ring
  -- the vertical argument
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ j, P j =
      2 * (rat (nodes a) (restWeight b m a (k + 1)) (b + 2 * (k + 1 : ℕ)) j : ℝ) - (b + 2 * (k + 1 : ℕ)) :=
    ⟨_, fun _ => rfl⟩
  have Beq : ∀ j, stepB b m a (k + 1) j = (1 + P j / S) / 2 := by
    intro j
    have e : (b : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) = S := by rw [hS]; push_cast; ring
    rw [stepB_eq, hP, e]; field_simp; ring
  have V := fun j (hj : j ≤ a + 1) => first_vertical (m := m) (k := k + 1) hab (by omega) hj
  have V2 := fun j (hj : j ≤ a + 1) => ((vertical_rat (m := m) (k := k + 1) hab (by omega)).1 j hj).1
  have Plow : ∀ j ≤ a + 1, 0 ≤ P j ∧ η ≤ (2 * m + 1) * P j := by
    intro j hj
    have v := V2 j hj
    rw [← hP] at v
    have p0 : 0 ≤ P j := (Real.sqrt_nonneg _).trans v
    refine ⟨p0, ?_⟩
    have e : (b : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) = S := by rw [hS]; push_cast; ring
    rw [e] at v
    have v2 : S ^ 2 - ((a : ℝ) + 1) ^ 2 ≤ P j ^ 2 := by
      by_contra hcon
      exact absurd (Real.lt_sqrt_of_sq_lt (not_le.1 hcon)) (not_lt.2 v)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [ηsq, mul_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left v2 (sq_nonneg _))
    have g1 : (b : ℝ) + 2 * m - (a + 1) ≤ (2 * m + 1) * (S - (a + 1)) := by nlinarith
    have g2 : (b : ℝ) + 2 * m + (a + 1) ≤ (2 * m + 1) * (S + (a + 1)) := by nlinarith
    have := mul_le_mul g1 g2 (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith
  have hj : ∀ i ≤ r + 1, r + 1 - i ≤ a + 1 := fun i _ => by omega
  have cj : ∀ i ≤ r + 1, ((r + 1 - i : ℕ) : ℝ) = r + 1 - i := fun i hi => by
    rw [Nat.cast_sub hi]; push_cast; ring
  rw [← hρ]
  constructor
  · intro i hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    refine ⟨?_, A1 i⟩
    have := (firstA_half k i).1
    have q : 0 ≤ i * (((i : ℝ) + (2 * k + 1)) / (2 * i + (2 * k + 1))) / S := by positivity
    linarith [Adiff i hi]
  · intro i hi
    refine ⟨?_, (stepB_bounds hb1 (by omega) hk _).2⟩
    have := div_nonneg (Plow _ (hj i hi)).1 S0.le
    rw [Beq]; linarith
  · intro i hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have q := (firstA_half k i)
    rw [Adiff i hi, abs_of_nonneg (by positivity), one_mul]
    calc _ ≤ (i : ℝ) * 1 / b := by gcongr; exacts [q.2, by linarith]
      _ = i * (1 / b) := by ring
      _ ≤ (i + 1) * ρ ^ 2 := mul_le_mul (by linarith) hρb (by positivity) (by positivity)
  · intro i hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have v := (V _ (hj i hi)).1
    rw [← hP, ← hη, cj i hi] at v
    have t : |2 * ((r : ℝ) + 1 - i) - (a + 1)| ≤ |2 * (r : ℝ) - (a + 1)| + 2 * (i + 1) := by
      rw [show 2 * ((r : ℝ) + 1 - i) - (a + 1) = (2 * r - (a + 1)) + (2 - 2 * i) by ring]
      refine (abs_add_le _ _).trans (add_le_add_right (abs_le.2 ⟨by linarith, by linarith⟩) _)
    have p := (Plow _ (hj i hi)).1
    have w : P (r + 1 - i) / S ≤ 2 * ρ + 2 * (i + 1) * ρ ^ 2 := by
      calc _ ≤ (2 * firstDen b m a r + 2 * (i + 1)) / b := by
            refine div_le_div₀ (by positivity) ?_ hb (by linarith)
            rw [hΔ]; linarith [abs_nonneg (2 * (r : ℝ) - (a + 1))]
        _ = 2 * ρ + 2 * (i + 1) * (1 / b) := by rw [hρ]; ring
        _ ≤ _ := by gcongr
    rw [Beq]; linarith
  · intro i h1 hi
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have hib : (i : ℝ) ≤ b := by exact_mod_cast (by omega : i ≤ b)
    have v := (V _ (hj i hi)).2
    rw [← hP, ← hη, cj i hi] at v
    obtain ⟨p0, p1⟩ := Plow _ (hj i hi)
    have b1 := (stepB_bounds hb1 (by omega : a ≤ b) hk (r + 1 - i)).2
    rw [Beq] at b1 ⊢
    obtain ⟨p, hp⟩ : ∃ p, p = P (r + 1 - i) := ⟨_, rfl⟩
    rw [← hp] at v p0 p1 b1 ⊢
    have t : |2 * (r : ℝ) - (a + 1)| ≤ |2 * ((r : ℝ) + 1 - i) - (a + 1)| + 2 * i := by
      rw [show 2 * (r : ℝ) - (a + 1) = (2 * ((r : ℝ) + 1 - i) - (a + 1)) + (2 * i - 2) by ring]
      refine (abs_add_le _ _).trans (add_le_add_right (abs_le.2 ⟨by linarith, by linarith⟩) _)
    have Δle : firstDen b m a r ≤ (26 * m + 15) * (p + i) := by
      rw [hΔ]; nlinarith
    have z0 : 0 ≤ p / S := by positivity
    have rate : 2 * (firstδ m * ρ) ≤ i / S + p / S := by
      have : firstDen b m a r * S ≤ (26 * m + 15) * (p + i) * ((2 * m + 1) * b) :=
        mul_le_mul Δle Sb' S0.le (by positivity)
      unfold firstδ
      rw [hρ, ← add_div, show 2 * (1 / (2 * (26 * (m : ℝ) + 15) * (2 * m + 1)) * (firstDen b m a r / b)) =
        firstDen b m a r / ((26 * m + 15) * (2 * m + 1) * b) by field_simp, div_le_div_iff₀ (by positivity) S0]
      linarith
    have ex : (1 - i / S) * (1 - p / S) ≤ Real.exp (-(2 * (firstδ m * ρ))) := by
      have e1 := Real.add_one_le_exp (-((i : ℝ) / S))
      have e2 := Real.add_one_le_exp (-(p / S))
      calc _ ≤ Real.exp (-((i : ℝ) / S)) * Real.exp (-(p / S)) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-(i / S + p / S)) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    rw [(Aeq i hi).2, (Aeq i hi).1]
    have iS : (i : ℝ) / S ≤ 1 := by rw [div_le_one S0]; linarith
    have s1 : (b : ℝ) + 1 - i ≤ (1 - i / S) * (S + i) := by
      have : (1 - (i : ℝ) / S) * (S + i) = S - i * (i / S) := by field_simp; ring
      rw [this]; nlinarith
    calc _ = i / (S * (2 * i + (2 * k + 1))) * ((b + 1 - i) * (1 - p / S)) * (1 / 2) := by ring
      _ ≤ i / (S * (2 * i + (2 * k + 1))) * ((1 - i / S) * (S + i) * (1 - p / S)) * (1 / 2) := by
          gcongr; linarith
      _ = i / (S * (2 * i + (2 * k + 1))) * (S + i) * ((1 - i / S) * (1 - p / S)) * (1 / 2) := by ring
      _ ≤ i / (S * (2 * i + (2 * k + 1))) * (S + i) * Real.exp (-(2 * (firstδ m * ρ))) * (1 / 2) := by
          gcongr
      _ ≤ i / (S * (2 * i + (2 * k + 1))) * (S + i) * Real.exp (-(2 * (firstδ m * ρ))) * ((1 + p / S) / 2) := by
          gcongr; linarith
      _ = _ := by field_simp
  · simp only [Nat.sub_self]; exact stepB_zero hb1 k

end

/-- The transfer for the binomial weight: decay, and comparison with the frozen model. -/
theorem first_transfer (m : ℕ) : ∀ k ≤ m, ∃ M ε : ℝ, 0 ≤ M ∧ 0 < ε ∧ ε ≤ firstδ m ∧
    ∀ a b r : ℕ, a + 2 ≤ b → r ≤ a →
      (∀ i ≤ r, |transfer b m a r k i| ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) *
        Real.exp (-(ε * (firstDen b m a r / b) * (i + 1)))) ∧
      ∀ i ≤ r, |transfer b m a r k i - firstO k i| ≤ M * firstP i * (firstDen b m a r / b) := by
  have δ0 : 0 < firstδ m := by unfold firstδ; positivity
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Real.exp (firstδ m * (2 * m + 2)), firstδ m, (Real.exp_pos _).le, δ0, le_rfl,
      fun a b r hab hr => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · have pp := firstP_pos i
      simp only [transfer]
      split_ifs with h
      · subst h
        have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
        have e1 : firstP 0 = 1 := by simp [firstP]
        rw [e1, abs_one, Nat.cast_zero, zero_add, div_one, mul_one, mul_one, mul_one, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have : firstDen b m a r / b ≤ 2 * m + 2 := by rw [div_le_iff₀ b0]; exact firstDen_le hab hr
        nlinarith [mul_le_mul_of_nonneg_left this δ0.le]
      · rw [abs_zero]; positivity
    · have pp := firstP_pos i
      have := firstDen_pos (m := m) hab r
      simp only [transfer, firstO, sub_self, abs_zero]
      positivity
  | succ k ih =>
    intro hk
    obtain ⟨M, ε, hM, hε, hεδ, H⟩ := ih (by omega)
    obtain ⟨M', hM', H'⟩ := first_step k (C := 1) (δ := firstδ m) zero_le_one hM hε hεδ
    refine ⟨M', ε / 2, hM', by positivity, by linarith, fun a b r hab hr => ?_⟩
    have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have Δ0 := firstDen_pos (m := m) hab r
    obtain ⟨h1, h2⟩ := H a b r hab hr
    obtain ⟨g1, g2⟩ := H' r _ _ _ (transfer b m a r k) (div_pos Δ0 b0)
      (firstStep_binomial hab hr (by omega : k < m)) h1 h2
      (fun h i hi => by subst h; simp only [transfer]; exact ite_eq_right (by omega))
    have e : ∀ i ≤ r, transfer b m a r (k + 1) i = fstOut (stepA b (k + 1))
        (fun i => stepB b m a (k + 1) (r + 1 - i)) r (transfer b m a r k) i :=
      fun i hi => transfer_succ b m a r k hi
    exact ⟨fun i hi => by rw [e i hi]; exact g1 i hi, fun i hi => by rw [e i hi]; exact g2 i hi⟩

end LowerDegrees
