/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 2: the hypotheses (5)-(8) for the binomial
weight.
-/
import LowerDegrees.FirstTransfer
import LowerDegrees.SimZero

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope

/-- The recurrence of the binomial weight, `u_j = j (2A + 1 - j)/4`, in doubled labels. -/
theorem first_link {a j : ℕ} (hj : j < a + 1) :
    normOP (nodes a) (rayZ a) (j + 1) / normOP (nodes a) (rayZ a) j = ((j : ℚ) + 1) * (a - j) := by
  have hab : a + 2 ≤ a + 2 := le_rfl
  have hq := quadStep_rest (b := a + 2) (a := a) (m := 1) (by omega) (by omega) one_pos
  have hl := hq.link j
  have hg := gSeq_succ (k := 1) hab 0 hj
  have r0 := rat_nu (k := 1) (m := 1) hab le_rfl (by omega : j ≤ a + 1)
  have r1 := rat_nu (k := 1) (m := 1) hab le_rfl (by omega : j + 1 ≤ a + 1)
  have e : normOP (nodes a) (restWeight (a + 2) 1 a 1) = normOP (nodes a) (rayZ a) := by
    congr 1; funext y; exact restWeight_self y
  simp only [zero_add] at hl hq
  rw [e] at hl
  rw [hl]
  have r0' : rat (nodes a) (restWeight (a + 2) 1 a 1) (((a + 2 : ℕ) : ℚ) + 2 * ((0 : ℕ) + 1)) j =
      (a + 2 : ℕ) + 2 * (1 : ℕ) - j + gSeq a (a + 2) 1 1 j := by rw [← r0]; norm_num
  have r1' : rat (nodes a) (restWeight (a + 2) 1 a 1) (((a + 2 : ℕ) : ℚ) + 2 * ((0 : ℕ) + 1)) (j + 1) =
      (a + 2 : ℕ) + 2 * (1 : ℕ) - (j + 1 : ℕ) + gSeq a (a + 2) 1 1 (j + 1) := by rw [← r1]; norm_num
  have p0 : 0 < ((a + 2 : ℕ) : ℚ) + 2 * (1 : ℕ) - j + gSeq a (a + 2) 1 1 j := by
    rw [← r0]; exact div_pos (nu_pos hab _ _ _) (nu_pos hab _ _ _)
  rw [r0', r1']
  simp only [hSeq, add_zero, sub_zero] at hg
  rw [hg]
  push_cast at p0 ⊢
  obtain ⟨g, hg'⟩ : ∃ g, g = gSeq a (a + 2) 1 1 j := ⟨_, rfl⟩
  rw [← hg'] at p0 ⊢
  rw [show (a : ℚ) + 2 + 2 * 1 + 1 + g - (j + 1) = a + 2 + 2 * 1 - j + g by ring]
  obtain ⟨D, hD⟩ : ∃ D, D = (a : ℚ) + 2 + 2 * 1 - j + g := ⟨_, rfl⟩
  rw [← hD] at p0 ⊢
  have p1 := p0.ne'
  obtain rfl : g = D - a - 4 + j := by rw [hD]; ring
  field_simp
  ring

section
variable {b m a r : ℕ}

theorem firstScale_pos (hab : a + 2 ≤ b) (r : ℕ) : 0 < layerScale b m a r := by
  rw [firstScale_eq]
  exact div_pos (by exact_mod_cast (by omega : 0 < b)) (firstDen_pos hab r)

theorem firstScale_one (hab : a + 2 ≤ b) (hr : r ≤ a) : 1 ≤ (2 * m + 2) * layerScale b m a r := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  rw [firstScale_eq, ← mul_div_assoc, le_div_iff₀ (firstDen_pos hab r), one_mul]
  exact firstDen_le hab hr

theorem firstScale_sq (hab : a + 2 ≤ b) (r : ℕ) : layerScale b m a r ^ 2 ≤ b := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have d := firstDen_pos (m := m) hab r
  rw [firstScale_eq, div_pow, div_le_iff₀ (by positivity), sq]
  exact mul_le_mul_of_nonneg_left (firstDen_sq hab r) b0.le

theorem firstScale_succ (hab : a + 2 ≤ b) (r : ℕ) : layerScale b m a r ≤ 2 * ((r : ℝ) + 1) := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have N0 := firstScale_pos (m := m) hab r
  rcases le_or_gt (b : ℝ) (4 * (r + 1)) with h | h
  · have := firstScale_sq (m := m) hab r
    nlinarith
  · have d := firstDen_pos (m := m) hab r
    rw [firstScale_eq, div_le_iff₀ d]
    have e : (b : ℝ) + 2 * m - (a + 1) ≤ √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have t : (a : ℝ) + 1 - 2 * r ≤ |2 * (r : ℝ) - (a + 1)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have : (b : ℝ) - 2 * r ≤ firstDen b m a r := by unfold firstDen; linarith
    nlinarith

theorem firstScale_lipschitz (hab : a + 2 ≤ b) (r r' : ℕ) :
    |layerScale b m a r - layerScale b m a r'| ≤ 2 * |(r : ℝ) - r'| := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have d := firstDen_pos (m := m) hab r
  have d' := firstDen_pos (m := m) hab r'
  have s := firstDen_sq (m := m) hab r
  have s' := firstDen_sq (m := m) hab r'
  have dd : (b : ℝ) ≤ firstDen b m a r * firstDen b m a r' := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq]; exact mul_le_mul s s' b0.le (by positivity)
  have diff : |firstDen b m a r' - firstDen b m a r| ≤ 2 * |(r : ℝ) - r'| := by
    unfold firstDen
    rw [add_sub_add_left_eq_sub]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
    rw [show 2 * (r' : ℝ) - (a + 1) - (2 * r - (a + 1)) = 2 * (r' - r) by ring, abs_mul,
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_sub_comm]
  rw [firstScale_eq, firstScale_eq, show (b : ℝ) / firstDen b m a r - b / firstDen b m a r' =
    b * (firstDen b m a r' - firstDen b m a r) / (firstDen b m a r * firstDen b m a r') by
      field_simp, abs_div, abs_of_pos (mul_pos d d'), abs_mul, abs_of_pos b0, div_le_iff₀ (mul_pos d d')]
  calc _ ≤ firstDen b m a r * firstDen b m a r' * (2 * |(r : ℝ) - r'|) :=
        mul_le_mul dd diff (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem firstScale_links (hm : 1 ≤ m) (hab : a + 2 ≤ b) {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ a)
    (hs : |(j : ℝ) - r| ≤ 1 * layerScale b m a r) :
    |1 - linkV (rayZ a) b m a j| ≤ 10 / layerScale b m a r ^ 2 := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b0 : (0 : ℝ) < b := by linarith
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have ja : (j : ℝ) ≤ a := by exact_mod_cast hj
  have d := firstDen_pos (m := m) hab r
  have dsq := firstDen_sq (m := m) hab r
  have l : normOP (nodes a) (rayZ a) j / normOP (nodes a) (rayZ a) (j - 1) = (j : ℚ) * (a + 1 - j) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Nat.add_sub_cancel, first_link (by omega)]; push_cast; ring
  obtain ⟨q, hq⟩ : ∃ q, q = linkV (rayZ a) b m a j := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; unfold linkV; positivity
  have qq : q ^ 2 = 4 * (j * (a + 1 - j)) / ((b : ℝ) + m + 1) ^ 2 := by
    rw [hq]; unfold linkV
    rw [l, div_pow, Real.sq_sqrt (by push_cast; exact mul_nonneg (by linarith) (by linarith))]
    push_cast; field_simp; ring
  rw [← hq]
  have R0 : 0 < ((b : ℝ) + m + 1) ^ 2 := by positivity
  have t : |2 * (j : ℝ) - (a + 1)| ≤ 3 * firstDen b m a r := by
    have : layerScale b m a r ≤ firstDen b m a r := by
      rw [firstScale_eq, div_le_iff₀ d]; nlinarith
    have t1 : |2 * (r : ℝ) - (a + 1)| ≤ firstDen b m a r := le_add_of_nonneg_left (Real.sqrt_nonneg _)
    rw [show 2 * (j : ℝ) - (a + 1) = (2 * r - (a + 1)) + 2 * (j - r) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  have t2 : (2 * (j : ℝ) - (a + 1)) ^ 2 ≤ 9 * firstDen b m a r ^ 2 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) t 2).trans (le_of_eq (by ring))
  have t3 : ((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2 ≤ firstDen b m a r ^ 2 := by
    rw [← (first_eta (m := m) hab).2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)) 2
  have q1 : 1 - q ^ 2 ≤ 10 / layerScale b m a r ^ 2 := by
    rw [qq, firstScale_eq, div_pow, div_div_eq_mul_div, one_sub_div R0.ne', div_le_div_iff₀ R0 (by positivity)]
    have u1 : ((b : ℝ) + m + 1) ^ 2 - 4 * (j * (a + 1 - j)) ≤ 10 * firstDen b m a r ^ 2 := by nlinarith
    refine mul_le_mul u1 (pow_le_pow_left₀ b0.le (by linarith) 2) (by positivity) (by positivity)
  have q2 : q ^ 2 ≤ 1 := by
    rw [qq, div_le_one R0]; nlinarith [sq_nonneg (2 * (j : ℝ) - (a + 1))]
  have q3 : q ≤ 1 := by nlinarith
  rw [abs_of_nonneg (by linarith)]
  nlinarith

end

theorem profile_binomial' {m : ℕ} (hm : 1 ≤ m) : ∃ K c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ a b : ℕ, 1 ≤ a → a < b →
    (b - a) % 2 = 0 → Profile (rayZ a) b m a (layerScale b m a) K c ε := by
  obtain ⟨M, ε, hM, hε, -, H⟩ := first_transfer m m le_rfl
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨C, hC, hasy⟩ := firstO_asymp m'
  set m := m' + 1 with hmdef
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * m + 12 + M * (1 + 1 / ε) + M + C := ⟨_, rfl⟩
  have me : 0 ≤ M * (1 + 1 / ε) := by positivity
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K, 1, 1, one_pos, one_pos, fun a b ha hab' hpar => ?_⟩
  have hab : a + 2 ≤ b := by omega
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hrho : ∀ r, firstDen b m a r / b = 1 / layerScale b m a r := fun r => by
    rw [firstScale_eq, one_div_div]
  have hp : ∀ i : ℕ, ((i : ℝ) + 1) ^ (-(3 / 2) : ℝ) = firstP i * (1 / ((i : ℝ) + 1)) := fun i => by
    have := sim_rpow_half (n := i + 1) (by omega); push_cast at this; exact this
  constructor
  · intro r hr
    have := firstScale_one (m := m) hab hr
    have N0 := firstScale_pos (m := m) hab r
    refine this.trans (mul_le_mul_of_nonneg_right ?_ N0.le)
    rw [hK]; linarith
  · intro r _
    refine (firstScale_sq hab r).trans (le_mul_of_one_le_left b0.le ?_)
    rw [hK]; linarith
  · intro r hr
    refine (firstScale_succ hab r).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [hK]; linarith
  · intro r _ r' _
    refine (firstScale_lipschitz hab r r').trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [hK]; linarith
  · intro r _ j h1 hj hs
    refine (firstScale_links hm hab h1 hj hs).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    rw [hK]; linarith
  · intro r hr i hi _
    have N0 := firstScale_pos (m := m) hab r
    have h1 := (H a b r hab hr).2 i hi
    have h2 := hasy i
    rw [transferV_rayZ', hp]
    rw [hrho] at h1
    have pp := firstP_pos i
    have n0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have e1 : M * firstP i * (1 / layerScale b m a r) =
        M * (firstP i * (1 / ((i : ℝ) + 1)) * (((i : ℝ) + 1) / layerScale b m a r)) := by field_simp
    have tri := abs_sub_le (transfer b m a r m i) (firstO m i)
      ((m : ℝ) / √2 * (firstP i * (1 / ((i : ℝ) + 1))))
    refine tri.trans ((add_le_add h1 h2).trans ?_)
    rw [e1]
    have q1 : 0 ≤ firstP i * (1 / ((i : ℝ) + 1)) * (((i : ℝ) + 1) / layerScale b m a r) := by positivity
    have q2 : 0 ≤ firstP i * (1 / ((i : ℝ) + 1)) * (1 / ((i : ℝ) + 1)) := by positivity
    have w1 := mul_le_mul_of_nonneg_right (by rw [hK]; linarith : M ≤ K) q1
    have w2 := mul_le_mul_of_nonneg_right (by rw [hK]; linarith : C ≤ K) q2
    have e2 : C * (1 / √((i : ℝ) + 1) * (1 / ((i : ℝ) + 1)) * (1 / ((i : ℝ) + 1))) =
      C * (firstP i * (1 / ((i : ℝ) + 1)) * (1 / ((i : ℝ) + 1))) := rfl
    rw [e2]
    linarith
  · intro r hr i hi
    have N0 := firstScale_pos (m := m) hab r
    have h1 := (H a b r hab hr).1 i hi
    rw [transferV_rayZ', hp]
    rw [hrho] at h1
    have pp := firstP_pos i
    refine h1.trans ?_
    obtain ⟨x, hx⟩ : ∃ x, x = ((i : ℝ) + 1) / layerScale b m a r := ⟨_, rfl⟩
    have x0 : 0 < x := by rw [hx]; positivity
    have ex : -(ε * (1 / layerScale b m a r) * ((i : ℝ) + 1)) = -(ε * x) := by rw [hx]; ring
    rw [ex, ← hx, Real.rpow_neg_one]
    have key : Real.exp (-(ε * x)) ≤ (1 + 1 / ε) * (1 + x)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      have g := Real.add_one_le_exp (ε * x)
      have g1 : 1 ≤ Real.exp (ε * x) := Real.one_le_exp (by positivity)
      have g2 : x ≤ 1 / ε * Real.exp (ε * x) := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε]; linarith
      linarith
    have q : 0 ≤ firstP i * (1 / ((i : ℝ) + 1)) := by positivity
    calc _ ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) * ((1 + 1 / ε) * (1 + x)⁻¹) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = M * (1 + 1 / ε) * (firstP i * (1 / ((i : ℝ) + 1))) * (1 + x)⁻¹ := by ring
      _ ≤ _ := by
          gcongr
          rw [hK]; linarith
  · intro r hr y hy
    have := represents_aux (m := m) (by omega : 1 ≤ b) hab' (by omega) hr y hy
    simp only [transferV_rayZ']
    exact this

end LowerDegrees
