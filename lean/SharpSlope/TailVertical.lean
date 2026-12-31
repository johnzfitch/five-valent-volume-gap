/-
The profile (8.3) for the vertical ratios of the transfer, with explicit constants.
-/
import SharpSlope.TailProfile
import SharpSlope.ExtEnergy

namespace SharpSlope

open Finset ThreeSpin

/-- The comparison of the two square roots `η_C`, `η_s`. -/
theorem eta_le {α S C m : ℝ} (hm : 0 ≤ m) (hα : 1 ≤ α) (hS : α + 3 ≤ S) (hSC : S ≤ C)
    (hC : C ≤ S + 2 * m) : √(C ^ 2 - α ^ 2) ≤ (2 * m + 2) * √(S ^ 2 - α ^ 2) ∧
      2 ≤ √(S ^ 2 - α ^ 2) := by
  have h1 : 3 * S ≤ S ^ 2 - α ^ 2 := by
    have := mul_nonneg (by linarith : 0 ≤ S - α - 3) (by linarith : 0 ≤ S + α)
    linarith
  constructor
  · rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * m + 2), ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have h2 : C ^ 2 ≤ (S + 2 * m) ^ 2 := pow_le_pow_left₀ (by linarith) hC 2
    have h3 : (4 * m ^ 2 + 8 * m) * (3 * S) ≤ (4 * m ^ 2 + 8 * m) * (S ^ 2 - α ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 0 ≤ m * (S - 1) := mul_nonneg hm (by linarith)
    have h5 : 0 ≤ m ^ 2 * (S - 1) := mul_nonneg (sq_nonneg _) (by linarith)
    have h6 : 0 ≤ m ^ 2 := sq_nonneg _
    nlinarith
  · exact Real.le_sqrt_of_sq_le (by linarith)

theorem le_sqrt_add {x y : ℝ} (hx : 0 ≤ x) : √x ≤ √(x + y ^ 2) ∧ |y| ≤ √(x + y ^ 2) := by
  constructor
  · exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

/-- The scalar form of (8.3). -/
theorem profile_scalar {α S C m : ℝ} {n : ℕ} (hn : (n : ℝ) = α) (hm : 0 ≤ m) (hα : 1 ≤ α)
    (hS : α + 3 ≤ S) (hSC : S ≤ C) (hC : C ≤ S + 2 * m) {G H : ℕ → ℝ} (hGz : G 0 = 0)
    (hG : ∀ j < n, G (j + 1) = fmap α (C + 1) (G j) ((j + 1 : ℕ) - H (j + 1)))
    (hX : ∀ j ≤ n, 0 ≤ (j : ℝ) - H j ∧ (j : ℝ) - H j ≤ α)
    (hH : ∀ j ≤ n, 0 ≤ H j ∧ H j ≤ barV α S - barV α C)
    (hlow : ∀ j ≤ n, √(S ^ 2 - α ^ 2) ≤ S - 2 * j + 2 * G j) {j : ℕ} (hj : j ≤ n) :
    profD C α j ≤ (16 * m + 14) * (S - 2 * j + 2 * G j) ∧
      S - 2 * j + 2 * G j ≤ 4 * profD C α j := by
  obtain ⟨e1, e2⟩ := eta_le hm hα hS hSC hC
  set ηC := √(C ^ 2 - α ^ 2) with hηC
  set ηS := √(S ^ 2 - α ^ 2) with hηS
  have hηCS : ηS ≤ ηC := Real.sqrt_le_sqrt (by nlinarith)
  have hL0 : ∀ j ≤ n, H j ≤ ⌈ηC / 2⌉₊ := fun j hj => by
    refine ((hH j hj).2.trans ?_).trans (Nat.le_ceil _)
    unfold barV; rw [← hηC, ← hηS]; linarith
  have hL1 : (⌈ηC / 2⌉₊ : ℝ) ≤ ηC := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ ηC / 2)
    linarith
  generalize ⌈ηC / 2⌉₊ = L at hL0 hL1
  obtain ⟨f0, f1, f2⟩ := feedback_bounds hn (by linarith) hGz hG hX (fun j hj => (hH j hj).1) hL0
  have hL2 : (L : ℝ) ≤ (2 * m + 2) * ηS := hL1.trans e1
  have hp := hlow j hj
  have b := binG_bounds hn hα (by linarith : α + 3 ≤ C)
  have hmη : 2 * m * 2 ≤ 2 * m * ηS := mul_le_mul_of_nonneg_left e2 (by linarith)
  have hmp : (14 * m + 12) * ηS ≤ (14 * m + 12) * (S - 2 * j + 2 * G j) :=
    mul_le_mul_of_nonneg_left hp (by linarith)
  have hm0 : 0 ≤ m * ηS := mul_nonneg hm (by linarith)
  have hm1 : 0 ≤ m * (S - 2 * j + 2 * G j) := mul_nonneg hm (by linarith)
  constructor
  · rcases Nat.lt_or_ge j L with h | h
    · have hD : profD C α j ≤ C := by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
        rw [profD_sq (by linarith) (by linarith)]
        have : (j : ℝ) ≤ α := by rw [← hn]; exact_mod_cast hj
        have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.2 this)
        linarith
      have h' : (j : ℝ) ≤ L := by exact_mod_cast h.le
      have := f0 j hj
      linarith
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h
      have a1 := f2 i hj
      have a2 := (b i (by omega)).1
      have a3 := (profD_lip (C := C) (by linarith : 0 ≤ α) (by linarith) (i : ℝ)
        (Nat.cast_nonneg L)).1
      push_cast at *
      linarith
  · have a1 := f1 j hj
    have a2 := (b j hj).2
    linarith

section
variable {a b m k : ℕ}

theorem mul_stepP' (hb : 1 ≤ b) (k j : ℕ) : ((b : ℝ) + 2 * k) * stepP b m a k j =
    2 * ((rat (nodes a) (restWeight b m a k) (b + 2 * k) j : ℚ) : ℝ) - (b + 2 * k) := by
  linear_combination 2 * mul_stepP (m := m) (a := a) hb k j

/-- **(8.3)**, with `C = b + 2m`, `α = a + 1` (doubled). -/
theorem profile (hab : a + 2 ≤ b) (hk : 1 ≤ k) (hkm : k ≤ m) {j : ℕ} (hj : j ≤ a + 1) :
    profD (b + 2 * m) (a + 1) j ≤ (16 * m + 14) * ((b + 2 * k) * stepP b m a k j) ∧
      (b + 2 * k) * stepP b m a k j ≤ 4 * profD (b + 2 * m) (a + 1) j := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hv : ∀ m', k ≤ m' → ∀ j ≤ a + 1, (rat (nodes a) (restWeight b m' a k) (b + 2 * k) j : ℝ) =
      b + 2 * k - j + gSeq a b k m' j := fun m' hm' j hj => by
    rw [rat_nu hab hm' hj]; push_cast; ring
  have hbar : ∀ m', k ≤ m' → ∀ j ≤ a + 1,
      √(((b : ℝ) + 2 * k) ^ 2 - ((a : ℝ) + 1) ^ 2) ≤ b + 2 * k - 2 * j + 2 * (gSeq a b k m' j : ℝ) ∧
        0 ≤ (j : ℝ) - gSeq a b k m' j := fun m' hm' j hj => by
    have := (vertical_rat hab hm').1 j hj
    rw [hv m' hm' j hj] at this
    constructor <;> linarith
  rw [mul_stepP' (by omega) k j, hv m hkm j hj]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [show 2 * ((b : ℝ) + 2 * k - j + gSeq a b k (k + i) j) - (b + 2 * k) =
    b + 2 * k - 2 * j + 2 * gSeq a b k (k + i) j by ring]
  refine profile_scalar (α := (a : ℝ) + 1) (S := (b : ℝ) + 2 * k) (C := (b : ℝ) + 2 * ((k + i : ℕ) : ℝ))
    (m := ((k + i : ℕ) : ℝ)) (n := a + 1) (G := fun j => (gSeq a b k (k + i) j : ℝ))
    (H := fun j => (hSeq a b k i j : ℝ)) (by push_cast; ring) (by positivity) (by linarith)
    (by linarith) (by linarith) (by linarith) (by simp only [gSeq, kap_zero, Rat.cast_zero])
    (fun j hj => ?_) (fun j hj => ?_) ?_ (fun j hj => (hbar _ (Nat.le_add_right k i) j hj).1) hj
  · have := congrArg (Rat.cast (K := ℝ)) (gSeq_succ (k := k) hab i hj)
    unfold fmap; push_cast at this ⊢; exact this
  · have e := rat_rho (k := k) hab i hj
    have p0 : 0 ≤ rat (nodes (a + 1)) (restWeight (b - 1) (k + i) (a + 1) k) (a + 1) j :=
      div_nonneg (rho_nonneg hab _ (by omega)) (rho_pos hab _ hj).le
    have p1 : rat (nodes (a + 1)) (restWeight (b - 1) (k + i) (a + 1) k) (a + 1) j ≤ a + 1 :=
      (div_le_iff₀ (rho_pos hab _ hj)).2 ((evenW_restWeight (by omega) _ k).eval_le j
        (rho_nonneg hab _ (by omega)))
    have q0 : 0 ≤ (j : ℚ) - hSeq a b k i j := by linarith
    have q1 : (j : ℚ) - hSeq a b k i j ≤ a + 1 := by linarith
    exact ⟨by exact_mod_cast q0, by exact_mod_cast q1⟩
  · cases i with
    | zero =>
      intro j hj
      simp only [hSeq, Rat.cast_zero, le_refl, true_and, add_zero, sub_self]
    | succ i =>
      refine feedback_small (α := (a : ℝ) + 1) (S := (b : ℝ) + 2 * k)
        (G := fun j => (gSeq a b k (k + i) j : ℝ)) (by linarith) (by linarith)
        (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
        (by simp only [hSeq, kap_zero, Rat.cast_zero]) (fun j hj => ?_)
        (fun j hj => (hbar _ (Nat.le_add_right k i) j hj).2) (fun j hj => ?_)
      · have := congrArg (Rat.cast (K := ℝ)) (hSeq_succ (k := k) hab i hj)
        unfold fmap; push_cast at this ⊢; exact this
      · have := (hbar _ (Nat.le_add_right k i) j hj).1
        unfold barV; linarith

end

end SharpSlope
