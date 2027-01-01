/-
"Two Reflections at Fixed Common Spin", the left problem for `J > r`: the values and the differences of a level of the tower.

`Lev` is the statement that is carried from `J` to `J + 1`: a family of joint eigenfunctions, the expansion of the values, and the expansion of what the
lowering operator gives. `step_abs` is one step of the first-order system in the calculus of `LeftApp.lean`.
-/
import TwoReflections.LeftApp
import TwoReflections.LeftProfile
import TwoReflections.LeftRow

namespace TwoReflections.Left

open Approx Filter Asymptotics Complex

variable {S R : ℕ} {m dn κ : ℤ} {P : ℝ} {G : ℝ → Fun} {α β : ℝ → ℂ}

/-- The row of the site `t` on the diagonal `j`. -/
noncomputable def ni (S j t : ℕ) : ℝ := t + ((j : ℝ) + S / 2 + 1) / 2

lemma ni_eq (S j t : ℕ) : rowN S ((t : ℤ) + j) ((t : ℤ) + (S / 2 : ℕ)) = ni S j t := by
  have h := half_cast S
  unfold rowN ni; simp only [Int.cast_add, Int.cast_natCast]; linarith

lemma ni_pos (S j t : ℕ) : 0 < ni S j t := by unfold ni; positivity

/-- The scaled value, and the scaled value of the lowering operator. -/
noncomputable def qf (S : ℕ) (κ : ℤ) (G : ℝ → Fun) (j : ℕ) (z : ℝ × ℕ) : ℂ := (ni S j z.2 : ℂ) ^ κ * G z.1 ((z.2 : ℤ) + j) ((z.2 : ℤ) + (S / 2 : ℕ))
noncomputable def lf (S : ℕ) (m dn κ : ℤ) (G : ℝ → Fun) (j : ℕ) (z : ℝ × ℕ) : ℂ :=
  (ni S j z.2 : ℂ) ^ (κ - 1) * lower' (off S) (S / 2) m (dn / 2) (G z.1) ((z.2 : ℤ) + j) ((z.2 : ℤ) + (S / 2 : ℕ))

/-- The two waves on the diagonal `j`. -/
noncomputable def ww (α β : ℝ → ℂ) (j : ℕ) (z : ℝ × ℕ) : ℂ := α z.1 * wave (-1) z + (-1) ^ j * β z.1 * wave 1 z

/-- `x = i p`. -/
noncomputable def xx (z : ℝ × ℕ) : ℂ := (z.1 : ℂ) * I

lemma xx_bdd : (fun z : ℝ × ℕ => xx z) =O[lim P] fun _ => (1 : ℝ) := IsBigO.of_bound |P| (lim_iff.2 ⟨0, fun p hp hp' t _ => by
  simp only [xx, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one, norm_one, abs_of_pos hp]
  exact hp'.trans (le_abs_self P)⟩)

/-- A level of the tower. -/
structure Lev (S R : ℕ) (m dn κ : ℤ) (P : ℝ) (G : ℝ → Fun) (α β : ℝ → ℂ) : Prop where
  left : ∀ p, 0 < p → p ≤ P → IsLeft S m dn R (p * I) (G p)
  ha : (fun z : ℝ × ℕ => α z.1) =O[lim P] fun _ => (1 : ℝ)
  hb : (fun z : ℝ × ℕ => β z.1) =O[lim P] fun _ => (1 : ℝ)
  exp : ∀ j, App P (qf S κ G j) fun z => pr S R j * ww α β j z
  low : ∀ j ≤ S, App P (lf S m dn κ G j) fun z => -2 * zz S R j * ((S / 2 - xx z) * (α z.1 * wave (-1) z) + (S / 2 + xx z) * ((-1) ^ (j + 1) * β z.1 * wave 1 z))

/-- One step of the first-order system. -/
theorem step_abs (J δ m n : ℝ) (κ : ℤ) (hκ : (κ : ℝ) = J + 2 + m + n) (hJ : J + 1 + δ ≠ 0) (c₀ : ℝ) {Be Bw Bc : ℝ} (hBe : Be ≠ 0) (hBc : Bc ≠ 0)
    (h1 : (J - δ) * (J + 1 - δ) * Bw = (J + δ) * (J + 1 + δ) * Be) (h2 : (J - δ) * Bc = (J + 1 + δ) * Be) {e w s c As Aw Ac : ℝ × ℕ → ℂ} (hw : Bw = 0 → ∀ᶠ z in lim P, w z = 0)
    (hE : ∀ᶠ z in lim P, East J m n 1 (((2 * (z.2 : ℝ) + c₀ + δ) / 2 : ℝ) : ℂ) (((2 * (z.2 : ℝ) + c₀ - δ) / 2 : ℝ) : ℂ) (e z) (w z) (s z) (c z))
    (hs : App P (fun z => (((2 * (z.2 : ℝ) + c₀) / 2 : ℝ) : ℂ) ^ κ * s z) As) (hw' : App P (fun z => (((2 * (z.2 : ℝ) + c₀) / 2 : ℝ) : ℂ) ^ κ * w z) Aw)
    (hc : App P (fun z => (((2 * (z.2 : ℝ) + c₀ + 1) / 2 : ℝ) : ℂ) ^ κ * c z) Ac) :
    App P (fun z => (((z.2 : ℝ) + 1 : ℝ) : ℂ) * ((((2 * (z.2 : ℝ) + c₀ + 2) / 2 : ℝ) : ℂ) ^ κ * e z - (((2 * (z.2 : ℝ) + c₀) / 2 : ℝ) : ℂ) ^ κ * s z)) fun z =>
      (Be : ℂ) * (0 - ((J + δ) / 2 : ℝ) * (1 / (Be : ℂ) * As z - 1 / (Bw : ℂ) * Aw z) - 1 / (Bc : ℂ) * Ac z) := by
  obtain ⟨C, u₀, hC, hu₀, H⟩ := east_step J δ m n 1 κ hκ hJ
  set u : ℕ → ℝ := fun t => 2 * (t : ℝ) + c₀ with hu
  set s' : ℝ × ℕ → ℂ := fun z => (((2 * (z.2 : ℝ) + c₀) / 2 : ℝ) : ℂ) ^ κ * s z with hs'
  set w' : ℝ × ℕ → ℂ := fun z => (((2 * (z.2 : ℝ) + c₀) / 2 : ℝ) : ℂ) ^ κ * w z with hw''
  set c' : ℝ × ℕ → ℂ := fun z => (((2 * (z.2 : ℝ) + c₀ + 1) / 2 : ℝ) : ℂ) ^ κ * c z with hc'
  set e' : ℝ × ℕ → ℂ := fun z => (((2 * (z.2 : ℝ) + c₀ + 2) / 2 : ℝ) : ℂ) ^ κ * e z with he'
  have late : ∀ᶠ t : ℕ in atTop, u₀ + 2 * |c₀| + 4 ≤ (t : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  -- the remainder
  let X : ℝ × ℕ → ℂ := fun z => e' z / Be - s' z / Be + (((J + δ) / u z.2 : ℝ) : ℂ) * (s' z / Be - w' z / Bw) + ((2 / u z.2 : ℝ) : ℂ) * 1 * (c' z / Bc)
  have bs := ((isBigO_const_const (1 / (Be : ℂ)) (one_ne_zero' ℝ) (lim P)).mul hs.bound).norm_left
  have bw := ((isBigO_const_const (1 / (Bw : ℂ)) (one_ne_zero' ℝ) (lim P)).mul hw'.bound).norm_left
  have bc := ((isBigO_const_const (1 / (Bc : ℂ)) (one_ne_zero' ℝ) (lim P)).mul hc.bound).norm_left
  obtain ⟨M, hM, hb⟩ := ((bs.add bw).add bc).exists_nonneg
  have hX : App P (fun z => (((z.2 : ℝ) + 1 : ℝ) : ℂ) * X z) fun _ => 0 := by
    refine ⟨IsBigO.of_bound (C * M) ?_, isBigO_const_const _ one_ne_zero _⟩
    filter_upwards [hE, hb.bound, tendsto_time.eventually late, (by
        by_cases hB : Bw = 0
        · filter_upwards [hw hB] with z hz _ using hz
        · exact Eventually.of_forall fun z h => absurd h hB : ∀ᶠ z in lim P, Bw = 0 → w z = 0)] with z q1 q2 q3 q4
    have c1 := neg_abs_le c₀
    have c0 := abs_nonneg c₀
    have t1 : (z.2 : ℝ) + 1 ≤ u z.2 := by simp only [hu]; linarith
    have t0 : (0 : ℝ) < (z.2 : ℝ) + 1 := by linarith
    have K := H (u z.2) (by simp only [hu]; linarith) 1 (e z) (w z) (s z) (c z) Be Bw Bc (by simp) hBe hBc q4 h1 h2 q1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one, norm_one, mul_one] at q2
    rw [sub_zero, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos t0, Real.norm_eq_abs, abs_of_pos (rate_pos z)]
    have e1 : ‖s' z / Be‖ + ‖w' z / Bw‖ + ‖c' z / Bc‖ ≤ M := by
      refine le_trans (le_of_eq ?_) q2
      simp only [one_div_mul_eq_div]
    have K2 : ‖X z‖ ≤ C / u z.2 ^ 2 * M := K.trans (mul_le_mul_of_nonneg_left e1 (by positivity))
    have h5 : (((z.2 : ℝ) + 1) ^ (3 / 4 : ℝ)) ≤ (z.2 : ℝ) + 1 := Waves.root_le (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ z.2)])
    calc ((z.2 : ℝ) + 1) * ‖X z‖ ≤ ((z.2 : ℝ) + 1) * (C / u z.2 ^ 2 * M) := mul_le_mul_of_nonneg_left K2 t0.le
      _ ≤ ((z.2 : ℝ) + 1) * (C / ((z.2 : ℝ) + 1) ^ 2 * M) := by gcongr
      _ = C * M * (1 / ((z.2 : ℝ) + 1)) := by field_simp
      _ ≤ C * M * rate z := by rw [rate]; gcongr
  have hT := (app_exp (P := P) (Expand.exp2_inv 0) c₀).2
  have I := ((app_const (P := P) (1 / (Be : ℂ))).mul hs).sub ((app_const (1 / (Bw : ℂ))).mul hw')
  have F := (app_const (P := P) (Be : ℂ)).mul (((hX.sub (((app_const (((J + δ : ℝ)) : ℂ)).mul hT).mul I)).sub (((app_const (2 : ℂ)).mul hT).mul ((app_const (1 / (Bc : ℂ))).mul hc))))
  refine F.congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · have hBe' : (Be : ℂ) ≠ 0 := by exact_mod_cast hBe
    change _ = (((z.2 : ℝ) + 1 : ℝ) : ℂ) * (e' z - s' z)
    simp only [X, hu]
    generalize w' z = w₁, c' z = c₁
    have e1 : (Be : ℂ) * (e' z / Be) = e' z := mul_div_cancel₀ _ hBe'
    have e2 : (Be : ℂ) * (s' z / Be) = s' z := mul_div_cancel₀ _ hBe'
    generalize e' z = e₁ at *
    generalize s' z = s₁ at *
    push_cast
    linear_combination ((z.2 : ℂ) + 1) * e1 - ((z.2 : ℂ) + 1) * e2
  · push_cast; ring

end TwoReflections.Left
