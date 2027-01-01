/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the expansion of all solutions in two waves, uniform for `|p| ≤ P`, `p = 0` included
(`sol_expand`).
-/
import TwoReflections.LeftSolStep

namespace TwoReflections.Left

open Waves Finset

variable {S : ℕ} {m dn κ : ℤ}

lemma nu_succ (S t : ℕ) (k : ℕ) : nu S (t + k) = nu S t + k := by unfold nu; push_cast; ring

/-- The difference of the two rates. -/
lemma rate_diff (S t j : ℕ) : |2 / ro S t j - 1 / nu S t| ≤ 2 * (2 * S + 3) / nu S t ^ 2 := by
  have h1 := (ro_pos S t j).2
  have h2 := nu_pos S t
  obtain ⟨h3, h4, h5⟩ := ro_nu S t j
  have p1 : 0 < ro S t j := by linarith
  have p2 : 0 < nu S t := by linarith
  have h0 : 0 ≤ 2 * nu S t - ro S t j := by linarith
  have e : 2 / ro S t j - 1 / nu S t = (2 * nu S t - ro S t j) / (ro S t j * nu S t) := by field_simp
  rw [e, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have : (2 * nu S t - ro S t j) * nu S t ≤ (2 * S + 3) * (2 * ro S t j) := mul_le_mul h5 h3 (by linarith) (by positivity)
  calc (2 * nu S t - ro S t j) * nu S t ^ 2 = (2 * nu S t - ro S t j) * nu S t * nu S t := by ring
    _ ≤ (2 * S + 3) * (2 * ro S t j) * nu S t := mul_le_mul_of_nonneg_right this p2.le
    _ = _ := by ring

section OneStep

variable {C P : ℝ} {t : ℕ} {x : ℂ} {g : Fun}

/-- What `steps` gives at one `t`. -/
structure At (S : ℕ) (κ : ℤ) (C : ℝ) (t : ℕ) (x : ℂ) (g : Fun) : Prop where
  east : ∀ j, j + 1 ≤ S → ‖qv S κ g (t + 1) (j + 1) - qv S κ g t (j + 1) + ((j / ro S t j : ℝ) : ℂ) * (qv S κ g t (j + 1) - qv S κ g t (j - 1)) +
      ((2 / ro S t j : ℝ) : ℂ) * x * qv S κ g (t + (j + 1) % 2) j‖ ≤ C / ro S t j ^ 2 * (2 * sz S κ g t + ‖qv S κ g (t + (j + 1) % 2) j‖)
  north : ∀ j, 1 ≤ j → j ≤ S → ‖qv S κ g (t + 1) (j - 1) - qv S κ g t (j - 1) + (((S - j) / ro S t j : ℝ) : ℂ) * (qv S κ g t (j - 1) - qv S κ g t (j + 1)) +
      ((2 / ro S t j : ℝ) : ℂ) * x * qv S κ g (t + (j + 1) % 2) j‖ ≤ C / ro S t j ^ 2 * (2 * sz S κ g t + ‖qv S κ g (t + (j + 1) % 2) j‖)

/-- A crude bound for the next value. -/
lemma crude {a b y c : ℂ} {α ρ s P C : ℝ} (hρ : 1 ≤ ρ) (hα : 0 ≤ α) (hC : 0 ≤ C) (hx : ‖x‖ ≤ P) (hb : ‖b‖ ≤ s) (hy : ‖y‖ ≤ s) (hc : ‖c‖ ≤ s) (hs : 0 ≤ s)
    (h : ‖a - b + ((α / ρ : ℝ) : ℂ) * (b - y) + ((2 / ρ : ℝ) : ℂ) * x * c‖ ≤ C / ρ ^ 2 * (2 * s + ‖c‖)) : ‖a‖ ≤ (1 + 2 * α + 2 * P + 3 * C) * s := by
  have hP := (norm_nonneg x).trans hx
  have e : a = (a - b + ((α / ρ : ℝ) : ℂ) * (b - y) + ((2 / ρ : ℝ) : ℂ) * x * c) + b - ((α / ρ : ℝ) : ℂ) * (b - y) - ((2 / ρ : ℝ) : ℂ) * x * c := by ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have i1 : α / ρ ≤ α := div_le_self hα hρ
  have i2 : 2 / ρ ≤ 2 := div_le_self (by norm_num) hρ
  have i3 : C / ρ ^ 2 ≤ C := div_le_self hC (by nlinarith)
  have b1 : ‖b - y‖ ≤ 2 * s := (norm_sub_le _ _).trans (by linarith)
  have c1 : α / ρ * ‖b - y‖ ≤ α * (2 * s) := mul_le_mul i1 b1 (norm_nonneg _) hα
  have c2 : 2 / ρ * ‖x‖ * ‖c‖ ≤ 2 * P * s := mul_le_mul (mul_le_mul i2 hx (norm_nonneg _) (by norm_num)) hc (norm_nonneg _) (by positivity)
  have c3 : C / ρ ^ 2 * (2 * s + ‖c‖) ≤ C * (2 * s + s) := mul_le_mul i3 (by linarith) (by positivity) hC
  linarith

/-- The values in the middle rows. -/
lemma At.mid (hS : 0 < S) (hC : 0 ≤ C) (hx : ‖x‖ ≤ P) (h : At S κ C t x g) (j : ℕ) (hj : j ≤ S) :
    ‖qv S κ g (t + (j + 1) % 2) j‖ ≤ (1 + 2 * S + 2 * P + 3 * C) * sz S κ g t := by
  have hP := (norm_nonneg x).trans hx
  have s0 := sz_nonneg (S := S) (κ := κ) (g := g) t
  have hS0 : (0 : ℝ) ≤ S := S.cast_nonneg
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · rw [show (j + 1) % 2 = 1 by omega]
    by_cases hj1 : j + 1 ≤ S
    · have H := h.north (j + 1) (by omega) hj1
      rw [show (j + 1 + 1) % 2 = 0 by omega, add_zero, Nat.add_sub_cancel] at H
      have h2 : ((j + 1 : ℕ) : ℝ) ≤ S := by exact_mod_cast hj1
      refine (crude (ro_pos S t (j + 1)).2 (sub_nonneg.2 h2) hC hx (qv_le t _) (qv_le t _) (qv_le t _) s0 H).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ s0
      have : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have H := h.east i hj
      rw [show (i + 1) % 2 = 0 by omega, add_zero] at H
      have h2 : ((i : ℕ) : ℝ) ≤ S := by exact_mod_cast (by omega : i ≤ S)
      refine (crude (ro_pos S t i).2 i.cast_nonneg hC hx (qv_le t _) (qv_le t _) (qv_le t _) s0 H).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ s0
      linarith
  · rw [show (j + 1) % 2 = 0 by omega, add_zero]
    refine (qv_le t j).trans ?_
    have : 0 ≤ (2 * S + 2 * P + 3 * C) * sz S κ g t := mul_nonneg (by positivity) s0
    linarith

variable (hS : 0 < S) (hC : 0 ≤ C) (hx : ‖x‖ ≤ P) (h : At S κ C t x g)
include hS hC hx h

/-- The errors. -/
lemma At.err (j : ℕ) (hj : j ≤ S) : C / ro S t j ^ 2 * (2 * sz S κ g t + ‖qv S κ g (t + (j + 1) % 2) j‖) ≤
    4 * C * (3 + 2 * S + 2 * P + 3 * C) / nu S t ^ 2 * sz S κ g t := by
  have h1 := h.mid hS hC hx j hj
  have h2 := inv_ro_sq S t j
  have hP := (norm_nonneg x).trans hx
  have s0 := sz_nonneg (S := S) (κ := κ) (g := g) t
  calc _ ≤ C / ro S t j ^ 2 * ((3 + 2 * S + 2 * P + 3 * C) * sz S κ g t) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / ro S t j ^ 2 * (C * ((3 + 2 * S + 2 * P + 3 * C) * sz S κ g t)) := by ring
    _ ≤ 4 / nu S t ^ 2 * (C * ((3 + 2 * S + 2 * P + 3 * C) * sz S κ g t)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-- The step on the diagonal `0`. -/
lemma At.zero : ‖qv S κ g (t + 1) 0 - qv S κ g t 0 + x / (nu S t : ℂ) * qv S κ g t 1‖ ≤
    2 * S / nu S t * dsum S κ g t + (4 * C * (3 + 2 * S + 2 * P + 3 * C) + 2 * (2 * S + 3) * P) / nu S t ^ 2 * sz S κ g t := by
  have hP := (norm_nonneg x).trans hx
  have s0 := sz_nonneg (S := S) (κ := κ) (g := g) t
  have H := (h.north 1 le_rfl hS).trans (h.err hS hC hx 1 hS)
  simp only [show (1 + 1) % 2 = 0 from rfl, add_zero, Nat.sub_self] at H
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have r1 := (ro_pos S t 1).2
  have n1 := nu_pos S t
  have e : qv S κ g (t + 1) 0 - qv S κ g t 0 + x / (nu S t : ℂ) * qv S κ g t 1 = (qv S κ g (t + 1) 0 - qv S κ g t 0 +
      (((S - (1 : ℕ)) / ro S t 1 : ℝ) : ℂ) * (qv S κ g t 0 - qv S κ g t (1 + 1)) + ((2 / ro S t 1 : ℝ) : ℂ) * x * qv S κ g t 1) +
      (((S - (1 : ℕ)) / ro S t 1 : ℝ) : ℂ) * dv S κ g t 1 - ((2 / ro S t 1 - 1 / nu S t : ℝ) : ℂ) * x * qv S κ g t 1 := by
    rw [dv]; push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have b1 : |(S - (1 : ℕ)) / ro S t 1| * ‖dv S κ g t 1‖ ≤ 2 * S / nu S t * dsum S κ g t := by
    rcases (show 1 ≤ S from hS).eq_or_lt with h1 | h1
    · have : |((S : ℝ) - (1 : ℕ)) / ro S t 1| = 0 := by rw [← h1]; simp
      rw [this, zero_mul]
      exact mul_nonneg (by positivity) (dsum_nonneg t)
    · have h2 : ‖dv S κ g t 1‖ ≤ dsum S κ g t := single_le_sum (f := fun j => ‖dv S κ g t j‖) (fun _ _ => norm_nonneg _) (mem_Ico.2 ⟨le_rfl, h1⟩)
      refine mul_le_mul ?_ h2 (norm_nonneg _) (by positivity)
      rw [Nat.cast_one, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
      calc ((S : ℝ) - 1) / ro S t 1 ≤ S * (1 / ro S t 1) := by rw [mul_one_div]; gcongr; linarith
        _ ≤ S * (2 / nu S t) := mul_le_mul_of_nonneg_left (inv_ro S t 1) (by positivity)
        _ = _ := by ring
  have b2 : |2 / ro S t 1 - 1 / nu S t| * ‖x‖ * ‖qv S κ g t 1‖ ≤ 2 * (2 * S + 3) / nu S t ^ 2 * P * sz S κ g t :=
    mul_le_mul (mul_le_mul (rate_diff S t 1) hx (norm_nonneg _) (by positivity)) (qv_le t 1) (norm_nonneg _) (by positivity)
  have e2 : (4 * C * (3 + 2 * S + 2 * P + 3 * C) + 2 * (2 * S + 3) * P) / nu S t ^ 2 * sz S κ g t =
    4 * C * (3 + 2 * S + 2 * P + 3 * C) / nu S t ^ 2 * sz S κ g t + 2 * (2 * S + 3) / nu S t ^ 2 * P * sz S κ g t := by ring
  rw [e2]
  linarith

/-- The step on the diagonal `1`. -/
lemma At.one : ‖qv S κ g (t + 1) 1 - qv S κ g t 1 + x / (nu S t : ℂ) * qv S κ g t 0‖ ≤
    (4 * C * (3 + 2 * S + 2 * P + 3 * C) + 2 * (2 * S + 3) * P * (1 + 2 * S + 2 * P + 3 * C) +
      P * (2 * S + (4 * C * (3 + 2 * S + 2 * P + 3 * C) + 2 * (2 * S + 3) * P) + P)) / nu S t ^ 2 * sz S κ g t := by
  have hP := (norm_nonneg x).trans hx
  have s0 := sz_nonneg (S := S) (κ := κ) (g := g) t
  have H := (h.east 0 hS).trans (h.err hS hC hx 0 (Nat.zero_le _))
  have M := h.mid hS hC hx 0 (Nat.zero_le _)
  have Z := h.zero hS hC hx
  set K := 4 * C * (3 + 2 * S + 2 * P + 3 * C) + 2 * (2 * S + 3) * P with hK
  have hK0 : 0 ≤ K := by positivity
  simp only [show (0 + 1) % 2 = 1 from rfl, zero_add] at H M
  have n1 := nu_pos S t
  have n0 : 0 < nu S t := by linarith
  have hds : dsum S κ g t ≤ sz S κ g t := by unfold sz size; linarith [norm_nonneg (zv S κ g t), norm_nonneg (wv S κ g t)]
  have D : ‖qv S κ g (t + 1) 0 - qv S κ g t 0‖ ≤ (2 * S + K + P) / nu S t * sz S κ g t := by
    have e : qv S κ g (t + 1) 0 - qv S κ g t 0 = (qv S κ g (t + 1) 0 - qv S κ g t 0 + x / (nu S t : ℂ) * qv S κ g t 1) - x / (nu S t : ℂ) * qv S κ g t 1 := by ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have b1 : ‖x / (nu S t : ℂ) * qv S κ g t 1‖ ≤ P / nu S t * sz S κ g t := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos n0]
      exact mul_le_mul (by gcongr) (qv_le t 1) (norm_nonneg _) (by positivity)
    have b2 : K / nu S t ^ 2 * sz S κ g t ≤ K / nu S t * sz S κ g t := by
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK0 n0 (by nlinarith)) s0
    have b3 : 2 * S / nu S t * dsum S κ g t ≤ 2 * S / nu S t * sz S κ g t := mul_le_mul_of_nonneg_left hds (by positivity)
    have e2 : (2 * S + K + P) / nu S t * sz S κ g t = 2 * S / nu S t * sz S κ g t + K / nu S t * sz S κ g t + P / nu S t * sz S κ g t := by ring
    rw [e2]; linarith
  have e : qv S κ g (t + 1) 1 - qv S κ g t 1 + x / (nu S t : ℂ) * qv S κ g t 0 = (qv S κ g (t + 1) 1 - qv S κ g t 1 +
      (((0 : ℕ) / ro S t 0 : ℝ) : ℂ) * (qv S κ g t 1 - qv S κ g t (0 - 1)) + ((2 / ro S t 0 : ℝ) : ℂ) * x * qv S κ g (t + 1) 0) -
      ((2 / ro S t 0 - 1 / nu S t : ℝ) : ℂ) * x * qv S κ g (t + 1) 0 - x / (nu S t : ℂ) * (qv S κ g (t + 1) 0 - qv S κ g t 0) := by
    push_cast; ring
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_mul (_ * _), norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos n0]
  have b2 : |2 / ro S t 0 - 1 / nu S t| * ‖x‖ * ‖qv S κ g (t + 1) 0‖ ≤ 2 * (2 * S + 3) / nu S t ^ 2 * P * ((1 + 2 * S + 2 * P + 3 * C) * sz S κ g t) :=
    mul_le_mul (mul_le_mul (rate_diff S t 0) hx (norm_nonneg _) (by positivity)) M (norm_nonneg _) (by positivity)
  have b3 : ‖x‖ / nu S t * ‖qv S κ g (t + 1) 0 - qv S κ g t 0‖ ≤ P / nu S t * ((2 * S + K + P) / nu S t * sz S κ g t) :=
    mul_le_mul (by gcongr) D (norm_nonneg _) (by positivity)
  have e2 : (4 * C * (3 + 2 * S + 2 * P + 3 * C) + 2 * (2 * S + 3) * P * (1 + 2 * S + 2 * P + 3 * C) + P * (2 * S + K + P)) / nu S t ^ 2 * sz S κ g t =
      4 * C * (3 + 2 * S + 2 * P + 3 * C) / nu S t ^ 2 * sz S κ g t + 2 * (2 * S + 3) / nu S t ^ 2 * P * ((1 + 2 * S + 2 * P + 3 * C) * sz S κ g t) +
        P / nu S t * ((2 * S + K + P) / nu S t * sz S κ g t) := by ring
  rw [e2]
  linarith

/-- The step of the differences. -/
lemma At.diff (ht : S ≤ t) : dsum S κ g (t + 1) ≤ (1 - 1 / nu S t) * dsum S κ g t +
    2 * S * (4 * C * (3 + 2 * S + 2 * P + 3 * C)) / nu S t ^ 2 * sz S κ g t := by
  have hP := (norm_nonneg x).trans hx
  have s0 := sz_nonneg (S := S) (κ := κ) (g := g) t
  set K := 4 * C * (3 + 2 * S + 2 * P + 3 * C) with hK
  have one : ∀ j ∈ Ico 1 S, ‖dv S κ g (t + 1) j‖ ≤ (1 - 1 / nu S t) * ‖dv S κ g t j‖ + 2 * K / nu S t ^ 2 * sz S κ g t := fun j hj => by
    obtain ⟨j1, j2⟩ := mem_Ico.1 hj
    have H1 := (h.east j j2).trans (h.err hS hC hx j j2.le)
    have H2 := (h.north j j1 j2.le).trans (h.err hS hC hx j j2.le)
    have r1 := (ro_pos S t j).2
    have r0 : 0 < ro S t j := by linarith
    have n1 := nu_pos S t
    have e : dv S κ g (t + 1) j = (qv S κ g (t + 1) (j + 1) - qv S κ g t (j + 1) + ((j / ro S t j : ℝ) : ℂ) * (qv S κ g t (j + 1) - qv S κ g t (j - 1)) +
        ((2 / ro S t j : ℝ) : ℂ) * x * qv S κ g (t + (j + 1) % 2) j) - (qv S κ g (t + 1) (j - 1) - qv S κ g t (j - 1) +
        (((S - j) / ro S t j : ℝ) : ℂ) * (qv S κ g t (j - 1) - qv S κ g t (j + 1)) + ((2 / ro S t j : ℝ) : ℂ) * x * qv S κ g (t + (j + 1) % 2) j) +
        ((1 - S / ro S t j : ℝ) : ℂ) * dv S κ g t j := by rw [dv, dv]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have a1 : (S : ℝ) ≤ ro S t j := (by exact_mod_cast ht : (S : ℝ) ≤ t).trans (ro_pos S t j).1
    have a2 : 0 ≤ 1 - S / ro S t j := by rw [sub_nonneg, div_le_one r0]; exact a1
    have a3 : 1 - S / ro S t j ≤ 1 - 1 / nu S t := by
      have h2 : (2 : ℝ) ≤ S := by exact_mod_cast (by omega : 2 ≤ S)
      have : 1 / nu S t ≤ S / ro S t j := by
        rw [div_le_div_iff₀ (by linarith) r0]
        nlinarith [(ro_nu S t j).2.1]
      linarith
    have b := mul_le_mul_of_nonneg_right a3 (norm_nonneg (dv S κ g t j))
    rw [abs_of_nonneg a2]
    have e2 : 2 * K / nu S t ^ 2 * sz S κ g t = K / nu S t ^ 2 * sz S κ g t + K / nu S t ^ 2 * sz S κ g t := by ring
    rw [e2]
    linarith
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.card_Ico]
  refine add_le_add le_rfl ?_
  have : ((S - 1 : ℕ) : ℝ) ≤ S := by exact_mod_cast Nat.sub_le _ _
  calc ((S - 1 : ℕ) : ℝ) * (2 * K / nu S t ^ 2 * sz S κ g t) ≤ S * (2 * K / nu S t ^ 2 * sz S κ g t) := mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring

end OneStep

end TwoReflections.Left
