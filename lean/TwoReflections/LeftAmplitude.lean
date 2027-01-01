/-
"Two Reflections at Fixed Common Spin", the left problem: the amplitude of the growing wave of a moment, in closed form.

Write `u = J + m + n`, `v = J + m - n`. Every shift `(m, n) → (m + 1, n + 1)` multiplies the amplitude by the same polynomial in `y`, whatever the
place of the first row: `(y - 1 - u + J) (y - 1 - u - J)` times a constant (`amp_up`, `amp_stay`, `amp_down`). This is the step `u → u + 2` of
`shape J u v y = Γ(y) / ∏ Γ((1 - u ± J + y) / 2) Γ((1 - v ± J + y) / 2)`, which is the amplitude at a pattern where the solution begins at one site.
The quotient of the two amplitudes, `y = r + x` and `y = r - x`, is the reflection coefficient of the paper (`shape_quotient`).
-/
import TwoReflections.LeftWave
import TwoReflections.LeftStart

namespace TwoReflections.Left

open Complex

/-- The limit of `wave_tendsto`, with `y = 2 z`. -/
noncomputable def amp (T J L : ℝ) (S0 y : ℂ) : ℂ :=
  S0 * (Gamma (1 + T) * Gamma (1 + T + J) * Gamma (1 + T + L) * Gamma y / fourGamma T J L (y / 2))

/-- The two Gamma functions that belong to `u`. -/
noncomputable def pairGamma (J u : ℝ) (y : ℂ) : ℂ := Gamma ((1 - u + J + y) / 2) * Gamma ((1 - u - J + y) / 2)

noncomputable def shape (J u v : ℝ) (y : ℂ) : ℂ := Gamma y / (pairGamma J u y * pairGamma J v y)

/-- The polynomial of one shift. -/
noncomputable def stepPoly (J u : ℝ) (y : ℂ) : ℂ := (-1 - u + J + y) / 2 * ((-1 - u - J + y) / 2)

variable {y : ℂ}

lemma half_ne (hy : y.im ≠ 0) (a : ℝ) : ((a : ℂ) + y) / 2 ≠ 0 := fun h => hy (by
  have h1 : (a : ℂ) + y = 0 := by simpa using h
  simpa using congrArg Complex.im h1)

lemma half_Gamma_ne (hy : y.im ≠ 0) (a : ℝ) : Gamma (((a : ℂ) + y) / 2) ≠ 0 := Gamma_ne_zero fun k h => hy (by
  have h1 : (a : ℂ) + y = -(2 * k : ℝ) := by push_cast; linear_combination 2 * h
  simpa using congrArg Complex.im h1)

lemma half_Gamma_succ (hy : y.im ≠ 0) (a : ℝ) : Gamma ((((a + 2 : ℝ) : ℂ) + y) / 2) = ((a : ℂ) + y) / 2 * Gamma (((a : ℂ) + y) / 2) := by
  rw [← Gamma_add_one _ (half_ne hy a)]
  congr 1
  push_cast
  ring

lemma pairGamma_ne (hy : y.im ≠ 0) (J u : ℝ) : pairGamma J u y ≠ 0 := by
  have h1 := half_Gamma_ne hy (1 - u + J)
  have h2 := half_Gamma_ne hy (1 - u - J)
  push_cast at h1 h2
  exact mul_ne_zero h1 h2

lemma pairGamma_step (hy : y.im ≠ 0) (J u : ℝ) : pairGamma J u y = stepPoly J u y * pairGamma J (u + 2) y := by
  have h1 := half_Gamma_succ hy (-1 - u + J)
  have h2 := half_Gamma_succ hy (-1 - u - J)
  push_cast at h1 h2
  rw [pairGamma, pairGamma, stepPoly, show (1 - u + J + y) / 2 = (-1 - u + J + 2 + y) / 2 by ring, h1,
    show (1 - u - J + y) / 2 = (-1 - u - J + 2 + y) / 2 by ring, h2]
  push_cast
  rw [show (1 - (u + 2) + J + y) / 2 = (-1 - u + J + y) / 2 by ring, show (1 - (u + 2) - J + y) / 2 = (-1 - u - J + y) / 2 by ring]
  ring

/-- `shape` under one shift. -/
lemma shape_step (hy : y.im ≠ 0) (J u v : ℝ) : shape J (u + 2) v y = stepPoly J u y * shape J u v y := by
  have h1 := pairGamma_ne hy J (u + 2)
  have h2 := pairGamma_ne hy J v
  have h3 : stepPoly J u y ≠ 0 := fun h => pairGamma_ne hy J u (by rw [pairGamma_step hy, h, zero_mul])
  rw [shape, shape, pairGamma_step hy J u]
  field_simp

/-- The four Gamma functions are two pairs. -/
lemma fourGamma_eq (T J L : ℝ) (y : ℂ) : fourGamma T J L (y / 2) = pairGamma J (-(T + L)) y * pairGamma J (-(T - L)) y := by
  rw [fourGamma, pairGamma, pairGamma]
  push_cast
  rw [show (1 + T + J + L : ℂ) / 2 + y / 2 = (1 - -(T + L) + J + y) / 2 by ring, show (1 + T + J - L : ℂ) / 2 + y / 2 = (1 - -(T - L) + J + y) / 2 by ring,
    show (1 + T - J + L : ℂ) / 2 + y / 2 = (1 - -(T + L) - J + y) / 2 by ring, show (1 + T - J - L : ℂ) / 2 + y / 2 = (1 - -(T - L) - J + y) / 2 by ring]
  ring

/-- **A pattern where the solution begins at one site** (`J + m = -T ≤ - |n|`): the amplitude is `shape`, up to the constants. -/
theorem amp_start (T J n : ℝ) (S0 y : ℂ) :
    amp T J n S0 y = S0 * (Gamma (1 + T) * Gamma (1 + T + J) * Gamma (1 + T + n)) * shape J (-T + n) (-T - n) y := by
  rw [amp, fourGamma_eq, shape, show -(T + n) = -T - n by ring, show -(T - n) = -T + n by ring]
  ring

/-- The first row moves up, `u = T + L`. -/
theorem amp_up (hy : y.im ≠ 0) {T J L : ℝ} (S0 : ℂ) (hT : 0 < T + 1) (hJ : 0 < T + 1 + J) (hL : 0 < T + 1 + L) :
    amp (T + 1) J (L + 1) (-((y ^ 2 - (T + L + 1 - J) ^ 2) * (y ^ 2 - (T + L + 1 + J) ^ 2)) /
      (4 * (T + 1) * (T + 1 + J) * (T + 1 + L) * (T + 2 + L)) * S0) y = -4 * stepPoly J (T + L) y * amp T J L S0 y := by
  have cast_ne : ∀ {a : ℝ} {b : ℂ}, 0 < a → (a : ℂ) = b → b ≠ 0 := fun ha e => by rw [← e]; exact_mod_cast ha.ne'
  have n1 : (1 + T : ℂ) ≠ 0 := cast_ne (by linarith : 0 < 1 + T) (by push_cast; ring)
  have n2 : (1 + T + J : ℂ) ≠ 0 := cast_ne (by linarith : 0 < 1 + T + J) (by push_cast; ring)
  have n3 : (1 + T + L : ℂ) ≠ 0 := cast_ne (by linarith : 0 < 1 + T + L) (by push_cast; ring)
  have n4 : (1 + T + L + 1 : ℂ) ≠ 0 := cast_ne (by linarith : 0 < 1 + T + L + 1) (by push_cast; ring)
  have g1 := Gamma_add_one _ n1
  have g2 := Gamma_add_one _ n2
  have g3 := Gamma_add_one _ n3
  have g4 := Gamma_add_one _ n4
  have hp := pairGamma_step hy J (-(T + L) - 2)
  rw [show -(T + L) - 2 + 2 = -(T + L) by ring] at hp
  have p1 := pairGamma_ne hy J (-(T + L))
  have p2 := pairGamma_ne hy J (-(T - L))
  have p3 : stepPoly J (-(T + L) - 2) y ≠ 0 := fun h => pairGamma_ne hy J (-(T + L) - 2) (by rw [hp, h, zero_mul])
  rw [amp, amp, fourGamma_eq, fourGamma_eq, show -(T + 1 + (L + 1)) = -(T + L) - 2 by ring, show -(T + 1 - (L + 1)) = -(T - L) by ring, hp]
  push_cast
  rw [show (1 + (T + 1) : ℂ) = 1 + T + 1 by ring, show (1 + T + 1 + J : ℂ) = 1 + T + J + 1 by ring,
    show (1 + T + 1 + (L + 1) : ℂ) = 1 + T + L + 1 + 1 by ring, g1, g2, g4, g3]
  rw [show (T + 1 : ℂ) = 1 + T by ring, show (T + 2 + L : ℂ) = 1 + T + L + 1 by ring]
  have hq : -((y ^ 2 - (T + L + 1 - J) ^ 2) * (y ^ 2 - (T + L + 1 + J) ^ 2)) = -4 * 4 * stepPoly J (T + L) y * stepPoly J (-(T + L) - 2) y := by
    rw [stepPoly, stepPoly]
    push_cast
    ring
  rw [hq]
  field_simp

/-- The first row stays, `u = -1`. -/
theorem amp_stay (hy : y.im ≠ 0) (T J : ℝ) (S0 : ℂ) :
    amp T J (1 - T) (-(y ^ 2 - J ^ 2) / (2 * T) * S0) y * Gamma (2 * T) = -4 / (2 * T) * stepPoly J (-1) y * amp T J (T - 1) S0 y := by
  have p1 := pairGamma_ne hy J (-(T + (T - 1)))
  have p2 := pairGamma_ne hy J (-(T - (T - 1)))
  rw [amp, amp, fourGamma_eq, fourGamma_eq, show -(T + (1 - T)) = -(T - (T - 1)) by ring, show -(T - (1 - T)) = -(T + (T - 1)) by ring, stepPoly]
  push_cast
  rw [show (1 + T + (1 - T) : ℂ) = 1 + 1 by ring, Gamma_add_one 1 one_ne_zero, Gamma_one, show (1 + T + (T - 1) : ℂ) = 2 * T by ring]
  field_simp
  ring

/-- The first row moves down, `u = L - T`. -/
theorem amp_down (hy : y.im ≠ 0) {T J L : ℝ} (S0 : ℂ) (hT : 0 < T) (hJ : 0 < T + J) :
    amp (T - 1) J (L + 1) (-(2 * (T + J)) / (2 * T - 1) * S0) y * T = -2 / (2 * T - 1) * stepPoly J (L - T) y * amp T J L S0 y := by
  have n1 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have n2 : (T + J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
  have g1 := Gamma_add_one _ n1
  have g2 := Gamma_add_one _ n2
  have hp := pairGamma_step hy J (L - T)
  have p1 := pairGamma_ne hy J (-(T + L))
  have p2 := pairGamma_ne hy J (L - T + 2)
  have p3 : stepPoly J (L - T) y ≠ 0 := fun h => pairGamma_ne hy J (L - T) (by rw [hp, h, zero_mul])
  rw [amp, amp, fourGamma_eq, fourGamma_eq, show -(T - 1 + (L + 1)) = -(T + L) by ring, show -(T - 1 - (L + 1)) = L - T + 2 by ring,
    show -(T - L) = L - T by ring, hp]
  push_cast
  rw [show (1 + (T - 1) : ℂ) = T by ring, show (1 + T : ℂ) = T + 1 by ring, show (T + 1 + J : ℂ) = T + J + 1 by ring,
    show (T + (L + 1) : ℂ) = T + 1 + L by ring, g1, g2]
  field_simp

/-- **The reflection coefficient of the paper** for `J = r`, `m = -a`: the quotient of the two amplitudes is `Γ(r + x) / Γ(r - x)` divided by the product
of the four quotients `Γ((1 + l + x) / 2) / Γ((1 + l - x) / 2)`, `l = a ± n ± r`. -/
theorem shape_quotient (r a n : ℝ) (x : ℂ) :
    shape r (r - a + n) (r - a - n) (r + x) / shape r (r - a + n) (r - a - n) (r - x) = Gamma (r + x) / Gamma (r - x) *
      ((Gamma ((1 + (a - n + r) - x) / 2) / Gamma ((1 + (a - n + r) + x) / 2)) * (Gamma ((1 + (a - n - r) - x) / 2) / Gamma ((1 + (a - n - r) + x) / 2)) *
      ((Gamma ((1 + (a + n + r) - x) / 2) / Gamma ((1 + (a + n + r) + x) / 2)) *
        (Gamma ((1 + (a + n - r) - x) / 2) / Gamma ((1 + (a + n - r) + x) / 2)))) := by
  simp only [shape, pairGamma]
  push_cast
  have e : ∀ {b c : ℂ}, b = c → Gamma (b / 2) = Gamma (c / 2) := fun h => by rw [h]
  rw [e (show 1 - (r - a + n) + r + (r + x) = 1 + (a - n + r) + x by ring), e (show 1 - (r - a + n) - r + (r + x) = 1 + (a - n - r) + x by ring),
    e (show 1 - (r - a - n) + r + (r + x) = 1 + (a + n + r) + x by ring), e (show 1 - (r - a - n) - r + (r + x) = 1 + (a + n - r) + x by ring),
    e (show 1 - (r - a + n) + r + (r - x) = 1 + (a - n + r) - x by ring), e (show 1 - (r - a + n) - r + (r - x) = 1 + (a - n - r) - x by ring),
    e (show 1 - (r - a - n) + r + (r - x) = 1 + (a + n + r) - x by ring), e (show 1 - (r - a - n) - r + (r - x) = 1 + (a + n - r) - x by ring)]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

end TwoReflections.Left
