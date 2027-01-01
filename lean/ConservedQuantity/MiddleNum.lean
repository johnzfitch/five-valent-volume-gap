/-
"The Other Conserved Quantity" (`conserved.tex`), Lemma "The quartic operator in the middle": the numbers. With `N = (l + c + 1) / 2`, `d = l - c`, `a = A + h`, `b = A - h`
the links of `(8 / A²) Q` that keep `d` are `N² - N + β + O(1/N + N⁴/A²)`, and the links that keep `N` are `¼ √(G(d) G(d - 1)) + O(1/N + N⁴/A²)`.
-/
import ConservedQuantity.Defs

namespace ConservedQuantity.Middle

open Set

/-- The size of the errors. -/
noncomputable def err (A N : ℝ) : ℝ := 1 / N + N / A + N ^ 4 / A ^ 2

theorem err_nonneg {A N : ℝ} (hA : 0 < A) (hN : 0 < N) : 0 ≤ err A N := by unfold err; positivity

theorem sqrt_near {P T ε : ℝ} (hT : 0 < T) (h : |P - T ^ 2| ≤ ε * T) : |√P - T| ≤ ε := by
  rcases le_or_gt 0 P with hP | hP
  · have h1 : |√P - T| * (√P + T) = |P - T ^ 2| := by
      have h0 : |√P + T| = √P + T := abs_of_nonneg (add_nonneg (Real.sqrt_nonneg P) hT.le)
      rw [← h0, ← abs_mul]; congr 1; nlinarith [Real.sq_sqrt hP]
    have h2 : |√P - T| * T ≤ ε * T := by
      refine le_trans ?_ h
      rw [← h1]; have := Real.sqrt_nonneg P; have := abs_nonneg (√P - T); nlinarith
    exact le_of_mul_le_mul_right h2 hT
  · rw [Real.sqrt_eq_zero_of_nonpos hP.le, zero_sub, abs_neg, abs_of_pos hT]
    rw [abs_of_neg (by nlinarith [sq_nonneg T])] at h
    refine le_of_mul_le_mul_right ?_ hT
    nlinarith

/-- `β = 3/8 - C/4 - (m² + n²)/2`. -/
noncomputable def beta (m n C : ℝ) : ℝ := 3 / 8 - C / 4 - (m ^ 2 + n ^ 2) / 2

/-- The product under the root of the radial link, without the factor of the far end. -/
noncomputable def prod4 (m n C N d : ℝ) : ℝ :=
  ((N - 1 / 2 + d / 2) ^ 2 - m ^ 2) * ((N - 1 / 2 - d / 2) ^ 2 - n ^ 2) * (((2 * N - 1) * (2 * N - 1 + 1) - C) * ((2 * N - 1 - 1) * (2 * N - 1) - C))

noncomputable def den (N d : ℝ) : ℝ := (4 * (N - 1 / 2 + d / 2) ^ 2 - 1) * (4 * (N - 1 / 2 - d / 2) ^ 2 - 1)

/-! The coefficients of the remainder. -/

noncomputable def r00 (m n d : ℝ) : ℝ :=
  d ^ 2*(d ^ 2*(m ^ 2*(-m ^ 2/4 - n ^ 2/2 + 3/8) + n ^ 2*(3/8 - n ^ 2/4) - 9/64) + m ^ 2*(m ^ 2 + 2*n ^ 2 - 3/2) + n ^ 2*(n ^ 2 - 3/2) + 9/16)

noncomputable def r01 (m n d : ℝ) : ℝ :=
  d*(d*(d ^ 2*(-m ^ 2/4 - n ^ 2/4 + 1/16) + 3*m ^ 2/2 + 3*n ^ 2/2 - 1/2) + m ^ 2 - n ^ 2) + m ^ 2*(1/2 - 2*n ^ 2) + n ^ 2/2 - 1/8

noncomputable def r02 (m n d : ℝ) : ℝ :=
  d*(d*(-m ^ 2/4 - n ^ 2/4 + 1/8) - m ^ 2/2 + n ^ 2/2) + m ^ 2*(n ^ 2 - 1/4) - n ^ 2/4 + 1/16

noncomputable def r10 (m n d : ℝ) : ℝ :=
  d*(d*(d ^ 2*(-m ^ 2 - n ^ 2 + 1/2) + m ^ 2*(-2*m ^ 2 - 4*n ^ 2 + 8) + n ^ 2*(8 - 2*n ^ 2) - 29/8) + 2*m ^ 2 - 2*n ^ 2) + m ^ 2*(1 - 4*n ^ 2) + n ^ 2 - 1/4

noncomputable def r11 (m n d : ℝ) : ℝ :=
  d*(d*(-4*m ^ 2 - 4*n ^ 2 + 3/2) - 6*m ^ 2 + 6*n ^ 2) + m ^ 2*(8*n ^ 2 - 4) - 4*n ^ 2 + 3/2

noncomputable def r12 (m n d : ℝ) : ℝ :=
  d*(m ^ 2 - n ^ 2) + m ^ 2 + n ^ 2 - 1/2

noncomputable def r20 (m n d : ℝ) : ℝ :=
  d*(d*(d ^ 2*(m ^ 2 + n ^ 2 - 1/2) + m ^ 2*(2*m ^ 2 + 4*n ^ 2 - 20) + n ^ 2*(2*n ^ 2 - 20) + 77/8) - 14*m ^ 2 + 14*n ^ 2) + m ^ 2*(-4*m ^ 2 + 12*n ^ 2 - 3) + n ^
    2*(-4*n ^ 2 - 3) + 1

noncomputable def r21 (m n d : ℝ) : ℝ :=
  d*(d*(4*m ^ 2 + 4*n ^ 2 - 3/2) + 12*m ^ 2 - 12*n ^ 2) + m ^ 2*(8 - 8*n ^ 2) + 8*n ^ 2 - 9/2

noncomputable def r22 (m n _d : ℝ) : ℝ :=
  -m ^ 2 - n ^ 2 + 1/2

noncomputable def r30 (m n d : ℝ) : ℝ :=
  d*(d*(24*m ^ 2 + 24*n ^ 2 - 12) + 36*m ^ 2 - 36*n ^ 2) + m ^ 2*(8*m ^ 2 - 16*n ^ 2 + 4) + n ^ 2*(8*n ^ 2 + 4) - 3/2

noncomputable def r31 (m n d : ℝ) : ℝ :=
  d*(-8*m ^ 2 + 8*n ^ 2) - 8*m ^ 2 - 8*n ^ 2 + 6

noncomputable def r40 (m n d : ℝ) : ℝ :=
  d*(d*(-12*m ^ 2 - 12*n ^ 2 + 6) - 40*m ^ 2 + 40*n ^ 2) + m ^ 2*(-4*m ^ 2 + 8*n ^ 2 - 2) + n ^ 2*(-4*n ^ 2 - 2) + 3/4

noncomputable def r41 (m n _d : ℝ) : ℝ :=
  4*m ^ 2 + 4*n ^ 2 - 3

noncomputable def r50 (m n d : ℝ) : ℝ :=
  d*(16*m ^ 2 - 16*n ^ 2)

noncomputable def remPoly (m n C d x : ℝ) : ℝ :=
  (r00 m n d + r01 m n d * C ^ 1 + r02 m n d * C ^ 2) * x ^ 5 +
    (r10 m n d + r11 m n d * C ^ 1 + r12 m n d * C ^ 2) * x ^ 4 +
    (r20 m n d + r21 m n d * C ^ 1 + r22 m n d * C ^ 2) * x ^ 3 +
    (r30 m n d + r31 m n d * C ^ 1) * x ^ 2 +
    (r40 m n d + r41 m n d * C ^ 1) * x ^ 1 +
    (r50 m n d) * x ^ 0

theorem prod4_eq (m n C d : ℝ) {N : ℝ} (hN : N ≠ 0) : prod4 m n C N d - (N ^ 2 - N + beta m n C) ^ 2 * den N d = N ^ 5 * remPoly m n C d (1 / N) := by
  unfold prod4 beta den remPoly r00 r01 r02 r10 r11 r12 r20 r21 r22 r30 r31 r40 r41 r50; field_simp; ring

theorem prod4_near (J m n C : ℝ) : ∃ K, 0 ≤ K ∧ ∀ N d : ℝ, 1 ≤ N → |d| ≤ J → |prod4 m n C N d - (N ^ 2 - N + beta m n C) ^ 2 * den N d| ≤ K * N ^ 5 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-J) J ×ˢ Icc (0 : ℝ) 1)).exists_bound_of_continuousOn (f := fun q : ℝ × ℝ => remPoly m n C q.1 q.2)
    (by unfold remPoly r00 r01 r02 r10 r11 r12 r20 r21 r22 r30 r31 r40 r41 r50; fun_prop)
  refine ⟨|K|, abs_nonneg _, fun N d hN hd => ?_⟩
  have hN0 : 0 < N := by linarith
  have h1 := hK (d, 1 / N) ⟨abs_le.1 hd, by positivity, (div_le_one hN0).2 hN⟩
  rw [prod4_eq m n C d hN0.ne', abs_mul, abs_of_pos (by positivity : 0 < N ^ 5), mul_comm]
  exact mul_le_mul_of_nonneg_right (h1.trans (le_abs_self K)) (by positivity)

/-- The factor of the far end. -/
theorem far_near (h L : ℝ) : ∃ K, 0 ≤ K ∧ ∀ A N l c : ℝ, 1 ≤ N → N ≤ A → |l| ≤ L * N → |c| ≤ L * N →
    |((A + h) ^ 2 - l ^ 2) * ((A - h) ^ 2 - c ^ 2) - A ^ 4| ≤ K * (N ^ 2 * A ^ 2) := by
  refine ⟨2 * h ^ 2 + h ^ 4 + 2 * ((1 + |h|) ^ 2 * L ^ 2) + L ^ 4, by positivity, fun A N l c hN hA hl hc => ?_⟩
  have hN0 : 0 < N := by linarith
  have hA1 : 1 ≤ A := hN.trans hA
  have hA0 : 0 < A := by linarith
  have a1 : |A + h| ≤ (1 + |h|) * A := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_pos hA0]; nlinarith [abs_nonneg h]
  have a2 : |A - h| ≤ (1 + |h|) * A := by
    refine (abs_sub _ _).trans ?_; rw [abs_of_pos hA0]; nlinarith [abs_nonneg h]
  have sq : ∀ {x y : ℝ}, |x| ≤ y → x ^ 2 ≤ y ^ 2 := fun h => by rw [← sq_abs]; gcongr
  have b1 := sq a1
  have b2 := sq a2
  have b3 := sq hl
  have b4 := sq hc
  have hNA : N ^ 2 ≤ A ^ 2 := by gcongr
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
  have c1 : (A + h) ^ 2 * c ^ 2 ≤ (1 + |h|) ^ 2 * L ^ 2 * (N ^ 2 * A ^ 2) := by
    calc _ ≤ ((1 + |h|) * A) ^ 2 * (L * N) ^ 2 := by gcongr
      _ = _ := by ring
  have c2 : (A - h) ^ 2 * l ^ 2 ≤ (1 + |h|) ^ 2 * L ^ 2 * (N ^ 2 * A ^ 2) := by
    calc _ ≤ ((1 + |h|) * A) ^ 2 * (L * N) ^ 2 := by gcongr
      _ = _ := by ring
  have c3 : l ^ 2 * c ^ 2 ≤ L ^ 4 * (N ^ 2 * A ^ 2) := by
    calc _ ≤ (L * N) ^ 2 * (L * N) ^ 2 := by gcongr
      _ = L ^ 4 * (N ^ 2 * N ^ 2) := by ring
      _ ≤ _ := by gcongr
  have c4 : h ^ 2 * A ^ 2 ≤ h ^ 2 * (N ^ 2 * A ^ 2) := by
    gcongr; nlinarith [sq_nonneg A]
  have c5 : h ^ 4 ≤ h ^ 4 * (N ^ 2 * A ^ 2) := le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hN2 hA2)
  have p1 : 0 ≤ (A + h) ^ 2 * c ^ 2 := by positivity
  have p2 : 0 ≤ (A - h) ^ 2 * l ^ 2 := by positivity
  have p3 : 0 ≤ l ^ 2 * c ^ 2 := by positivity
  have p4 : 0 ≤ h ^ 2 * A ^ 2 := by positivity
  have p5 : 0 ≤ h ^ 4 := by positivity
  rw [show ((A + h) ^ 2 - l ^ 2) * ((A - h) ^ 2 - c ^ 2) - A ^ 4 = -(2 * (h ^ 2 * A ^ 2)) + h ^ 4 - (A + h) ^ 2 * c ^ 2 - (A - h) ^ 2 * l ^ 2 + l ^ 2 * c ^ 2 by ring, abs_le]
  constructor <;> nlinarith

/-- `T = N² - N + β` is comparable with `N²`. -/
theorem quad_bounds (β : ℝ) {N : ℝ} (hN : 2 + 4 * |β| ≤ N) : N ^ 2 / 4 ≤ N ^ 2 - N + β ∧ N ^ 2 - N + β ≤ (1 + |β|) * N ^ 2 := by
  have h0 := abs_nonneg β
  have h1 := neg_abs_le β
  have h2 := le_abs_self β
  have hN2 : 2 ≤ N := by linarith
  constructor <;> nlinarith

theorem den_lower {J N d : ℝ} (hN : 2 + J ≤ N) (hN2 : 2 ≤ N) (hd : |d| ≤ J) : N ^ 4 / 4 ≤ den N d := by
  have h1 := abs_le.1 hd
  have a1 : N / 2 ≤ N - 1 / 2 + d / 2 := by linarith
  have a2 : N / 2 ≤ N - 1 / 2 - d / 2 := by linarith
  have b1 : N ^ 2 / 2 ≤ 4 * (N - 1 / 2 + d / 2) ^ 2 - 1 := by nlinarith
  have b2 : N ^ 2 / 2 ≤ 4 * (N - 1 / 2 - d / 2) ^ 2 - 1 := by nlinarith
  unfold den
  calc N ^ 4 / 4 = N ^ 2 / 2 * (N ^ 2 / 2) := by ring
    _ ≤ _ := mul_le_mul b1 b2 (by positivity) (le_trans (by positivity) b1)

end ConservedQuantity.Middle
