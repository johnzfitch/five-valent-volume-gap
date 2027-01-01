/-
"The Other Conserved Quantity" (`conserved.tex`), Lemma "The quartic operator in the middle": the links and the diagonal of the operator `𝒬` as real functions of
`N = (l + c + 1) / 2` and `d = l - c`, up to `K · err A N`.
-/
import ConservedQuantity.MiddleNum

namespace ConservedQuantity.Middle

/-- The square of a link of one pair of spins, `(a² - l²)(l² - m²) / (4 l² - 1)`. -/
noncomputable def lk (a m l : ℝ) : ℝ := (a ^ 2 - l ^ 2) * (l ^ 2 - m ^ 2) / (4 * l ^ 2 - 1)

theorem lk_nonneg {a m l : ℝ} (h1 : |l| ≤ a) (h2 : |m| ≤ |l|) (h3 : 1 ≤ |l|) : 0 ≤ lk a m l := by
  have a1 : l ^ 2 ≤ a ^ 2 := by rw [← sq_abs l]; gcongr
  have a2 : m ^ 2 ≤ l ^ 2 := by rw [← sq_abs l, ← sq_abs m]; gcongr
  have a3 : 1 ≤ l ^ 2 := by rw [← sq_abs l]; exact one_le_pow₀ h3
  unfold lk
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

/-- The sizes of `l` and `c`. -/
theorem size {J N d x : ℝ} (hJ : 0 ≤ J) (hN : 2 + J ≤ N) (hd : |d| ≤ J) (hx : x = N - 1 / 2 + d / 2 ∨ x = N - 1 / 2 - d / 2 ∨ x = N + 1 / 2 - d / 2) :
    N / 2 ≤ x ∧ x ≤ (2 + J) * N := by
  have h1 := abs_le.1 hd
  have h2 : 0 ≤ J * N := by nlinarith
  have h3 : J ≤ J * N := by nlinarith
  rcases hx with rfl | rfl | rfl <;> constructor <;> nlinarith

/-- The radial link: `(l, c) → (l - 1, c - 1)`. -/
theorem radial_near {J : ℝ} (hJ : 0 ≤ J) (m n C h : ℝ) : ∃ K N₀ : ℝ, 0 ≤ K ∧ ∀ A N d : ℝ, N₀ ≤ N → 2 * (3 + J) * N ≤ A → |d| ≤ J →
    |√(lk (A + h) m (N - 1 / 2 + d / 2)) * √(lk (A - h) n (N - 1 / 2 - d / 2)) *
        √(((2 * N - 1) * (2 * N - 1 + 1) - C) * ((2 * N - 1 - 1) * (2 * N - 1) - C)) / A ^ 2 - (N ^ 2 - N + beta m n C)| ≤ K * err A N := by
  obtain ⟨K₁, hK₁, h1⟩ := far_near h (2 + J)
  obtain ⟨K₂, hK₂, h2⟩ := prod4_near J m n C
  set β := beta m n C
  refine ⟨K₁ * (1 + |β|) + 16 * (K₁ + 1) * K₂, 2 + J + 4 * |β| + 2 * |m| + 2 * |n| + |h|, by positivity, fun A N d hN hA hd => ?_⟩
  have q0 := abs_nonneg β
  have q1 := abs_nonneg m
  have q2 := abs_nonneg n
  have q3 := abs_nonneg h
  have hN2 : 2 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hNJ : 2 + J ≤ N := by linarith
  have hNA : N ≤ A := by nlinarith
  have hA0 : 0 < A := by linarith
  obtain ⟨l1, l2⟩ := size hJ hNJ hd (Or.inl rfl)
  obtain ⟨c1, c2⟩ := size hJ hNJ hd (Or.inr (Or.inl rfl))
  obtain ⟨t1, t2⟩ := quad_bounds β (by linarith : 2 + 4 * |β| ≤ N)
  have hden := den_lower hNJ hN2 hd
  have hab : |h| ≤ A / 2 := by nlinarith
  have hab' := abs_le.1 hab
  have h2A : (2 + J) * N ≤ A / 2 := by nlinarith
  set l := N - 1 / 2 + d / 2 with hl
  set c := N - 1 / 2 - d / 2 with hc
  set T := N ^ 2 - N + β with hT
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) t1
  have l0 : 0 ≤ l := by linarith
  have c0 : 0 ≤ c := by linarith
  have X0 : 0 ≤ lk (A + h) m l := lk_nonneg (by rw [abs_of_nonneg l0]; linarith) (by rw [abs_of_nonneg l0]; linarith) (by rw [abs_of_nonneg l0]; linarith)
  have Y0 : 0 ≤ lk (A - h) n c := lk_nonneg (by rw [abs_of_nonneg c0]; linarith) (by rw [abs_of_nonneg c0]; linarith) (by rw [abs_of_nonneg c0]; linarith)
  set FF := ((2 * N - 1) * (2 * N - 1 + 1) - C) * ((2 * N - 1 - 1) * (2 * N - 1) - C) with hFF
  set P := lk (A + h) m l * lk (A - h) n c * FF / A ^ 4 with hP
  have e1 : √(lk (A + h) m l) * √(lk (A - h) n c) * √FF / A ^ 2 = √P := by
    rw [← Real.sqrt_mul X0, ← Real.sqrt_mul (mul_nonneg X0 Y0), hP, Real.sqrt_div' _ (by positivity), show A ^ 4 = (A ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [e1]
  refine sqrt_near hT0 ?_
  have far := h1 A N l c (by linarith) hNA (by rw [abs_of_nonneg l0]; exact l2) (by rw [abs_of_nonneg c0]; exact c2)
  have mid := h2 N d (by linarith) hd
  set E₁ := ((A + h) ^ 2 - l ^ 2) * ((A - h) ^ 2 - c ^ 2) - A ^ 4 with hE₁
  set E₂ := prod4 m n C N d - T ^ 2 * den N d with hE₂
  have hD0 : 0 < den N d := lt_of_lt_of_le (by positivity) hden
  have hDe : den N d = (4 * l ^ 2 - 1) * (4 * c ^ 2 - 1) := rfl
  have hl4 : 4 * l ^ 2 - 1 ≠ 0 := by intro h0; rw [hDe, h0, zero_mul] at hD0; exact lt_irrefl _ hD0
  have hc4 : 4 * c ^ 2 - 1 ≠ 0 := by intro h0; rw [hDe, h0, mul_zero] at hD0; exact lt_irrefl _ hD0
  have e2 : P - T ^ 2 = E₁ / A ^ 4 * (T ^ 2 + E₂ / den N d) + E₂ / den N d := by
    have e3 : P = ((A + h) ^ 2 - l ^ 2) * ((A - h) ^ 2 - c ^ 2) / A ^ 4 * (prod4 m n C N d / den N d) := by
      rw [hP, hDe]; unfold lk prod4; rw [← hl, ← hc, ← hFF]; field_simp
    have e4 : ((A + h) ^ 2 - l ^ 2) * ((A - h) ^ 2 - c ^ 2) / A ^ 4 = 1 + E₁ / A ^ 4 := by rw [hE₁]; field_simp; ring
    have e5 : prod4 m n C N d / den N d = T ^ 2 + E₂ / den N d := by rw [hE₂]; field_simp; ring
    rw [e3, e4, e5]; ring
  have b1 : |E₁ / A ^ 4| ≤ K₁ * (N ^ 2 / A ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < A ^ 4), div_le_iff₀ (by positivity)]
    refine far.trans (le_of_eq ?_); field_simp
  have b2 : |E₂ / den N d| ≤ 4 * K₂ * N := by
    rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    calc _ ≤ K₂ * N ^ 5 := mid
      _ = 4 * K₂ * N * (N ^ 4 / 4) := by ring
      _ ≤ _ := by gcongr
  have b3 : N ^ 2 / A ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by gcongr)
  have b4 : N ≤ 4 * (1 / N) * T := by
    have : 4 * (1 / N) * (N ^ 2 / 4) = N := by field_simp
    calc N = 4 * (1 / N) * (N ^ 2 / 4) := this.symm
      _ ≤ _ := by gcongr
  have b5 : N ^ 2 / A ^ 2 * T ^ 2 ≤ (1 + |β|) * (N ^ 4 / A ^ 2) * T := by
    calc N ^ 2 / A ^ 2 * T ^ 2 = N ^ 2 / A ^ 2 * T * T := by ring
      _ ≤ N ^ 2 / A ^ 2 * ((1 + |β|) * N ^ 2) * T := by gcongr
      _ = _ := by ring
  have hK₂N : 0 ≤ 4 * K₂ * N := by positivity
  rw [e2]
  calc _ ≤ |E₁ / A ^ 4| * (T ^ 2 + |E₂ / den N d|) + |E₂ / den N d| := by
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        rw [abs_mul]; gcongr
        refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_of_nonneg (sq_nonneg T)]
    _ ≤ K₁ * (N ^ 2 / A ^ 2) * (T ^ 2 + 4 * K₂ * N) + 4 * K₂ * N := by gcongr
    _ = K₁ * (N ^ 2 / A ^ 2 * T ^ 2) + K₁ * (4 * K₂ * N) * (N ^ 2 / A ^ 2) + 4 * K₂ * N := by ring
    _ ≤ K₁ * ((1 + |β|) * (N ^ 4 / A ^ 2) * T) + K₁ * (4 * K₂ * N) * 1 + 4 * K₂ * N := by gcongr
    _ = K₁ * (1 + |β|) * (N ^ 4 / A ^ 2) * T + 4 * (K₁ + 1) * K₂ * N := by ring
    _ ≤ K₁ * (1 + |β|) * (N ^ 4 / A ^ 2) * T + 4 * (K₁ + 1) * K₂ * (4 * (1 / N) * T) := by gcongr
    _ = (K₁ * (1 + |β|) * (N ^ 4 / A ^ 2) + 16 * (K₁ + 1) * K₂ * (1 / N)) * T := by ring
    _ ≤ (K₁ * (1 + |β|) * err A N + 16 * (K₁ + 1) * K₂ * err A N) * T := by
        have r1 : 0 ≤ 1 / N := by positivity
        have r2 : 0 ≤ N / A := by positivity
        have r3 : 0 ≤ N ^ 4 / A ^ 2 := by positivity
        have r4 : N ^ 4 / A ^ 2 ≤ err A N := by unfold err; linarith
        have r5 : 1 / N ≤ err A N := by unfold err; linarith
        gcongr
    _ = _ := by ring

theorem quarter_near (m : ℝ) {N x : ℝ} (hN : 2 ≤ N) (hx : N / 2 ≤ x) : |(x ^ 2 - m ^ 2) / (4 * x ^ 2 - 1) - 1 / 4| ≤ (1 + 4 * m ^ 2) * (1 / N) := by
  have hN0 : 0 < N := by linarith
  have h1 : N ≤ 4 * x ^ 2 - 1 := by nlinarith
  have h2 : 0 < 4 * x ^ 2 - 1 := by linarith
  rw [show (x ^ 2 - m ^ 2) / (4 * x ^ 2 - 1) - 1 / 4 = (1 / 4 - m ^ 2) / (4 * x ^ 2 - 1) by
      rw [div_sub' h2.ne']; congr 1; ring, abs_div, abs_of_pos h2, mul_one_div]
  have h3 : |1 / 4 - m ^ 2| ≤ 1 + 4 * m ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg m]
  gcongr

/-- The link that keeps `N`: `(l, c) → (l - 1, c + 1)`, without the factor `√(G(d) G(d - 1))`. -/
theorem opposite_near {J : ℝ} (hJ : 0 ≤ J) (m n h : ℝ) : ∃ K N₀ : ℝ, 0 ≤ K ∧ ∀ A N d : ℝ, N₀ ≤ N → 2 * (3 + J) * N ≤ A → |d| ≤ J →
    |√(lk (A + h) m (N - 1 / 2 + d / 2)) * √(lk (A - h) n (N + 1 / 2 - d / 2)) / A ^ 2 - 1 / 4| ≤ K * err A N := by
  obtain ⟨K₁, hK₁, h1⟩ := far_near h (2 + J)
  set a := 1 + 4 * m ^ 2 with ha
  set b := 1 + 4 * n ^ 2 with hb
  have a0 : 0 ≤ a := by positivity
  have b0 : 0 ≤ b := by positivity
  refine ⟨4 * (K₁ * (1 / 4 + a) * (1 / 4 + b) + (a * (1 / 4 + b) + b)), 2 + J + 2 * |m| + 2 * |n| + |h|, by positivity, fun A N d hN hA hd => ?_⟩
  have q1 := abs_nonneg m
  have q2 := abs_nonneg n
  have q3 := abs_nonneg h
  have hN2 : 2 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hNJ : 2 + J ≤ N := by linarith
  have hNA : N ≤ A := by nlinarith
  have hA0 : 0 < A := by linarith
  obtain ⟨l1, l2⟩ := size hJ hNJ hd (Or.inl rfl)
  obtain ⟨c1, c2⟩ := size hJ hNJ hd (Or.inr (Or.inr rfl))
  have hab' := abs_le.1 (show |h| ≤ A / 2 by nlinarith)
  have h2A : (2 + J) * N ≤ A / 2 := by nlinarith
  set l := N - 1 / 2 + d / 2
  set c := N + 1 / 2 - d / 2
  have l0 : 0 ≤ l := by linarith
  have c0 : 0 ≤ c := by linarith
  have X0 : 0 ≤ lk (A + h) m l := lk_nonneg (by rw [abs_of_nonneg l0]; linarith) (by rw [abs_of_nonneg l0]; linarith) (by rw [abs_of_nonneg l0]; linarith)
  have e1 : √(lk (A + h) m l) * √(lk (A - h) n c) / A ^ 2 = √(lk (A + h) m l * lk (A - h) n c / A ^ 4) := by
    rw [← Real.sqrt_mul X0, Real.sqrt_div' _ (by positivity), show A ^ 4 = (A ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have r1 : 0 ≤ 1 / N := by positivity
  have r2 : 0 ≤ N / A := by positivity
  have r3 : 0 ≤ N ^ 4 / A ^ 2 := by positivity
  have r4 : N ^ 2 / A ^ 2 ≤ err A N := by
    have : N ^ 2 / A ^ 2 ≤ N ^ 4 / A ^ 2 := by gcongr <;> linarith
    unfold err; linarith
  have r5 : 1 / N ≤ err A N := by unfold err; linarith
  have r6 : 1 / N ≤ 1 := (div_le_one hN0).2 (by linarith)
  have u1 := quarter_near m hN2 l1
  have u2 := quarter_near n hN2 c1
  have far := h1 A N l c (by linarith) hNA (by rw [abs_of_nonneg l0]; exact l2) (by rw [abs_of_nonneg c0]; exact c2)
  set E₁ := ((A + h) ^ 2 - l ^ 2) * ((A - h) ^ 2 - c ^ 2) - A ^ 4 with hE₁
  set x := (l ^ 2 - m ^ 2) / (4 * l ^ 2 - 1) - 1 / 4 with hx
  set y := (c ^ 2 - n ^ 2) / (4 * c ^ 2 - 1) - 1 / 4 with hy
  have b1 : |E₁ / A ^ 4| ≤ K₁ * (N ^ 2 / A ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < A ^ 4), div_le_iff₀ (by positivity)]
    refine far.trans (le_of_eq ?_); field_simp
  have e2 : lk (A + h) m l * lk (A - h) n c / A ^ 4 - (1 / 4) ^ 2 = E₁ / A ^ 4 * ((1 / 4 + x) * (1 / 4 + y)) + (x * (1 / 4 + y) + 1 / 4 * y) := by
    have e3 : lk (A + h) m l * lk (A - h) n c / A ^ 4 = (1 + E₁ / A ^ 4) * ((1 / 4 + x) * (1 / 4 + y)) := by
      rw [show 1 + E₁ / A ^ 4 = ((A + h) ^ 2 - l ^ 2) * ((A - h) ^ 2 - c ^ 2) / A ^ 4 by rw [hE₁]; field_simp; ring, hx, hy]
      unfold lk; ring
    rw [e3]; ring
  have x1 : |1 / 4 + x| ≤ 1 / 4 + a := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have : a * (1 / N) ≤ a := mul_le_of_le_one_right a0 r6
    linarith
  have y1 : |1 / 4 + y| ≤ 1 / 4 + b := by
    refine (abs_add_le _ _).trans ?_; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have : b * (1 / N) ≤ b := mul_le_of_le_one_right b0 r6
    linarith
  rw [e1]
  refine sqrt_near (by norm_num) ?_
  rw [e2]
  calc _ ≤ |E₁ / A ^ 4| * (|1 / 4 + x| * |1 / 4 + y|) + (|x| * |1 / 4 + y| + 1 / 4 * |y|) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
        · rw [abs_mul, abs_mul]
        · rw [abs_mul]
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    _ ≤ K₁ * err A N * ((1 / 4 + a) * (1 / 4 + b)) + (a * err A N * (1 / 4 + b) + 1 * (b * err A N)) := by
        have w1 := b1.trans (mul_le_mul_of_nonneg_left r4 hK₁)
        have w2 := u1.trans (mul_le_mul_of_nonneg_left r5 a0)
        have w3 := u2.trans (mul_le_mul_of_nonneg_left r5 b0)
        have := err_nonneg hA0 hN0
        gcongr; norm_num
    _ = _ := by ring

/-- The diagonal, with `S_a = (a² + m² - 1) / 2` and `S_b = (b² + n² - 1) / 2`. -/
theorem diag_near {J : ℝ} (hJ : 0 ≤ J) (m n C h : ℝ) : ∃ K N₀ : ℝ, 0 ≤ K ∧ ∀ A N d Sa Sb : ℝ, N₀ ≤ N → 2 * (3 + J) * N ≤ A → |d| ≤ J →
    Sa = ((A + h) ^ 2 + m ^ 2 - 1) / 2 → Sb = ((A - h) ^ 2 + n ^ 2 - 1) / 2 →
      |8 / A ^ 2 * (1 / 4 * ((N - 1 / 2 + d / 2) * (N - 1 / 2 + d / 2 + 1) - Sa) * ((N - 1 / 2 - d / 2) * (N - 1 / 2 - d / 2 + 1) - Sb) - Sa * Sb / 4) + (C + m ^ 2 + n ^ 2 - 1) -
        (-2 * N ^ 2 + 1 / 2 - 1 / 2 * d ^ 2 + C + m ^ 2 + n ^ 2 - 1)| ≤ K * err A N := by
  set c₁ := (h ^ 2 + m ^ 2 - 1) / 2 with hc₁
  set c₂ := (h ^ 2 + n ^ 2 - 1) / 2 with hc₂
  set L := 2 * (2 + J) ^ 2 with hL
  refine ⟨2 * (L ^ 2 + 2 * |h| * J + (|c₁| + |c₂|) * L), 2 + J, by positivity, fun A N d Sa Sb hN hA hd ha hb => ?_⟩
  have hN2 : 2 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hNA : N ≤ A := by nlinarith
  have hA0 : 0 < A := by linarith
  obtain ⟨l1, l2⟩ := size hJ hN hd (Or.inl rfl)
  obtain ⟨c1, c2⟩ := size hJ hN hd (Or.inr (Or.inl rfl))
  set l := N - 1 / 2 + d / 2 with hl
  set c := N - 1 / 2 - d / 2 with hc
  have sz : ∀ {x : ℝ}, N / 2 ≤ x → x ≤ (2 + J) * N → 0 ≤ x * (x + 1) ∧ x * (x + 1) ≤ L * N ^ 2 := fun {x} h1 h2 => by
    have h3 : x + 1 ≤ 2 * ((2 + J) * N) := by nlinarith
    refine ⟨by nlinarith, ?_⟩
    calc x * (x + 1) ≤ (2 + J) * N * (2 * ((2 + J) * N)) := by gcongr; nlinarith
      _ = _ := by rw [hL]; ring
  obtain ⟨s1, s2⟩ := sz l1 l2
  obtain ⟨s3, s4⟩ := sz c1 c2
  have e1 : 8 / A ^ 2 * (1 / 4 * (l * (l + 1) - Sa) * (c * (c + 1) - Sb) - Sa * Sb / 4) + (C + m ^ 2 + n ^ 2 - 1) -
      (-2 * N ^ 2 + 1 / 2 - 1 / 2 * d ^ 2 + C + m ^ 2 + n ^ 2 - 1) =
      2 / A ^ 2 * (l * (l + 1) * (c * (c + 1)) + 2 * h * d * (N * A) - c₁ * (c * (c + 1)) - c₂ * (l * (l + 1))) := by
    rw [ha, hb, hc₁, hc₂, hl, hc]; field_simp; ring
  have hNN : N ^ 2 ≤ N * A := by rw [pow_two]; gcongr
  have hL0 : 0 ≤ L := by positivity
  have q4 : l * (l + 1) * (c * (c + 1)) ≤ L ^ 2 * N ^ 4 := by
    calc _ ≤ L * N ^ 2 * (L * N ^ 2) := by gcongr
      _ = _ := by ring
  have t2 : |2 * h * d * (N * A)| ≤ 2 * |h| * J * (N * A) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : 0 < N * A)]; gcongr
  have t3 : |c₁ * (c * (c + 1))| ≤ |c₁| * (L * (N * A)) := by
    rw [abs_mul, abs_of_nonneg s3]; exact mul_le_mul_of_nonneg_left (s4.trans (mul_le_mul_of_nonneg_left hNN hL0)) (abs_nonneg _)
  have t4 : |c₂ * (l * (l + 1))| ≤ |c₂| * (L * (N * A)) := by
    rw [abs_mul, abs_of_nonneg s1]; exact mul_le_mul_of_nonneg_left (s2.trans (mul_le_mul_of_nonneg_left hNN hL0)) (abs_nonneg _)
  have t1 : |l * (l + 1) * (c * (c + 1))| ≤ L ^ 2 * N ^ 4 := by rw [abs_of_nonneg (mul_nonneg s1 s3)]; exact q4
  have r1 : 0 ≤ 1 / N := by positivity
  have r2 : 0 ≤ N / A := by positivity
  have r3 : 0 ≤ N ^ 4 / A ^ 2 := by positivity
  have r4 : N ^ 4 / A ^ 2 ≤ err A N := by unfold err; linarith
  have r5 : N / A ≤ err A N := by unfold err; linarith
  rw [e1, abs_mul, abs_of_pos (by positivity : 0 < 2 / A ^ 2)]
  calc _ ≤ 2 / A ^ 2 * (L ^ 2 * N ^ 4 + 2 * |h| * J * (N * A) + |c₁| * (L * (N * A)) + |c₂| * (L * (N * A))) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)
    _ = 2 * (L ^ 2 * (N ^ 4 / A ^ 2) + (2 * |h| * J + (|c₁| + |c₂|) * L) * (N / A)) := by field_simp; ring
    _ ≤ 2 * (L ^ 2 * err A N + (2 * |h| * J + (|c₁| + |c₂|) * L) * err A N) := by gcongr
    _ = _ := by ring

end ConservedQuantity.Middle
