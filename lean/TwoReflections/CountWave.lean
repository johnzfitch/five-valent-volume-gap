/-
"Two Reflections at Fixed Common Spin": the eigenvectors at the fixed levels are explicit waves.
-/
import TwoReflections.CountGap
import TwoReflections.ModeSquare
import TwoReflections.ModeSpan

namespace TwoReflections.Count

open Filter Topology Finset HalfStrip PhaseRule VolumeGap

variable {S m dn : ℕ} {lam : ℤ}

/-- The passage from a vector `W` to a vector `V` with the norm `√T` up to `O(1)`. -/
lemma change_vector {ι : Type*} [Fintype ι] {u W V : ι → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1) {T c ε : ℝ} (hT : 0 < T) (hW : 0 < ∑ i, ‖W i‖ ^ 2)
    (h1 : ∑ i, ‖W i - V i‖ ^ 2 ≤ c) (h2 : |∑ i, ‖W i‖ ^ 2 - T| ≤ c)
    (h3 : ∑ i, ‖u i - ζ * (((√(∑ i, ‖W i‖ ^ 2))⁻¹ : ℝ) * W i)‖ ^ 2 ≤ ε) :
    ∑ i, ‖u i - ζ * (((√T)⁻¹ : ℝ) * V i)‖ ^ 2 ≤ 2 * ε + 4 * c / T + 4 * c ^ 2 / T ^ 2 := by
  set N := ∑ i, ‖W i‖ ^ 2 with hN
  have hs : 0 < √N := Real.sqrt_pos.2 hW
  have ht : 0 < √T := Real.sqrt_pos.2 hT
  have hs2 : √N ^ 2 = N := Real.sq_sqrt hW.le
  have ht2 : √T ^ 2 = T := Real.sq_sqrt hT.le
  have two : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have pt : ∀ i, ‖u i - ζ * (((√T)⁻¹ : ℝ) * V i)‖ ^ 2 ≤ 2 * ‖u i - ζ * (((√N)⁻¹ : ℝ) * W i)‖ ^ 2 + 4 / T * ‖W i - V i‖ ^ 2 + 4 * ((√N)⁻¹ - (√T)⁻¹) ^ 2 * ‖W i‖ ^ 2 := fun i => by
    have e : u i - ζ * (((√T)⁻¹ : ℝ) * V i) = (u i - ζ * (((√N)⁻¹ : ℝ) * W i)) + ζ * (((√T)⁻¹ : ℝ) * (W i - V i) + (((√N)⁻¹ - (√T)⁻¹ : ℝ) : ℂ) * W i) := by push_cast; ring
    have b1 := two (u i - ζ * (((√N)⁻¹ : ℝ) * W i)) (ζ * (((√T)⁻¹ : ℝ) * (W i - V i) + (((√N)⁻¹ - (√T)⁻¹ : ℝ) : ℂ) * W i))
    have b2 := two (((√T)⁻¹ : ℝ) * (W i - V i)) ((((√N)⁻¹ - (√T)⁻¹ : ℝ) : ℂ) * W i)
    rw [norm_mul ζ, hζ, one_mul, ← e] at b1
    rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inv_pow, ht2] at b2
    have b3 : 4 / T * ‖W i - V i‖ ^ 2 = 2 * (2 * (T⁻¹ * ‖W i - V i‖ ^ 2)) := by ring
    linarith
  refine (sum_le_sum fun i _ => pt i).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← hN]
  have h4 : 4 / T * ∑ i, ‖W i - V i‖ ^ 2 ≤ 4 * c / T := by rw [div_mul_eq_mul_div]; gcongr
  have h5 : 4 * ((√N)⁻¹ - (√T)⁻¹) ^ 2 * N ≤ 4 * c ^ 2 / T ^ 2 := by
    have e1 : ((√N)⁻¹ - (√T)⁻¹) ^ 2 * N = (√T - √N) ^ 2 / T := by
      nth_rewrite 2 [← hs2]
      nth_rewrite 3 [← ht2]
      field_simp
    have e2 : (√T - √N) ^ 2 * T ≤ c ^ 2 := by
      have k1 : (√T - √N) * (√T + √N) = T - N := by linear_combination ht2 - hs2
      have k2 : (T - N) ^ 2 ≤ c ^ 2 := by rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      rw [← k1, mul_pow] at k2
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) k2
      nlinarith
    rw [mul_assoc, e1, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ hT (by positivity)]
    nlinarith
  linarith

/-- The powers of the logarithm in the error. -/
lemma eventually_log (n : ℕ) : ∀ᶠ L : ℝ in atTop, (L ^ n) ^ 2 * Real.exp (-(1 / 4 * L)) ≤ 1 := by
  filter_upwards [eventually_small 1 (n * 2) (show (0 : ℝ) < 1 / 4 by norm_num) one_pos, eventually_gt_atTop 0] with L h h0
  rw [one_mul, lt_div_iff₀ (by positivity), pow_mul] at h
  linarith

lemma profile_bound (S R : ℕ) : ∃ B : ℝ, ∀ n, ‖((Left.profile S R n : ℤ) : ℂ)‖ ≤ B := by
  refine ⟨∑ n ∈ (((1 + Polynomial.X : Polynomial ℤ) ^ ((S + R) / 2) * (1 - Polynomial.X) ^ ((S - R) / 2)).support), ‖((Left.profile S R n : ℤ) : ℂ)‖, fun n => ?_⟩
  by_cases h : n ∈ (((1 + Polynomial.X : Polynomial ℤ) ^ ((S + R) / 2) * (1 - Polynomial.X) ^ ((S - R) / 2)).support)
  · exact single_le_sum (f := fun n => ‖((Left.profile S R n : ℤ) : ℂ)‖) (fun _ _ => norm_nonneg _) h
  · have : Left.profile S R n = 0 := Polynomial.notMem_support_iff.1 h
    rw [this, Int.cast_zero, norm_zero]
    exact sum_nonneg fun _ _ => norm_nonneg _

/-- The rate of the level in real numbers. -/
lemma level_rate {M C μ y : ℝ} (hM0 : 0 < M) (hC : 0 ≤ C) (h : |μ - 2 * M * y| ≤ √((2 * M) ^ 2 * (300 * C * (1 / √M)))) :
    |μ / (2 * M) - y| ≤ (300 * C + 1) * M ^ (-(1 / 4) : ℝ) := by
  have h2M : 0 < 2 * M := by linarith
  have hq : 1 / √M = M ^ (-(1 / 2) : ℝ) := by rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hM0.le]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq h2M.le] at h
  have k2 : √(300 * C * (1 / √M)) ≤ (300 * C + 1) * M ^ (-(1 / 4) : ℝ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have k3 : (M ^ (-(1 / 4) : ℝ)) ^ 2 = 1 / √M := by rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; norm_num
    rw [mul_pow, k3]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have k4 : μ / (2 * M) - y = (μ - 2 * M * y) / (2 * M) := by field_simp
  rw [k4, abs_div, abs_of_pos h2M, div_le_iff₀ h2M, mul_comm _ (2 * M)]
  exact h.trans (mul_le_mul_of_nonneg_left k2 h2M.le)

/-- The rate of the eigenvector in real numbers. -/
lemma vector_rate {M C a : ℝ} {n : ℕ} (hM0 : 0 < M) (ha : 0 < a) (hL : 0 < Real.log M) (hC : 0 ≤ C) (hl : (Real.log M ^ n) ^ 2 * Real.exp (-(1 / 4 * Real.log M)) ≤ 1) :
    2 * (√((2 * M) ^ 2 * (300 * C * (1 / √M))) / (2 * M * (a / Real.log M ^ n))) ^ 2 ≤ 600 * C / a ^ 2 * M ^ (-(1 / 4) : ℝ) := by
  rw [div_pow, Real.sq_sqrt (by positivity)]
  have e1 : M ^ (-(1 / 4) : ℝ) = Real.exp (-(1 / 4 * Real.log M)) := by rw [Real.rpow_def_of_pos hM0]; ring_nf
  have e2 : 1 / √M = M ^ (-(1 / 4) : ℝ) * M ^ (-(1 / 4) : ℝ) := by rw [← Real.rpow_add hM0, Real.sqrt_eq_rpow, one_div (M ^ _), ← Real.rpow_neg hM0.le]; norm_num
  have hx : 0 < M ^ (-(1 / 4) : ℝ) := by positivity
  rw [← e1] at hl
  rw [e2]
  generalize M ^ (-(1 / 4) : ℝ) = t at *
  have e3 : 2 * ((2 * M) ^ 2 * (300 * C * (t * t)) / (2 * M * (a / Real.log M ^ n)) ^ 2) = 600 * C / a ^ 2 * t * ((Real.log M ^ n) ^ 2 * t) := by
    field_simp; ring
  rw [e3]
  exact mul_le_of_le_one_right (by positivity) hl

/-- **The wave of a level**, with all the estimates; the residual is at the prediction `2 M R p`. -/
theorem Good.wave {e : ℕ → {q // IsFixedRecord S q}} (H : Good S m dn lam e) (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn)
    (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ B₀ : ℕ, ∀ x y z w : ℕ, HasPattern m dn lam x y z w →
      B₀ ≤ secondSmallest x y z w → ∀ M : ℝ, M = secondSmallest x y z w + 1 → 1 ≤ Real.log M ∧ ∃ p ∈ Set.Ioo (0 : ℝ) 1,
        p * Real.log M - 2 * gammaPhase (S / 2) p + phase (triple m dn lam) ((e i).1.1 / 2) p = Real.pi * ((e i).1.2 + 1 - delta m dn lam (e i).1.1 / 2) ∧
        predictedLevel S m dn lam M i = (e i).1.1 * p ∧ pred S m dn lam (Real.log M) (e i) = (e i).1.1 * p ∧
        |level (gridMatrix 2 2 S x y z w) i / (2 * M) - (e i).1.1 * p| ≤ C * M ^ (-(1 / 4) : ℝ) ∧
        ∃ W : ℤ × ℤ → ℂ, (∀ s ∈ gridSite S x y z w, ‖W s - Mode.flat S (e i).1.1 lam p M s‖ ^ 2 ≤ C * (1 / Mode.row s ^ 2 + 1 / M)) ∧
          (∀ s ∈ gridSite S x y z w, ‖W s - Mode.flat S (e i).1.1 lam p M s‖ ^ 2 ≤ C * (Mode.row s ^ (-(5 / 2) : ℝ) + 1 / M)) ∧
          ∑ s : gridSite S x y z w, ‖∑ s' : gridSite S x y z w, (gridMatrix 2 2 S x y z w s s' : ℂ) * W s' - ((2 * M * ((e i).1.1 * p) : ℝ) : ℂ) * W s‖ ^ 2 ≤
            (2 * M) ^ 2 * (C * M ^ (-(1 / 2) : ℝ)) ∧
          ∑ s : gridSite S x y z w, ‖W s - Mode.flat S (e i).1.1 lam p M s‖ ^ 2 ≤ C ∧
          0 < ∑ s : gridSite S x y z w, ‖W s‖ ^ 2 ∧
          |∑ s : gridSite S x y z w, ‖W s‖ ^ 2 - 2 * Mode.kappa S (e i).1.1 * Real.log M| ≤ C ∧
          ∀ u : gridSite S x y z w → ℂ, (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = level (gridMatrix 2 2 S x y z w) i * u s) →
            ∑ s, ‖u s‖ ^ 2 = 1 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
              ∑ s, ‖u s - ζ * (((√(∑ s : gridSite S x y z w, ‖W s‖ ^ 2))⁻¹ : ℝ) * W s)‖ ^ 2 ≤ C * M ^ (-(1 / 4) : ℝ) := by
  obtain ⟨n, a, ha, hg⟩ := H.gap i
  obtain ⟨C, F, K, hC, B₁, hQ⟩ := Mode.quasi_mode_vector hS hn hpar hmn (e i).2
  obtain ⟨B, hB⟩ := profile_bound S (e i).1.1
  set D : ℝ := S + 2 * m + 2 * dn + |(lam : ℝ)| + 1 with hD
  have hK' := Mode.kappa_pos S (e i).1.1
  have hD0 : 1 ≤ D := by
    rw [hD]; linarith [abs_nonneg (lam : ℝ), (Nat.cast_nonneg S : (0 : ℝ) ≤ S), (Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg dn : (0 : ℝ) ≤ dn)]
  have hz := Mode.zz_nonneg
  set c1 : ℝ := 2 * (F + K + B * 2) ^ 2 with hc1
  set c2 : ℝ := c1 * ((S + 1) * (16 * Mode.zz + 9)) with hc2
  set c3 : ℝ := (F + K + B * 2) ^ 2 * ((S + 1) * 32) + Mode.kappa S (e i).1.1 * (168 * (2 * m + dn + 2 * S + 2 + 2 * D)) with hc3
  set c4 : ℝ := 600 * C / a ^ 2 with hc4
  have p1 : 0 ≤ c1 := by positivity
  have p2 : 0 ≤ c2 := by positivity
  have p3 : 0 ≤ c3 := by positivity
  have p4 : 0 ≤ c4 := by positivity
  have hsize : Tendsto (size) (patt m dn lam) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left))
  have p5 : 0 ≤ 300 * C + 1 := by positivity
  refine ⟨c1 + c2 + c3 + c4 + (300 * C + 1), by positivity, ?_⟩
  obtain ⟨B₀, h⟩ := eventually_patt.1 (((hg.and (tendsto_len.eventually (eventually_log n))).and (tendsto_len.eventually_ge_atTop 1)).and
    (hsize.eventually_ge_atTop (10 * D + 2 * m + dn + 16)))
  refine ⟨max B₀ B₁, fun x y z w hp hs M hM => ?_⟩
  obtain ⟨⟨⟨⟨hL0, g1, g2, g3, j₀, g0, g4⟩, hl⟩, hL1⟩, hbig⟩ := h x y z w hp ((le_max_left _ _).trans hs)
  obtain ⟨p, hp0, -, heq, g, b, b', b'', E, q1, q2⟩ := hQ x y z w hp ((le_max_right _ _).trans hs) _ rfl
  have hcast : ((secondSmallest x y z w + 1 : ℕ) : ℝ) = M := by rw [hM]; push_cast; ring
  have hsz : size (x, y, z, w) = M := hM.symm
  have P := Mode.pat_of_pattern (S := S) hp
  rw [hcast, ← hD] at P
  rw [hcast] at heq E q1 q2
  rw [hsz] at hL0 g1 g2 g3 hl hL1 hbig
  simp only [hsz] at g0 g4
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hdn0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hM16 : 16 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hy := g2 _ ⟨p, hp0, rfl, heq⟩
  have hq2 : 1 / √M = M ^ (-(1 / 2) : ℝ) := by rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hM0.le]
  have hg0 : 0 < 2 * M * (a / Real.log M ^ n) := by positivity
  have hres : ∑ s : gridSite S x y z w, ‖∑ s' : gridSite S x y z w, (gridMatrix 2 2 S x y z w s s' : ℂ) * Mode.mode S m dn (e i).1.1 lam p M g b s' -
      ((2 * M * ((e i).1.1 * p) : ℝ) : ℂ) * Mode.mode S m dn (e i).1.1 lam p M g b s‖ ^ 2 ≤
        √((2 * M) ^ 2 * (300 * C * (1 / √M))) ^ 2 * ∑ s : gridSite S x y z w, ‖Mode.mode S m dn (e i).1.1 lam p M g b s‖ ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    refine q2.trans ?_
    have h5 := mul_le_mul_of_nonneg_left q1 (show 0 ≤ (2 * M) ^ 2 * (300 * C * (1 / √M)) by positivity)
    linarith
  refine ⟨hL1, p, hp0, heq, g1.trans hy.symm, hy.symm, ?_, Mode.mode S m dn (e i).1.1 lam p M g b, fun s hs' => ?_, fun s hs' => ?_, ?_, ?_, by linarith, ?_, fun u hu hu1 => ?_⟩
  · rw [← hy] at g3 g4
    have k1 := Mode.level_near (gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := x) (a₃ := y) (a₄ := z) (a₅ := w)) (by linarith) (Real.sqrt_nonneg _) hres g0 g4 g3
    exact (level_rate hM0 hC k1).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · refine (Mode.mode_close hn hS hp hp0.1 hM16 hB E hs').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hN0 : 0 < Mode.row s := by obtain ⟨-, -, -, -, -, -, -, hr⟩ := Mode.site_facts hS hs'; linarith
    exact (Mode.mode_close_strong hn hS hp hp0.1 hM16 hB E hs').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · rw [← hq2]
    exact q2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity))
  · exact (Mode.mode_flat hn hS hp P hp0.1 hM16 (by linarith) hB E).trans (by rw [← hc1, ← hc2]; linarith)
  · have k1 := Mode.mode_norm hn hS hp P hp0.1 hM16 (by linarith) hB E
    have k2 := Mode.flat_norm hn hS hp P (by linarith) (e i).2.1 (e i).2.2.1 (e i).2.2.2 hp0.1 hp0.2.le
    refine (abs_sub_le _ _ _).trans ((add_le_add k1 k2).trans ?_)
    rw [← hc3]; linarith
  · rw [← hy] at g3 g4
    obtain ⟨ζ, z1, z2⟩ := Mode.near_eigenvector (gridMatrix_isHermitian (α := 2) (β := 2) (S := S) (a₂ := x) (a₃ := y) (a₄ := z) (a₅ := w))
      (W := fun s => Mode.mode S m dn (e i).1.1 lam p M g b s) (u := u) (t := 2 * M * ((e i).1.1 * p)) (ε := √((2 * M) ^ 2 * (300 * C * (1 / √M))))
      (μ := level (gridMatrix 2 2 S x y z w) i) (by linarith) hg0 (Real.sqrt_nonneg _) hres g4 g3 hu hu1
    refine ⟨ζ, z1, z2.trans ?_⟩
    exact (vector_rate hM0 ha (by linarith) hC hl).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- **The wave.** The records are numbered so that the level `i` belongs to the record `e i`. Every unit vector at this level is, up to a factor of modulus one, the
normalised vector `W` up to `O(M^{-1/8})`; at each site `W` is the explicit wave `flat` up to `O(1 / N + M^{-1/2})`, and the square of its norm is `2 κ log M + O(1)`. -/
theorem fixed_wave (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ e : ℕ → {q // IsFixedRecord S q}, Function.Bijective e ∧ ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∃ B₀ : ℕ, ∀ x y z w : ℕ, HasPattern m dn lam x y z w →
      B₀ ≤ secondSmallest x y z w → ∀ M : ℝ, M = secondSmallest x y z w + 1 → 1 ≤ Real.log M ∧ ∃ p ∈ Set.Ioo (0 : ℝ) 1,
        p * Real.log M - 2 * gammaPhase (S / 2) p + phase (triple m dn lam) ((e i).1.1 / 2) p = Real.pi * ((e i).1.2 + 1 - delta m dn lam (e i).1.1 / 2) ∧
        predictedLevel S m dn lam M i = (e i).1.1 * p ∧
        ∃ W : ℤ × ℤ → ℂ, (∀ s ∈ gridSite S x y z w, ‖W s - Mode.flat S (e i).1.1 lam p M s‖ ^ 2 ≤ C * (1 / Mode.row s ^ 2 + 1 / M)) ∧
          ∑ s : gridSite S x y z w, ‖W s - Mode.flat S (e i).1.1 lam p M s‖ ^ 2 ≤ C ∧
          0 < ∑ s : gridSite S x y z w, ‖W s‖ ^ 2 ∧
          |∑ s : gridSite S x y z w, ‖W s‖ ^ 2 - 2 * Mode.kappa S (e i).1.1 * Real.log M| ≤ C ∧
          ∀ u : gridSite S x y z w → ℂ, (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = level (gridMatrix 2 2 S x y z w) i * u s) →
            ∑ s, ‖u s‖ ^ 2 = 1 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
              ∑ s, ‖u s - ζ * (((√(∑ s : gridSite S x y z w, ‖W s‖ ^ 2))⁻¹ : ℝ) * W s)‖ ^ 2 ≤ C * M ^ (-(1 / 4) : ℝ) := by
  obtain ⟨e, H⟩ := exists_gap (m := m) (lam := lam) hS hn hpar hmn
  refine ⟨e, H.1, fun i => ?_⟩
  obtain ⟨C, hC, B₀, h⟩ := H.wave hS hn hpar hmn i
  refine ⟨C, hC, B₀, fun x y z w hp hs M hM => ?_⟩
  obtain ⟨h1, p, h2, h3, h4, -, -, W, h5, -, -, h6⟩ := h x y z w hp hs M hM
  exact ⟨h1, p, h2, h3, h4, W, h5, h6⟩

/-- **The explicit wave.** Every unit vector at the level `i` is, up to a factor of modulus one, the vector `flat / √(2 κ log M)` up to `O((log M)^{-1/2})`. -/
theorem fixed_wave_explicit (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ e : ℕ → {q // IsFixedRecord S q}, Function.Bijective e ∧ ∀ i, ∃ C : ℝ, ∃ B₀ : ℕ, ∀ x y z w : ℕ, HasPattern m dn lam x y z w →
      B₀ ≤ secondSmallest x y z w → ∀ M : ℝ, M = secondSmallest x y z w + 1 → ∃ p ∈ Set.Ioo (0 : ℝ) 1,
        p * Real.log M - 2 * gammaPhase (S / 2) p + phase (triple m dn lam) ((e i).1.1 / 2) p = Real.pi * ((e i).1.2 + 1 - delta m dn lam (e i).1.1 / 2) ∧
        predictedLevel S m dn lam M i = (e i).1.1 * p ∧
          ∀ u : gridSite S x y z w → ℂ, (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = level (gridMatrix 2 2 S x y z w) i * u s) →
            ∑ s, ‖u s‖ ^ 2 = 1 → ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
              ∑ s, ‖u s - ζ * (((√(2 * Mode.kappa S (e i).1.1 * Real.log M))⁻¹ : ℝ) * Mode.flat S (e i).1.1 lam p M s)‖ ^ 2 ≤ C / Real.log M := by
  obtain ⟨e, he, h⟩ := fixed_wave (m := m) (lam := lam) hS hn hpar hmn
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨C, hC, B₀, h⟩ := h i
  have hκ := Mode.kappa_pos S (e i).1.1
  refine ⟨8 * C + 4 * C + 4 * C ^ 2, B₀, fun x y z w hp hs M hM => ?_⟩
  obtain ⟨hL, p, hp0, h1, h2, W, -, w2, w3, w4, w5⟩ := h x y z w hp hs M hM
  refine ⟨p, hp0, h1, h2, fun u hu hu1 => ?_⟩
  obtain ⟨ζ, z1, z2⟩ := w5 u hu hu1
  have hL0 : 0 < Real.log M := by linarith
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨ζ, z1, (change_vector z1 (by positivity) w3 w2 w4 z2).trans ?_⟩
  have t1 : M ^ (-(1 / 4) : ℝ) ≤ 4 / Real.log M := by
    have : Real.log M / 4 ≤ M ^ (1 / 4 : ℝ) := by
      have := Real.add_one_le_exp (Real.log M / 4)
      rw [Real.rpow_def_of_pos hM0, mul_one_div]; linarith
    rw [Real.rpow_neg hM0.le, inv_eq_one_div, div_le_div_iff₀ (by positivity) hL0]
    linarith
  have t2 : Real.log M ≤ 2 * Mode.kappa S (e i).1.1 * Real.log M := by nlinarith
  have t3 : 4 * C / (2 * Mode.kappa S (e i).1.1 * Real.log M) ≤ 4 * C / Real.log M := div_le_div_of_nonneg_left (by positivity) hL0 t2
  have t4 : 4 * C ^ 2 / (2 * Mode.kappa S (e i).1.1 * Real.log M) ^ 2 ≤ 4 * C ^ 2 / Real.log M := by
    refine div_le_div_of_nonneg_left (by positivity) hL0 ?_
    nlinarith
  have t5 := mul_le_mul_of_nonneg_left t1 hC
  have t6 : (8 * C + 4 * C + 4 * C ^ 2) / Real.log M = 2 * (C * (4 / Real.log M)) + 4 * C / Real.log M + 4 * C ^ 2 / Real.log M := by ring
  linarith

end TwoReflections.Count
