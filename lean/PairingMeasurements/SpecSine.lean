/-
"What the Three Pairings Measure" (`digammas.tex`), the theorem on the first levels: in the coordinate `t = log (1 + l) / L` the eigenvector of `D` with the index `s` tends to the sine
`√2 sin (π (s + 1) t)` (`eig_sine`). The sine is given as an explicit vector (`sine`).
-/
import PairingMeasurements.SpecVecC
import PairingMeasurements.SpecInt

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

/-- The sine with the number `s + 1` in the coordinate `log (1 + i) / L`, with the weight of the labels. -/
noncomputable def sine (L : ℝ) (s i : ℕ) : ℂ := ((√(1 + (i : ℝ)))⁻¹ * Real.sin (Real.pi * (s + 1) * (Real.log (1 + i) / L)) : ℝ)

/-- The same as a vector. -/
noncomputable def sinev (D : Dat) (L : ℝ) (s : ℕ) : EuclideanSpace ℂ (Fin D.n) := WithLp.toLp 2 fun i : Fin D.n => sine L s i

lemma norm_toLp (f : ℕ → ℂ) : ‖(WithLp.toLp 2 fun i : Fin D.n => f i : EuclideanSpace ℂ (Fin D.n))‖ ^ 2 = ∑ i ∈ range D.n, ‖f i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_ex (f := fun i => ‖f i‖ ^ 2)]

/-- **The standing wave is a sine.** -/
theorem wav_sine (al be Δ C₀ Ct : ℝ) (hbe : |be| ≤ al) (s : ℕ) : ∃ (K : ℝ) (n₀ : ℕ), 0 ≤ K ∧ ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n → 1 ≤ L → |ys L (s + 1)| ≤ Real.pi * (s + 1) / 2 →
    ∃ a : ℂ, ‖wav D L (s + 1) - a • sinev D L s‖ ≤ K := by
  obtain ⟨c, Cw, K, n₀, hc, hCw, hK, h1⟩ := flat al be Δ hbe
  obtain ⟨c', C', -, hC', h2⟩ := w0_bounds al be Δ hbe
  obtain ⟨Y, dY⟩ : ∃ Y, Y = Real.pi * (s + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂, h3⟩ := us_sine al be Y
  obtain ⟨G, dG⟩ : ∃ G, G = Real.exp (4 * Y ^ 2) := ⟨_, rfl⟩
  have hG : 0 < G := by rw [dG]; exact Real.exp_pos _
  refine ⟨√(4 * C₂ ^ 2 * C' + 2 * G ^ 2 * K), n₀, Real.sqrt_nonneg _, fun D D' P P' L hs hn hL hy => ?_⟩
  rw [← dY] at hy
  have hL0 : 0 < L := by linarith
  have hw := hs.two.sys.weight
  obtain ⟨W, hW1, hW2, hflat⟩ := h1 D hs.par hw hn
  have hW : 0 ≤ W := hc.le.trans hW1
  obtain ⟨F, hF⟩ : ∃ F, F = Real.exp (lr D (ys L (s + 1)) D.n) := ⟨_, rfl⟩
  have hF0 : 0 < F := by rw [hF]; exact Real.exp_pos _
  have hFG : F ≤ G := by rw [hF, dG]; exact Real.exp_le_exp.2 ((le_abs_self _).trans (h3 D hs.par.al hs.par.be _ hy 0 D.hn).2)
  refine ⟨((F * √W : ℝ) : ℂ), Real.le_sqrt_of_sq_le ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, f = fun i => ((us D (ys L (s + 1)) (pha D (ys L (s + 1))) i : ℝ) : ℂ) - ((F * √W : ℝ) : ℂ) * sine L s i := ⟨_, rfl⟩
  have e0 : wav D L (s + 1) - ((F * √W : ℝ) : ℂ) • sinev D L s = WithLp.toLp 2 fun i : Fin D.n => f i := by
    rw [hf]; ext i; rfl
  rw [e0, norm_toLp f, hf]
  have step : ∀ i ∈ range D.n, ‖((us D (ys L (s + 1)) (pha D (ys L (s + 1))) i : ℝ) : ℂ) - ((F * √W : ℝ) : ℂ) * sine L s i‖ ^ 2 ≤ 2 * C₂ ^ 2 * C' * (1 / ((i : ℝ) + 1) ^ 2) + 2 * G ^ 2 * |w0 D i ^ 2 - W / (1 + i)| := fun i hi => by
    have hi' := mem_range.1 hi
    have hi0 : (0 : ℝ) < 1 + i := by positivity
    have hi1 : (1 : ℝ) ≤ 1 + i := by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    have w1 := w0_pos D hw hi'
    have q1 := (h3 D hs.par.al hs.par.be _ hy i hi').1
    rw [← hF, abs_of_pos w1] at q1
    have earg : 2 * ys L (s + 1) * Real.log (1 + (i : ℝ)) = Real.pi * (s + 1) * (Real.log (1 + i) / L) := by unfold ys; push_cast; field_simp
    rw [earg] at q1
    obtain ⟨S, hS⟩ : ∃ S, S = Real.sin (Real.pi * (s + 1) * (Real.log (1 + (i : ℝ)) / L)) := ⟨_, rfl⟩
    have hS1 : |S| ≤ 1 := by rw [hS]; exact Real.abs_sin_le_one _
    obtain ⟨v, hv⟩ : ∃ v, v = √W * (√(1 + (i : ℝ)))⁻¹ := ⟨_, rfl⟩
    have hv0 : 0 ≤ v := by rw [hv]; positivity
    have hv2 : v ^ 2 = W / (1 + i) := by rw [hv, mul_pow, inv_pow, Real.sq_sqrt hW, Real.sq_sqrt hi0.le, div_eq_mul_inv]
    unfold sine
    rw [← hS] at q1 ⊢
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, show F * √W * ((√(1 + (i : ℝ)))⁻¹ * S) = F * (v * S) by rw [hv]; ring]
    generalize us D (ys L (s + 1)) (pha D (ys L (s + 1))) i = u at *
    have e2 : |u - F * (v * S)| ≤ C₂ * (w0 D i / (1 + i)) + G * |w0 D i - v| := by
      have : u - F * (v * S) = (u - F * (w0 D i * S)) + F * ((w0 D i - v) * S) := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add q1 ?_)
      rw [abs_mul, abs_mul, abs_of_pos hF0]
      exact mul_le_mul hFG (mul_le_of_le_one_right (abs_nonneg _) hS1) (by positivity) hG.le
    have e3 : |w0 D i - v| ^ 2 ≤ |w0 D i ^ 2 - W / (1 + i)| := by
      rw [← hv2, show w0 D i ^ 2 - v ^ 2 = (w0 D i - v) * (w0 D i + v) by ring, abs_mul, pow_two]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_of_nonneg (show 0 ≤ w0 D i + v by positivity), abs_le]; constructor <;> linarith
    have e4 : (w0 D i / (1 + i)) ^ 2 ≤ C' * (1 / ((i : ℝ) + 1) ^ 2) := by
      have h4 := (h2 D hs.par i hi').1
      have h5 : w0 D i ^ 2 ≤ C' := h4.trans (div_le_self hC'.le hi1)
      rw [div_pow, mul_one_div, add_comm (i : ℝ)]
      exact div_le_div_of_nonneg_right h5 (by positivity)
    have a0 := abs_nonneg (u - F * (v * S))
    calc |u - F * (v * S)| ^ 2 ≤ (C₂ * (w0 D i / (1 + i)) + G * |w0 D i - v|) ^ 2 := pow_le_pow_left₀ a0 e2 2
      _ ≤ 2 * (C₂ ^ 2 * (w0 D i / (1 + i)) ^ 2) + 2 * (G ^ 2 * |w0 D i - v| ^ 2) := by nlinarith [sq_nonneg (C₂ * (w0 D i / (1 + i)) - G * |w0 D i - v|)]
      _ ≤ 2 * (C₂ ^ 2 * (C' * (1 / ((i : ℝ) + 1) ^ 2))) + 2 * (G ^ 2 * |w0 D i ^ 2 - W / (1 + i)|) := by gcongr
      _ = _ := by ring
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have s1 := mul_le_mul_of_nonneg_left (Box.sum_sq D.n) (show 0 ≤ 2 * C₂ ^ 2 * C' by positivity)
  have s2 := mul_le_mul_of_nonneg_left hflat (show 0 ≤ 2 * G ^ 2 by positivity)
  linarith

/-- **The eigenvectors near the bottom of a sector are sines.** -/
theorem eig_sine (al be Δ C₀ Ct : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (hCt : 0 ≤ Ct) (s : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n →
    ∀ (φ : EuclideanSpace ℂ (Fin D.n)) (x : ℝ), ‖φ‖ = 1 → opT D P L φ = (x : ℂ) • φ → |x - (mm ((al - be + 1) / 2) 0 + xs ((al - be + 1) / 2) s / L ^ 2)| ≤ eta ((al - be + 1) / 2) / L ^ 2 →
      0 < ‖sinev D L s‖ → 1 - ε ≤ ang (sinev D L s) φ := by
  obtain ⟨c₁, C₁, n₁, hc₁, hC₁, hsz⟩ := wav_size al be Δ C₀ Ct hbe hC₀ s
  obtain ⟨K, n₂, hK, h2⟩ := wav_sine al be Δ C₀ Ct hbe s
  obtain ⟨n₃, h3⟩ := vec_limit al be Δ C₀ Ct hbe hΔ hC₀ hCt s (ε := (ε / 4) ^ 2) (by positivity)
  obtain ⟨n₄, hn₄⟩ := large_L al be Δ C₀ Ct hC₀ ((4 * K / ε) ^ 2 / c₁)
  refine ⟨n₁ + n₂ + n₃ + n₄, fun D D' P P' L h hn φ x hφ hT hx hs0 => ?_⟩
  obtain ⟨hL1, hy, k1, -⟩ := hsz D D' P P' L h (by omega)
  obtain ⟨hL, -⟩ := hn₄ D D' P P' L h (by omega)
  have hL0 : 0 < L := by linarith
  obtain ⟨a, ha⟩ := h2 D D' P P' L h (by omega) hL1 (hy.trans (div_le_self (by positivity) hL1))
  have a3 := h3 D D' P P' L h (by omega) φ x hφ hT hx
  have hw0 : 0 < ‖wav D L (s + 1)‖ := by
    have : 0 < ‖wav D L (s + 1)‖ ^ 2 := lt_of_lt_of_le (by positivity) k1
    exact lt_of_le_of_ne (norm_nonneg _) fun h0 => by rw [← h0] at this; norm_num at this
  have hφ0 : 0 < ‖φ‖ := by rw [hφ]; exact one_pos
  have b1 := ang_proj φ hφ hw0 hφ0 a3
  have b2 := ang_near (u := wav D L (s + 1)) (A := sinev D L s) (r := wav D L (s + 1) - a • sinev D L s) (a := a) φ (by abel) hw0 hs0 hφ0
  have b3 : ang φ φ = 1 := by unfold ang; rw [inner_self_eq_norm_sq_to_K, hφ]; simp
  rw [b3, Real.sqrt_sq (by positivity)] at b1
  have b4 : 2 * ‖wav D L (s + 1) - a • sinev D L s‖ / ‖wav D L (s + 1)‖ ≤ ε / 2 := by
    rw [div_le_iff₀ hw0]
    have h5 : 4 * K / ε ≤ ‖wav D L (s + 1)‖ := by
      refine le_of_sq_le_sq ?_ hw0.le
      rw [div_le_iff₀ hc₁] at hL; linarith
    rw [div_le_iff₀ hε] at h5
    linarith
  have c1 := (abs_le.1 b1).2
  have c2 := (abs_le.1 (b2.trans b4)).2
  linarith

end PairingMeasurements.Spec
