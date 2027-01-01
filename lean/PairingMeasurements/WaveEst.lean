/-
The estimates of the sine waves at the two ends, and the residual of `D - m(p)`.
-/
import PairingMeasurements.WaveResid

namespace PairingMeasurements.Wave

open Finset Radial SectorRow Box

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ : ℝ}

/-- The number in the estimates. -/
noncomputable def Z0 : ℝ := ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)

lemma summable_Z : Summable fun i : ℕ => 1 / ((i : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 (show (1 : ℝ) < 3 / 2 by norm_num))
  exact h.congr fun i => by push_cast; rfl

lemma Z0_nonneg : 0 ≤ Z0 := tsum_nonneg fun i => by positivity

lemma log_sum (n : ℕ) : ∑ i ∈ range n, (1 + Real.log (1 + (i : ℝ))) ^ 2 / (1 + (i : ℝ)) ^ 2 ≤ 16 * Z0 := by
  have h : ∀ i : ℕ, (1 + Real.log (1 + (i : ℝ))) ^ 2 / (1 + (i : ℝ)) ^ 2 ≤ 16 * (1 / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)) := fun i => by
    have hx : (0 : ℝ) < 1 + i := by positivity
    have h1 : (1 : ℝ) ≤ 1 + i := by linarith [i.cast_nonneg (α := ℝ)]
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4))
    rw [Real.log_rpow hx] at h2
    have h3 : 0 ≤ Real.log (1 + i) := Real.log_nonneg h1
    have h4 : 1 + Real.log (1 + i) ≤ 4 * (1 + i : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have h5 : (1 + Real.log (1 + (i : ℝ))) ^ 2 ≤ 16 * (1 + i : ℝ) ^ (1 / 2 : ℝ) := by
      refine (pow_le_pow_left₀ (by linarith) h4 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast ((1 + i : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx.le]; norm_num
    rw [mul_one_div, add_comm (i : ℝ) 1, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ 16 * (1 + i : ℝ) ^ (1 / 2 : ℝ) * (1 + i) ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hx, show (1 / 2 + 3 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  calc _ ≤ ∑ i ∈ range n, 16 * (1 / ((i : ℝ) + 1) ^ (3 / 2 : ℝ)) := sum_le_sum fun i _ => h i
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (summable_Z.sum_le_tsum _ fun i _ => by positivity) (by norm_num)

/-- Cauchy-Schwarz with the weight `1 + i`. -/
lemma weighted {n : ℕ} {r v : ℕ → ℂ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ i < n, ‖r i‖ ^ 2 ≤ K ^ 2 * (1 + Real.log (1 + (i : ℝ))) ^ 2 / (1 + (i : ℝ)) ^ 3) :
    ‖∑ i ∈ range n, r i * v i‖ ≤ K * √(16 * Z0) * √(∑ i ∈ range n, ‖v i‖ ^ 2 / (1 + i)) := by
  have h1 : ‖∑ i ∈ range n, r i * v i‖ ≤ ∑ i ∈ range n, (‖r i‖ * √(1 + i)) * (‖v i‖ / √(1 + i)) := (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
    have : (0 : ℝ) < √(1 + i) := Real.sqrt_pos.2 (by positivity)
    rw [norm_mul]; exact le_of_eq (by field_simp))
  have h2 := sum_mul_sq_le_sq_mul_sq (range n) (fun i => ‖r i‖ * √(1 + (i : ℝ))) fun i => ‖v i‖ / √(1 + (i : ℝ))
  have h3 : ∑ i ∈ range n, (‖r i‖ * √(1 + (i : ℝ))) ^ 2 ≤ K ^ 2 * (16 * Z0) := by
    refine (sum_le_sum fun i hi => ?_).trans ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left (log_sum n) (sq_nonneg K)))
    have hx : (0 : ℝ) < 1 + i := by positivity
    rw [mul_pow, Real.sq_sqrt hx.le]
    calc _ ≤ K ^ 2 * (1 + Real.log (1 + (i : ℝ))) ^ 2 / (1 + (i : ℝ)) ^ 3 * (1 + i) := mul_le_mul_of_nonneg_right (h i (mem_range.1 hi)) hx.le
      _ = _ := by field_simp
  have h4 : ∑ i ∈ range n, (‖v i‖ / √(1 + (i : ℝ))) ^ 2 = ∑ i ∈ range n, ‖v i‖ ^ 2 / (1 + i) := sum_congr rfl fun i _ => by rw [div_pow, Real.sq_sqrt (by positivity)]
  rw [h4] at h2
  have h5 : 0 ≤ ∑ i ∈ range n, ‖v i‖ ^ 2 / (1 + (i : ℝ)) := sum_nonneg fun i _ => by positivity
  refine h1.trans ?_
  rw [show K * √(16 * Z0) * √(∑ i ∈ range n, ‖v i‖ ^ 2 / (1 + i)) = √(K ^ 2 * (16 * Z0) * ∑ i ∈ range n, ‖v i‖ ^ 2 / (1 + i)) by
    rw [Real.sqrt_mul (show 0 ≤ K ^ 2 * (16 * Z0) by have := Z0_nonneg; positivity), Real.sqrt_mul (sq_nonneg K) (16 * Z0), Real.sqrt_sq hK]]
  exact Real.le_sqrt_of_sq_le (h2.trans (mul_le_mul_of_nonneg_right h3 h5))

lemma sin_le (t : ℝ) : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs

/-- The phase at a label. -/
lemma ph_bound (al be Y : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ D : Dat, D.al = al → D.be = be → ∀ y, |y| ≤ Y → ∀ i : ℕ, |ph D y i| ≤ C * |y| * (1 + Real.log (1 + (i : ℝ))) := by
  obtain ⟨C, hC, h⟩ := ph_ratio Y al be
  refine ⟨C + 2, by linarith, fun D h1 h2 y hy i => ?_⟩
  have h3 := h D h1 h2 y hy 0 i (Nat.zero_le i)
  rw [ph_zero] at h3
  simp only [Nat.cast_zero, add_zero, Real.log_one, sub_zero, zero_add, div_one] at h3
  have h4 : 0 ≤ Real.log (1 + (i : ℝ)) := Real.log_nonneg (by linarith [i.cast_nonneg (α := ℝ)])
  have h5 : |2 * y * Real.log (1 + (i : ℝ))| = 2 * |y| * Real.log (1 + i) := by rw [abs_mul, abs_mul, abs_two, abs_of_nonneg h4]
  have h6 : |ph D y i| ≤ |ph D y i - 2 * y * Real.log (1 + (i : ℝ))| + |2 * y * Real.log (1 + (i : ℝ))| := by
    have := abs_add_le (ph D y i - 2 * y * Real.log (1 + (i : ℝ))) (2 * y * Real.log (1 + (i : ℝ)))
    rwa [sub_add_cancel] at this
  rw [h5] at h6
  nlinarith [mul_nonneg hC (mul_nonneg (abs_nonneg y) h4), abs_nonneg y]

/-- The total phase is `2 y log n`, up to `O(y)`. -/
lemma Th_bound (al be Δ Y : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D D' P P', Par al be Δ D → Two D D' P P' → ∀ y, |y| ≤ Y → |Th D D' y - 2 * y * Real.log (1 + D.n)| ≤ C * |y| := by
  have key : ∀ al be : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Dat, D.al = al → D.be = be → ∀ y, |y| ≤ Y → |th D y - y * Real.log (1 + D.n)| ≤ C * |y| := fun al be => by
    let Q := al + 1 + (al + be + 1) / 2
    refine ⟨2 * (2 * |1 - Q| + 8 * Y ^ 2 + 1), by positivity, fun D h1 h2 y hy => ?_⟩
    have hQ : gb D = Q := by unfold gb sg; rw [h1, h2]
    have h := incr' (X := fun m => ∑ j ∈ range m, Real.arctan (y / (Q + j))) (θ := y) (K := |y| * (2 * |1 - Q| + 8 * Y ^ 2)) (by positivity) (Nat.zero_le D.n) fun j _ _ => by
      rw [sum_range_succ, add_sub_cancel_left]
      exact arctan_step (by rw [← hQ]; linarith [gb_pos D]) hy j
    simp only [range_zero, sum_empty, sub_zero, Nat.cast_zero, add_zero, Real.log_one, zero_add, div_one] at h
    unfold th; rw [hQ]
    refine h.trans (le_of_eq (by ring))
  obtain ⟨C, hC, h⟩ := key al be
  obtain ⟨C', hC', h'⟩ := key ((al - be + Δ) / 2) ((be - al + Δ) / 2)
  refine ⟨C + C' + 2, by positivity, fun D D' P P' hD t y hy => ?_⟩
  have h1 := abs_le.1 (h D hD.al hD.be y hy)
  have h2 := h' D' (hD.dual t).al (hD.dual t).be y hy
  rw [t.hn] at h2
  have h2 := abs_le.1 h2
  obtain ⟨g1, g2, g3⟩ := sg_lt D
  have hC := D.hC
  have hn : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have key2 : ∀ x : ℝ, 1 ≤ x → |Real.arctan (y / x)| ≤ |y| := fun x hx => by
    have a1 : |Real.arctan (y / x)| ≤ |y / x| := Real.abs_arctan_le_abs
    refine a1.trans ?_
    rw [abs_div, abs_of_pos (show 0 < x by linarith)]; exact div_le_self (abs_nonneg y) hx
  have a1 := abs_le.1 (key2 (D.A + sg D) (by linarith [A_pos D]))
  have a2 := abs_le.1 (key2 (D.C + 1 - sg D) (by linarith))
  unfold Th
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, a1.1, a1.2, a2.1, a2.2]

lemma mm_even {q : ℝ} (hq : 0 < q) (p : ℝ) : mm q (-p) = mm q p := by
  have h := (mm_hasSum hq (-p)).unique ((mm_hasSum hq p).congr_fun fun n => by unfold mt; rw [neg_div, neg_sq])
  linarith

lemma norm_zw (D : Dat) (y φ : ℝ) (i : ℕ) : ‖zw D y φ i‖ = |md D y i| := by
  unfold zw
  rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_of_nonneg (norm_nonneg (ew D y i))]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).1 (norm_ew D y i)

/-- The transform of a sine wave, at the other end. -/
lemma tv_zw {y φ χ : ℝ} {κ : ℕ} (h : tv D P (ew D y) κ = χ * Complex.exp (-(Complex.I * Th D D' y)) * star (ew D' y κ)) :
    ‖tv D P (zw D y φ) κ‖ = |χ| * |md D' y κ| ∧ (tv D P (zw D y φ) κ).im = χ * md D' y κ * Real.sin (φ - Th D D' y + ph D' y κ) := by
  have e : tv D P (zw D y φ) κ = ((χ * md D' y κ : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ - Th D D' y + ph D' y κ : ℝ) : ℂ)) := by
    have : tv D P (zw D y φ) κ = Complex.exp (Complex.I * φ) * tv D P (ew D y) κ := tv_smul _ _ κ
    rw [this, h, ← ew_neg]
    unfold ew
    have h1 : lr D' (-y) κ = lr D' y κ := by unfold lr lm; simp only [neg_div, neg_sq]
    have h2 : ph D' (-y) κ = -ph D' y κ := by unfold ph; simp only [neg_div, Real.arctan_neg, ← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [h1, h2, show Complex.I * ((φ - Th D D' y + ph D' y κ : ℝ) : ℂ) = Complex.I * φ + -(Complex.I * Th D D' y) + -(Complex.I * ((-ph D' y κ : ℝ) : ℂ)) by push_cast; ring, Complex.exp_add, Complex.exp_add]
    change _ * (_ * (((md D' y κ : ℝ) : ℂ) * _)) = _
    push_cast; ring
  rw [e]
  refine ⟨?_, im_exp _ _⟩
  rw [norm_mul, Complex.norm_real, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_mul]

/-- One label in the estimate of the residual. -/
lemma label {z a b : ℂ} {p M S Cp Cm Cs y l x : ℝ} (hx : 0 < x) (hl : 1 ≤ l) (hCp : 0 ≤ Cp) (hCs : 0 ≤ Cs) (hz : ‖z‖ = M) (hM : M ^ 2 ≤ Cm / x) (hi : |z.im| ≤ M * S) (hSs : S ≤ Cs * |y| * l)
    (hp : |p| ≤ Cp / x) (ha : ‖a - p‖ ≤ 6 * |y| / x) (hb : ‖b - p‖ ≤ 6 * |y| / x) : ‖(a * star z - b * z) / (2 * Complex.I)‖ ^ 2 ≤ (√Cm * (Cp * Cs + 6) * |y|) ^ 2 * l ^ 2 / x ^ 3 := by
  have hM0 : 0 ≤ M := hz ▸ norm_nonneg z
  have hCm : 0 ≤ Cm := by
    have := (sq_nonneg M).trans hM
    by_contra h
    exact absurd (div_neg_of_neg_of_pos (not_le.1 h) hx) (not_lt.2 this)
  have h1 := mix_bound (z := z) ha hb
  have h2 : ‖(a * star z - b * z) / (2 * Complex.I)‖ ≤ M * ((Cp * Cs + 6) * |y| * l / x) := by
    refine h1.trans ?_
    rw [hz]
    have h3 : |p| * |z.im| ≤ Cp / x * (M * (Cs * |y| * l)) := mul_le_mul hp (hi.trans (mul_le_mul_of_nonneg_left hSs hM0)) (abs_nonneg _) (by positivity)
    have h4 : 6 * |y| / x * M ≤ 6 * |y| / x * M * l := le_mul_of_one_le_right (by positivity) hl
    calc _ ≤ Cp / x * (M * (Cs * |y| * l)) + 6 * |y| / x * M * l := add_le_add h3 h4
      _ = _ := by ring
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCm]
  calc M ^ 2 * ((Cp * Cs + 6) * |y| * l / x) ^ 2 ≤ Cm / x * ((Cp * Cs + 6) * |y| * l / x) ^ 2 := mul_le_mul_of_nonneg_right hM (sq_nonneg _)
    _ = _ := by field_simp

lemma sin_shift (x : ℝ) (s : ℕ) : |Real.sin (x + Real.pi * s)| = |Real.sin x| := by
  rw [mul_comm, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- **The residual of a sine wave.** -/
theorem residual (al be Δ Y C₀ C₁ : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hY : 0 ≤ Y) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) : ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ D D' P P', Par al be Δ D → Two D D' P P' → n₀ ≤ D.n →
    ∀ L, |L - Real.log D.n| ≤ C₀ / D.n → ∀ (y : ℝ) (s : ℕ), |y| ≤ Y → 2 * y * L = Real.pi * s → ∀ φ, |φ| ≤ C₁ * |y| → ∀ v,
    ‖B D P L (fun i => us D y φ i) v - mm (ga D) (2 * y) * ∑ i ∈ range D.n, (us D y φ i : ℂ) * v i‖ ≤ C * |y| * √(ends D P v) + C * √(Real.log D.n) / D.n * √(nsq D v) := by
  have hbe' : |(be - al + Δ) / 2| ≤ (al - be + Δ) / 2 := by rw [abs_le]; have := (abs_le.1 hbe).2; constructor <;> linarith
  obtain ⟨cp, Cp, hcp, hCp, p1⟩ := pot_bounds al be
  obtain ⟨cp', Cp', hcp', hCp', p1'⟩ := pot_bounds ((al - be + Δ) / 2) ((be - al + Δ) / 2)
  obtain ⟨Cf, hCf, p2⟩ := ph_bound al be Y
  obtain ⟨Cf', hCf', p2'⟩ := ph_bound ((al - be + Δ) / 2) ((be - al + Δ) / 2) Y
  obtain ⟨_, Cm, _, hCm, p3⟩ := md_bounds al be Δ Y hbe
  obtain ⟨_, Cm', _, hCm', p3'⟩ := md_bounds ((al - be + Δ) / 2) ((be - al + Δ) / 2) (al + be) Y hbe'
  obtain ⟨CT, hCT, p4⟩ := Th_bound al be Δ Y
  obtain ⟨X, n₁, hX, p5⟩ := chi_bounds al be Δ Y hbe hΔ
  obtain ⟨Cτ, hCτ, p6⟩ := tau_near al be Δ C₀ hY
  obtain ⟨_, CN, n₂, _, hCN, p7⟩ := norm_bounds al be Δ Y hbe
  let G := C₁ + Cf' + CT + 2 * (C₀ + 1)
  let K₁ := √Cm * (Cp * (Cf + C₁) + 6)
  let K₂ := √(X ^ 2 * Cm') * (Cp' * G + 6)
  have hK₁ : 0 ≤ K₁ := by positivity
  have hG : 0 ≤ G := by positivity
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨(K₁ + K₂) * √(16 * Z0) + Cτ * √CN, max n₁ n₂, by positivity, fun D D' P P' hD t hn L hL y s hy hs φ hφ v => ?_⟩
  have hn1 : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hn0 : (0 : ℝ) < D.n := by linarith
  have hD' := hD.dual t
  obtain ⟨χ, hχ, q5⟩ := p5 D D' P P' hD t ((le_max_left _ _).trans hn) y hy
  have hq : 0 < ga D := by have := ga_pos D; linarith
  have hends1 : ∑ i ∈ range D.n, ‖v i‖ ^ 2 / (1 + (i : ℝ)) ≤ ends D P v := le_add_of_nonneg_right (sum_nonneg fun i _ => by positivity)
  have hends2 : ∑ κ ∈ range D.n, ‖tv D P v κ‖ ^ 2 / (1 + (κ : ℝ)) ≤ ends D P v := le_add_of_nonneg_left (sum_nonneg fun i _ => by positivity)
  have hlog : ∀ i : ℕ, 1 ≤ 1 + Real.log (1 + (i : ℝ)) := fun i => by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 1 + i by linarith [i.cast_nonneg (α := ℝ)])]
  have hy0 := abs_nonneg y
  rw [B_sine t L y φ (mm (ga D) (2 * y)) v]
  -- the left end
  have r1 := weighted (n := D.n) (v := v) (r := fun i => (potc D (-y) i * star (zw D y φ i) - potc D y i * zw D y φ i) / (2 * Complex.I)) (K := K₁ * |y|) (by positivity) fun i hi => by
    have hx : (0 : ℝ) < 1 + i := by positivity
    have a1 := (p1 D hD.al hD.be i)
    refine label (p := pot D i) (M := |md D y i|) (S := |ph D y i - φ|) hx (hlog i) hCp.le (by positivity) (norm_zw D y φ i) ?_ ?_ ?_ ?_ ?_ (potc_near D y i)
    · rw [sq_abs]; exact (p3 D hD y hy i hi).1
    · rw [zw_im, abs_neg]; unfold us; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (sin_le _) (abs_nonneg _)
    · refine (abs_sub _ _).trans ?_
      have a2 := p2 D hD.al hD.be y hy i
      have a3 : C₁ * |y| ≤ C₁ * |y| * (1 + Real.log (1 + (i : ℝ))) := le_mul_of_one_le_right (by positivity) (hlog i)
      calc _ ≤ Cf * |y| * (1 + Real.log (1 + (i : ℝ))) + C₁ * |y| * (1 + Real.log (1 + (i : ℝ))) := add_le_add a2 (hφ.trans a3)
        _ = _ := by ring
    · rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ cp / (1 + i)).trans a1.1)]; exact a1.2
    · have := potc_near D (-y) i
      rwa [abs_neg] at this
  -- the right end
  have r2 := weighted (n := D.n) (v := tv D P v) (r := fun κ => (potc D' y κ * star (tv D P (zw D y φ) κ) - potc D' (-y) κ * tv D P (zw D y φ) κ) / (2 * Complex.I)) (K := K₂ * |y|) (by positivity) fun κ hκ => by
    have hx : (0 : ℝ) < 1 + κ := by positivity
    obtain ⟨z1, z2⟩ := tv_zw (φ := φ) (q5 κ hκ)
    refine label (p := pot D' κ) (M := |χ| * |md D' y κ|) (S := |Real.sin (φ - Th D D' y + ph D' y κ)|) hx (hlog κ) hCp'.le hG z1 ?_ ?_ ?_ ?_ (potc_near D' y κ) ?_
    · have a1 := (p3' D' hD' y hy κ (t.hn ▸ hκ)).1
      have a2 : χ ^ 2 ≤ X ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hχ 2
      rw [mul_pow, sq_abs, sq_abs, mul_div_assoc]
      exact mul_le_mul a2 a1 (sq_nonneg _) (sq_nonneg _)
    · rw [z2, abs_mul, abs_mul]
    · rw [← sin_shift _ s, show φ - Th D D' y + ph D' y κ + Real.pi * s = φ + ph D' y κ + -(Th D D' y - Real.pi * s) by ring]
      refine (sin_le _).trans ((abs_add_three _ _ _).trans ?_)
      rw [abs_neg]
      have a2 := p2' D' hD'.al hD'.be y hy κ
      have a3 := p4 D D' P P' hD t y hy
      have a4 : |Th D D' y - Real.pi * s| ≤ (CT + 2 * (C₀ + 1)) * |y| := by
        rw [← hs]
        have a5 : |Real.log (1 + D.n) - L| ≤ C₀ + 1 := by
          have b1 := Real.log_le_sub_one_of_pos (show 0 < (1 + (D.n : ℝ)) / D.n by positivity)
          rw [Real.log_div (by positivity) hn0.ne', add_div, div_self hn0.ne'] at b1
          have b2 := Real.log_le_log hn0 (show (D.n : ℝ) ≤ 1 + D.n by linarith)
          have b3 : C₀ / D.n ≤ C₀ := div_le_self hC₀ hn1
          have b4 : 1 / (D.n : ℝ) ≤ 1 := div_le_self zero_le_one hn1
          have b5 := abs_le.1 hL
          rw [abs_le]; constructor <;> linarith [b5.1, b5.2]
        calc _ = |(Th D D' y - 2 * y * Real.log (1 + D.n)) + 2 * y * (Real.log (1 + D.n) - L)| := by congr 1; ring
          _ ≤ CT * |y| + 2 * |y| * (C₀ + 1) := (abs_add_le _ _).trans (add_le_add a3 (by rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left a5 (by positivity)))
          _ = _ := by ring
      have a6 : (C₁ + (CT + 2 * (C₀ + 1))) * |y| ≤ (C₁ + (CT + 2 * (C₀ + 1))) * |y| * (1 + Real.log (1 + (κ : ℝ))) := le_mul_of_one_le_right (by positivity) (hlog κ)
      calc _ ≤ C₁ * |y| + Cf' * |y| * (1 + Real.log (1 + (κ : ℝ))) + (CT + 2 * (C₀ + 1)) * |y| := add_le_add (add_le_add hφ a2) a4
        _ ≤ Cf' * |y| * (1 + Real.log (1 + (κ : ℝ))) + (C₁ + (CT + 2 * (C₀ + 1))) * |y| * (1 + Real.log (1 + (κ : ℝ))) := by linarith
        _ = _ := by ring
    · have a1 := p1' D' hD'.al hD'.be κ
      rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ cp' / (1 + κ)).trans a1.1)]; exact a1.2
    · have := potc_near D' (-y) κ
      rwa [abs_neg] at this
  -- the energy
  have r3 : ‖∑ i ∈ range D.n, ((tauC D (sg D + Complex.I * ((-y : ℝ) : ℂ)) - L - mm (ga D) (2 * y)) * star (zw D y φ i) - (tauC D (sg D + Complex.I * y) - L - mm (ga D) (2 * y)) * zw D y φ i) / (2 * Complex.I) * v i‖ ≤
      Cτ * √CN * √(Real.log D.n) / D.n * √(nsq D v) := by
    have b1 : ∀ y', |y'| ≤ Y → mm (ga D) (2 * y') = mm (ga D) (2 * y) → ‖tauC D (sg D + Complex.I * y') - L - mm (ga D) (2 * y) - (0 : ℝ)‖ ≤ Cτ / D.n := fun y' h1 h2 => by
      have := p6 D hD L hL y' h1
      rw [h2] at this
      rw [Complex.ofReal_zero, sub_zero]; push_cast at this; rwa [sub_sub]
    have c1 := b1 (-y) (by rwa [abs_neg]) (by rw [mul_neg, mm_even hq])
    have c2 := b1 y hy rfl
    calc _ ≤ ∑ i ∈ range D.n, Cτ / D.n * (|md D y i| * ‖v i‖) := (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
          have := mix_bound (z := zw D y φ i) c1 c2
          rw [abs_zero, zero_mul, zero_add, norm_zw] at this
          rw [norm_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right this (norm_nonneg _))
      _ = Cτ / D.n * ∑ i ∈ range D.n, |md D y i| * ‖v i‖ := by rw [mul_sum]
      _ ≤ Cτ / D.n * (√(CN * Real.log D.n) * √(nsq D v)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
          simp only [sq_abs]
          exact (p7 D hD ((le_max_right _ _).trans hn) y hy).2
      _ = _ := by rw [Real.sqrt_mul hCN.le]; ring
  have r1' := r1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hends1) (by positivity))
  have r2' := r2.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hends2) (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add r1' r2')) r3).trans ?_)
  have e1 : 0 ≤ Cτ * √CN * |y| * √(ends D P v) := by positivity
  have e2 : 0 ≤ (K₁ + K₂) * √(16 * Z0) * √(Real.log D.n) / D.n * √(nsq D v) := by positivity
  have e3 : ((K₁ + K₂) * √(16 * Z0) + Cτ * √CN) * |y| * √(ends D P v) + ((K₁ + K₂) * √(16 * Z0) + Cτ * √CN) * √(Real.log D.n) / D.n * √(nsq D v) =
      K₁ * |y| * √(16 * Z0) * √(ends D P v) + K₂ * |y| * √(16 * Z0) * √(ends D P v) + Cτ * √CN * √(Real.log D.n) / D.n * √(nsq D v) + Cτ * √CN * |y| * √(ends D P v) +
        (K₁ + K₂) * √(16 * Z0) * √(Real.log D.n) / D.n * √(nsq D v) := by ring
  rw [e3]; linarith

end PairingMeasurements.Wave
