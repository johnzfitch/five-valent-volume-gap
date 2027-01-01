/-
The size of the waves: the ground state is comparable with `(1 + i)^(-1/2)`, the squared norm of a wave with `log n`, and the factor in the transform with one.
-/
import PairingMeasurements.WaveBounds

namespace PairingMeasurements.Wave

open Finset Radial SectorRow Box

/-- The sectors with fixed parameters; only the number of states varies. -/
structure Par (al be Δ : ℝ) (D : Dat) : Prop where
  al : D.al = al
  be : D.be = be
  CA : D.C - D.A = Δ

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ : ℝ}

lemma Par.abs_le (h : Par al be Δ D) : |be| ≤ al := by rw [← h.al, ← h.be]; exact D.hbe

lemma Par.nonneg (h : Par al be Δ D) : 0 ≤ Δ := by rw [← h.CA]; exact sub_nonneg.2 D.hC

/-- The parameters of the dual sector. -/
lemma Par.dual (h : Par al be Δ D) (t : Two D D' P P') : Par ((al - be + Δ) / 2) ((be - al + Δ) / 2) (al + be) D' := by
  have h1 := h.al
  have h2 := h.be
  have h3 := h.CA
  refine ⟨?_, ?_, ?_⟩
  · rw [t.hal]; unfold Dat.sig; linarith
  · rw [t.hbe]; unfold Dat.sig; linarith
  · rw [t.hC]; linarith

lemma A_pos (D : Dat) : 1 ≤ D.A := by
  have := D.al_nonneg
  have : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  unfold Dat.A; linarith

lemma w0_pos (D : Dat) (h : D.Weight (wgt D)) {i : ℕ} (hi : i < D.n) : 0 < w0 D i := by
  have hs : sg D = (D.al + D.be + 1) / 2 := rfl
  unfold w0
  exact mul_pos (Real.sqrt_pos.2 (h.pos i hi)) (by rw [hs]; exact zt_pos D.hbe i)

lemma w0_sq (D : Dat) {i : ℕ} (hi : i < D.n) : w0 D i ^ 2 = wt D.al D.be i * yt D.al D.A D.C i * zt D.al (sg D) i ^ 2 := by
  have h := wgt_weight D
  unfold w0
  rw [mul_pow, Real.sq_sqrt (h.pos i hi).le, wgt_eq D hi]

/-- The ground state is comparable with `(1 + i)^(-1/2)`. -/
lemma w0_bounds (al be Δ : ℝ) (hbe : |be| ≤ al) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D, Par al be Δ D → ∀ i < D.n, w0 D i ^ 2 ≤ C / (1 + i) ∧ (D.ell i ≤ D.A / 2 → c / (1 + i) ≤ w0 D i ^ 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := omega_bounds hbe Δ
  refine ⟨c, C, hc, hC, fun D hD i hi => ?_⟩
  obtain ⟨h1, h2⟩ := h D hD.al hD.be hD.CA i hi
  have hz := pow_pos (z0_pos D 0) 2
  have e : wgt D i * D.z i (sg D) ^ 2 = w0 D i ^ 2 * D.z 0 (sg D) ^ 2 := by
    have := congrArg (· ^ 2) (w0_eq D hi.le)
    simp only [mul_pow, Real.sq_sqrt ((wgt_weight D).pos i hi).le] at this
    linarith
  change wgt D i * D.z i (sg D) ^ 2 ≤ _ * D.z 0 (sg D) ^ 2 at h1
  change _ → _ * D.z 0 (sg D) ^ 2 ≤ wgt D i * D.z i (sg D) ^ 2 at h2
  rw [e] at h1 h2
  exact ⟨le_of_mul_le_mul_right h1 hz, fun hl => le_of_mul_le_mul_right (h2 hl) hz⟩

/-- The square of the ground state times `1 + i` is almost constant, for large `i` far from the upper end. -/
lemma w0_ratio (al be Δ : ℝ) (hbe : |be| ≤ al) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D, Par al be Δ D → ∀ m i : ℕ, m ≤ i → i < D.n → D.ell i ≤ D.A / 2 →
    |Real.log (w0 D i ^ 2 * (1 + i)) - Real.log (w0 D m ^ 2 * (1 + m))| ≤ C * (1 / (m + 1) + (D.ell i / D.A) ^ 2) := by
  obtain ⟨K, hK, h1⟩ := wt_step hbe
  obtain ⟨K', hK', h2⟩ := zt_step hbe
  let G := 8 * |Δ| * (1 + 2 * |Δ|)
  refine ⟨2 * (K + 2 * K' + 1) + G, by positivity, fun D hD m i hmi hi hl => ?_⟩
  have hΔ : |Δ| = D.C - D.A := by rw [hD.CA, abs_of_nonneg hD.nonneg]
  have hA := A_pos D
  have hs : sg D = (al + be + 1) / 2 := by unfold sg; rw [hD.al, hD.be]
  have hm : m < D.n := by omega
  have hlm : D.ell m ≤ D.ell i := by unfold Dat.ell; have : (m : ℝ) ≤ i := (by exact_mod_cast hmi); linarith
  have key : ∀ j : ℕ, j < D.n → D.ell j ≤ D.ell i → ∃ e : ℝ, 0 ≤ e ∧ e ≤ G * (D.ell i / D.A) ^ 2 ∧
      Real.log (w0 D j ^ 2 * (1 + j)) = Real.log (wt al be j) + 2 * Real.log (zt al ((al + be + 1) / 2) j) + Real.log (1 + j) - e := fun j hj hji => by
    obtain ⟨y1, y2, y3⟩ := yt_bounds D hj
    have hw := wt_pos hbe j
    have hz := zt_pos hbe j
    refine ⟨-Real.log (yt D.al D.A D.C j), neg_nonneg.2 (Real.log_nonpos y1.le y2), ?_, ?_⟩
    · have h3 := (Real.le_log_iff_exp_le y1).2 (y3 (hji.trans hl))
      rw [← hΔ] at h3
      have h4 : (D.ell j / D.A) ^ 2 ≤ (D.ell i / D.A) ^ 2 := pow_le_pow_left₀ (div_nonneg (D.ell_nonneg j) (by linarith)) (by gcongr) 2
      have h5 : G * (D.ell j / D.A) ^ 2 ≤ G * (D.ell i / D.A) ^ 2 := mul_le_mul_of_nonneg_left h4 (by positivity)
      change -(G * _) ≤ _ at h3
      linarith
    · rw [w0_sq D hj, hs]
      generalize yt D.al D.A D.C j = yy at *
      rw [hD.al, hD.be]
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul hw.ne' y1.ne', Real.log_pow]; push_cast; ring
  obtain ⟨e, he, he1, he2⟩ := key i hi le_rfl
  obtain ⟨e', he', he1', he2'⟩ := key m hm hlm
  have h := incr' (X := fun j => Real.log (wt al be j) + 2 * Real.log (zt al ((al + be + 1) / 2) j)) (θ := -1) (K := K + 2 * K') (by positivity) hmi fun j _ _ => ?_
  · rw [he2, he2']
    rw [abs_neg, abs_one] at h
    have e3 : (2 * (K + 2 * K' + 1) + G) * (1 / ((m : ℝ) + 1) + (D.ell i / D.A) ^ 2) = 2 * (K + 2 * K' + 1) / (m + 1) + G * (D.ell i / D.A) ^ 2 + (2 * (K + 2 * K' + 1) * (D.ell i / D.A) ^ 2 + G / (m + 1)) := by ring
    have p1 : 0 ≤ 2 * (K + 2 * K' + 1) * (D.ell i / D.A) ^ 2 + G / (m + 1) := by positivity
    rw [e3]
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · have a1 := h1 j
    have a2 := h2 j
    have e4 : (K + 2 * K') / ((j : ℝ) + 1) ^ 2 = K / (j + 1) ^ 2 + 2 * (K' / (j + 1) ^ 2) := by ring
    have e5 : (-1 : ℝ) / (j + 1) = (2 * al + 2 * be + 1) / (j + 1) + 2 * (-(al + be + 1) / (j + 1)) := by ring
    rw [e4, e5]
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The real modulus of a wave. -/
noncomputable def md (D : Dat) (y : ℝ) (i : ℕ) : ℝ := w0 D i * Real.exp (lr D y i)

lemma lr_zero (D : Dat) (y : ℝ) : lr D y 0 = 0 := by simp [lr]

lemma ph_zero (D : Dat) (y : ℝ) : ph D y 0 = 0 := by simp [ph]

lemma md_bounds (al be Δ Y : ℝ) (hbe : |be| ≤ al) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D, Par al be Δ D → ∀ y, |y| ≤ Y → ∀ i < D.n,
    md D y i ^ 2 ≤ C / (1 + i) ∧ (D.ell i ≤ D.A / 2 → c / (1 + i) ≤ md D y i ^ 2) := by
  obtain ⟨c, C, hc, hC, h⟩ := w0_bounds al be Δ hbe
  refine ⟨c * Real.exp (-(8 * Y ^ 2)), C * Real.exp (8 * Y ^ 2), by positivity, by positivity, fun D hD y hy i hi => ?_⟩
  have h1 := lr_ratio Y D hy (Nat.zero_le i)
  rw [lr_zero, sub_zero, Nat.cast_zero, zero_add, div_one, abs_le] at h1
  obtain ⟨h2, h3⟩ := h D hD i hi
  have e : md D y i ^ 2 = w0 D i ^ 2 * Real.exp (2 * lr D y i) := by unfold md; rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
  rw [e]
  constructor
  · calc _ ≤ C / (1 + i) * Real.exp (8 * Y ^ 2) := mul_le_mul h2 (Real.exp_le_exp.2 (by linarith [h1.2])) (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  · intro hl
    calc _ = c / (1 + i) * Real.exp (-(8 * Y ^ 2)) := by ring
      _ ≤ _ := mul_le_mul (h3 hl) (Real.exp_le_exp.2 (by linarith [h1.1])) (Real.exp_pos _).le (sq_nonneg _)

lemma harmonic_bounds (m : ℕ) : Real.log (1 + m) ≤ ∑ j ∈ range m, 1 / (1 + (j : ℝ)) ∧ ∑ j ∈ range m, 1 / (1 + (j : ℝ)) ≤ 1 + Real.log (1 + m) := by
  have h : ∀ m : ℕ, Real.log (1 + m) ≤ ∑ j ∈ range m, 1 / (1 + (j : ℝ)) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + (m + 1 : ℕ) : ℝ) / (1 + m) by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at h1
      have e : (1 + (m + 1 : ℕ) : ℝ) / (1 + m) - 1 = 1 / (1 + m) := by push_cast; field_simp; ring_nf
      linarith
  have h2 := harmonic_log m
  simp only [add_comm _ (1 : ℝ)] at h2
  exact ⟨h m, by linarith [(abs_le.1 h2).2]⟩

/-- The squared norm of a wave. -/
lemma norm_bounds (al be Δ Y : ℝ) (hbe : |be| ≤ al) : ∃ (c C : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < C ∧ ∀ D, Par al be Δ D → n₀ ≤ D.n → ∀ y, |y| ≤ Y →
    c * Real.log D.n ≤ ∑ i ∈ range D.n, md D y i ^ 2 ∧ ∑ i ∈ range D.n, md D y i ^ 2 ≤ C * Real.log D.n := by
  obtain ⟨c, C, hc, hC, h⟩ := md_bounds al be Δ Y hbe
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  refine ⟨c / 2, 3 * C, max 16 ⌈4 * al⌉₊, by positivity, by positivity, fun D hD hn y hy => ?_⟩
  have h16 : 16 ≤ D.n := (le_max_left _ _).trans hn
  have h16' : (16 : ℝ) ≤ D.n := by exact_mod_cast h16
  have hal' : 4 * al ≤ D.n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hlog1 : 1 ≤ Real.log D.n := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
  constructor
  · have h1 : ∑ i ∈ range (D.n / 4), c * (1 / (1 + (i : ℝ))) ≤ ∑ i ∈ range D.n, md D y i ^ 2 := by
      refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.div_le_self _ _)) fun _ _ _ => sq_nonneg _)
      have hi := mem_range.1 hi
      have h2 : (i : ℝ) ≤ D.n / 4 := by
        have : ((D.n / 4 : ℕ) : ℝ) ≤ D.n / 4 := by exact_mod_cast Nat.cast_div_le
        exact le_trans (by exact_mod_cast hi.le) this
      rw [mul_one_div]
      exact (h D hD y hy i (by omega)).2 (by unfold Dat.ell Dat.A; rw [hD.al]; linarith)
    refine le_trans ?_ h1
    rw [← mul_sum]
    have h3 := (harmonic_bounds (D.n / 4)).1
    have h4 : Real.log D.n / 2 ≤ Real.log (1 + (D.n / 4 : ℕ)) := by
      have h5 : (D.n : ℝ) / 4 ≤ 1 + (D.n / 4 : ℕ) := by
        have : D.n < 4 * (1 + D.n / 4) := by omega
        have : (D.n : ℝ) < 4 * (1 + (D.n / 4 : ℕ)) := by exact_mod_cast this
        linarith
      have h6 : √(D.n : ℝ) ≤ D.n / 4 := by
        rw [Real.sqrt_le_left (by positivity)]; nlinarith
      rw [← Real.log_sqrt (by positivity)]
      exact Real.log_le_log (Real.sqrt_pos.2 (by linarith)) (h6.trans h5)
    calc c / 2 * Real.log D.n = c * (Real.log D.n / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h4.trans h3) hc.le
  · have h1 : ∑ i ∈ range D.n, md D y i ^ 2 ≤ ∑ i ∈ range D.n, C * (1 / (1 + (i : ℝ))) := sum_le_sum fun i hi => by
      rw [mul_one_div]; exact (h D hD y hy i (mem_range.1 hi)).1
    refine h1.trans ?_
    rw [← mul_sum]
    have h3 := (harmonic_bounds D.n).2
    have h4 : Real.log (1 + D.n) ≤ 2 * Real.log D.n := by
      rw [← Real.log_rpow (by linarith), Real.rpow_two]
      exact Real.log_le_log (by linarith) (by nlinarith)
    calc _ ≤ C * (3 * Real.log D.n) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = _ := by ring

lemma norm_ew (D : Dat) (y : ℝ) (i : ℕ) : ‖ew D y i‖ ^ 2 = md D y i ^ 2 := by
  unfold ew md
  rw [norm_mul, Complex.norm_real, show -(Complex.I * (ph D y i : ℂ)) = ((-ph D y i : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, sq_abs]

/-- The transform preserves the norm. -/
lemma om_isometry (h : D.Sys (wgt D) P) (u : ℕ → ℂ) : ∑ κ ∈ range D.n, ‖∑ i ∈ range D.n, (om D P i κ : ℂ) * u i‖ ^ 2 = ∑ i ∈ range D.n, ‖u i‖ ^ 2 := by
  have h1 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z => by rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ((∑ κ ∈ range D.n, ‖∑ i ∈ range D.n, (om D P i κ : ℂ) * u i‖ ^ 2 : ℝ) : ℂ) = ((∑ i ∈ range D.n, ‖u i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simp only [h1, star_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    have : ∀ j ∈ range D.n, ∑ κ ∈ range D.n, star ((om D P i κ : ℂ) * u i) * ((om D P j κ : ℂ) * u j) = if i = j then star (u i) * u j else 0 := fun j hj => by
      have h3 := congrArg (fun x : ℝ => (x : ℂ)) (om_row h (mem_range.1 hi) (mem_range.1 hj))
      simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h3
      have : ∀ κ, star ((om D P i κ : ℂ) * u i) * ((om D P j κ : ℂ) * u j) = (om D P i κ : ℂ) * om D P j κ * (star (u i) * u j) := fun κ => by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
      simp only [this]
      rw [← sum_mul, h3]; split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq, ite_eq_left hi]
  exact_mod_cast h2

/-- **The factor in the transform of a wave is bounded.** -/
theorem chi_bounds (al be Δ Y : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ D D' P P', Par al be Δ D → Two D D' P P' → n₀ ≤ D.n → ∀ y, |y| ≤ Y →
    ∃ χ : ℝ, |χ| ≤ C ∧ ∀ κ < D.n, ∑ i ∈ range D.n, (om D P i κ : ℂ) * ew D y i = χ * Complex.exp (-(Complex.I * Th D D' y)) * star (ew D' y κ) := by
  obtain ⟨c, C, n₀, hc, hC, h⟩ := norm_bounds al be Δ Y hbe
  obtain ⟨c', C', n₀', hc', hC', h'⟩ := norm_bounds ((al - be + Δ) / 2) ((be - al + Δ) / 2) (al + be) Y (by rw [abs_le]; have := (abs_le.1 hbe).2; constructor <;> linarith)
  refine ⟨√(C / c'), max 2 (max n₀ n₀'), Real.sqrt_pos.2 (by positivity), fun D D' P P' hD t hn y hy => ?_⟩
  obtain ⟨χ, hχ⟩ := transform_wave t y
  refine ⟨χ, ?_, hχ⟩
  have hn2 : (2 : ℝ) ≤ D.n := by exact_mod_cast (le_max_left _ _).trans hn
  have hL : 0 < Real.log D.n := Real.log_pos (by linarith)
  have h1 := (h D hD ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) y hy).2
  have h2 := (h' D' (hD.dual t) (by rw [t.hn]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hn)) y hy).1
  have h3 := om_isometry t.sys (ew D y)
  simp only [norm_ew] at h3
  have h4 : ∑ κ ∈ range D.n, ‖∑ i ∈ range D.n, (om D P i κ : ℂ) * ew D y i‖ ^ 2 = χ ^ 2 * ∑ κ ∈ range D.n, md D' y κ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun κ hκ => ?_
    rw [hχ κ (mem_range.1 hκ), norm_mul, norm_mul, norm_star, Complex.norm_real, show -(Complex.I * (Th D D' y : ℂ)) = ((-Th D D' y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, norm_ew, Real.norm_eq_abs, sq_abs]
  rw [t.hn] at h2
  rw [h4] at h3
  refine Real.abs_le_sqrt ?_
  rw [le_div_iff₀ hc']
  refine le_of_mul_le_mul_right ?_ hL
  calc χ ^ 2 * c' * Real.log D.n = χ ^ 2 * (c' * Real.log D.n) := by ring
    _ ≤ χ ^ 2 * ∑ κ ∈ range D.n, md D' y κ ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ ≤ _ := h3.trans_le h1

end PairingMeasurements.Wave
