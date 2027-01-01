/-
The entries of `Ψ_t(k)` off the diagonal increase in size with `|t|`, and the size of the exact kernel at `t = σ - α - 1`.
-/
import PairingMeasurements.WaveEst

namespace PairingMeasurements.Frame

open Finset Radial SectorRow Box Wave PairingMeasurements.Positive Filter Topology

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ : ℝ}

lemma tendsto_dg (x : ℝ) : Tendsto (fun b : ℕ => dg (x + b) - Real.log b) atTop (𝓝 0) := by
  have h := ((Real.tendsto_log_comp_add_sub_log x).comp tendsto_natCast_atTop_atTop).sub (ConstNum.tendsto_lg x)
  rw [sub_zero] at h
  refine h.congr fun b => ?_
  simp only [Function.comp]
  unfold ConstNum.lg dg
  rw [add_comm (b : ℝ) x]; ring

/-- **The entries off the diagonal are monotone in `|t|`.** -/
theorem ent_mono {W : ℕ → ℝ} (h : D.Sys W P) {m t : ℝ} (hm : |m| ≤ t) (ht : t < D.kay 0 + 1) {i j : ℕ} (hi : i < D.n) (hj : j < D.n) : 0 ≤ D.ent P (fun k => Psi m k - Psi t k) i j := by
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  have hk : ∀ κ, 0 ≤ D.kay κ - D.kay 0 := fun κ => by rw [kay_eq]; have := κ.cast_nonneg (α := ℝ); linarith
  have hsq : 0 ≤ t ^ 2 - m ^ 2 := by nlinarith
  let F : ℕ → ℝ → ℝ := fun N k => ∑ l ∈ range N, (t ^ 2 - m ^ 2) * ((1 / 2 * (1 / (k + (1 + l - t)) + 1 / (k + (1 + l + t)))) * (1 / (k + (1 + l - m)) * (1 / (k + (1 + l + m)))))
  have h1 : ∀ N, Pos D P (F N) := fun N => Pos.sum h N fun l _ => by
    have hl := l.cast_nonneg (α := ℝ)
    exact Pos.smul hsq (Pos.mul h (Pos.smul (by norm_num) (Pos.add (pos_inv h (by linarith)) (pos_inv h (by linarith)))) (Pos.mul h (pos_inv h (by linarith)) (pos_inv h (by linarith))))
  refine Pos.lim h1 (fun κ _ => ?_) i hi j hj
  set k := D.kay κ
  have hk0 := hk κ
  have p1 : 0 < k + 1 - t := by linarith
  have p2 : 0 < k + 1 + t := by linarith
  have p3 : 0 < k + 1 - m := by linarith
  have p4 : 0 < k + 1 + m := by linarith
  have e : ∀ N, F N k = (dg (k + 1 - t + N) - dg (k + 1 - t) + (dg (k + 1 + t + N) - dg (k + 1 + t)) - (dg (k + 1 - m + N) - dg (k + 1 - m)) - (dg (k + 1 + m + N) - dg (k + 1 + m))) / 2 := fun N => by
    rw [← sum_dg p1, ← sum_dg p2, ← sum_dg p3, ← sum_dg p4, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun l _ => ?_
    have hl := l.cast_nonneg (α := ℝ)
    have q1 : k + 1 - t + l ≠ 0 := by positivity
    have q2 : k + 1 + t + l ≠ 0 := by positivity
    have q3 : k + 1 - m + l ≠ 0 := by positivity
    have q4 : k + 1 + m + l ≠ 0 := by positivity
    rw [show k + (1 + l - t) = k + 1 - t + l by ring, show k + (1 + l + t) = k + 1 + t + l by ring, show k + (1 + l - m) = k + 1 - m + l by ring, show k + (1 + l + m) = k + 1 + m + l by ring]
    field_simp; ring
  simp only [e]
  have T := ((((tendsto_dg (k + 1 - t)).add (tendsto_dg (k + 1 + t))).sub ((tendsto_dg (k + 1 - m)).add (tendsto_dg (k + 1 + m)))).add_const (dg (k + 1 - m) + dg (k + 1 + m) - dg (k + 1 - t) - dg (k + 1 + t))).div_const 2
  have e2 : (0 + 0 - (0 + 0) + (dg (k + 1 - m) + dg (k + 1 + m) - dg (k + 1 - t) - dg (k + 1 + t))) / 2 = Psi m k - Psi t k := by unfold Psi; ring
  rw [e2] at T
  exact T.congr fun N => by ring

/-- The size of the exact kernel, for two labels of comparable size. -/
lemma ker_lower (al be Δ : ℝ) (hbe : |be| ≤ al) : ∃ c : ℝ, 0 < c ∧ ∀ D, Par al be Δ D → D.Weight (wgt D) → ∀ i j : ℕ, j < i → i < D.n → D.ell i ≤ D.A / 2 → Real.log (1 + i) - Real.log (1 + j) ≤ 1 →
    c / ((i : ℝ) - j) ≤ √(wgt D i) * √(wgt D j) * D.ker (wgt D) i j := by
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  obtain ⟨K₁, hK₁, h1⟩ := R_bounds hal
  obtain ⟨K₂, hK₂, h2⟩ := wt_bounds hbe
  let Q := 2 * al + 2 * K₁ + (|2 * al + 2 * be + 1| + 2 * K₂ + |2 * Δ * (1 + 2 * Δ)|) / 2
  refine ⟨Real.exp (-Q) / 3, by positivity, fun D hD hW i j hji hi hA hx => ?_⟩
  have hj : j < D.n := by omega
  have hij : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
  have hj0 := j.cast_nonneg (α := ℝ)
  have wi := hW.pos i hi
  have wj := hW.pos j hj
  have hell : D.ell j ≤ D.A / 2 := le_trans (by unfold Dat.ell; linarith) hA
  have hx0 : 0 ≤ Real.log (1 + i) - Real.log (1 + j) := sub_nonneg.2 (Real.log_le_log (by linarith) (by linarith))
  have hi3 : (1 : ℝ) + i ≤ 3 * (1 + j) := by
    have a1 := Real.exp_le_exp.2 hx
    rw [Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at a1
    have := Real.exp_one_lt_d9
    nlinarith
  -- the coefficient
  have r1 := abs_le.1 (h1 D hD.al i)
  have r2 := abs_le.1 (h1 D hD.al j)
  have w1 := abs_le.1 (h2 i)
  have w2 := abs_le.1 (h2 j)
  have y1 := yt_bounds D hi
  have y2 := yt_bounds D hj
  have ly : -(2 * Δ * (1 + 2 * Δ)) ≤ Real.log (yt D.al D.A D.C i) := by
    have a1 := Real.log_le_log (Real.exp_pos _) (y1.2.2 hA)
    rw [Real.log_exp, hD.CA] at a1
    have a2 : D.ell i / D.A ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith [A_pos D])]; linarith
    have a3 : 0 ≤ D.ell i / D.A := div_nonneg (D.ell_nonneg i) (by linarith [A_pos D])
    have a4 : (D.ell i / D.A) ^ 2 ≤ 1 / 4 := by nlinarith
    have a5 : 0 ≤ Δ * (1 + 2 * Δ) := mul_nonneg hD.nonneg (by linarith [hD.nonneg])
    nlinarith
  have ly2 : Real.log (yt D.al D.A D.C j) ≤ 0 := Real.log_nonpos y2.1.le y2.2.1
  have key : Real.exp (-Q) ≤ √(wgt D i) / √(wgt D j) * (D.R j / D.R i) := by
    have p : 0 < √(wgt D i) / √(wgt D j) * (D.R j / D.R i) := mul_pos (div_pos (Real.sqrt_pos.2 wi) (Real.sqrt_pos.2 wj)) (div_pos (D.R_pos j) (D.R_pos i))
    rw [← Real.le_log_iff_exp_le p, Real.log_mul (by have := Real.sqrt_pos.2 wi; have := Real.sqrt_pos.2 wj; positivity) (by have := D.R_pos j; have := D.R_pos i; positivity),
      Real.log_div (Real.sqrt_pos.2 wi).ne' (Real.sqrt_pos.2 wj).ne', Real.log_div (D.R_pos j).ne' (D.R_pos i).ne', Real.log_sqrt wi.le, Real.log_sqrt wj.le, wgt_eq D hi, wgt_eq D hj, hD.al, hD.be,
      Real.log_mul (wt_pos hbe i).ne' (by rw [← hD.al]; exact y1.1.ne'), Real.log_mul (wt_pos hbe j).ne' (by rw [← hD.al]; exact y2.1.ne')]
    rw [hD.al] at ly ly2
    have b1 : -|2 * al + 2 * be + 1| ≤ (2 * al + 2 * be + 1) * (Real.log (1 + i) - Real.log (1 + j)) := by
      have := neg_abs_le ((2 * al + 2 * be + 1) * (Real.log (1 + i) - Real.log (1 + j)))
      rw [abs_mul, abs_of_nonneg hx0] at this
      nlinarith [abs_nonneg (2 * al + 2 * be + 1)]
    have b2 : 2 * al * (Real.log (1 + i) - Real.log (1 + j)) ≤ 2 * al := mul_le_of_le_one_right (by linarith) hx
    have b3 := le_abs_self (2 * Δ * (1 + 2 * Δ))
    simp only [Q]
    linarith [r1.1, r1.2, r2.1, r2.2, w1.1, w1.2, w2.1, w2.2]
  rw [Dat.ker_eq]
  have hl : D.ell i - D.ell j = i - j := by unfold Dat.ell; ring
  have hd : (0 : ℝ) < i - j := by linarith
  have hell0 := D.ell_nonneg j
  have hell1 := D.ell_nonneg i
  have q1 : 1 / 3 ≤ (2 * D.ell j + 1) / (D.ell i + D.ell j + 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    unfold Dat.ell
    have := D.al_nonneg
    linarith
  have e : √(wgt D i) * √(wgt D j) * (D.R j / (wgt D j * D.R i) * ((2 * D.ell j + 1) / ((D.ell i - D.ell j) * (D.ell i + D.ell j + 1)))) =
      √(wgt D i) / √(wgt D j) * (D.R j / D.R i) * ((2 * D.ell j + 1) / (D.ell i + D.ell j + 1)) / (i - j) := by
    have a1 := (Real.sqrt_pos.2 wj).ne'
    have a2 := (D.R_pos i).ne'
    have a3 : D.ell i + D.ell j + 1 ≠ 0 := by positivity
    rw [hl]
    nth_rewrite 2 [← Real.sq_sqrt wj.le]
    field_simp
  rw [e, div_right_comm, div_eq_mul_one_div (Real.exp (-Q) / _), show Real.exp (-Q) / (i - j) * (1 / 3) = Real.exp (-Q) * (1 / 3) / (i - j) by ring]
  refine div_le_div_of_nonneg_right ?_ hd.le
  exact mul_le_mul key q1 (by norm_num) ((Real.exp_pos _).le.trans key)

end PairingMeasurements.Frame
