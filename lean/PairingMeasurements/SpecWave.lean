/-
The standing waves as approximate eigenvectors of the operator of a sector.
-/
import PairingMeasurements.SpecSector
import PairingMeasurements.WaveEst
import PairingMeasurements.FrameThm

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

/-- The standing wave with the number `s`. -/
noncomputable def wav (D : Dat) (L : ℝ) (s : ℕ) : EuclideanSpace ℂ (Fin D.n) := WithLp.toLp 2 fun i : Fin D.n => (us D (ys L s) (pha D (ys L s)) i : ℂ)

/-- Its energy. -/
noncomputable def lev (q L : ℝ) (s : ℕ) : ℝ := mm q (Real.pi * s / L)

lemma lev_eq (q L : ℝ) (s : ℕ) : mm q (2 * ys L s) = lev q L s := by unfold lev ys; congr 1; ring

lemma wav_star (D : Dat) (L : ℝ) (s : ℕ) : wav D L s = WithLp.toLp 2 fun i : Fin D.n => star ((fun i : ℕ => (us D (ys L s) (pha D (ys L s)) i : ℂ)) i) := by
  unfold wav; congr 1; funext i; exact (Complex.conj_ofReal _).symm

lemma inner_wav (s : ℕ) (v : EuclideanSpace ℂ (Fin D.n)) : inner ℂ (wav D L s) v = Tr D L (ex v) s := by
  unfold Tr
  rw [sum_ex (n := D.n) (f := fun i => (us D (ys L s) (pha D (ys L s)) i : ℂ) * ex v i), PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [ex_fin, RCLike.inner_apply, mul_comm]
  congr 1; exact Complex.conj_ofReal _

/-- The mass at both ends is at most the whole mass. -/
lemma ends_le (h : D.Sys (wgt D) P) (v : ℕ → ℂ) : 0 ≤ ends D P v ∧ ends D P v ≤ 2 * nsq D v := by
  have h1 := om_isometry h v
  have h2 : ∀ (f : ℕ → ℂ), ∑ i ∈ range D.n, ‖f i‖ ^ 2 / (1 + i) ≤ ∑ i ∈ range D.n, ‖f i‖ ^ 2 := fun f => sum_le_sum fun i _ =>
    div_le_self (sq_nonneg _) (by linarith [i.cast_nonneg (α := ℝ)])
  refine ⟨add_nonneg (sum_nonneg fun i _ => by positivity) (sum_nonneg fun i _ => by positivity), ?_⟩
  have h3 := add_le_add (h2 v) (h2 (tv D P v))
  refine h3.trans (le_of_eq ?_)
  change _ + ∑ κ ∈ range D.n, ‖∑ i ∈ range D.n, (om D P i κ : ℂ) * v i‖ ^ 2 = _
  rw [h1]; unfold nsq; ring

/-- **The waves are approximate eigenvectors.** -/
theorem wav_resid (al be Δ C₀ Ct Y : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hY : 0 ≤ Y) (hC₀ : 0 ≤ C₀) : ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n → ∀ s, |ys L s| ≤ Y →
    ∀ v, ‖inner ℂ (wav D L s) (opT D P L v) - lev ((al - be + 1) / 2) L s * inner ℂ (wav D L s) v‖ ≤ C * |ys L s| * √(ends D P (ex v)) + C * √(Real.log D.n) / D.n * √(nsq D (ex v)) := by
  obtain ⟨C₁, hC₁, h1⟩ := pha_bound al be Y
  obtain ⟨C, n₀, hC, h2⟩ := residual al be Δ Y C₀ C₁ hbe hΔ hY hC₀ hC₁
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (Real.exp (C₀ + 1))
  refine ⟨C, max n₀ n₁, hC, fun D D' P P' L h hn s hs v => ?_⟩
  have hn1 : Real.exp (C₀ + 1) < D.n := lt_of_lt_of_le hn₁ (by exact_mod_cast (le_max_right _ _).trans hn)
  have hnp : (1 : ℝ) ≤ D.n := le_trans (Real.one_le_exp (by linarith)) hn1.le
  have hL : 0 < L := by
    have a1 : C₀ + 1 < Real.log D.n := (Real.lt_log_iff_exp_lt (by linarith)).2 hn1
    have a2 := (abs_le.1 h.hL).1
    have a3 : C₀ / D.n ≤ C₀ := div_le_self hC₀ hnp
    linarith
  have e := h2 D D' P P' h.par h.two ((le_max_left _ _).trans hn) L h.hL (ys L s) s hs (by unfold ys; field_simp) (pha D (ys L s)) (h1 D h.par.al h.par.be _ hs) (ex v)
  rw [lev_eq, show ga D = (al - be + 1) / 2 by rw [ga_eq, h.par.al, h.par.be], ← opT_inner, ← wav_star] at e
  rw [inner_wav (s := s) v]
  exact e

lemma norm_resid (T : EuclideanSpace ℂ (Fin D.n) →ₗ[ℂ] EuclideanSpace ℂ (Fin D.n)) (hT : T.IsSymmetric) {u : EuclideanSpace ℂ (Fin D.n)} {m C : ℝ} (h : ∀ v, ‖inner ℂ u (T v) - m * inner ℂ u v‖ ≤ C * ‖v‖) (hC : 0 ≤ C) : ‖T u - (m : ℂ) • u‖ ≤ C := by
  set x := T u - (m : ℂ) • u with hx
  have h1 : inner ℂ x x = inner ℂ u (T x) - m * inner ℂ u x := by
    nth_rewrite 1 [hx]
    rw [inner_sub_left, hT, inner_smul_left, Complex.conj_ofReal]
  have h2 := h x
  rw [← h1, inner_self_eq_norm_sq_to_K, norm_pow] at h2
  have h3 : ‖((‖x‖ : ℝ) : ℂ)‖ = ‖x‖ := by rw [Complex.norm_real, norm_norm]
  change ‖((‖x‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at h2
  rw [h3] at h2
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg x]

/-- The residual in the norm. -/
theorem wav_norm (al be Δ C₀ Ct Y : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hY : 0 ≤ Y) (hC₀ : 0 ≤ C₀) : ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n → ∀ s, |ys L s| ≤ Y →
    ‖opT D P L (wav D L s) - (lev ((al - be + 1) / 2) L s : ℂ) • wav D L s‖ ≤ C := by
  obtain ⟨C, n₀, hC, h⟩ := wav_resid al be Δ C₀ Ct Y hbe hΔ hY hC₀
  refine ⟨C * Y * 2 + C, n₀ + 1, by positivity, fun D D' P P' L hs hn s hy => ?_⟩
  have hnp : (1 : ℝ) ≤ D.n := by exact_mod_cast (by omega : 1 ≤ D.n)
  refine norm_resid _ (Matrix.isSymmetric_toEuclideanLin_iff.2 (mt_herm L)) (fun v => (h D D' P P' L hs (by omega) s hy v).trans ?_) (by positivity)
  obtain ⟨e1, e2⟩ := ends_le hs.two.sys (ex v)
  rw [nsq_ex] at e2 ⊢
  have e3 : √(ends D P (ex v)) ≤ 2 * ‖v‖ := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg ‖v‖]
  have e4 : √(Real.log D.n) / D.n ≤ 1 := by
    rw [div_le_one (by linarith), Real.sqrt_le_left (by linarith)]
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < D.n)
    nlinarith
  rw [Real.sqrt_sq (norm_nonneg _), mul_div_assoc]
  have e5 : C * |ys L s| * √(ends D P (ex v)) ≤ C * Y * (2 * ‖v‖) := mul_le_mul (mul_le_mul_of_nonneg_left hy hC) e3 (Real.sqrt_nonneg _) (by positivity)
  have e6 : C * (√(Real.log D.n) / D.n) * ‖v‖ ≤ C * 1 * ‖v‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e4 hC) (norm_nonneg _)
  linarith

end PairingMeasurements.Spec
