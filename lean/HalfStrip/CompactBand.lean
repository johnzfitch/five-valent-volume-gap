/-
Compactness of the finite operators in the half-strip, part 11: along a sequence of spins of one pattern the estimates (I), (II), (III)
of `SquareRootGrowth/DiamFaces.lean` bound the arrays on bounded strips and their mass beyond. The localized moments in (I) are
bounded by the input norm, so nothing about the kernel is used.
-/
import HalfStrip.CompactSeq
import SquareRootGrowth.DiamKernel
import SquareRootGrowth.DiamFirstMain
import SquareRootGrowth.DiamBaseMain
import SquareRootGrowth.DiamTailMain

namespace HalfStrip

open MeasureTheory Set VolumeGap UniformGap SquareRootGrowth SquareRootGrowth.Diam Filter Topology

variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}

/-- In the end the spins are in a fixed window. -/
lemma ev_win (hc : 0 < c) (h : Grids m dn lam c S o) : ∃ (D : ℕ) (Γ : ℝ), ∀ᶠ k in atTop, InWin D Γ (sq S o k) := by
  refine ⟨m + dn + lam.natAbs, 2 / c ^ 2 + 2 * c ^ 2, ?_⟩
  have hc2 : 0 < c ^ 2 := by positivity
  filter_upwards [(kp_sq h).eventually_const_lt (show c ^ 2 / 2 < c ^ 2 by linarith),
    (kp_sq h).eventually_lt_const (show c ^ 2 < 2 * c ^ 2 by linarith)] with k h1 h2
  obtain ⟨d1, d2, d3, d4⟩ := sq_data h k
  have hb := sq_bpos (S := S) (o := o) k
  have hκ := kp_pos (S k)
  rw [lt_div_iff₀ hb] at h1
  rw [div_lt_iff₀ hb] at h2
  have ek : kap (sq S o k) = kp (S k) := rfl
  have hl : (((lam.natAbs : ℕ) : ℝ)) = |(lam : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have d0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg dn
  have l0 := abs_nonneg (lam : ℝ)
  refine ⟨d1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ek]
    have : (sq S o k).b ≤ 2 / c ^ 2 * kp (S k) ^ 2 := by rw [div_mul_eq_mul_div, le_div_iff₀ hc2]; linarith
    nlinarith [mul_nonneg hc2.le (sq_nonneg (kp (S k)))]
  · rw [ek]
    have : 0 ≤ 2 / c ^ 2 * (sq S o k).b := by positivity
    linarith
  · rw [d4]; push_cast [hl]
    rw [show (sq S o k).b - (lam : ℝ) / 2 - (sq S o k).b = -((lam : ℝ) / 2) by ring, abs_neg, abs_div, abs_two]; linarith
  · rw [d3]; push_cast [hl]; linarith
  · rw [d2]; push_cast [hl]; linarith

/-- In the end the ends of the grid are far beyond a bounded strip. -/
lemma ev_cap (hc : 0 < c) (h : Grids m dn lam c S o) (A B : ℝ) : ∀ᶠ k in atTop, A * kp (S k) + B ≤ (sq S o k).b := by
  have h1 : Tendsto (fun k => kp (S k) / (sq S o k).b) atTop (𝓝 0) := by
    have := (kp_sq h).mul (kp_top hc h).inv_tendsto_atTop
    rw [mul_zero] at this
    refine this.congr fun k => ?_
    have := kp_pos (S k); simp only [Pi.inv_apply]; field_simp
  have h2 := (h1.const_mul A).add ((sq_btop h).inv_tendsto_atTop.const_mul B)
  rw [mul_zero, mul_zero, add_zero] at h2
  filter_upwards [h2.eventually_lt_const one_pos] with k hk
  have hb := sq_bpos (S := S) (o := o) k
  simp only [Pi.inv_apply] at hk
  rw [show A * (kp (S k) / (sq S o k).b) + B * ((sq S o k).b)⁻¹ = (A * kp (S k) + B) / (sq S o k).b by field_simp, div_lt_one hb] at hk
  exact hk.le

/-- **The bound on bounded strips and the tail** along the sequence. -/
theorem band_seq (hc : 0 < c) (h : Grids m dn lam c S o) {w : ℕ → ℕ → ℕ → ℝ} (hw : ∀ k, OnNds (sq S o k) (w k)) {B : ℝ}
    (hin : ∀ k, √(massD (sq S o k) (w k)) ≤ B) (hout : ∀ k, et (sq S o k) (w k) ≤ B) :
    (∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, BandB (sq S o k) (w k) R C) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ k in atTop, tailM (sq S o k) (w k) R ≤ ε := by
  obtain ⟨D, Γ, hwin⟩ := ev_win hc h
  obtain ⟨δ, hδ, hδ1, h1, h2⟩ := core_of_faces (N := m) ⟨fun q _ => firstCorner q D Γ, baseBand D Γ, tailBound D Γ⟩
  have hB : 0 ≤ B := (Real.sqrt_nonneg _).trans (hin 0)
  set E := (1 + 14 / δ) * B with hE
  have hE0 : 0 ≤ E := by positivity
  have hBE : B ≤ E := by rw [hE]; have : 0 ≤ 14 / δ * B := by positivity
                         linarith
  have adm : ∀ k, Adm m (sq S o k) := fun k => ⟨m, le_rfl, by
    have := (h.family k).2.2.1
    exact this.symm⟩
  have ek : ∀ k, kap (sq S o k) = kp (S k) := fun _ => rfl
  have hmom : ∀ᶠ k in atTop, MomB (sq S o k) δ (w k) E := by
    filter_upwards [(kp_top hc h).eventually_ge_atTop (1 / δ)] with k hk q _ j _
    refine (mom_le (sq_data h k).1 hδ (by linarith) ?_ (w k) j).trans ?_
    · rw [ek]; rw [div_le_iff₀ hδ] at hk; linarith
    · calc _ ≤ 14 / δ * B := mul_le_mul_of_nonneg_left (hin k) (by positivity)
        _ ≤ E := by rw [hE]; linarith
  constructor
  · intro R
    obtain ⟨C, K₀, hC, f⟩ := h1 R
    refine ⟨C * E, by positivity, ?_⟩
    filter_upwards [hwin, hmom, (kp_top hc h).eventually_ge_atTop K₀] with k g1 g2 g3
    exact f _ _ _ g1 (adm k) g3 (hw k) ((hout k).trans hBE) g2
  · intro ε hε
    obtain ⟨R, K₀, hR, f⟩ := h2 (ε / (E ^ 2 + 1)) (by positivity)
    refine ⟨R, hR, ?_⟩
    filter_upwards [hwin, hmom, (kp_top hc h).eventually_ge_atTop K₀] with k g1 g2 g3
    refine (f _ _ _ g1 (adm k) g3 (hw k) ((hout k).trans hBE) g2).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

end HalfStrip
