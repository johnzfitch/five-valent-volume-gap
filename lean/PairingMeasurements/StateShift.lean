/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: multiplication by `(1 + l)^{i s}` shifts the frequency of an exact wave, up to an error of the size
`(1 + i)^{-3/2}` (`shift`).
-/
import PairingMeasurements.StatePhase
import PairingMeasurements.WaveSize
import PairingMeasurements.FrameSlow

namespace PairingMeasurements.State

open Finset Radial Wave
open Box (sg)

/-- The phase of a wave in terms of the two sums of angles. -/
lemma ph_arcs (D : Dat) (y : ℝ) (i : ℕ) : ph D y i = arcs (ga D) y i + arcs (gb D) y i := by unfold ph arcs; rw [sum_add_distrib]

/-- `c` is the constant of the angles at `q`, with the bound `K` for `|t| ≤ T`. -/
def IsPhase (q T K : ℝ) (c : ℝ → ℝ) : Prop := (∀ t, |t| ≤ T → ∀ n : ℕ, |arcs q t n - t * Real.log (1 + n) - c t| ≤ K * |t| / (n + 1)) ∧
  ∀ t t', |t| ≤ T → |t'| ≤ T → |c t - c t'| ≤ K * |t - t'|

lemma exp_I_sub (x x' : ℝ) : ‖Complex.exp (Complex.I * x) - Complex.exp (Complex.I * x')‖ ≤ |x - x'| := by
  have h : Complex.exp (Complex.I * x) - Complex.exp (Complex.I * x') = Complex.exp (Complex.I * x') * (Complex.exp (Complex.I * ((x - x' : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h, norm_mul, mul_comm Complex.I (x' : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma log_ell (D : Dat) (i : ℕ) : |Real.log (1 + D.ell i) - Real.log (1 + i)| ≤ D.al / (1 + i) := by
  have h0 := D.al_nonneg
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  have he : D.ell i = D.al + i := rfl
  rw [← Real.log_div (by rw [he]; positivity) (by positivity), abs_of_nonneg (Real.log_nonneg (by rw [he, le_div_iff₀ (by positivity)]; linarith))]
  refine (Real.log_le_sub_one_of_pos (by rw [he]; positivity)).trans (le_of_eq ?_)
  rw [he]; field_simp; ring

/-- **The shift.** -/
theorem shift (al be Δ Y : ℝ) (hbe : |be| ≤ al) (hY : 0 ≤ Y) (Ka Kb : ℝ) (hKa : 0 ≤ Ka) (hKb : 0 ≤ Kb) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Dat, Par al be Δ D → ∀ ca cb : ℝ → ℝ, IsPhase (ga D) Y Ka ca → IsPhase (gb D) Y Kb cb →
    ∀ y y', |y| ≤ Y → |y'| ≤ Y → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ C ∧ ∀ i < D.n,
      ‖Complex.exp (Complex.I * ((2 * (y' - y) * Real.log (1 + D.ell i) : ℝ) : ℂ)) * ew D y' i - ((ρ : ℝ) : ℂ) * Complex.exp (Complex.I * (((ca y + cb y) - (ca y' + cb y') : ℝ) : ℂ)) * ew D y i‖ ^ 2 ≤
        C / (1 + (i : ℝ)) ^ 3 := by
  obtain ⟨_, Cm, _, hCm, hm⟩ := md_bounds al be Δ Y hbe
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  set E : ℝ := Real.exp (8 * Y ^ 2) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set Q : ℝ := 4 * Y * al + 2 * Y * (Ka + Kb) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  refine ⟨E + (E * Q + E * (8 * Y ^ 2)) ^ 2 * Cm, by positivity, fun D hD ca cb hca hcb y y' hy hy' => ?_⟩
  have hlr : ∀ t, |t| ≤ Y → ∀ i ≤ D.n, |lr D t D.n - lr D t i| ≤ 4 * Y ^ 2 / (i + 1) := fun t ht i hi => lr_ratio Y D ht hi
  set r : ℝ := lr D y' D.n - lr D y D.n with hr
  have hr8 : r ≤ 8 * Y ^ 2 := by
    have h1 := hlr y hy 0 (Nat.zero_le _)
    have h2 := hlr y' hy' 0 (Nat.zero_le _)
    rw [lr_zero, sub_zero, Nat.cast_zero, zero_add, div_one] at h1 h2
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]
  refine ⟨Real.exp r, Real.exp_pos _, (Real.exp_le_exp.2 hr8).trans (le_add_of_nonneg_right (by positivity)), fun i hi => ?_⟩
  have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
  -- the moduli
  set m : ℝ := md D y i with hmd
  set r₁ : ℝ := lr D y' i - lr D y i with hr₁
  have e1 : ew D y' i = ((m * Real.exp r₁ : ℝ) : ℂ) * Complex.exp (Complex.I * ((-ph D y' i : ℝ) : ℂ)) := by
    unfold ew
    have : w0 D i * Real.exp (lr D y' i) = m * Real.exp r₁ := by
      rw [hmd, hr₁]; unfold md; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [this]; congr 2; push_cast; ring
  have e2 : ew D y i = (m : ℂ) * Complex.exp (Complex.I * ((-ph D y i : ℝ) : ℂ)) := by
    unfold ew; rw [hmd]; unfold md; congr 2; push_cast; ring
  have hr₁8 : |r₁ - r| ≤ 8 * Y ^ 2 / (1 + i) := by
    have h1 := abs_le.1 (hlr y hy i hi.le)
    have h2 := abs_le.1 (hlr y' hy' i hi.le)
    have h3 : 8 * Y ^ 2 / (1 + (i : ℝ)) = 2 * (4 * Y ^ 2 / (i + 1)) := by rw [add_comm (1 : ℝ)]; ring
    rw [h3, abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hr₁m : r₁ ≤ 8 * Y ^ 2 := by
    have h1 := lr_ratio Y D hy (Nat.zero_le i)
    have h2 := lr_ratio Y D hy' (Nat.zero_le i)
    rw [lr_zero, sub_zero, Nat.cast_zero, zero_add, div_one] at h1 h2
    linarith [(abs_le.1 h1).1, (abs_le.1 h2).2]
  -- the phases
  set θ₁ : ℝ := 2 * (y' - y) * Real.log (1 + D.ell i) - ph D y' i with hθ₁
  set θ₂ : ℝ := (ca y + cb y) - (ca y' + cb y') - ph D y i with hθ₂
  have hθ : |θ₁ - θ₂| ≤ Q / (1 + i) := by
    have a1 := hca.1 y hy i; have a2 := hca.1 y' hy' i; have a3 := hcb.1 y hy i; have a4 := hcb.1 y' hy' i
    have a5 := log_ell D i
    rw [hD.al] at a5
    have b1 : |2 * (y' - y) * (Real.log (1 + D.ell i) - Real.log (1 + i))| ≤ 4 * Y * (al / (1 + i)) := by
      rw [abs_mul]
      refine mul_le_mul ?_ a5 (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_two]; have := abs_sub y' y; linarith
    have mono : ∀ {K t : ℝ}, 0 ≤ K → |t| ≤ Y → K * |t| / ((i : ℝ) + 1) ≤ K * Y / (i + 1) := fun hK ht => by gcongr
    have c1 := abs_le.1 (a1.trans (mono hKa hy)); have c2 := abs_le.1 (a2.trans (mono hKa hy'))
    have c3 := abs_le.1 (a3.trans (mono hKb hy)); have c4 := abs_le.1 (a4.trans (mono hKb hy'))
    have c5 := abs_le.1 b1
    have e : θ₁ - θ₂ = 2 * (y' - y) * (Real.log (1 + D.ell i) - Real.log (1 + i)) + (arcs (ga D) y i - y * Real.log (1 + i) - ca y) + (arcs (gb D) y i - y * Real.log (1 + i) - cb y) -
        (arcs (ga D) y' i - y' * Real.log (1 + i) - ca y') - (arcs (gb D) y' i - y' * Real.log (1 + i) - cb y') := by
      rw [hθ₁, hθ₂, ph_arcs, ph_arcs]; ring
    have e' : Q / (1 + (i : ℝ)) = 4 * Y * (al / (1 + i)) + 2 * (Ka * Y / (i + 1)) + 2 * (Kb * Y / (i + 1)) := by rw [hQ, add_comm (i : ℝ) 1]; ring
    rw [e, e', abs_le]
    constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, c5.1, c5.2]
  -- together
  have hm0 : 0 ≤ m := mul_nonneg (w0_pos D (SectorRow.wgt_weight D) hi).le (Real.exp_pos _).le
  have big : ‖Complex.exp (Complex.I * ((2 * (y' - y) * Real.log (1 + D.ell i) : ℝ) : ℂ)) * ew D y' i - ((Real.exp r : ℝ) : ℂ) * Complex.exp (Complex.I * (((ca y + cb y) - (ca y' + cb y') : ℝ) : ℂ)) * ew D y i‖ ≤
      m * ((E * Q + E * (8 * Y ^ 2)) / (1 + i)) := by
    have f1 : Complex.exp (Complex.I * ((2 * (y' - y) * Real.log (1 + D.ell i) : ℝ) : ℂ)) * ew D y' i = ((m * Real.exp r₁ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)) := by
      rw [e1, mul_left_comm, ← Complex.exp_add]; congr 2; rw [hθ₁]; push_cast; ring
    have f2 : ((Real.exp r : ℝ) : ℂ) * Complex.exp (Complex.I * (((ca y + cb y) - (ca y' + cb y') : ℝ) : ℂ)) * ew D y i = ((m * Real.exp r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ)) := by
      have : Complex.exp (Complex.I * (θ₂ : ℂ)) = Complex.exp (Complex.I * (((ca y + cb y) - (ca y' + cb y') : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-ph D y i : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; rw [hθ₂]; push_cast; ring
      rw [e2, this]; push_cast; ring
    have g1 := (exp_I_sub θ₁ θ₂).trans hθ
    have g2 := (Frame.exp_lip hr₁m hr8).trans (mul_le_mul_of_nonneg_left hr₁8 (Real.exp_pos _).le)
    have g3 : Real.exp r₁ ≤ E := Real.exp_le_exp.2 hr₁m
    have n1 : ‖((m * Real.exp r₁ : ℝ) : ℂ) * (Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)))‖ ≤ m * (E * (Q / (1 + i))) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul g3 g1 (norm_nonneg _) (by positivity)) hm0
    have n2 : ‖((m * (Real.exp r₁ - Real.exp r) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ m * (E * (8 * Y ^ 2 / (1 + i))) := by
      rw [norm_mul, Complex.norm_real, mul_comm Complex.I (θ₂ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg hm0]
      exact mul_le_mul_of_nonneg_left g2 hm0
    rw [f1, f2, show ((m * Real.exp r₁ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ)) - ((m * Real.exp r : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ)) =
      ((m * Real.exp r₁ : ℝ) : ℂ) * (Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))) + ((m * (Real.exp r₁ - Real.exp r) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ)) by
      push_cast; ring]
    exact (norm_add_le _ _).trans ((add_le_add n1 n2).trans (le_of_eq (by ring)))
  refine (pow_le_pow_left₀ (norm_nonneg _) big 2).trans ?_
  rw [mul_pow, div_pow]
  have h1 := (hm D hD y hy i hi).1
  rw [← hmd] at h1
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  rw [div_mul_div_comm, show (1 + (i : ℝ)) * (1 + i) ^ 2 = (1 + i) ^ 3 by ring]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end PairingMeasurements.State
