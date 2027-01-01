/-
The mass at the right end, part 4: the substitution `cosh s' = c² cosh s`. It carries a test function that is cut off to `c² cosh s ≥ 5` to a
test function for `c = 1`. The Jacobian `J = sinh s' / (c² sinh s)` is at most one, and `ℒ'₁ g = J · (ℒ'_c f) ∘ T`, so both norms compare
with the constant one.
-/
import FreeEnd.RightMassOp

namespace FreeEnd.RightMass

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The cutoff: zero for `U ≤ 5`, one for `U ≥ 6`. -/
noncomputable def chi (U : ℝ) : ℝ := Real.smoothTransition (U - 5)

theorem contDiff_chi : ContDiff ℝ ∞ chi := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem chi_zero {U : ℝ} (h : U ≤ 5) : chi U = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem chi_one {U : ℝ} (h : 6 ≤ U) : chi U = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem chi_nonneg (U : ℝ) : 0 ≤ chi U := Real.smoothTransition.nonneg _

theorem chi_le_one (U : ℝ) : chi U ≤ 1 := Real.smoothTransition.le_one _

/-- The function `χ(U) F`. -/
noncomputable def cutU (c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := chi (c ^ 2 * Real.cosh p.1) * F p

/-- The old variable `s` as a function of the new one. -/
noncomputable def th (c s : ℝ) : ℝ := Real.arcosh (Real.cosh s / c ^ 2)

/-- The substitution. -/
noncomputable def T (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (th c p.1, p.2)

/-- The Jacobian. -/
noncomputable def J (c s : ℝ) : ℝ := Real.sinh s / (c ^ 2 * Real.sinh (th c s))

theorem core_cutU {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F) (c : ℝ) : IsCore closed (cutU c F) := by
  obtain ⟨h1, ⟨s₀, h2⟩, ⟨r, hr, h3⟩, h4, h5, h6⟩ := hF
  refine ⟨?_, ⟨s₀, fun p hp h => ?_⟩, ⟨r, hr, fun p hp h => ?_⟩, fun t ht => ?_, fun s hs => ?_, fun hc s hs => ?_⟩
  · exact (contDiff_chi.comp (contDiff_const.mul (Real.contDiff_cosh.comp contDiff_fst))).mul h1
  · rw [cutU, h2 p hp h, mul_zero]
  · rw [cutU, h3 p hp h, mul_zero]
  · rw [cutU, h4 t ht, mul_zero]
  · rw [cutU, h5 s hs, mul_zero]
  · rw [cutU, h6 hc s hs, mul_zero]

section Small

variable {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
include hc hc1

theorem one_lt_arg (s : ℝ) : 1 < Real.cosh s / c ^ 2 := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.one_le_cosh s]

theorem cosh_th (s : ℝ) : Real.cosh (th c s) = Real.cosh s / c ^ 2 := Real.cosh_arcosh (one_lt_arg hc hc1 s).le

theorem U_th (s : ℝ) : c ^ 2 * Real.cosh (th c s) = Real.cosh s := by rw [cosh_th hc hc1]; field_simp

theorem th_pos (s : ℝ) : 0 < th c s := Real.arcosh_pos (one_lt_arg hc hc1 s)

theorem le_th (s : ℝ) : s ≤ th c s := by
  refine (le_abs_self s).trans ?_
  rw [← abs_of_pos (th_pos hc hc1 s), ← Real.cosh_le_cosh, cosh_th hc hc1, le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right (Real.cosh_pos s).le (pow_le_one₀ hc.le hc1.le)

theorem hasDerivAt_th (s : ℝ) : HasDerivAt (th c) (J c s) s := by
  have h1 := (Real.hasDerivAt_arcosh (one_lt_arg hc hc1 s)).comp s ((Real.hasDerivAt_cosh s).div_const (c ^ 2))
  refine h1.congr_deriv ?_
  rw [J, th, Real.sinh_arcosh (one_lt_arg hc hc1 s).le]
  rw [div_mul_eq_div_div, div_eq_mul_inv (Real.sinh s / c ^ 2), mul_comm]

theorem contDiff_th : ContDiff ℝ ∞ (th c) := contDiff_iff_contDiffAt.2 fun s =>
  (Real.contDiffAt_arcosh (one_lt_arg hc hc1 s)).comp s (Real.contDiff_cosh.contDiffAt.div_const _)

theorem J_mul (s : ℝ) : J c s * (c ^ 2 * Real.sinh (th c s)) = Real.sinh s :=
  div_mul_cancel₀ _ (mul_pos (by positivity) (Real.sinh_pos_iff.2 (th_pos hc hc1 s))).ne'

theorem J_pos {s : ℝ} (hs : 0 < s) : 0 < J c s :=
  div_pos (Real.sinh_pos_iff.2 hs) (mul_pos (by positivity) (Real.sinh_pos_iff.2 (th_pos hc hc1 s)))

theorem J_le_one (s : ℝ) : J c s ≤ 1 := by
  have h1 : 0 < c ^ 2 * Real.sinh (th c s) := mul_pos (by positivity) (Real.sinh_pos_iff.2 (th_pos hc hc1 s))
  rw [J, div_le_one h1]
  refine le_of_sq_le_sq ?_ h1.le
  have h2 : (c ^ 2 * Real.sinh (th c s)) ^ 2 = Real.cosh s ^ 2 - c ^ 4 := by
    rw [← U_th hc hc1 s]
    have := Real.cosh_sq (th c s)
    linear_combination -c ^ 4 * this
  have h3 : c ^ 4 ≤ 1 := pow_le_one₀ hc.le hc1.le
  rw [h2, Real.cosh_sq s]; linarith

/-- The substituted function is a test function. -/
theorem core_move {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F) : IsCore closed fun p => cutU c F (T c p) := by
  have h0 : ∀ p : ℝ × ℝ, Real.cosh p.1 ≤ 5 → cutU c F (T c p) = 0 := fun p hp => by
    rw [cutU, T, U_th hc hc1, chi_zero hp, zero_mul]
  have h7 : Real.cosh 1 ≤ 5 := by
    rw [Real.cosh_eq]
    have := Real.exp_one_lt_d9
    have h8 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    linarith
  have h9 : ∀ p : ℝ × ℝ, |p.1| < 1 → cutU c F (T c p) = 0 := fun p hp =>
    h0 p (le_trans (Real.cosh_le_cosh.2 (by rw [abs_one]; exact hp.le)) h7)
  obtain ⟨h1, ⟨s₀, h2⟩, -, h4, h5, h6⟩ := core_cutU hF c
  have hT : ∀ p ∈ closedStrip, T c p ∈ closedStrip := fun p hp => ⟨(th_pos hc hc1 p.1).le, hp.2⟩
  refine ⟨?_, ⟨s₀, fun p hp h => h2 _ (hT p hp) (h.trans (le_th hc hc1 p.1))⟩, ⟨1, one_pos, fun p hp h => h9 p ?_⟩, fun t _ => h9 _ (by simp),
    fun s _ => h5 _ (th_pos hc hc1 s).le, fun hcl s _ => h6 hcl _ (th_pos hc hc1 s).le⟩
  · exact h1.comp (((contDiff_th hc hc1).comp contDiff_fst).prodMk contDiff_snd)
  · rcases h with h | h <;>
    · rw [Prod.dist_eq] at h
      have := (le_max_left _ _).trans_lt h
      rwa [Real.dist_eq, sub_zero] at this

theorem mixed_move {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) : mixed (fun p => f (T c p)) p = J c p.1 * mixed f (T c p) := by
  have h1 : ∀ s, deriv (fun t => f (T c (s, t))) p.2 = fderiv ℝ f (th c s, p.2) (0, 1) := fun s => (hasDerivAt_snd hf (th c s) p.2).deriv
  unfold mixed
  simp_rw [h1]
  have h2 := (hasDerivAt_fst hf (th c p.1) p.2).comp p.1 (hasDerivAt_th hc hc1 p.1)
  rw [mul_comm]
  exact h2.deriv

theorem lop_move (lam : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (p : ℝ × ℝ) :
    lop lam 1 (fun p => f (T c p)) p = J c p.1 * lop lam c f (T c p) := by
  have h1 : W lam 1 p = J c p.1 * W lam c (T c p) := by
    simp only [W, T]
    rw [← U_th hc hc1 p.1, ← J_mul hc hc1 p.1]; ring
  rw [lop, lop, mixed_move hc hc1 hf, h1]; ring

end Small

end FreeEnd.RightMass
