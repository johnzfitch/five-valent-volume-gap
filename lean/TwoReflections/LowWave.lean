/-
"Two Reflections at Fixed Common Spin", the low levels, part 17: the explicit wave on the scale `log N / log M` tends to a cosine or a sine.
-/
import TwoReflections.LowRefl
import TwoReflections.ModeShape
import TwoReflections.LowSlow

namespace TwoReflections.Low

open Real Filter Topology Mode Finset

/-- The two waves with the phase `u`. -/
noncomputable def shp (ρ : ℂ) (u : ℝ) : ℂ := ρ * Complex.exp (-(u * Complex.I)) + Complex.exp (u * Complex.I)

lemma midAmp_eq (S R : ℕ) (lam : ℤ) (p : ℝ) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) {n : ℕ} (hn : n % 2 = 1) :
    midAmp S R lam p M n N = Left.profile S R n * shp (Right.reflRight S lam R p) (p * (log N - log M)) := by
  have h : ((N / M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hs : (-1 : ℂ) ^ (n + 1) = 1 := Even.neg_one_pow (Nat.even_iff.2 (by omega))
  unfold midAmp shp
  rw [Complex.cpow_def_of_ne_zero h, Complex.cpow_def_of_ne_zero h, ← Complex.ofReal_log (by positivity), log_div hN.ne' hM.ne', hs, one_mul,
    show ((log N - log M : ℝ) : ℂ) * -(p * Complex.I) = -(((p * (log N - log M) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    show ((log N - log M : ℝ) : ℂ) * (p * Complex.I) = ((p * (log N - log M) : ℝ) : ℂ) * Complex.I by push_cast; ring]

open Classical in
/-- The real part or the imaginary part, half of it. -/
noncomputable def half (r : Prop) (c : ℂ) : ℝ := if r then c.re / 2 else c.im / 2

open Classical in
/-- The limit of the wave. -/
noncomputable def wv (r : Prop) (t : ℝ) : ℝ := if r then cos t else sin t

lemma abs_half (r : Prop) (c : ℂ) : |half r c| ≤ ‖c‖ / 2 := by
  unfold half
  split_ifs <;> rw [abs_div, abs_two]
  · exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm c) two_pos.le
  · exact div_le_div_of_nonneg_right (Complex.abs_im_le_norm c) two_pos.le

lemma half_shp (r : Prop) (u : ℝ) : half r (shp ((FreeEnd.Lower.Basis.sg r : ℝ) : ℂ) u) = wv r u := by
  have h1 : Complex.exp (u * Complex.I) = cos u + sin u * Complex.I := by rw [Complex.exp_mul_I]; push_cast; rfl
  have h2 : Complex.exp (-(u * Complex.I)) = cos u - sin u * Complex.I := by
    rw [show -((u : ℂ) * Complex.I) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  unfold half shp wv FreeEnd.Lower.Basis.sg
  rw [h1, h2]
  split_ifs
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

lemma norm_shp_sub (ρ ρ' : ℂ) (u u' : ℝ) (h : ‖ρ'‖ ≤ 1) : ‖shp ρ u - shp ρ' u'‖ ≤ ‖ρ - ρ'‖ + 2 * |u - u'| := by
  have n1 : ∀ v : ℝ, ‖Complex.exp (v * Complex.I)‖ = 1 := fun v => Complex.norm_exp_ofReal_mul_I v
  have n2 : ∀ v : ℝ, ‖Complex.exp (-(v * Complex.I))‖ = 1 := fun v => by rw [show -((v : ℂ) * Complex.I) = ((-v : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact n1 _
  have d : ∀ v v' : ℝ, ‖Complex.exp (v * Complex.I) - Complex.exp (v' * Complex.I)‖ ≤ |v - v'| := fun v v' => by
    have e : Complex.exp (v * Complex.I) - Complex.exp (v' * Complex.I) = Complex.exp (v' * Complex.I) * (Complex.exp (Complex.I * ((v - v' : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
    rw [e, norm_mul, n1, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have d' : ‖Complex.exp (-(u * Complex.I)) - Complex.exp (-(u' * Complex.I))‖ ≤ |u - u'| := by
    have := d (-u) (-u')
    rw [show -u - -u' = -(u - u') by ring, abs_neg] at this
    convert this using 4 <;> push_cast <;> ring
  have e : shp ρ u - shp ρ' u' = (ρ - ρ') * Complex.exp (-(u * Complex.I)) + ρ' * (Complex.exp (-(u * Complex.I)) - Complex.exp (-(u' * Complex.I))) +
      (Complex.exp (u * Complex.I) - Complex.exp (u' * Complex.I)) := by unfold shp; ring
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, n2, mul_one]
  have := mul_le_mul h d' (norm_nonneg _) zero_le_one
  linarith [d u u']

lemma norm_shp {ρ : ℂ} (h : ‖ρ‖ ≤ 1) (u : ℝ) : ‖shp ρ u‖ ≤ 2 := by
  have n1 : ∀ v : ℝ, ‖Complex.exp (v * Complex.I)‖ = 1 := fun v => Complex.norm_exp_ofReal_mul_I v
  unfold shp
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, n1, show -((u : ℂ) * Complex.I) = ((-u : ℝ) : ℂ) * Complex.I by push_cast; ring, n1]
  linarith

variable {I : Type*} {U : Ultrafilter I} {S : ℕ} {M : I → ℝ}

/-- **The limit of the wave.** -/
theorem wave_lim {R : ℕ} {lam : ℤ} (hR0 : 0 < R) (hR : (lam - R) % 2 = 0) (hM : Tendsto M U atTop) {p : I → ℝ} {τ : ℝ} (hp : ∀ᶠ i in U, 0 < p i)
    (hτ : Tendsto (fun i => p i * log (M i)) U (𝓝 τ)) : ∀ ε > 0, ∀ η > 0, ∀ᶠ i in U, ∀ k,
      η * log (M i) ≤ log (rk S k) → log (rk S k) ≤ (1 - η) * log (M i) →
        |half (FreeEnd.rightFree lam R) (shp (Right.reflRight S lam R (p i)) (p i * (log (rk S k) - log (M i)))) -
          wv (FreeEnd.rightFree lam R) (τ * (log (rk S k) / log (M i) - 1))| ≤ ε := fun ε hε η hη => by
  have hL : Tendsto (fun i => log (M i)) U atTop := tendsto_log_atTop.comp hM
  have hp0 : Tendsto p U (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hp⟩
    refine (hτ.div_atTop hL).congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with i h
    exact mul_div_cancel_right₀ _ h.ne'
  have h1 := (tendsto_refl S hR0 hR).comp hp0
  have h2 := Metric.tendsto_nhds.1 h1 (ε / 2) (half_pos hε)
  have h3 := Metric.tendsto_nhds.1 hτ (ε / 4) (by positivity)
  filter_upwards [h2, h3, hL.eventually_gt_atTop 0] with i h4 h5 h6 k h7 h8
  rw [dist_eq_norm] at h4
  rw [Real.dist_eq] at h5
  set r := FreeEnd.rightFree lam R
  rw [← half_shp]
  have e : ∀ c c' : ℂ, half r c - half r c' = half r (c - c') := fun c c' => by unfold half; split_ifs <;> simp <;> ring
  rw [e]
  refine (abs_half _ _).trans ?_
  have hsg : ‖((FreeEnd.Lower.Basis.sg r : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs, FreeEnd.Lower.Basis.sg_abs]
  have h9 := norm_shp_sub (Right.reflRight S lam R (p i)) _ (p i * (log (rk S k) - log (M i))) (τ * (log (rk S k) / log (M i) - 1)) hsg
  have h10 : |p i * (log (rk S k) - log (M i)) - τ * (log (rk S k) / log (M i) - 1)| ≤ ε / 4 := by
    have e2 : p i * (log (rk S k) - log (M i)) - τ * (log (rk S k) / log (M i) - 1) = (p i * log (M i) - τ) * (log (rk S k) / log (M i) - 1) := by field_simp
    rw [e2, abs_mul]
    have h11 : 0 ≤ log (rk S k) / log (M i) := hη.le.trans ((le_div_iff₀ h6).2 h7)
    have h12 : log (rk S k) / log (M i) ≤ 1 := ((div_le_iff₀ h6).2 h8).trans (by linarith)
    have := mul_le_mul h5.le (show |log (rk S k) / log (M i) - 1| ≤ 1 from abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    linarith
  have h13 : ‖Right.reflRight S lam R (p i) - ((FreeEnd.Lower.Basis.sg r : ℝ) : ℂ)‖ ≤ ε / 2 := h4.le
  linarith

end TwoReflections.Low
