/-
The corner with two zero traces, part 17: the logarithmic cutoff `η_N(p)`, `p = s t`: it is `0` for `p ≤ e^{-2N}` and `1` for `p ≥ e^{-N}`, and
`p η'` and `p (p η')'` are `O(1/N)`.
-/
import HalfStrip.CornerOp

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- The logarithmic cutoff. -/
noncomputable def eta (N p : ℝ) : ℝ := if p ≤ Real.exp (-(2 * N)) then 0 else Real.smoothTransition (2 + Real.log p / N)

theorem eta_zero {N p : ℝ} (h : p ≤ Real.exp (-(2 * N))) : eta N p = 0 := ite_eq_left h

theorem eta_eq {N p : ℝ} (hN : 0 < N) (hp : 0 < p) : eta N p = Real.smoothTransition (2 + Real.log p / N) := by
  rw [eta]
  split_ifs with h
  · refine (Real.smoothTransition.zero_of_nonpos ?_).symm
    have h1 : Real.log p ≤ -(2 * N) := (Real.log_le_iff_le_exp hp).2 h
    have h2 : Real.log p / N ≤ -2 := by rw [div_le_iff₀ hN]; linarith
    linarith
  · rfl

theorem eta_one {N p : ℝ} (hN : 0 < N) (h : Real.exp (-N) ≤ p) : eta N p = 1 := by
  have hp := (Real.exp_pos _).trans_le h
  rw [eta_eq hN hp]
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : -N ≤ Real.log p := (Real.le_log_iff_exp_le hp).2 h
  have h2 : -1 ≤ Real.log p / N := by rw [le_div_iff₀ hN]; linarith
  linarith

theorem abs_eta_le (N p : ℝ) : |eta N p| ≤ 1 := by
  rw [eta]
  split_ifs
  · simp
  · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

theorem contDiff_eta {N : ℝ} (hN : 0 < N) : ContDiff ℝ ∞ (eta N) := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  rcases lt_or_ge 0 p with hp | hp
  · have h1 : ContDiffAt ℝ ∞ (fun p => Real.smoothTransition (2 + Real.log p / N)) p :=
      Real.smoothTransition.contDiff.contDiffAt.comp p (contDiffAt_const.add ((Real.contDiffAt_log.2 hp.ne').div_const N))
    exact h1.congr_of_eventuallyEq ((eventually_gt_nhds hp).mono fun y hy => eta_eq hN hy)
  · have h1 : eta N =ᶠ[𝓝 p] fun _ => 0 := (eventually_lt_nhds (hp.trans_lt (Real.exp_pos _))).mono fun y hy => eta_zero hy.le
    exact contDiffAt_const.congr_of_eventuallyEq h1

theorem exists_ST_bound : ∃ D, 0 ≤ D ∧ ∀ x, |deriv Real.smoothTransition x| ≤ D ∧ |deriv (deriv Real.smoothTransition) x| ≤ D := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hs1 : ContDiff ℝ ∞ (deriv Real.smoothTransition) := (contDiff_infty_iff_deriv.1 hs).2
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hs1.continuous.continuousOn
  obtain ⟨D', hD'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn (hs1.continuous_deriv (by simp)).continuousOn
  have z : ∀ x, x ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · filter_upwards [eventually_lt_nhds hx] with y hy
      have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 0 := (eventually_lt_nhds hy).mono fun z hz => Real.smoothTransition.zero_of_nonpos hz.le
      rw [this.deriv_eq, deriv_const]
    · filter_upwards [eventually_gt_nhds hx] with y hy
      have : Real.smoothTransition =ᶠ[𝓝 y] fun _ => 1 := (eventually_gt_nhds hy).mono fun z hz => Real.smoothTransition.one_of_one_le hz.le
      rw [this.deriv_eq, deriv_const]
  refine ⟨|D| + |D'|, by positivity, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact ⟨(hD x hx).trans ((le_abs_self D).trans (le_add_of_nonneg_right (abs_nonneg _))),
      (hD' x hx).trans ((le_abs_self D').trans (le_add_of_nonneg_left (abs_nonneg _)))⟩
  · rw [(z x hx).deriv_eq, (z x hx).eq_of_nhds, deriv_const, abs_zero]; exact ⟨by positivity, by positivity⟩

theorem deriv_eta {N p : ℝ} (hN : 0 < N) (hp : 0 < p) : deriv (eta N) p = deriv Real.smoothTransition (2 + Real.log p / N) / (N * p) := by
  have h1 : eta N =ᶠ[𝓝 p] fun p => Real.smoothTransition (2 + Real.log p / N) := (eventually_gt_nhds hp).mono fun y hy => eta_eq hN hy
  have h2 : HasDerivAt (fun p => 2 + Real.log p / N) (p⁻¹ / N) p := ((Real.hasDerivAt_log hp.ne').div_const N).const_add 2
  have h3 := ((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp) (2 + Real.log p / N)).hasDerivAt.comp p h2
  rw [h1.deriv_eq, show (fun p => Real.smoothTransition (2 + Real.log p / N)) = Real.smoothTransition ∘ fun p => 2 + Real.log p / N from rfl, h3.deriv]
  field_simp

theorem deriv2_eta {N p : ℝ} (hN : 0 < N) (hp : 0 < p) :
    deriv (eta N) p + p * deriv (deriv (eta N)) p = deriv (deriv Real.smoothTransition) (2 + Real.log p / N) / (N ^ 2 * p) := by
  have h1 : deriv (eta N) =ᶠ[𝓝 p] fun p => deriv Real.smoothTransition (2 + Real.log p / N) / (N * p) :=
    (eventually_gt_nhds hp).mono fun y hy => deriv_eta hN hy
  have h2 : HasDerivAt (fun p => 2 + Real.log p / N) (p⁻¹ / N) p := ((Real.hasDerivAt_log hp.ne').div_const N).const_add 2
  have hs1 : ContDiff ℝ ∞ (deriv Real.smoothTransition) := (contDiff_infty_iff_deriv.1 Real.smoothTransition.contDiff).2
  have h3 := (hs1.differentiable (by simp) (2 + Real.log p / N)).hasDerivAt.comp p h2
  have h4 := h3.div ((hasDerivAt_id p).const_mul N) (by simp only [id]; positivity)
  have h5 : deriv (deriv (eta N)) p = _ := h1.deriv_eq.trans h4.deriv
  rw [h5, deriv_eta hN hp]
  simp only [Function.comp, id]
  field_simp
  ring

/-- The bounds of the logarithmic cutoff. -/
theorem eta_bounds {N D p : ℝ} (hN : 1 ≤ N) (hD : ∀ x, |deriv Real.smoothTransition x| ≤ D ∧ |deriv (deriv Real.smoothTransition) x| ≤ D) (hp : 0 < p) :
    |deriv (eta N) p| ≤ D / N / p ∧ |deriv (eta N) p + p * deriv (deriv (eta N)) p| ≤ D / N / p := by
  have hN0 : 0 < N := by linarith
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0).1
  constructor
  · rw [deriv_eta hN0 hp, abs_div, abs_of_pos (by positivity : 0 < N * p), div_div]
    gcongr; exact (hD _).1
  · rw [deriv2_eta hN0 hp, abs_div, abs_of_pos (by positivity : 0 < N ^ 2 * p), div_div]
    gcongr
    · exact (hD _).2
    · nlinarith

theorem deriv_zero_of {f : ℝ → ℝ} {δ v : ℝ} (hf : ∀ p < δ, f p = v) {p : ℝ} (hp : p < δ) : deriv f p = 0 := by
  have : f =ᶠ[𝓝 p] fun _ => v := (eventually_lt_nhds hp).mono hf
  rw [this.deriv_eq, deriv_const]

theorem deriv_zero_of' {f : ℝ → ℝ} {δ v : ℝ} (hf : ∀ p, δ < p → f p = v) {p : ℝ} (hp : δ < p) : deriv f p = 0 := by
  have : f =ᶠ[𝓝 p] fun _ => v := (eventually_gt_nhds hp).mono hf
  rw [this.deriv_eq, deriv_const]

/-- The derivatives of the cutoff `ψ(s, t) = θ(s) θ(t) η(s t)`. -/
noncomputable def ps0 (θ η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := θ p.1 * θ p.2 * η (p.1 * p.2)

noncomputable def psS (θ η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv θ p.1 * θ p.2 * η (p.1 * p.2) + θ p.1 * θ p.2 * (deriv η (p.1 * p.2) * p.2)

noncomputable def psT (θ η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := θ p.1 * deriv θ p.2 * η (p.1 * p.2) + θ p.1 * θ p.2 * (deriv η (p.1 * p.2) * p.1)

noncomputable def psST (θ η : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv θ p.1 * deriv θ p.2 * η (p.1 * p.2) +
  (deriv θ p.1 * θ p.2 * (deriv η (p.1 * p.2) * p.1) + θ p.1 * deriv θ p.2 * (deriv η (p.1 * p.2) * p.2) +
    θ p.1 * θ p.2 * (deriv η (p.1 * p.2) + p.1 * p.2 * deriv (deriv η) (p.1 * p.2)))

/-- The mixed derivative of `ψ A(s) B(t)`. -/
theorem deriv_psi {θ η A B : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hη : ContDiff ℝ ∞ η) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (p : ℝ × ℝ) :
    deriv (fun s => deriv (fun t => ps0 θ η (s, t) * (A s * B t)) p.2) p.1 =
      ps0 θ η p * (deriv A p.1 * deriv B p.2) + psS θ η p * (A p.1 * deriv B p.2) + psT θ η p * (deriv A p.1 * B p.2) +
        psST θ η p * (A p.1 * B p.2) := by
  have hη1 : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.1 hη).2
  have dθ : ∀ x, HasDerivAt θ (deriv θ x) x := fun x => (hθ.differentiable (by simp) x).hasDerivAt
  have dA : ∀ x, HasDerivAt A (deriv A x) x := fun x => (hA.differentiable (by simp) x).hasDerivAt
  have dB : ∀ x, HasDerivAt B (deriv B x) x := fun x => (hB.differentiable (by simp) x).hasDerivAt
  have dη : ∀ x, HasDerivAt η (deriv η x) x := fun x => (hη.differentiable (by simp) x).hasDerivAt
  have dη1 : ∀ x, HasDerivAt (deriv η) (deriv (deriv η) x) x := fun x => (hη1.differentiable (by simp) x).hasDerivAt
  have l1 : ∀ s t : ℝ, HasDerivAt (fun t => s * t) s t := fun s t => by simpa using (hasDerivAt_id t).const_mul s
  have l2 : ∀ s t : ℝ, HasDerivAt (fun s => s * t) t s := fun s t => by simpa using (hasDerivAt_id s).mul_const t
  have e1 : ∀ s, deriv (fun t => ps0 θ η (s, t) * (A s * B t)) p.2 =
      ((θ s * deriv θ p.2) * η (s * p.2) + θ s * θ p.2 * (deriv η (s * p.2) * s)) * (A s * B p.2) +
        θ s * θ p.2 * η (s * p.2) * (A s * deriv B p.2) := fun s => by
    have := (((dθ p.2).const_mul (θ s)).mul ((dη (s * p.2)).comp p.2 (l1 s p.2))).mul ((dB p.2).const_mul (A s))
    exact this.deriv
  simp_rw [e1]
  have d1 := (dη (p.1 * p.2)).comp p.1 (l2 p.1 p.2)
  have d2 := (dη1 (p.1 * p.2)).comp p.1 (l2 p.1 p.2)
  have h1 := ((((dθ p.1).mul_const (deriv θ p.2)).mul d1).add (((dθ p.1).mul_const (θ p.2)).mul (d2.mul (hasDerivAt_id p.1)))).mul
    ((dA p.1).mul_const (B p.2))
  have h2 := (((dθ p.1).mul_const (θ p.2)).mul d1).mul ((dA p.1).mul_const (deriv B p.2))
  refine (h1.add h2).deriv.trans ?_
  simp only [ps0, psS, psT, psST, Function.comp, id, Pi.mul_apply, Pi.add_apply]
  ring

end HalfStrip.Corner
