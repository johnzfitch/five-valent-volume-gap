/-
The left end, part 22: the kernel of the lowering operator in the class `Sl` has dimension at most one. For two elements the Wronskian divided by a
power of `sech x` is constant on the strip, and it tends to zero at the corner. Then a linear system of two ordinary equations on the lines.
-/
import FreeEnd.LeftEndLower

namespace FreeEnd.LeftEnd

open Set HalfStrip HalfStrip.Corner MeasureTheory Filter Topology

/-- Uniqueness for a linear system `x' = α y`, `y' = β x + γ y`. -/
theorem ode_zero {I : Set ℝ} (hI : I.OrdConnected) {x y α β γ : ℝ → ℝ} (ca : ContinuousOn α I) (cb : ContinuousOn β I) (cc : ContinuousOn γ I)
    (hx : ∀ t ∈ I, HasDerivAt x (α t * y t) t) (hy : ∀ t ∈ I, HasDerivAt y (β t * x t + γ t * y t) t) {t₀ : ℝ} (h0 : t₀ ∈ I) (x0 : x t₀ = 0) (y0 : y t₀ = 0) :
    ∀ t ∈ I, x t = 0 ∧ y t = 0 := by
  intro t ht
  have hsub : uIcc t₀ t ⊆ I := hI.uIcc_subset h0 ht
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn (((ca.abs.add cb.abs).add (cc.abs.const_smul (2 : ℝ))).mono hsub)
  have hZ : ∀ r ∈ uIcc t₀ t, ∀ ε : ℝ, HasDerivAt (fun r => (x r ^ 2 + y r ^ 2) * Real.exp (ε * K * r))
      ((2 * x r * (α r * y r) + 2 * y r * (β r * x r + γ r * y r) + ε * K * (x r ^ 2 + y r ^ 2)) * Real.exp (ε * K * r)) r := fun r hr ε => by
    have d1 := ((hx r (hsub hr)).pow 2).add ((hy r (hsub hr)).pow 2)
    have d2 : HasDerivAt (fun r : ℝ => Real.exp (ε * K * r)) (Real.exp (ε * K * r) * (ε * K)) r := by
      simpa using ((hasDerivAt_id r).const_mul (ε * K)).exp
    refine (d1.mul d2).congr_deriv ?_
    simp only [Pi.add_apply, Pi.pow_apply]; push_cast; ring
  have hB : ∀ r ∈ uIcc t₀ t, |2 * x r * (α r * y r) + 2 * y r * (β r * x r + γ r * y r)| ≤ K * (x r ^ 2 + y r ^ 2) := fun r hr => by
    have h1 := hK r hr
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    have h2 : |2 * (x r * y r)| ≤ x r ^ 2 + y r ^ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg (x r + y r)], by nlinarith [sq_nonneg (x r - y r)]⟩
    have h3 : 0 ≤ x r ^ 2 + y r ^ 2 := by positivity
    calc _ = |(α r + β r) * (2 * (x r * y r)) + 2 * γ r * y r ^ 2| := by congr 1; ring
      _ ≤ (|α r| + |β r|) * (x r ^ 2 + y r ^ 2) + 2 * |γ r| * (x r ^ 2 + y r ^ 2) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]; exact mul_le_mul (abs_add_le _ _) h2 (abs_nonneg _) (by positivity)
          · rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (y r))]
            exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (x r)]) (by positivity)
      _ ≤ _ := by nlinarith
  have hfin : x t ^ 2 + y t ^ 2 ≤ 0 := by
    rcases le_total t₀ t with h | h
    · rw [uIcc_of_le h] at hZ hB
      have hA : AntitoneOn (fun r => (x r ^ 2 + y r ^ 2) * Real.exp (-1 * K * r)) (Icc t₀ t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun r hr => (hZ r hr _).continuousAt.continuousWithinAt)
          (fun r hr => (hZ r (interior_subset hr) _).differentiableAt.differentiableWithinAt) fun r hr => ?_
        rw [(hZ r (interior_subset hr) _).deriv]
        have := (abs_le.1 (hB r (interior_subset hr))).2
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
      have := hA ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
      simp only [x0, y0] at this
      have h1 := Real.exp_pos (-1 * K * t)
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hc h1]
    · rw [uIcc_of_ge h] at hZ hB
      have hA : MonotoneOn (fun r => (x r ^ 2 + y r ^ 2) * Real.exp (1 * K * r)) (Icc t t₀) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun r hr => (hZ r hr _).continuousAt.continuousWithinAt)
          (fun r hr => (hZ r (interior_subset hr) _).differentiableAt.differentiableWithinAt) fun r hr => ?_
        rw [(hZ r (interior_subset hr) _).deriv]
        have := (abs_le.1 (hB r (interior_subset hr))).1
        exact mul_nonneg (by linarith) (Real.exp_pos _).le
      have := hA ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
      simp only [x0, y0] at this
      have h1 := Real.exp_pos (1 * K * t)
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hc h1]
  exact ⟨by nlinarith [sq_nonneg (x t), sq_nonneg (y t)], by nlinarith [sq_nonneg (x t), sq_nonneg (y t)]⟩

section

variable {m n : ℝ} {P F : ℝ × ℝ → ℝ} (hP : Rg m n P) (hP0 : ∀ p ∈ Om, ll m P p = 0) (hF : Rg m n F) (hF0 : ∀ p ∈ Om, ll m F p = 0)

include hP0 in
theorem ker_rel : ∀ p ∈ Om, Real.sinh p.1 * Ds P p = Real.sin p.2 * Dt P p + (2 * m - 1) * tX p * P p := fun p hp => by
  have := hP0 p hp; rw [ll] at this; linarith

include hP hP0

theorem ker_t {p : ℝ × ℝ} (hp : p ∈ Om) : HasDerivAt (fun t => Real.sin t * Dt P (p.1, t))
    (Real.sinh p.1 * (cc m n p * P p) - (2 * m - 1) * (tXt p * P p + tX p * Dt P p)) p.2 := by
  have h1 := ((hP.dts p hp).const_mul (Real.sinh p.1)).sub (((tX_t' (s := p.1) (t := p.2) hp).mul (hP.dt p hp)).const_mul (2 * m - 1))
  refine h1.congr_of_eventuallyEq ((line_t (s := p.1) (t := p.2) hp).mono fun x hx => ?_)
  have := ker_rel hP0 _ hx
  simp only [Pi.sub_apply, Pi.mul_apply] at this ⊢; linarith

theorem ker_s {p : ℝ × ℝ} (hp : p ∈ Om) : HasDerivAt (fun s => Real.sinh s * Ds P (s, p.2))
    (Real.sin p.2 * (cc m n p * P p) + (2 * m - 1) * (tXs p * P p + tX p * Ds P p)) p.1 := by
  have h1 := ((hP.dst p hp).const_mul (Real.sin p.2)).add (((tX_s' (s := p.1) (t := p.2) hp).mul (hP.ds p hp)).const_mul (2 * m - 1))
  refine h1.congr_of_eventuallyEq ((line_s (s := p.1) (t := p.2) hp).mono fun x hx => ?_)
  have := ker_rel hP0 _ hx
  simp only [Pi.add_apply, Pi.mul_apply] at this ⊢; linarith

/-- An element of the kernel that vanishes at a point with its first derivative is zero. -/
theorem ker_zero {p₀ : ℝ × ℝ} (h0 : p₀ ∈ Om) (h1 : P p₀ = 0) (h2 : Dt P p₀ = 0) : ∀ p ∈ Om, P p = 0 := by
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := coef_cont m n
  have kc := cc_cont' m n
  have hv : ∀ p ∈ Om, Real.sin p.2 ≠ 0 := fun p hp => (om_facts (s := p.1) (t := p.2) hp).2.1.ne'
  have hu : ∀ p ∈ Om, Real.sinh p.1 ≠ 0 := fun p hp => (om_facts (s := p.1) (t := p.2) hp).1.ne'
  have c1 : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) Om := by fun_prop
  have c2 : ContinuousOn (fun p : ℝ × ℝ => Real.sinh p.1) Om := by fun_prop
  have lt : ∀ f : ℝ × ℝ → ℝ, ContinuousOn f Om → ContinuousOn (fun t => f (p₀.1, t)) (Ioo 0 Real.pi) := fun f hf =>
    hf.comp (by fun_prop : Continuous fun t : ℝ => ((p₀.1, t) : ℝ × ℝ)).continuousOn fun t ht => ⟨h0.1, ht⟩
  have key := ode_zero (I := Ioo 0 Real.pi) ordConnected_Ioo (x := fun t => P (p₀.1, t)) (y := fun t => Real.sin t * Dt P (p₀.1, t))
    (α := fun t => 1 / Real.sin t) (β := fun t => Real.sinh p₀.1 * cc m n (p₀.1, t) - (2 * m - 1) * tXt (p₀.1, t))
    (γ := fun t => -(2 * m - 1) * tX (p₀.1, t) / Real.sin t) (lt _ (continuousOn_const.div c1 hv))
    ((continuousOn_const.mul (lt _ kc)).sub (continuousOn_const.mul (lt _ k4))) (lt _ ((continuousOn_const.mul k3).div c1 hv))
    (fun t ht => (hP.dt (p₀.1, t) ⟨h0.1, ht⟩).congr_deriv (by have := hv (p₀.1, t) ⟨h0.1, ht⟩; simp only at this ⊢; field_simp))
    (fun t ht => (ker_t hP hP0 (p := (p₀.1, t)) ⟨h0.1, ht⟩).congr_deriv (by have := hv (p₀.1, t) ⟨h0.1, ht⟩; simp only at this ⊢; field_simp; ring))
    h0.2 h1 (by simp [h2])
  rintro ⟨s, t⟩ hp
  have ls : ∀ f : ℝ × ℝ → ℝ, ContinuousOn f Om → ContinuousOn (fun s => f (s, t)) (Ioi 0) := fun f hf =>
    hf.comp (by fun_prop : Continuous fun s : ℝ => ((s, t) : ℝ × ℝ)).continuousOn fun s hs => ⟨hs, hp.2⟩
  have hp' : ((p₀.1, t) : ℝ × ℝ) ∈ Om := ⟨h0.1, hp.2⟩
  obtain ⟨z1, z2⟩ := key t hp.2
  have z3 : Real.sinh p₀.1 * Ds P (p₀.1, t) = 0 := by
    have := ker_rel hP0 _ hp'
    simp only at this z1 z2
    rw [this, z1, z2]; ring
  exact (ode_zero (I := Ioi 0) ordConnected_Ioi (x := fun s => P (s, t)) (y := fun s => Real.sinh s * Ds P (s, t))
    (α := fun s => 1 / Real.sinh s) (β := fun s => Real.sin t * cc m n (s, t) + (2 * m - 1) * tXs (s, t))
    (γ := fun s => (2 * m - 1) * tX (s, t) / Real.sinh s) (ls _ (continuousOn_const.div c2 hu))
    ((continuousOn_const.mul (ls _ kc)).add (continuousOn_const.mul (ls _ k5))) (ls _ ((continuousOn_const.mul k3).div c2 hu))
    (fun s hs => (hP.ds (s, t) ⟨hs, hp.2⟩).congr_deriv (by have := hu (s, t) ⟨hs, hp.2⟩; simp only at this ⊢; field_simp))
    (fun s hs => (ker_s hP hP0 (p := (s, t)) ⟨hs, hp.2⟩).congr_deriv (by have := hu (s, t) ⟨hs, hp.2⟩; simp only at this ⊢; field_simp; ring))
    h0.1 z1 z3 s hp.1).1

end

/-- `sech x`. -/
noncomputable def sx (p : ℝ × ℝ) : ℝ := Real.sinh p.1 * Real.sin p.2 / (Real.cosh p.1 - Real.cos p.2)

theorem sx_pos {p : ℝ × ℝ} (h : p ∈ Om) : 0 < sx p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts (s := p.1) (t := p.2) h
  have : 0 < Real.cosh p.1 - Real.cos p.2 := by linarith
  unfold sx; positivity

theorem sx_t {s t : ℝ} (h : ((s, t) : ℝ × ℝ) ∈ Om) : HasDerivAt (fun t => sx (s, t)) (-(tX (s, t) / Real.sin t) * sx (s, t)) t := by
  obtain ⟨a1, a2⟩ := de_ne h
  have h2 := (om_facts h).2.1.ne'
  refine (((Real.hasDerivAt_sin t).const_mul (Real.sinh s)).div ((Real.hasDerivAt_cos t).const_sub (Real.cosh s)) a1).congr_deriv ?_
  simp only [tX, sx]
  field_simp
  linear_combination (-Real.sinh s) * Real.sin_sq_add_cos_sq t

theorem sx_s {s t : ℝ} (h : ((s, t) : ℝ × ℝ) ∈ Om) : HasDerivAt (fun s => sx (s, t)) (tX (s, t) / Real.sinh s * sx (s, t)) s := by
  obtain ⟨a1, a2⟩ := de_ne h
  have h2 := (om_facts h).1.ne'
  refine (((Real.hasDerivAt_sinh s).mul_const (Real.sin t)).div ((Real.hasDerivAt_cosh s).sub_const (Real.cos t)) a1).congr_deriv ?_
  simp only [tX, sx]
  field_simp
  linear_combination Real.sin t * Real.cosh_sq_sub_sinh_sq s

/-- `sech x` is bounded below on the diagonal near the corner. -/
theorem sx_diag : ∃ c, 0 < c ∧ ∀ d ∈ Ioc (0 : ℝ) 1, c ≤ sx (d, d) := by
  have hp := Real.pi_gt_three
  have hc := Real.cosh_pos 1
  refine ⟨2 / Real.pi / (1 + Real.cosh 1 ^ 3), by positivity, fun d hd => ?_⟩
  have h0 : 0 < d := hd.1
  have hO : ((d, d) : ℝ × ℝ) ∈ Om := ⟨h0, h0, by linarith [hd.2]⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts hO
  have k1 := (sinh_bounds h0.le hd.2).2.2.2.2
  have k2 := Real.one_sub_sq_div_two_le_cos (x := d)
  have k3 := Real.mul_le_sin h0.le (by linarith [hd.2])
  have k4 := Real.self_le_sinh_iff.2 h0.le
  have k5 : d ^ 4 ≤ d ^ 2 := pow_le_pow_of_le_one h0.le hd.2 (by norm_num)
  have k6 : Real.cosh d - Real.cos d ≤ (1 + Real.cosh 1 ^ 3) * d ^ 2 := by
    have : Real.cosh 1 ^ 3 * d ^ 4 ≤ Real.cosh 1 ^ 3 * d ^ 2 := by gcongr
    have : 0 ≤ Real.cosh 1 ^ 3 * d ^ 2 := by positivity
    linarith
  rw [sx, div_le_div_iff₀ (by positivity) (by simp only; linarith)]
  have k7 : d * (2 / Real.pi * d) ≤ Real.sinh d * Real.sin d := mul_le_mul k4 k3 (by positivity) h1.le
  calc 2 / Real.pi * (Real.cosh d - Real.cos d) ≤ 2 / Real.pi * ((1 + Real.cosh 1 ^ 3) * d ^ 2) := by gcongr
    _ = d * (2 / Real.pi * d) * (1 + Real.cosh 1 ^ 3) := by ring
    _ ≤ _ := by gcongr

/-- The Wronskian of two elements of the kernel is zero. -/
theorem wronski {M : ℕ} {n : ℝ} {P F : ℝ × ℝ → ℝ} (hP : Sl (M + 1) n P) (hP0 : ∀ p ∈ Om, ll (M + 1) P p = 0) (hF : Sl (M + 1) n F)
    (hF0 : ∀ p ∈ Om, ll (M + 1) F p = 0) : ∀ p ∈ Om, Dt P p * F p = P p * Dt F p := by
  have rP := hP.reg
  have rF := hF.reg
  set E : ℝ × ℝ → ℝ := fun p => Real.sin p.2 * Dt P p * F p - P p * (Real.sin p.2 * Dt F p) with hE
  have hE' : ∀ p ∈ Om, E p = Real.sinh p.1 * Ds P p * F p - P p * (Real.sinh p.1 * Ds F p) := fun p hp => by
    rw [ker_rel hP0 p hp, ker_rel hF0 p hp]; simp only [hE]; ring
  set R : ℝ × ℝ → ℝ := fun p => E p / sx p ^ (2 * M + 1) with hRd
  have Rt : ∀ p ∈ Om, HasDerivAt (fun t => R (p.1, t)) 0 p.2 := fun p hp => by
    have h2 := (om_facts (s := p.1) (t := p.2) hp).2.1.ne'
    have hw := (sx_pos hp).ne'
    have d1 := ((ker_t rP hP0 hp).mul (rF.dt p hp)).sub ((rP.dt p hp).mul (ker_t rF hF0 hp))
    have d2 := (sx_t (s := p.1) (t := p.2) hp).pow (2 * M + 1)
    refine (d1.div d2 (pow_ne_zero _ hw)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Nat.add_sub_cancel]
    rw [pow_succ]
    field_simp
    push_cast; ring
  have Rs : ∀ p ∈ Om, HasDerivAt (fun s => R (s, p.2)) 0 p.1 := fun p hp => by
    have h2 := (om_facts (s := p.1) (t := p.2) hp).1.ne'
    have hw := (sx_pos hp).ne'
    have d1 := ((ker_s rP hP0 hp).mul (rF.ds p hp)).sub ((rP.ds p hp).mul (ker_s rF hF0 hp))
    have d2 := (sx_s (s := p.1) (t := p.2) hp).pow (2 * M + 1)
    have d3 : HasDerivAt (fun s => (Real.sinh s * Ds P (s, p.2) * F (s, p.2) - P (s, p.2) * (Real.sinh s * Ds F (s, p.2))) / sx (s, p.2) ^ (2 * M + 1)) 0 p.1 := by
      refine (d1.div d2 (pow_ne_zero _ hw)).congr_deriv ?_
      simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Nat.add_sub_cancel]
      rw [pow_succ]
      field_simp
      push_cast; ring
    refine d3.congr_of_eventuallyEq ((line_s (s := p.1) (t := p.2) hp).mono fun x hx => ?_)
    simp only [hRd]; rw [hE' _ hx]
  have const : ∀ p ∈ Om, ∀ q ∈ Om, R p = R q := by
    rintro ⟨s, t⟩ hp ⟨s', t'⟩ hq
    have c1 : R (s, t) = R (s, t') := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (f := fun t => R (s, t))
      (fun x hx => (Rt (s, x) ⟨hp.1, hx⟩).differentiableAt.differentiableWithinAt) (fun x hx => (Rt (s, x) ⟨hp.1, hx⟩).deriv) hp.2 hq.2
    have c2 : R (s, t') = R (s', t') := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (f := fun s => R (s, t'))
      (fun x hx => (Rs (x, t') ⟨hx, hq.2⟩).differentiableAt.differentiableWithinAt) (fun x hx => (Rs (x, t') ⟨hx, hq.2⟩).deriv) hp.1 hq.1
    rw [c1, c2]
  obtain ⟨γ, hγ, hb⟩ := hP.bd1
  obtain ⟨δ, hδ, hb'⟩ := hF.bd1
  have h1π : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨A, hA, a⟩ := hb 1 1 h1π
  obtain ⟨B, hB, b⟩ := hb' 1 1 h1π
  obtain ⟨c, hc, hsx⟩ := sx_diag
  intro p hp
  have hR0 : R p = 0 := by
    have lim : Tendsto (fun k : ℕ => 2 * A * B * (1 / ((k : ℝ) + 1)) ^ (γ + δ) / c ^ (2 * M + 1)) atTop (𝓝 0) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const (p := γ + δ) (.inr (by positivity))).const_mul (2 * A * B)
      have := this.div_const (c ^ (2 * M + 1))
      simpa [Real.zero_rpow (by positivity : γ + δ ≠ 0)] using this
    have hle : ∀ k : ℕ, |R p| ≤ 2 * A * B * (1 / ((k : ℝ) + 1)) ^ (γ + δ) / c ^ (2 * M + 1) := fun k => by
      set d := 1 / ((k : ℝ) + 1) with hd
      have d0 : 0 < d := by positivity
      have d1 : d ≤ 1 := by rw [hd, div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
      have hbx : ((d, d) : ℝ × ℝ) ∈ box 1 1 := ⟨⟨d0, d1⟩, d0, d1⟩
      have hO := box_om h1π hbx
      rw [const p hp (d, d) hO]
      have hs := hsx d ⟨d0, d1⟩
      have hs0 := sx_pos hO
      simp only [hRd]
      rw [abs_div, abs_of_pos (pow_pos hs0 _)]
      obtain ⟨a1, -, a3⟩ := a _ hbx
      obtain ⟨b1, -, b3⟩ := b _ hbx
      simp only at a1 a3 b1 b3
      have hsn := (om_facts hO).2.1
      have q1 : |Real.sin d * Dt P (d, d)| ≤ A * (d * d) ^ γ := by
        rw [abs_mul, abs_of_pos hsn]; exact (mul_le_mul_of_nonneg_right (Real.sin_le d0.le) (abs_nonneg _)).trans a3
      have q2 : |Real.sin d * Dt F (d, d)| ≤ B * (d * d) ^ δ := by
        rw [abs_mul, abs_of_pos hsn]; exact (mul_le_mul_of_nonneg_right (Real.sin_le d0.le) (abs_nonneg _)).trans b3
      have q3 : |E (d, d)| ≤ 2 * A * B * d ^ (γ + δ) := by
        have e1 : (d * d) ^ γ ≤ d ^ γ := Real.rpow_le_rpow (by positivity) (by nlinarith) hγ.le
        have e2 : (d * d) ^ δ ≤ d ^ δ := Real.rpow_le_rpow (by positivity) (by nlinarith) hδ.le
        have f1 := q1.trans (mul_le_mul_of_nonneg_left e1 hA)
        have f2 := q2.trans (mul_le_mul_of_nonneg_left e2 hB)
        have f3 := a1.trans (mul_le_mul_of_nonneg_left e1 hA)
        have f4 := b1.trans (mul_le_mul_of_nonneg_left e2 hB)
        have g0 : 0 ≤ d ^ γ := by positivity
        simp only [hE]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul _ (F _), abs_mul (P _), Real.rpow_add d0]
        have g1 := mul_le_mul f1 f4 (abs_nonneg _) (by positivity)
        have g2 := mul_le_mul f3 f2 (abs_nonneg _) (by positivity)
        linarith
      exact div_le_div₀ (by positivity) q3 (by positivity) (pow_le_pow_left₀ hc.le hs _)
    exact abs_nonpos_iff.1 (ge_of_tendsto' lim hle)
  have hw := sx_pos hp
  have hE0 : E p = 0 := by
    simp only [hRd] at hR0
    exact (div_eq_zero_iff.1 hR0).resolve_right (pow_pos hw _).ne'
  have h2 := (om_facts (s := p.1) (t := p.2) hp).2.1.ne'
  simp only [hE] at hE0
  have : Real.sin p.2 * (Dt P p * F p - P p * Dt F p) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_left h2
  linarith

theorem Rg.ll_add {m n : ℝ} {P Q : ℝ × ℝ → ℝ} (hP : Rg m n P) (hQ : Rg m n Q) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ Om) :
    Dt (fun r => P r + c * Q r) p = Dt P p + c * Dt Q p ∧ ll m (fun r => P r + c * Q r) p = ll m P p + c * ll m Q p := by
  have h1 : Dt (fun r => P r + c * Q r) p = Dt P p + c * Dt Q p := ((hP.dt p hp).add ((hQ.dt p hp).const_mul c)).deriv
  have h2 : Ds (fun r => P r + c * Q r) p = Ds P p + c * Ds Q p := ((hP.ds p hp).add ((hQ.ds p hp).const_mul c)).deriv
  refine ⟨h1, ?_⟩
  rw [ll, h1, h2, ll, ll]; ring

/-- **The kernel of the lowering operator.** -/
theorem ker_dim {M : ℕ} {n : ℝ} {P F : ℝ × ℝ → ℝ} (hP : Sl (M + 1) n P) (hP0 : ∀ p ∈ Om, ll (M + 1) P p = 0) (hF : Sl (M + 1) n F)
    (hF0 : ∀ p ∈ Om, ll (M + 1) F p = 0) {p₀ : ℝ × ℝ} (h0 : p₀ ∈ Om) (hne : F p₀ ≠ 0) : ∃ c, ∀ p ∈ Om, P p = c * F p := by
  refine ⟨P p₀ / F p₀, fun p hp => ?_⟩
  have hR := hP.add_smul hF (-(P p₀ / F p₀))
  have hl := fun p hp => Rg.ll_add hP.reg hF.reg (-(P p₀ / F p₀)) (p := p) hp
  have := ker_zero hR.reg (fun p hp => by rw [(hl p hp).2, hP0 p hp, hF0 p hp]; ring) h0 (by field_simp; ring) (by
    rw [(hl p₀ h0).1]
    have := wronski hP hP0 hF hF0 p₀ h0
    field_simp; linarith) p hp
  linarith

end FreeEnd.LeftEnd
