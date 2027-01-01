/-
The operator commutes with the averages: for smooth `a`, `b` the function
`F(s, t) = a(r cosh s) ∫ Q(q, z) cos(μ q cosh s) b((cos t + δ z) / r) dq dz`, `r = 1 - 2 δ`, `μ = δ c² / 2`, with a radial `Q`, has the
average of the operator applied to `a(X) b(Y)` as its image. The only facts used are two integrations by parts, that is, the invariance of
`Q` under rotations.
-/
import HalfStrip.TailAve
import HalfStrip.TailPot

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff

/-- The radial profile. -/
noncomputable def rho : ℝ → ℝ := exists_cut.choose

theorem rho_contDiff : ContDiff ℝ ∞ rho := exists_cut.choose_spec.1

theorem rho_zero {x : ℝ} (hx : 1 ≤ x) : rho x = 0 := exists_cut.choose_spec.2.2.1 x hx

theorem rho_nonneg (x : ℝ) : 0 ≤ rho x := exists_cut.choose_spec.2.2.2.2.2.2 x

theorem rho_deriv_zero {x : ℝ} (hx : 1 ≤ x) : deriv rho x = 0 :=
  exists_cut.choose_spec.2.2.2.2.2.1 x fun h => absurd h.2 (not_lt.2 hx)

theorem rho_at_zero : rho 0 = 1 := exists_cut.choose_spec.2.1 0 le_rfl

theorem continuous_deriv_rho : Continuous (deriv rho) := rho_contDiff.continuous_deriv (by simp)

theorem hasDerivAt_rho (x : ℝ) : HasDerivAt rho (deriv rho x) x := (rho_contDiff.differentiable (by simp) x).hasDerivAt

/-- The smooth function on the disk, its derivative in `z`, and its integral. -/
noncomputable def disc (w : ℝ × ℝ) : ℝ := rho (w.1 ^ 2 + w.2 ^ 2)

noncomputable def disc1 (w : ℝ × ℝ) : ℝ := deriv rho (w.1 ^ 2 + w.2 ^ 2) * (2 * w.2)

theorem one_le_sq {w : ℝ × ℝ} (hw : 1 ≤ |w.1| ∨ 1 ≤ |w.2|) : 1 ≤ w.1 ^ 2 + w.2 ^ 2 := by
  rcases hw with h | h
  · have := pow_le_pow_left₀ zero_le_one h 2
    rw [sq_abs] at this; nlinarith [sq_nonneg w.2]
  · have := pow_le_pow_left₀ zero_le_one h 2
    rw [sq_abs] at this; nlinarith [sq_nonneg w.1]

theorem isDisc_disc : IsDisc disc :=
  ⟨rho_contDiff.continuous.comp (by fun_prop), fun _ hw => rho_zero (one_le_sq hw)⟩

theorem isDisc_disc1 : IsDisc disc1 :=
  ⟨(continuous_deriv_rho.comp (by fun_prop)).mul (by fun_prop), fun _ hw => by unfold disc1; rw [rho_deriv_zero (one_le_sq hw), zero_mul]⟩

theorem integral_disc_pos : 0 < ∫ w, disc w :=
  isDisc_disc.1.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.intro isCompact_sq fun _ hw => isDisc_disc.off hw)
    (fun _ => rho_nonneg _) (x := 0) (by simp [disc, rho_at_zero])

variable {δ : ℝ} {Γ : ℝ → ℝ}

theorem hasDerivAt_inner (δ Y : ℝ) (hΓ : ContDiff ℝ ∞ Γ) (z : ℝ) :
    HasDerivAt (fun z => Γ ((Y + δ * z) / (1 - 2 * δ))) (δ / (1 - 2 * δ) * deriv Γ ((Y + δ * z) / (1 - 2 * δ))) z := by
  have h1 : HasDerivAt (fun z => (Y + δ * z) / (1 - 2 * δ)) (δ / (1 - 2 * δ)) z := by
    simpa using (((hasDerivAt_id z).const_mul δ).const_add Y).div_const (1 - 2 * δ)
  have h2 := (hΓ.differentiable (by simp) ((Y + δ * z) / (1 - 2 * δ))).hasDerivAt
  simpa [mul_comm, Function.comp_def] using h2.comp z h1

theorem hasDerivAt_disc (q z : ℝ) : HasDerivAt (fun z => disc (q, z)) (disc1 (q, z)) z := by
  have h1 : HasDerivAt (fun z : ℝ => q ^ 2 + z ^ 2) (2 * z) z := by simpa using (hasDerivAt_pow 2 z).const_add (q ^ 2)
  exact (hasDerivAt_rho (q ^ 2 + z ^ 2)).comp z h1

theorem hasDerivAt_disc' (q z : ℝ) : HasDerivAt (fun q => disc (q, z)) (deriv rho (q ^ 2 + z ^ 2) * (2 * q)) q := by
  have h1 : HasDerivAt (fun q : ℝ => q ^ 2 + z ^ 2) (2 * q) q := by simpa using (hasDerivAt_pow 2 q).add_const (z ^ 2)
  exact (hasDerivAt_rho (q ^ 2 + z ^ 2)).comp q h1

/-- Integration by parts in `z`, for a factor `f(q)`. -/
theorem parts_z (hΓ : ContDiff ℝ ∞ Γ) (δ Y : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    δ / (1 - 2 * δ) * ∫ w : ℝ × ℝ, disc w * (f w.1 * deriv Γ ((Y + δ * w.2) / (1 - 2 * δ))) =
      -∫ w : ℝ × ℝ, disc1 w * (f w.1 * Γ ((Y + δ * w.2) / (1 - 2 * δ))) := by
  have c1 := hΓ.continuous
  have c2 : Continuous (deriv Γ) := hΓ.continuous_deriv (by simp)
  have d1 := isDisc_disc1.mul (f := fun w => f w.1 * Γ ((Y + δ * w.2) / (1 - 2 * δ))) (by fun_prop)
  have d2 := isDisc_disc.mul (f := fun w => f w.1 * (δ / (1 - 2 * δ) * deriv Γ ((Y + δ * w.2) / (1 - 2 * δ)))) (by fun_prop)
  have h := int_dz (Ψ := fun w => disc w * (f w.1 * Γ ((Y + δ * w.2) / (1 - 2 * δ))))
    (Ψ' := fun w => disc1 w * (f w.1 * Γ ((Y + δ * w.2) / (1 - 2 * δ))) +
      disc w * (f w.1 * (δ / (1 - 2 * δ) * deriv Γ ((Y + δ * w.2) / (1 - 2 * δ)))))
    (isDisc_disc.mul (by fun_prop)) ⟨d1.1.add d2.1, fun w hw => by simp only; rw [isDisc_disc1.2 w hw, isDisc_disc.2 w hw]; ring⟩
    fun q z => (hasDerivAt_disc q z).mul ((hasDerivAt_inner δ Y hΓ z).const_mul (f q))
  rw [integral_add d1.integrable d2.integrable] at h
  rw [← integral_const_mul]
  have e : ∫ w : ℝ × ℝ, δ / (1 - 2 * δ) * (disc w * (f w.1 * deriv Γ ((Y + δ * w.2) / (1 - 2 * δ)))) =
      ∫ w : ℝ × ℝ, disc w * (f w.1 * (δ / (1 - 2 * δ) * deriv Γ ((Y + δ * w.2) / (1 - 2 * δ)))) :=
    integral_congr_ae (.of_forall fun w => by ring)
  rw [e]; linarith

/-- The invariance under rotations. -/
theorem rotation (hΓ : ContDiff ℝ ∞ Γ) (δ κ Y : ℝ) :
    δ / (1 - 2 * δ) * ∫ w : ℝ × ℝ, disc w * (w.1 * Real.sin (κ * w.1) * deriv Γ ((Y + δ * w.2) / (1 - 2 * δ))) =
      κ * ∫ w : ℝ × ℝ, disc w * (w.2 * Real.cos (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ))) := by
  have c1 := hΓ.continuous
  rw [parts_z hΓ δ Y (f := fun q => q * Real.sin (κ * q)) (by fun_prop)]
  have d1 := isDisc_disc1.mul (f := fun w => w.1 * Real.sin (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ))) (by fun_prop)
  have d2 := isDisc_disc.mul (f := fun w => κ * (w.2 * Real.cos (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ)))) (by fun_prop)
  have h := int_dq (Ψ := fun w => disc w * (Real.sin (κ * w.1) * (w.2 * Γ ((Y + δ * w.2) / (1 - 2 * δ)))))
    (Ψ' := fun w => disc1 w * (w.1 * Real.sin (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ))) +
      disc w * (κ * (w.2 * Real.cos (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ)))))
    (isDisc_disc.mul (by fun_prop)) ⟨d1.1.add d2.1, fun w hw => by simp only; rw [isDisc_disc1.2 w hw, isDisc_disc.2 w hw]; ring⟩
    fun q z => by
      have h1 : HasDerivAt (fun q => Real.sin (κ * q)) (Real.cos (κ * q) * κ) q := by
        simpa using ((hasDerivAt_id q).const_mul κ).sin
      refine ((hasDerivAt_disc' q z).mul (h1.mul_const (z * Γ ((Y + δ * z) / (1 - 2 * δ))))).congr_deriv ?_
      simp only [disc1]; ring
  rw [integral_add d1.integrable d2.integrable] at h
  rw [← integral_const_mul]
  have e : ∫ w : ℝ × ℝ, κ * (disc w * (w.2 * Real.cos (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ)))) =
      ∫ w : ℝ × ℝ, disc w * (κ * (w.2 * Real.cos (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ)))) :=
    integral_congr_ae (.of_forall fun w => by ring)
  rw [e]; linarith

theorem ave_deriv_Y (hΓ : ContDiff ℝ ∞ Γ) (δ κ Y : ℝ) :
    HasDerivAt (fun Y => ave disc δ Γ κ Y) (1 / (1 - 2 * δ) * ave disc δ (deriv Γ) κ Y) Y := by
  have c1 := hΓ.continuous
  have c2 : Continuous (deriv Γ) := hΓ.continuous_deriv (by simp)
  have c3 := isDisc_disc.1
  have h := deriv_param (G := fun Y w => disc w * (Real.cos (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ))))
    (G' := fun Y w => 1 / (1 - 2 * δ) * (disc w * (Real.cos (κ * w.1) * deriv Γ ((Y + δ * w.2) / (1 - 2 * δ)))))
    (by fun_prop) (by fun_prop) (fun x w hw => by rw [isDisc_disc.off hw, zero_mul]) (fun x w hw => by rw [isDisc_disc.off hw]; ring)
    (fun x w => by
      have h1 : HasDerivAt (fun x => (x + δ * w.2) / (1 - 2 * δ)) (1 / (1 - 2 * δ)) x :=
        ((hasDerivAt_id x).add_const (δ * w.2)).div_const (1 - 2 * δ)
      have h2 := (hΓ.differentiable (by simp) ((x + δ * w.2) / (1 - 2 * δ))).hasDerivAt.comp x h1
      exact ((h2.const_mul (Real.cos (κ * w.1))).const_mul (disc w)).congr_deriv (by ring)) Y
  rwa [integral_const_mul] at h

theorem ave_deriv_κ (hΓ : Continuous Γ) (δ κ Y : ℝ) :
    HasDerivAt (fun κ => ave disc δ Γ κ Y) (-∫ w : ℝ × ℝ, disc w * (w.1 * Real.sin (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ)))) κ := by
  have c3 := isDisc_disc.1
  have h := deriv_param (G := fun κ w => disc w * (Real.cos (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ))))
    (G' := fun κ w => -(disc w * (w.1 * Real.sin (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ)))))
    (by fun_prop) (by fun_prop) (fun x w hw => by rw [isDisc_disc.off hw, zero_mul]) (fun x w hw => by rw [isDisc_disc.off hw]; ring)
    (fun x w => by
      have h1 : HasDerivAt (fun x => Real.cos (x * w.1)) (-Real.sin (x * w.1) * w.1) x := by
        simpa using ((hasDerivAt_id x).mul_const w.1).cos
      exact ((h1.mul_const (Γ ((Y + δ * w.2) / (1 - 2 * δ)))).const_mul (disc w)).congr_deriv (by ring)) κ
  rwa [integral_neg] at h

theorem contDiff_ave (hΓ : ContDiff ℝ ∞ Γ) (δ : ℝ) : ContDiff ℝ ∞ fun x : ℝ × ℝ => ave disc δ Γ x.1 x.2 := by
  have h1 : ContDiff ℝ ∞ disc := rho_contDiff.comp (by fun_prop)
  refine contDiff_param (G := fun x => disc x.2 * (Real.cos (x.1.1 * x.2.1) * Γ ((x.1.2 + δ * x.2.2) / (1 - 2 * δ)))) ?_
    fun x w hw => by simp only; rw [isDisc_disc.off hw, zero_mul]
  refine (h1.comp contDiff_snd).mul (ContDiff.mul ?_ ?_)
  · exact Real.contDiff_cos.comp (by fun_prop)
  · exact hΓ.comp (by fun_prop)

/-- The operator on an average. -/
theorem stripL_ave {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (lam c : ℝ) (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) (p : ℝ × ℝ) :
    stripL (1 / 2) (1 / 2) lam c
        (fun p => a ((1 - 2 * δ) * Real.cosh p.1) * ave disc δ b (δ * c ^ 2 / 2 * Real.cosh p.1) (Real.cos p.2)) p =
      Real.sinh p.1 * Real.sin p.2 / 2 * ave disc δ (fun y => -4 * deriv a ((1 - 2 * δ) * Real.cosh p.1) * deriv b y +
        (lam * c ^ 2 + c ^ 4 * ((1 - 2 * δ) * Real.cosh p.1) * y) * a ((1 - 2 * δ) * Real.cosh p.1) * b y)
          (δ * c ^ 2 / 2 * Real.cosh p.1) (Real.cos p.2) := by
  have hr : 0 < 1 - 2 * δ := by linarith
  have cb := hb.continuous
  have cb' : Continuous (deriv b) := hb.continuous_deriv (by simp)
  obtain ⟨s, t⟩ := p
  set X := Real.cosh s with hX
  set Y := Real.cos t with hY
  set r := 1 - 2 * δ with hrd
  set κ := δ * c ^ 2 / 2 * X with hκ
  -- the first derivative
  have e1 : ∀ s, deriv (fun t => a (r * Real.cosh s) * ave disc δ b (δ * c ^ 2 / 2 * Real.cosh s) (Real.cos t)) t =
      -Real.sin t / r * (a (r * Real.cosh s) * ave disc δ (deriv b) (δ * c ^ 2 / 2 * Real.cosh s) Y) := fun s => by
    have := ((ave_deriv_Y hb δ (δ * c ^ 2 / 2 * Real.cosh s) (Real.cos t)).comp t (Real.hasDerivAt_cos t)).const_mul (a (r * Real.cosh s))
    refine this.deriv.trans ?_
    rw [← hrd]; ring
  set I := ∫ w : ℝ × ℝ, disc w * (w.1 * Real.sin (κ * w.1) * deriv b ((Y + δ * w.2) / (1 - 2 * δ))) with hI
  set Z := ∫ w : ℝ × ℝ, disc w * (w.2 * Real.cos (κ * w.1) * b ((Y + δ * w.2) / (1 - 2 * δ))) with hZ
  have hrot : δ / r * I = κ * Z := rotation hb δ κ Y
  -- the second derivative
  have hc : HasDerivAt (fun s => r * Real.cosh s) (r * Real.sinh s) s := (Real.hasDerivAt_cosh s).const_mul r
  have hc' : HasDerivAt (fun s => δ * c ^ 2 / 2 * Real.cosh s) (δ * c ^ 2 / 2 * Real.sinh s) s := (Real.hasDerivAt_cosh s).const_mul _
  have e2 : HasDerivAt (fun s => -Real.sin t / r * (a (r * Real.cosh s) * ave disc δ (deriv b) (δ * c ^ 2 / 2 * Real.cosh s) Y))
      (-Real.sin t / r * (deriv a (r * X) * (r * Real.sinh s) * ave disc δ (deriv b) κ Y +
        a (r * X) * (-I * (δ * c ^ 2 / 2 * Real.sinh s)))) s := by
    have h3 := (ha.differentiable (by simp) (r * Real.cosh s)).hasDerivAt.comp s hc
    have h4 := (ave_deriv_κ cb' δ (δ * c ^ 2 / 2 * Real.cosh s) Y).comp s hc'
    exact (h3.mul h4).const_mul _
  have e3 : stripL (1 / 2) (1 / 2) lam c (fun p => a (r * Real.cosh p.1) * ave disc δ b (δ * c ^ 2 / 2 * Real.cosh p.1) (Real.cos p.2))
      (s, t) = 2 * (-Real.sin t / r * (deriv a (r * X) * (r * Real.sinh s) * ave disc δ (deriv b) κ Y +
        a (r * X) * (-I * (δ * c ^ 2 / 2 * Real.sinh s)))) +
        Real.sinh s * Real.sin t / 2 * (lam * c ^ 2 + c ^ 4 * (X * Y)) * (a (r * X) * ave disc δ b κ Y) := by
    unfold stripL
    simp only
    rw [funext e1, e2.deriv, potential_half]
  -- the right side
  have d1 := isDisc_disc.mul (f := fun w => Real.cos (κ * w.1) * deriv b ((Y + δ * w.2) / (1 - 2 * δ))) (by fun_prop)
  have d2 := isDisc_disc.mul (f := fun w => Real.cos (κ * w.1) * b ((Y + δ * w.2) / (1 - 2 * δ))) (by fun_prop)
  have d3 := isDisc_disc.mul (f := fun w => w.2 * Real.cos (κ * w.1) * b ((Y + δ * w.2) / (1 - 2 * δ))) (by fun_prop)
  have e4 : ave disc δ (fun y => -4 * deriv a (r * X) * deriv b y + (lam * c ^ 2 + c ^ 4 * (r * X) * y) * a (r * X) * b y) κ Y =
      -4 * deriv a (r * X) * ave disc δ (deriv b) κ Y + (lam * c ^ 2 + c ^ 4 * X * Y) * a (r * X) * ave disc δ b κ Y +
        c ^ 4 * X * δ * a (r * X) * Z := by
    unfold ave
    rw [hZ, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (d1.integrable.const_mul _) (d2.integrable.const_mul _)]
    refine Eq.trans ?_ (integral_add ((d1.integrable.const_mul _).add (d2.integrable.const_mul _)) (d3.integrable.const_mul _))
    refine integral_congr_ae (.of_forall fun w => ?_)
    have h5 : r * ((Y + δ * w.2) / (1 - 2 * δ)) = Y + δ * w.2 := by rw [← hrd]; field_simp
    simp only
    rw [show c ^ 4 * (r * X) * ((Y + δ * w.2) / (1 - 2 * δ)) = c ^ 4 * X * (r * ((Y + δ * w.2) / (1 - 2 * δ))) by ring, h5]
    ring
  rw [e3]
  simp only
  rw [e4]
  have h6 : I / r = c ^ 2 / 2 * X * Z := by
    have : δ * (I / r) = δ * (c ^ 2 / 2 * X * Z) := by
      calc δ * (I / r) = δ / r * I := by ring
        _ = _ := by rw [hrot, hκ]; ring
    exact mul_left_cancel₀ h1.ne' this
  have h7 : ∀ x y : ℝ, -Real.sin t / r * (x * (r * Real.sinh s) * y + a (r * X) * (-I * (δ * c ^ 2 / 2 * Real.sinh s))) =
      -Real.sin t * (x * Real.sinh s * y) + Real.sin t * a (r * X) * (I / r) * (δ * c ^ 2 / 2 * Real.sinh s) := fun x y => by
    field_simp; ring
  rw [h7, h6]
  ring

end HalfStrip.Tail
