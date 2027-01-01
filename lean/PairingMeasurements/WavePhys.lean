/-
The two orthonormal bases of a sector, with real overlaps in both directions, and the constants of the sector.
-/
import PairingMeasurements.SectorProblem
import PairingMeasurements.WaveDual
import PairingMeasurements.WaveSize
import PairingMeasurements.FrameSlow

namespace PairingMeasurements.Phys

open Matrix Finset VolumeGap Radial SectorDat SectorRow ThreePairings Wave

variable {S : ℕ} {d : Fin 4 → ℕ} {b : ℕ} {H : ℤ} {D D' : Dat} {P P' : ℕ → ℕ → ℝ}

lemma first_ne (h : D.Sys (wgt D) P) {κ : ℕ} (hκ : κ < D.n) : P κ 0 ≠ 0 := fun h0 => by
  have hall : ∀ i, i < D.n → P κ i = 0 := fun i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with - | i
      · exact h0
      have h1 := (h.eig κ hκ).eq i (by omega)
      unfold Dat.opV at h1
      have h2 : D.ca (D.ell i) * P κ (i - 1) = 0 := by
        rcases i with - | i
        · simp [h0]
        · rw [ih (i + 1 - 1) (by omega) (by omega), mul_zero]
      rw [ih i (by omega) (by omega), h2, mul_zero, mul_zero] at h1
      have h3 := (D.cb_pos hi).ne'
      exact (mul_eq_zero.1 (by linarith : D.cb (D.ell i) * P κ (i + 1) = 0)).resolve_left h3
  have h1 := h.orth κ κ hκ hκ
  rw [ite_eq_left rfl, sum_eq_zero fun i hi => by rw [hall i (mem_range.1 hi)]; ring] at h1
  exact zero_ne_one h1

lemma sys_sign (h : D.Sys (wgt D) P) {σ : ℕ → ℝ} (hσ : ∀ κ < D.n, σ κ ^ 2 = 1) : D.Sys (wgt D) fun κ i => σ κ * P κ i where
  weight := h.weight
  eig κ hκ := ⟨(h.eig κ hκ).sum, fun i hi => by
    have := (h.eig κ hκ).eq i hi
    unfold Dat.opV at this ⊢
    linear_combination σ κ * this⟩
  complete i j hi hj := by
    rw [← h.complete i j hi hj]; congr 1
    exact sum_congr rfl fun κ hκ => by linear_combination (P κ i * P κ j) * hσ κ (mem_range.1 hκ)
  orth κ κ' hκ hκ' := by
    have e : ∑ i ∈ range D.n, wgt D i * (σ κ * P κ i * (σ κ' * P κ' i)) = σ κ * σ κ' * ∑ i ∈ range D.n, wgt D i * (P κ i * P κ' i) := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e, h.orth κ κ' hκ hκ']
    split_ifs with h1
    · subst h1; linear_combination hσ κ hκ
    · ring

lemma unit_real {z : ℂ} (hz : star z * z = 1) (h : z.im = 0) : z.re ^ 2 = 1 := by
  have := congrArg Complex.re hz
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re, h] at this
  nlinarith

/-- Two real matrices that differ by unit phases of the rows and the columns differ by signs. -/
lemma signs {n : ℕ} (hn : 0 < n) {x x' : ℕ → ℕ → ℝ} {c d : ℕ → ℂ} (hc : ∀ i, star (c i) * c i = 1) (hd : ∀ κ, star (d κ) * d κ = 1)
    (h : ∀ i < n, ∀ κ < n, (x' i κ : ℂ) = c i * d κ * x i κ) (h0 : ∀ κ < n, x 0 κ ≠ 0) (h1 : ∀ i < n, ∃ κ < n, x i κ ≠ 0) :
    ∃ σ τ : ℕ → ℝ, (∀ i < n, σ i ^ 2 = 1) ∧ (∀ κ < n, τ κ ^ 2 = 1) ∧ ∀ i < n, ∀ κ < n, x' i κ = σ i * τ κ * x i κ := by
  have im0 : ∀ i < n, ∀ κ < n, x i κ ≠ 0 → (c i * d κ).im = 0 := fun i hi κ hκ hx => by
    have := congrArg Complex.im (h i hi κ hκ)
    rw [Complex.ofReal_im, Complex.im_mul_ofReal] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hx
  have hu : ∀ i κ, star (c i * d κ) * (c i * d κ) = 1 := fun i κ => by rw [star_mul']; linear_combination (star (d κ) * d κ) * hc i + hd κ
  have e0 : ∀ κ < n, ((c 0 * d κ).re : ℂ) = c 0 * d κ := fun κ hκ => Complex.ext (by simp) (by rw [Complex.ofReal_im, im0 0 hn κ hκ (h0 κ hκ)])
  have r : ∀ i < n, (c i * star (c 0)).im = 0 := fun i hi => by
    obtain ⟨κ, hκ, hx⟩ := h1 i hi
    have a1 := im0 i hi κ hκ hx
    have a2 := e0 κ hκ
    have a3 : c i * star (c 0) = (c i * d κ) * star ((c 0 * d κ).re : ℂ) := by
      rw [a2, star_mul']; linear_combination -(c i * star (c 0)) * hd κ
    rw [a3, Complex.star_def, Complex.conj_ofReal, Complex.im_mul_ofReal, a1, zero_mul]
  have ru : ∀ i, star (c i * star (c 0)) * (c i * star (c 0)) = 1 := fun i => by
    rw [star_mul', star_star]; linear_combination (star (c 0) * c 0) * hc i + hc 0
  refine ⟨fun i => (c i * star (c 0)).re, fun κ => (c 0 * d κ).re, fun i hi => unit_real (ru i) (r i hi), fun κ hκ => unit_real (hu 0 κ) (im0 0 hn κ hκ (h0 κ hκ)), fun i hi κ hκ => ?_⟩
  have a1 : ((c i * star (c 0)).re : ℂ) = c i * star (c 0) := Complex.ext (by simp) (by rw [Complex.ofReal_im, r i hi])
  have a2 : (x' i κ : ℂ) = (((c i * star (c 0)).re * (c 0 * d κ).re * x i κ : ℝ) : ℂ) := by
    rw [h i hi κ hκ]; push_cast; rw [a1, e0 κ hκ]; linear_combination -(c i * d κ * x i κ) * hc 0
  exact_mod_cast a2

/-- **The two bases of a sector**, with one real matrix of overlaps. -/
theorem two (m : Model S d b H) : ∃ P P' : ℕ → ℕ → ℝ, Two (dat _ _ _ _ m.F) (dat _ _ _ _ m.F') P P' ∧ ∀ v ∈ secSp (spins S d b) (yy d b H), ∀ g : ℝ → ℝ,
    Form.form (spins S d b) 1 2 g v = ∑ i ∈ range (dat _ _ _ _ m.F).n, g ((dat _ _ _ _ m.F).ell i) * ‖co m.e v i‖ ^ 2 ∧
    Form.form (spins S d b) 2 3 g v = ∑ κ ∈ range (dat _ _ _ _ m.F).n, g ((dat _ _ _ _ m.F).kay κ) * ‖tr (dat _ _ _ _ m.F) P (co m.e v) κ‖ ^ 2 := by
  have hn := num_dual m.F m.F'
  have hk := ell_dual m.F m.F'
  have hk' : ∀ κ, (dat _ _ _ _ m.F).ell κ = (dat _ _ _ _ m.F').kay κ := ell_dual m.F' m.F
  obtain ⟨P, θ, hθ, hP, hef⟩ := join m.he m.hf hn hk
  obtain ⟨P', θ', hθ', hP', hfe⟩ := join m.hf m.he hn.symm hk'
  set D := dat _ _ _ _ m.F with hD
  set D' := dat _ _ _ _ m.F' with hD'
  have hx : ∀ i < D.n, ∀ κ < D.n, ((√(wgt D' κ) * P' i κ : ℝ) : ℂ) = θ' i * θ κ * ((√(wgt D i) * P κ i : ℝ) : ℂ) := fun i hi κ hκ => by
    rw [← hfe κ (by omega) i (by omega), ← hef i hi κ hκ, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h1 := star_dot (m.e i) (m.f κ)
    have h2 : star (θ κ * (star (m.e i) ⬝ᵥ m.f κ)) = θ κ * (star (m.e i) ⬝ᵥ m.f κ) := by
      have := hef i hi κ hκ
      rw [dotProduct_smul, smul_eq_mul] at this
      rw [this, Complex.star_def, Complex.conj_ofReal]
    rw [star_mul', h1] at h2
    linear_combination (θ' i * θ κ) * h2 - θ' i * (star (m.f κ) ⬝ᵥ m.e i) * hθ κ
  have w : ∀ i < D.n, √(wgt D i) ≠ 0 := fun i hi => (Real.sqrt_pos.2 (hP.weight.pos i hi)).ne'
  obtain ⟨σ, τ, hσ, hτ, hst⟩ := signs D.hn (x := fun i κ => √(wgt D i) * P κ i) (x' := fun i κ => √(wgt D' κ) * P' i κ) hθ' hθ hx (fun κ hκ => mul_ne_zero (w 0 D.hn) (first_ne hP hκ)) fun i hi => by
    by_contra hc
    push Not at hc
    have h1 := hP.complete i i hi hi
    rw [ite_eq_left rfl, sum_eq_zero, mul_zero] at h1
    · exact zero_ne_one h1
    · intro κ hκ
      rw [(mul_eq_zero.1 (hc κ (mem_range.1 hκ))).resolve_left (w i hi), zero_mul]
  have hk0 : D'.al = D.sig - D.be - 1 := by
    have := hk 0
    unfold Dat.ell Dat.kay at this; push_cast at this; linarith
  refine ⟨fun κ i => τ κ * P κ i, fun i κ => σ i * P' i κ, ⟨hn, hk0, ?_, ?_, sys_sign hP hτ, sys_sign hP' (by rw [hn]; exact hσ), fun i hi κ hκ => ?_⟩, fun v hv g => ⟨form_diag m.he g hv, ?_⟩⟩
  · have h1 := be_eq m.F
    have h2 := be_eq m.F'
    have e : |((b + d 0 : ℕ) : ℝ) - (b + d 1 : ℕ) - ((yy d b H : ℕ) - (b + d 2 : ℕ))| = |((b + d 2 : ℕ) : ℝ) - (b + d 1 : ℕ) - ((yy d b H : ℕ) - (b + d 0 : ℕ))| := by congr 1; ring
    rw [e] at h1
    change D.al - D.be = _ at h1
    change D'.al - D'.be = _ at h2
    linarith
  · have h1 := CA_eq m.F'
    have h2 := al_mul_be (h := m.F)
    have h3 := al_sq_be (h := m.F)
    change D.al * D.be = _ at h2
    change D.al ^ 2 + D.be ^ 2 = _ at h3
    have h4 : 0 ≤ D.al + D.be := by linarith [(abs_le.1 D.hbe).1]
    have h5 : (D.al + D.be) ^ 2 = ((((b + d 2 : ℕ) : ℝ) + (b + d 1 : ℕ) - ((yy d b H : ℕ) + (b + d 0 : ℕ))) / 2) ^ 2 := by linear_combination h3 + 2 * h2
    change D'.C - D'.A = _ at h1
    rw [h1, ← abs_of_nonneg h4, (sq_eq_sq_iff_abs_eq_abs _ _).1 h5, abs_div, abs_two]
  · have := hst i hi κ hκ
    have h2 := hσ i hi
    linear_combination -(σ i) * this - (√(wgt D i) * P κ i * τ κ) * h2
  · rw [form_diag m.hf g hv]
    change ∑ i ∈ range D'.n, _ = _
    rw [hn]
    refine sum_congr rfl fun κ hκ => ?_
    have hκ' := mem_range.1 hκ
    have hv' := mem_secSp.1 hv
    have h1 : star (θ κ • m.f κ) ⬝ᵥ WithLp.ofLp v = tr D P (co m.e v) κ := by
      rw [parseval m.he hv'.1 hv'.2]
      refine sum_congr rfl fun i hi => ?_
      rw [hef i (mem_range.1 hi) κ hκ', Complex.star_def, Complex.conj_ofReal]; rfl
    have h2 : ‖θ κ‖ = 1 := by
      have h3 := congrArg norm (hθ κ)
      rw [norm_mul, norm_star, norm_one] at h3
      nlinarith [norm_nonneg (θ κ)]
    have h4 : tr D (fun κ i => τ κ * P κ i) (co m.e v) κ = τ κ * tr D P (co m.e v) κ := by
      unfold tr; rw [mul_sum]; exact sum_congr rfl fun i _ => by push_cast; ring
    rw [h4, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hτ κ hκ', one_mul, ← h1, star_smul, smul_dotProduct, norm_smul, norm_star, h2, one_mul]
    change g (D'.ell κ) * _ = _
    rw [hk]; rfl

end PairingMeasurements.Phys
