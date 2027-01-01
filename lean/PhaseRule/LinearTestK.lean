/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: `K = Im (f ḡ)` in the coordinates of the strip,
its derivatives, and the pair `F, G` of its odd and even parts in `t`.
-/
import PhaseRule.LinearTestTurn

namespace PhaseRule.LinearTest

open Complex Filter Topology Set ComplexConjugate HalfStrip

/-- `K = Im (f ḡ)`. -/
noncomputable def kk (f g : ℂ → ℂ) (w : ℂ) : ℝ := (f w * conj (g w)).im
/-- The derivative of `K` in the real direction. -/
noncomputable def kx (f g : ℂ → ℂ) (w : ℂ) : ℝ := (deriv f w * conj (g w) + f w * conj (deriv g w)).im
/-- The points above and below the axis. -/
noncomputable def up (p : ℝ × ℝ) : ℂ := p.1 + p.2 * I
noncomputable def dn (p : ℝ × ℝ) : ℂ := p.1 - p.2 * I

/-- The odd part of a function of `w`, with the sign of the paper, and the even part. -/
noncomputable def od (K : ℂ → ℝ) (p : ℝ × ℝ) : ℝ := (K (dn p) - K (up p)) / 2
noncomputable def ev (K : ℂ → ℝ) (p : ℝ × ℝ) : ℝ := (K (up p) + K (dn p)) / 2

theorem im_ray {u v : ℝ → ℂ} {u' v' : ℂ} {x : ℝ} (hu : HasDerivAt u u' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun x => (u x * conj (v x)).im) (u' * conj (v x) + u x * conj v').im x := by
  have h1 : HasDerivAt (fun x => conj (v x)) (conj v') x := hv.star
  exact (imCLM.hasFDerivAt.comp_hasDerivAt x (hu.mul h1))

variable {m n lam c : ℝ} {E μ μ' : ℂ} {f g : ℂ → ℂ}

theorem ray_re (a : ℂ) (x : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ) + a) 1 x := by
  simpa using (ofRealCLM.hasDerivAt (x := x)).add_const a

theorem ray_im (s : ℂ) (b : ℂ) (x : ℝ) : HasDerivAt (fun x : ℝ => s + (x : ℂ) * b) b x := by
  simpa using ((ofRealCLM.hasDerivAt (x := x)).mul_const b).const_add s

theorem Sol.ray {q h : ℂ → ℂ} (hh : Sol Om q h) {u : ℝ → ℂ} {b : ℂ} {x : ℝ} (hu : HasDerivAt u b x) (hx : u x ∈ Om) :
    HasDerivAt (fun x => h (u x)) (deriv h (u x) * b) x ∧ HasDerivAt (fun x => deriv h (u x)) (q (u x) * h (u x) * b) x :=
  ⟨(hh.hasDerivAt isOpen_Om hx).comp x hu, (hh.hasDerivAt' isOpen_Om hx).comp x hu⟩

/-- The derivative of `K` along the real direction. -/
theorem kk_ray {q : ℂ → ℂ} (hf : Sol Om q f) (hg : Sol Om q g) {u : ℝ → ℂ} {x : ℝ} (hu : HasDerivAt u 1 x) (hx : u x ∈ Om) :
    HasDerivAt (fun x => kk f g (u x)) (kx f g (u x)) x := by
  refine (im_ray (hf.ray hu hx).1 (hg.ray hu hx).1).congr_deriv ?_
  simp only [kx, mul_one]

/-- The mixed derivative: `∂_t ∂_s K = -2 Im (q) K` upwards. -/
theorem kx_ray {q : ℂ → ℂ} (hf : Sol Om q f) (hg : Sol Om q g) {u : ℝ → ℂ} {x ε : ℝ} (hu : HasDerivAt u (ε * I) x) (hx : u x ∈ Om) :
    HasDerivAt (fun x => kx f g (u x)) (-(2 * ε * (q (u x)).im * kk f g (u x))) x := by
  have h1 := (im_ray (hf.ray hu hx).2 (hg.ray hu hx).1).add (im_ray (hf.ray hu hx).1 (hg.ray hu hx).2)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp only [kx, add_im, Pi.add_apply]
  · simp only [kk, map_mul, conj_ofReal, conj_I]
    simp only [add_im, mul_im, mul_re, conj_re, conj_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im]
    ring

theorem contOn_kk {q : ℂ → ℂ} (hf : Sol Om q f) (hg : Sol Om q g) : ContinuousOn (kk f g) Om :=
  continuous_im.comp_continuousOn (hf.1.continuousOn.mul (continuous_conj.comp_continuousOn hg.1.continuousOn))

theorem contOn_kx {q : ℂ → ℂ} (hf : Sol Om q f) (hg : Sol Om q g) : ContinuousOn (kx f g) Om := by
  have h1 := (hf.1.deriv isOpen_Om).continuousOn
  have h2 := (hg.1.deriv isOpen_Om).continuousOn
  exact continuous_im.comp_continuousOn ((h1.mul (continuous_conj.comp_continuousOn hg.1.continuousOn)).add
    (hf.1.continuousOn.mul (continuous_conj.comp_continuousOn h2)))

/-- The points of the strip without corners. -/
theorem up_dn_mem {p : ℝ × ℝ} (hp : p ∈ closedStrip) (h0 : p ≠ (0, 0)) (h1 : p ≠ (0, Real.pi)) : up p ∈ Om ∧ dn p ∈ Om := by
  have hs : (0 : ℝ) ≤ p.1 := hp.1
  have e1 : (up p).re = p.1 := by simp [up]
  have e2 : (dn p).re = p.1 := by simp [dn]
  have e3 : (up p).im = p.2 := by simp [up]
  have e4 : (dn p).im = -p.2 := by simp [dn]
  rcases hs.eq_or_lt with h | h
  · have h2 : p.2 ≠ 0 := fun h2 => h0 (Prod.ext h.symm h2)
    have h3 : p.2 ≠ Real.pi := fun h3 => h1 (Prod.ext h.symm h3)
    have h4 : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm h2)
    have h5 : p.2 < Real.pi := lt_of_le_of_ne hp.2.2 h3
    exact ⟨Or.inr (Or.inl ⟨by rwa [e3], by rwa [e3]⟩), Or.inr (Or.inr ⟨by rw [e4]; linarith, by rw [e4]; linarith⟩)⟩
  · exact ⟨Or.inl (show 0 < (up p).re by rwa [e1]), Or.inl (show 0 < (dn p).re by rwa [e2])⟩

/-- The four derivatives. -/
theorem od_ev_deriv (hf : Sol Om (fun w => coeff m n lam (c ^ 2) w + E) f) (hg : Sol Om (fun w => coeff m n lam (c ^ 2) w + E) g) {p : ℝ × ℝ}
    (h1 : up p ∈ Om) (h2 : dn p ∈ Om) :
    HasDerivAt (fun s => od (kk f g) (s, p.2)) (od (kx f g) p) p.1 ∧ HasDerivAt (fun s => ev (kk f g) (s, p.2)) (ev (kx f g) p) p.1 ∧
    HasDerivAt (fun t => od (kx f g) (p.1, t)) ((4 * E.im * ev (kk f g) p - potential m n lam c p * od (kk f g) p) / 2) p.2 ∧
    HasDerivAt (fun t => ev (kx f g) (p.1, t)) ((4 * E.im * od (kk f g) p - potential m n lam c p * ev (kk f g) p) / 2) p.2 := by
  have a1 : HasDerivAt (fun s : ℝ => up (s, p.2)) 1 p.1 := ray_re (p.2 * I) _
  have a2 : HasDerivAt (fun s : ℝ => dn (s, p.2)) 1 p.1 := by
    refine (ray_re (-(p.2 * I)) p.1).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [dn]; ring
  have b1 : HasDerivAt (fun t : ℝ => up (p.1, t)) (((1 : ℝ) : ℂ) * I) p.2 := by
    rw [ofReal_one, one_mul]; exact ray_im (p.1 : ℂ) I p.2
  have b2 : HasDerivAt (fun t : ℝ => dn (p.1, t)) (((-1 : ℝ) : ℂ) * I) p.2 := by
    refine ((ray_im p.1 (((-1 : ℝ) : ℂ) * I) p.2)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [dn]; push_cast; ring
  have v1 : (coeff m n lam (c ^ 2) (up p) + E).im = potential m n lam c p / 4 + E.im := by
    rw [potential_eq (p := p) h1, add_im]; simp only [up]; ring
  have v2 : (coeff m n lam (c ^ 2) (dn p) + E).im = -potential m n lam c p / 4 + E.im := by
    have e : dn p = (((p.1, -p.2) : ℝ × ℝ).1 : ℂ) + (((p.1, -p.2) : ℝ × ℝ).2 : ℂ) * I := by simp only [dn]; push_cast; ring
    have h3 : potential m n lam c (p.1, -p.2) = -potential m n lam c p := by
      simp only [potential, Real.sin_neg, Real.cos_neg]; ring
    rw [← h3, potential_eq (p := (p.1, -p.2)) (e ▸ h2), add_im, ← e]; ring
  have c1 := kk_ray hf hg a1 h1
  have c2 := kk_ray hf hg a2 h2
  have d1 := kx_ray hf hg b1 h1
  have d2 := kx_ray hf hg b2 h2
  refine ⟨(c2.sub c1).div_const 2, (c1.add c2).div_const 2, ((d2.sub d1).div_const 2).congr_deriv ?_, ((d1.add d2).div_const 2).congr_deriv ?_⟩
  · simp only [Prod.mk.eta, v1, v2, od, ev]; ring
  · simp only [Prod.mk.eta, v1, v2, od, ev]; ring

theorem cont_up : Continuous up := by unfold up; fun_prop
theorem cont_dn : Continuous dn := by unfold dn; fun_prop

/-- If `K` and its derivatives vanish, the Wronskian vanishes. -/
theorem wr_zero_of_kk {w : ℂ} (h1 : kk f g w = 0) (h2 : kx f g w = 0) (h3 : (I * (deriv f w * conj (g w) - f w * conj (deriv g w))).im = 0) :
    wr f g w = 0 := by
  have e1 : f w * conj (g w) - conj (f w) * g w = 0 := by
    have : f w * conj (g w) - conj (f w) * g w = ((2 * kk f g w : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [kk]
      · simp [kk]; ring
    rw [this, h1]; simp
  have e2 : deriv f w * conj (g w) - conj (f w) * deriv g w = 0 := by
    have : deriv f w * conj (g w) - conj (f w) * deriv g w = (((I * (deriv f w * conj (g w) - f w * conj (deriv g w))).im : ℝ) : ℂ) + (kx f g w : ℝ) * I := by
      apply Complex.ext
      · simp [kx]
      · simp [kx]; ring
    rw [this, h2, h3]; simp
  unfold wr
  by_cases hf0 : f w = 0
  · by_cases hg0 : g w = 0
    · rw [hf0, hg0]; ring
    · refine mul_left_cancel₀ ((map_ne_zero conj).2 hg0) ?_
      linear_combination (deriv g w) * e1 - (g w) * e2
  · refine mul_left_cancel₀ ((map_ne_zero conj).2 hf0) ?_
    linear_combination (deriv f w) * e1 - (f w) * e2

end PhaseRule.LinearTest
