/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`): sums of `x^j sin((n + 1/2) t)` and of `x^j cos((n + 1/2) t)` with
coefficients in a field `K` (the rational or the real numbers), and the strip operator on them, with `x = e^(-s)`.
-/
import HalfStrip.FamilyTest

namespace HalfStrip.Trial

open MeasureTheory Set

/-- The half-odd sines. -/
noncomputable def sn (n : ℕ) (t : ℝ) : ℝ := Real.sin ((n + 1 / 2) * t)

/-- The half-odd cosines. -/
noncomputable def cs (n : ℕ) (t : ℝ) : ℝ := Real.cos ((n + 1 / 2) * t)

variable (K : Type*) [Field K] [Algebra K ℝ]

/-- The span of the functions `x^j φ_n(t)` over `K`. -/
def Mode (φ : ℕ → ℝ → ℝ) : Submodule K (ℝ × ℝ → ℝ) := Submodule.span K (range fun q : ℕ × ℕ => fun p => p.1 ^ q.1 * φ q.2 p.2)

variable {K} {φ ψ : ℕ → ℝ → ℝ} {f g : ℝ × ℝ → ℝ}

theorem mode_gen (j n : ℕ) : (fun p : ℝ × ℝ => p.1 ^ j * φ n p.2) ∈ Mode K φ := Submodule.subset_span ⟨(j, n), rfl⟩

/-- To show that a linear operation maps sums to sums it is enough to look at the products. -/
theorem mode_map {T : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} (h0 : T 0 = 0) (ha : ∀ f g, T (f + g) = T f + T g) (hs : ∀ (r : K) f, T (r • f) = r • T f)
    (hg : ∀ j n, T (fun p => p.1 ^ j * φ n p.2) ∈ Mode K ψ) (hf : f ∈ Mode K φ) : T f ∈ Mode K ψ := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨q, rfl⟩ := hx; exact hg _ _
  | zero => rw [h0]; exact zero_mem _
  | add x y _ _ hx hy => rw [ha]; exact add_mem hx hy
  | smul r x _ hx => rw [hs]; exact Submodule.smul_mem _ _ hx

/-- Multiplication by a fixed function. -/
theorem mode_mul (w : ℝ × ℝ → ℝ) (hg : ∀ j n, (fun p : ℝ × ℝ => w p * (p.1 ^ j * φ n p.2)) ∈ Mode K ψ) (hf : f ∈ Mode K φ) :
    (fun p => w p * f p) ∈ Mode K ψ := by
  refine mode_map (T := fun f p => w p * f p) ?_ (fun f g => ?_) (fun r f => ?_) hg hf
  · ext p; simp
  · ext p; simp [mul_add]
  · ext p; simp [Algebra.smul_def, mul_left_comm]

theorem mode_const (a : K) (hf : f ∈ Mode K φ) : (fun p => algebraMap K ℝ a * f p) ∈ Mode K φ := by
  have := Submodule.smul_mem _ a hf
  convert this using 2 with p
  simp [Algebra.smul_def]

theorem mode_x (hf : f ∈ Mode K φ) : (fun p => p.1 * f p) ∈ Mode K φ := by
  refine mode_mul (fun p => p.1) (fun j n => ?_) hf
  convert mode_gen (K := K) (φ := φ) (j + 1) n using 2 with p
  ring

theorem mode_xn (k : ℕ) (hf : f ∈ Mode K φ) : (fun p => p.1 ^ k * f p) ∈ Mode K φ := by
  refine mode_mul (fun p => p.1 ^ k) (fun j n => ?_) hf
  convert mode_gen (K := K) (φ := φ) (k + j) n using 2 with p
  ring

theorem cos_mul_sn (n : ℕ) (t : ℝ) : Real.cos t * sn (n + 1) t = 1 / 2 * (sn (n + 2) t + sn n t) := by
  unfold sn
  push_cast
  rw [show ((n : ℝ) + 2 + 1 / 2) * t = (n + 1 + 1 / 2) * t + t by ring, show ((n : ℝ) + 1 / 2) * t = (n + 1 + 1 / 2) * t - t by ring,
    Real.sin_add, Real.sin_sub]
  ring

theorem cos_mul_sn_zero (t : ℝ) : Real.cos t * sn 0 t = 1 / 2 * (sn 1 t - sn 0 t) := by
  unfold sn
  push_cast
  have h : Real.sin ((0 + 1 / 2) * t) = - Real.sin ((0 + 1 / 2) * t - t) := by rw [← Real.sin_neg]; ring_nf
  nth_rw 2 [h]
  rw [show ((1 : ℝ) + 1 / 2) * t = (0 + 1 / 2) * t + t by ring, Real.sin_add, Real.sin_sub]
  ring

theorem cos_mul_cs (n : ℕ) (t : ℝ) : Real.cos t * cs (n + 1) t = 1 / 2 * (cs (n + 2) t + cs n t) := by
  unfold cs
  push_cast
  rw [show ((n : ℝ) + 2 + 1 / 2) * t = (n + 1 + 1 / 2) * t + t by ring, show ((n : ℝ) + 1 / 2) * t = (n + 1 + 1 / 2) * t - t by ring,
    Real.cos_add, Real.cos_sub]
  ring

theorem cos_mul_cs_zero (t : ℝ) : Real.cos t * cs 0 t = 1 / 2 * (cs 1 t + cs 0 t) := by
  unfold cs
  push_cast
  have h : Real.cos ((0 + 1 / 2) * t) = Real.cos ((0 + 1 / 2) * t - t) := by rw [← Real.cos_neg]; ring_nf
  nth_rw 2 [h]
  rw [show ((1 : ℝ) + 1 / 2) * t = (0 + 1 / 2) * t + t by ring, Real.cos_add, Real.cos_sub]
  ring

theorem sin_mul_sn (n : ℕ) (t : ℝ) : Real.sin t * sn (n + 1) t = 1 / 2 * (cs n t - cs (n + 2) t) := by
  unfold sn cs
  push_cast
  rw [show ((n : ℝ) + 2 + 1 / 2) * t = (n + 1 + 1 / 2) * t + t by ring, show ((n : ℝ) + 1 / 2) * t = (n + 1 + 1 / 2) * t - t by ring,
    Real.cos_add, Real.cos_sub]
  ring

theorem sin_mul_sn_zero (t : ℝ) : Real.sin t * sn 0 t = 1 / 2 * (cs 0 t - cs 1 t) := by
  unfold sn cs
  push_cast
  have h : Real.cos ((0 + 1 / 2) * t) = Real.cos ((0 + 1 / 2) * t - t) := by rw [← Real.cos_neg]; ring_nf
  rw [h, show ((1 : ℝ) + 1 / 2) * t = (0 + 1 / 2) * t + t by ring, Real.cos_add, Real.cos_sub]
  ring

theorem half_map : algebraMap K ℝ (1 / 2) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]

theorem mode_half {a b : ℝ × ℝ → ℝ} (ha : a ∈ Mode K φ) (hb : b ∈ Mode K φ) : (fun p => 1 / 2 * (a p + b p)) ∈ Mode K φ := by
  have := mode_const (1 / 2 : K) (add_mem ha hb)
  rwa [half_map] at this

theorem mode_half' {a b : ℝ × ℝ → ℝ} (ha : a ∈ Mode K φ) (hb : b ∈ Mode K φ) : (fun p => 1 / 2 * (a p - b p)) ∈ Mode K φ := by
  have := mode_const (1 / 2 : K) (sub_mem ha hb)
  rwa [half_map] at this

theorem sn_cos (hf : f ∈ Mode K sn) : (fun p => Real.cos p.2 * f p) ∈ Mode K sn := by
  refine mode_mul (fun p => Real.cos p.2) (fun j n => ?_) hf
  rcases n with - | n
  · convert mode_half' (mode_gen (K := K) (φ := sn) j 1) (mode_gen j 0) using 2 with p
    rw [mul_left_comm, cos_mul_sn_zero]; ring
  · convert mode_half (mode_gen (K := K) (φ := sn) j (n + 2)) (mode_gen j n) using 2 with p
    rw [mul_left_comm, cos_mul_sn]; ring

theorem cs_cos (hf : f ∈ Mode K cs) : (fun p => Real.cos p.2 * f p) ∈ Mode K cs := by
  refine mode_mul (fun p => Real.cos p.2) (fun j n => ?_) hf
  rcases n with - | n
  · convert mode_half (mode_gen (K := K) (φ := cs) j 1) (mode_gen j 0) using 2 with p
    rw [mul_left_comm, cos_mul_cs_zero]; ring
  · convert mode_half (mode_gen (K := K) (φ := cs) j (n + 2)) (mode_gen j n) using 2 with p
    rw [mul_left_comm, cos_mul_cs]; ring

theorem sn_sin (hf : f ∈ Mode K sn) : (fun p => Real.sin p.2 * f p) ∈ Mode K cs := by
  refine mode_mul (fun p => Real.sin p.2) (fun j n => ?_) hf
  rcases n with - | n
  · convert mode_half' (mode_gen (K := K) (φ := cs) j 0) (mode_gen j 1) using 2 with p
    rw [mul_left_comm, sin_mul_sn_zero]; ring
  · convert mode_half' (mode_gen (K := K) (φ := cs) j n) (mode_gen j (n + 2)) using 2 with p
    rw [mul_left_comm, sin_mul_sn]; ring

/-- `H = 1 + x² - 2 x cos t`. -/
noncomputable def hh (p : ℝ × ℝ) : ℝ := 1 + p.1 ^ 2 - 2 * p.1 * Real.cos p.2

theorem sn_hh (hf : f ∈ Mode K sn) : (fun p => hh p * f p) ∈ Mode K sn := by
  have h1 := mode_const (2 : K) (mode_x (sn_cos hf))
  convert sub_mem (add_mem hf (mode_xn 2 hf)) h1 using 2 with p
  simp only [Pi.sub_apply, Pi.add_apply, hh, map_ofNat]
  ring

/-! ### Smoothness and the mixed derivative -/

/-- A function of `x = e^(-s)` and `t` as a function of `s` and `t`. -/
noncomputable def up (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f (Real.exp (-p.1), p.2)

theorem sn_smooth (n : ℕ) : ContDiff ℝ 2 (sn n) := by unfold sn; fun_prop

theorem cs_smooth (n : ℕ) : ContDiff ℝ 2 (cs n) := by unfold cs; fun_prop

theorem mode_smooth (hφ : ∀ n, ContDiff ℝ 2 (φ n)) (hf : f ∈ Mode K φ) : ContDiff ℝ 2 f := by
  induction hf using Submodule.span_induction with
  | mem x hx => obtain ⟨q, rfl⟩ := hx; exact (contDiff_fst.pow _).mul ((hφ _).comp contDiff_snd)
  | zero => exact contDiff_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul r x _ hx =>
    have : r • x = fun p => algebraMap K ℝ r * x p := by ext p; simp [Algebra.smul_def]
    rw [this]; exact contDiff_const.mul hx

theorem up_smooth (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (up f) :=
  hf.comp ((Real.contDiff_exp.comp contDiff_fst.neg).prodMk contDiff_snd)

theorem mixed_add {F G : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (p : ℝ × ℝ) :
    mixed (fun p => F p + G p) p = mixed F p + mixed G p := by
  have e1 : (fun s => deriv (fun t => F (s, t) + G (s, t)) p.2) = fun s => fderiv ℝ F (s, p.2) (0, 1) + fderiv ℝ G (s, p.2) (0, 1) :=
    funext fun s => ((hasDerivAt_snd hF s p.2).add (hasDerivAt_snd hG s p.2)).deriv
  change deriv (fun s => deriv (fun t => F (s, t) + G (s, t)) p.2) p.1 = _
  rw [e1]
  exact ((hasDerivAt_fst hF p.1 p.2).add (hasDerivAt_fst hG p.1 p.2)).deriv

theorem mixed_smul {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (r : ℝ) (p : ℝ × ℝ) : mixed (fun p => r * F p) p = r * mixed F p := by
  have e1 : (fun s => deriv (fun t => r * F (s, t)) p.2) = fun s => r * fderiv ℝ F (s, p.2) (0, 1) :=
    funext fun s => ((hasDerivAt_snd hF s p.2).const_mul r).deriv
  change deriv (fun s => deriv (fun t => r * F (s, t)) p.2) p.1 = _
  rw [e1]
  exact ((hasDerivAt_fst hF p.1 p.2).const_mul r).deriv

theorem hasDerivAt_sn (n : ℕ) (t : ℝ) : HasDerivAt (sn n) ((n + 1 / 2) * cs n t) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((n : ℝ) + 1 / 2) * t) ((n : ℝ) + 1 / 2) t := by simpa using (hasDerivAt_id t).const_mul ((n : ℝ) + 1 / 2)
  have h2 := h1.sin
  rw [mul_comm] at h2
  exact h2

theorem hasDerivAt_xs (j : ℕ) (s : ℝ) : HasDerivAt (fun s => Real.exp (-s) ^ j) (-(j * Real.exp (-s) ^ j)) s := by
  have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s) ^ j) _ s := ((hasDerivAt_neg s).exp).pow j
  convert h1 using 1
  rcases j with - | j
  · simp
  · rw [Nat.add_sub_cancel]; ring

/-- The mixed derivative `-x ∂ₓ ∂ₜ` gives `x` times a sum of cosines. -/
theorem mixed_up (hf : f ∈ Mode K sn) : ∃ g ∈ Mode K cs, ∀ p, mixed (up f) p = Real.exp (-p.1) * up g p := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j, n⟩, rfl⟩ := hx
    refine ⟨_, mode_const (-(j * (n + 1 / 2)) : K) (mode_gen (j - 1) n), fun p => ?_⟩
    have e1 : ∀ s, deriv (fun t => up (fun p => p.1 ^ j * sn n p.2) (s, t)) p.2 = Real.exp (-s) ^ j * ((n + 1 / 2) * cs n p.2) :=
      fun s => ((hasDerivAt_sn n p.2).const_mul (Real.exp (-s) ^ j)).deriv
    have e3 : (algebraMap K ℝ) (-(j * (n + 1 / 2)) : K) = -(j * (n + 1 / 2)) := by
      rw [map_neg, map_mul, map_add, half_map, map_natCast, map_natCast]
    unfold mixed
    simp only [e1]
    refine (((hasDerivAt_xs j p.1).mul_const _).deriv).trans ?_
    simp only [up, e3]
    rcases j with - | j
    · simp
    · rw [Nat.add_sub_cancel]; ring
  | zero => exact ⟨0, zero_mem _, fun p => by simp [mixed, up]⟩
  | add x y hx hy h1 h2 =>
    obtain ⟨a, ha, h1⟩ := h1
    obtain ⟨b, hb, h2⟩ := h2
    refine ⟨a + b, add_mem ha hb, fun p => ?_⟩
    refine (mixed_add (up_smooth (mode_smooth sn_smooth hx)) (up_smooth (mode_smooth sn_smooth hy)) p).trans ?_
    rw [h1 p, h2 p, ← mul_add]; rfl
  | smul r x hx h1 =>
    obtain ⟨a, ha, h1⟩ := h1
    have e0 : ∀ x : ℝ × ℝ → ℝ, r • x = fun p => algebraMap K ℝ r * x p := fun x => by ext p; simp [Algebra.smul_def]
    refine ⟨r • a, Submodule.smul_mem _ _ ha, fun p => ?_⟩
    rw [e0, e0]
    refine (mixed_smul (up_smooth (mode_smooth sn_smooth hx)) _ p).trans ?_
    rw [h1 p, mul_left_comm]; rfl

/-- `x³ H² r`, the form of the trial functions. -/
noncomputable def pre (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ 3 * hh p ^ 2 * r p

theorem pre_eq (hf : f ∈ Mode K sn) : ∃ g ∈ Mode K sn, ∀ p, pre f p = p.1 ^ 3 * g p :=
  ⟨_, sn_hh (sn_hh hf), fun p => by unfold pre; ring⟩

theorem pre_mem (hf : f ∈ Mode K sn) : pre f ∈ Mode K sn := by
  obtain ⟨g, hg, h⟩ := pre_eq hf
  rw [show pre f = _ from funext h]
  exact mode_xn 3 hg

theorem hh_pos {p : ℝ × ℝ} (hp : p ∈ strip) : 0 < hh (Real.exp (-p.1), p.2) := by
  have h1 : Real.exp (-p.1) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hp.1)
  have h2 := Real.exp_pos (-p.1)
  have h3 := Real.cos_le_one p.2
  unfold hh
  simp only
  nlinarith [mul_nonneg h2.le (sub_nonneg.2 h3), mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]

/-- The potential in the variables `x` and `t`: `cosh s - cos t = H / (2 x)`. -/
theorem potential_x (lam c : ℝ) {p : ℝ × ℝ} (hp : p ∈ strip) : potential 0 (1 / 2) lam c p =
    (1 - Real.exp (-p.1) ^ 2) / (2 * Real.exp (-p.1)) * Real.sin p.2 / 2 * (lam * c ^ 2 + c ^ 4 * ((1 + Real.exp (-p.1) ^ 2) /
      (2 * Real.exp (-p.1)) * Real.cos p.2) + 4 * Real.exp (-p.1) ^ 2 / hh (Real.exp (-p.1), p.2) ^ 2) := by
  have h1 := Real.exp_pos (-p.1)
  have h2 := hh_pos hp
  have e0 : Real.exp p.1 = (Real.exp (-p.1))⁻¹ := by rw [Real.exp_neg, inv_inv]
  have e1 : Real.sinh p.1 = (1 - Real.exp (-p.1) ^ 2) / (2 * Real.exp (-p.1)) := by rw [Real.sinh_eq, e0]; field_simp
  have e2 : Real.cosh p.1 = (1 + Real.exp (-p.1) ^ 2) / (2 * Real.exp (-p.1)) := by rw [Real.cosh_eq, e0]; field_simp
  have e3 : Real.cosh p.1 - Real.cos p.2 = hh (Real.exp (-p.1), p.2) / (2 * Real.exp (-p.1)) := by
    rw [e2]; unfold hh; field_simp
  unfold potential
  rw [e3, e1, e2]
  field_simp
  ring

/-- The image of a trial function under the strip operator is `x` times a sum of cosines. -/
theorem stripL_pre {lam : ℤ} {c : ℝ} {q : K} (hq : c ^ 2 = algebraMap K ℝ q) (hf : f ∈ Mode K sn) :
    ∃ g ∈ Mode K cs, ∀ p ∈ strip, stripL 0 (1 / 2) lam c (up (pre f)) p = Real.exp (-p.1) * up g p := by
  obtain ⟨a, ha, h1⟩ := mixed_up (pre_mem hf)
  have m1 := sn_hh (sn_hh hf)
  have m2 := mode_const (lam * q / 4 : K) (mode_x m1)
  have m3 := mode_const (q ^ 2 / 8 : K) (sn_cos m1)
  have m4 := sub_mem (add_mem (add_mem m2 m3) (mode_xn 3 hf)) (add_mem (add_mem (mode_xn 2 m2) (mode_xn 4 m3)) (mode_xn 5 hf))
  refine ⟨_, add_mem (mode_const 2 ha) (sn_sin m4), fun p hp => ?_⟩
  have h3 := Real.exp_pos (-p.1)
  have h4 := hh_pos hp
  change 2 * mixed (up (pre f)) p + _ = _
  rw [h1, potential_x _ _ hp, show c ^ 4 = (c ^ 2) ^ 2 by ring, hq]
  simp only [up, pre, Pi.add_apply, Pi.sub_apply, map_ofNat, map_div₀, map_mul, map_pow, map_intCast]
  generalize Real.exp (-p.1) = x at *
  field_simp
  ring

end HalfStrip.Trial
