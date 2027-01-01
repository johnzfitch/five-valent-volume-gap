/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4, the upper bound: the trial function, its image, and the bound of the
image outside the main term.
-/
import FreeEnd.UpperEnds
import FreeEnd.UpperScalar

namespace FreeEnd.Upper

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology

/-! ### A square integrable weight -/

theorem memLp_weight : MemLp (fun p : ℝ × ℝ => 1 / (1 + p.1)) 2 (volume.restrict strip) := by
  have hm : Measurable fun p : ℝ × ℝ => 1 / (1 + p.1) := by fun_prop
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have h1 : IntegrableOn (fun s : ℝ => (1 / (1 + s)) ^ 2) (Ioi 0) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.integrableOn (s := Ioi 0))
      (by have : Measurable fun s : ℝ => (1 / (1 + s)) ^ 2 := by fun_prop
          exact this.aestronglyMeasurable) ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => ?_)
    have hs' : 0 < s := hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div, inv_pow]
    gcongr
    nlinarith
  have h2 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 Real.pi) := integrableOn_const (by simp)
  have h3 := Integrable.mul_prod h1 h2
  rw [strip, Measure.volume_eq_prod, ← Measure.prod_restrict]
  simpa using h3

theorem memLp_of_weight {f : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict strip)) {B : ℝ}
    (h : ∀ p ∈ strip, |f p| ≤ B * (1 / (1 + p.1))) : MemLp f 2 (volume.restrict strip) :=
  memLp_weight.of_le_mul hf (c := B) ((ae_restrict_mem measurableSet_strip).mono fun p hp => by
    have : 0 < p.1 := hp.1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (1 + p.1))]
    exact h p hp)

theorem weight_le {s S B x : ℝ} (hs : 0 ≤ s) (hS : s ≤ S) (hB : 0 ≤ B) (h : x ≤ B) : x ≤ B * (1 + S) * (1 / (1 + s)) := by
  refine h.trans ?_
  rw [mul_one_div, le_div_iff₀ (by linarith)]
  gcongr

/-! ### The trial function -/

/-- The data of a trial function: `P` solves the left end with the limit `u sin rt`, and `A` the right end with the start `v sin rt`. -/
structure Ends (m dn : ℕ) (lam : ℤ) (r u v : ℝ) (P A : ℝ × ℝ → ℝ) (C : ℝ) : Prop where
  left : IsLeft m (dn / 2) (Even dn) P
  smooth : ContDiffOn ℝ 2 P (Ioi 0 ×ˢ Icc 0 Real.pi)
  nonneg : 0 ≤ C
  bound : ∀ p ∈ strip, |P p| ≤ C
  near : ∀ s, 1 ≤ s → ∀ t ∈ Ioo 0 Real.pi, |dt P (s, t) - u * (r * Real.cos (r * t))| ≤ C * Real.exp (-s)
  right : IsRight lam A
  zero : ∀ U, 0 ≤ U → A (U, 0) = 0
  wall : Even lam → ∀ U, 0 ≤ U → A (U, Real.pi) = 0
  decay : ∀ U, 0 ≤ U → ∀ t ∈ Icc 0 Real.pi, |A (U, t)| ≤ C / √(1 + U)
  start : ∀ U ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo 0 Real.pi, |dt A (U, t) - v * (r * Real.cos (r * t))| ≤ C * U
  pot : ∀ p : ℝ × ℝ, 1 ≤ p.1 → |potential m (dn / 2) 0 0 p| ≤ C * Real.exp (-p.1)
  cut : ∀ a x : ℝ, |deriv (cutoff a) x| ≤ C

/-- The amplitude of `sin rt` without the parts that belong to the two ends. -/
noncomputable def rest (l : Prop) (k b T s : ℝ) : ℝ := amp l k b T s - md l k 0 * cutoff (b - 1) s - md l k 1 * (1 - cutoff T s)

/-- The trial function. -/
noncomputable def trial (l : Prop) (k r b T c : ℝ) (P A : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  rest l k b T p.1 * Real.sin (r * p.2) + (cutoff (b - 1) p.1 * P p + (1 - cutoff T p.1) * A (c ^ 2 * Real.cosh p.1, p.2))

/-- The image of the trial function without the main term `2 r a'(s) cos rt`. -/
noncomputable def err (m n lam : ℝ) (l : Prop) (k r b T c : ℝ) (P A : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (deriv (cutoff (b - 1)) p.1 * (dt P p - md l k 0 * (r * Real.cos (r * p.2)))) +
  -2 * (deriv (cutoff T) p.1 * (dt A (c ^ 2 * Real.cosh p.1, p.2) - md l k 1 * (r * Real.cos (r * p.2)))) +
  potential m n lam c p * (rest l k b T p.1 * Real.sin (r * p.2)) +
  cutoff (b - 1) p.1 * ((potential m n lam c p - potential m n 0 0 p) * P p) +
  (1 - cutoff T p.1) * (potential m n 0 0 p * A (c ^ 2 * Real.cosh p.1, p.2))

/-- The image of the trial function. -/
noncomputable def image (m n lam : ℝ) (l : Prop) (k r b T c : ℝ) (P A : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (amp' l k b T p.1 * (r * Real.cos (r * p.2))) + err m n lam l k r b T c P A p

variable {m dn : ℕ} {lam : ℤ} {l : Prop} {k r b T c C : ℝ} {P A : ℝ × ℝ → ℝ}

theorem abs_rest_le (l : Prop) (k b T s : ℝ) : |rest l k b T s| ≤ 3 := by
  unfold rest
  have h1 := abs_md_le l k ((max b (min s T) - b) / (T - b))
  have h2 : |md l k 0 * cutoff (b - 1) s| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_md_le _ _ _)).trans (abs_cutoff_le _ _)
  have h3 : |md l k 1 * (1 - cutoff T s)| ≤ 1 := by
    rw [abs_mul]; refine (mul_le_of_le_one_left (abs_nonneg _) (abs_md_le _ _ _)).trans (abs_le.2 ?_)
    have a1 := Real.smoothTransition.nonneg (T + 1 - s)
    have a2 := Real.smoothTransition.le_one (T + 1 - s)
    unfold cutoff; constructor <;> linarith
  exact (abs_sub _ _).trans (by linarith [abs_sub (amp l k b T s) (md l k 0 * cutoff (b - 1) s), show |amp l k b T s| ≤ 1 from h1])

theorem abs_one_sub_cutoff (T s : ℝ) : |1 - cutoff T s| ≤ 1 := by
  have a1 := Real.smoothTransition.nonneg (T + 1 - s)
  have a2 := Real.smoothTransition.le_one (T + 1 - s)
  unfold cutoff; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem rest_left (hb : b < T) {s : ℝ} (hs : s ≤ b - 1) : rest l k b T s = 0 := by
  unfold rest; rw [amp_left hb.le (by linarith), cutoff_one hs, cutoff_one (by linarith)]; ring

theorem rest_right (hb : b < T) {s : ℝ} (hs : T + 1 ≤ s) : rest l k b T s = 0 := by
  unfold rest; rw [amp_right hb (by linarith), cutoff_zero (by linarith), cutoff_zero hs]; ring

theorem continuous_rest : Continuous (rest l k b T) := by
  have h1 : Continuous (cutoff (b - 1)) := (contDiff_cutoff (b - 1) (n := 0)).continuous
  have h2 : Continuous (cutoff T) := (contDiff_cutoff T (n := 0)).continuous
  have h3 : Continuous (amp l k b T) := continuous_amp
  unfold rest; fun_prop

theorem rest_integral (hb : 1 ≤ b) (hbT : b < T) (s : ℝ) (hs : 0 ≤ s) :
    IntegrableOn (fun x => amp' l k b T x - md l k 0 * deriv (cutoff (b - 1)) x + md l k 1 * deriv (cutoff T) x) (Ioc 0 s) ∧
      rest l k b T s = ∫ x in Ioc 0 s, (amp' l k b T x - md l k 0 * deriv (cutoff (b - 1)) x + md l k 1 * deriv (cutoff T) x) := by
  have key : ∀ a, 0 ≤ a → IntegrableOn (deriv (cutoff a)) (Ioc 0 s) ∧ ∫ x in Ioc 0 s, deriv (cutoff a) x = cutoff a s - 1 := fun a ha => by
    have hχ : ContDiff ℝ 1 (cutoff a) := contDiff_cutoff a (n := 1)
    have hd := hχ.continuous_deriv le_rfl
    refine ⟨(hd.intervalIntegrable 0 s).1, ?_⟩
    rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hχ.differentiable one_ne_zero x).hasDerivAt)
      (hd.intervalIntegrable _ _), cutoff_one ha]
  obtain ⟨a1, a2⟩ := amp_integral (l := l) (k := k) (b := b) (T := T) (by linarith) s
  obtain ⟨b1, b2⟩ := key (b - 1) (by linarith)
  obtain ⟨c1, c2⟩ := key T (by linarith)
  have b3 : IntegrableOn (fun x => md l k 0 * deriv (cutoff (b - 1)) x) (Ioc 0 s) := Integrable.const_mul b1 _
  have c3 : IntegrableOn (fun x => md l k 1 * deriv (cutoff T) x) (Ioc 0 s) := Integrable.const_mul c1 _
  refine ⟨(a1.sub b3).add c3, ?_⟩
  have e1 := integral_add (a1.sub b3) c3
  simp only [Pi.sub_apply] at e1
  rw [e1, integral_sub a1 b3, integral_const_mul, integral_const_mul, b2, c2]
  unfold rest; rw [a2]; ring

/-- The trial function is a double primitive. -/
theorem trial_prim (h : Ends m dn lam r (md l k 0) (md l k 1) P A C) (hb : 2 ≤ b) (hbT : b < T) :
    Prim (trial l k r b T c P A) fun p => (image m (dn / 2) lam l k r b T c P A p - potential m (dn / 2) lam c p * trial l k r b T c P A p) / 2 := by
  have h1 := prim_prod (β := fun t => Real.sin (r * t)) (β' := fun t => r * Real.cos (r * t)) (rest_integral (l := l) (k := k) (by linarith : 1 ≤ b) hbT)
    (fun t => by have := ((hasDerivAt_id' t).const_mul r).sin; rwa [mul_one, mul_comm] at this) (by fun_prop) (by simp)
  have hC : ∀ s, 1 ≤ s → ∀ t ∈ Ioo 0 Real.pi, |dt P (s, t)| ≤ C + |r| := fun s hs t ht => by
    have e1 := h.near s hs t ht
    have e2 : |md l k 0 * (r * Real.cos (r * t))| ≤ |r| := by
      rw [abs_mul, abs_mul]
      exact (mul_le_of_le_one_left (by positivity) (abs_md_le _ _ _)).trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    have e3 : C * Real.exp (-s) ≤ C := mul_le_of_le_one_right h.nonneg (Real.exp_le_one_iff.2 (by linarith))
    have e4 := abs_sub_abs_le_abs_sub (dt P (s, t)) (md l k 0 * (r * Real.cos (r * t)))
    linarith
  have h2 := prim_left h.left h.smooth hC (show 1 ≤ b - 1 by linarith)
  have h3 := prim_right h.right h.zero (show 0 ≤ T by linarith) c m (dn / 2)
  refine (h1.add (h2.add h3)).congr (fun p _ => rfl) fun p _ => ?_
  unfold image err trial rest
  ring

end FreeEnd.Upper
