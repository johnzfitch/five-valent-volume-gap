/-
Tools for `connection`: the statement from the two unperturbed families of solutions.
-/
import PhaseRule.ConnectionClose

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- The unperturbed family on the left: the multiplier `e^{-πiz}`, the mean one, the singular coefficient `c T(z)`. -/
def LeftModel (m : ℕ) (n lam : ℝ) (F : ℂ → ℂ → ℂ) (b : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, z.im ≠ 0 → Sol (qL m n lam 0 (z ^ 2 / 4)) (F z) ∧ HasMultiplier (mu (-z)) (F z) ∧ (∀ s : ℝ, 0 < s → mean (-z) (F z) s = 1) ∧
    SingularAt m (F z) (b z)) ∧
  ∀ Z : ℝ, ∃ (s D : ℝ) (N : ℕ), 0 < s ∧ 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ Z → z.im ≠ 0 → |z.im| ≤ 1 → dat (F z) s ≤ D * |z.im|⁻¹ ^ N

/-- The unperturbed family on the right: the multiplier `e^{πiz}`, the mean one, the growing coefficient `b z`. -/
def RightModel (m : ℕ) (n lam : ℝ) (F : ℂ → ℂ → ℂ) (b : ℂ → ℂ) : Prop :=
  (∀ z : ℂ, z.im ≠ 0 → Sol (qR m n lam 0 (z ^ 2 / 4)) (F z) ∧ HasMultiplier (mu z) (F z) ∧ (∀ s : ℝ, 0 < s → mean z (F z) s = 1) ∧
    GrowsLike lam 1 (F z) (b z)) ∧
  ∀ s Z : ℝ, 0 < s → ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ Z → z.im ≠ 0 → |z.im| ≤ 1 → dat (F z) s ≤ D * |z.im|⁻¹ ^ N

/-- `b` has no zero outside the real axis, and `1 / b` grows at most like a power near `±r`. -/
def Tame (b : ℂ → ℂ) (r : ℝ) : Prop := (∀ z : ℂ, z.im ≠ 0 → b z ≠ 0) ∧
  ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ᶠ p in 𝓝[>] (0 : ℝ), ‖(b (kp r p))⁻¹‖ ≤ D * p⁻¹ ^ N ∧ ‖(b (-kp r p))⁻¹‖ ≤ D * p⁻¹ ^ N

theorem Sol.zero (q : ℂ → ℂ) : Sol q fun _ => 0 := ⟨differentiableOn_const _, fun w _ => by simp⟩

/-- Data that are not zero at one point are not zero at any point. -/
theorem data_ne {q f : ℂ → ℂ} (hq : DifferentiableOn ℂ q RH) (hf : Sol q f) {w w' : ℂ} (hw : w ∈ RH) (hw' : w' ∈ RH) (h : (f w, deriv f w) ≠ 0) :
    (f w', deriv f w') ≠ 0 := by
  intro h1
  rw [Prod.mk_eq_zero] at h1
  have hE := Sol.unique hq hf (Sol.zero q) hw' h1.1 (by rw [h1.2]; simp)
  exact h (by rw [hE hw, deriv_eqOn hE hw]; simp)

theorem ne_of_mean {q f : ℂ → ℂ} (hq : DifferentiableOn ℂ q RH) (hf : Sol q f) {z : ℂ} {s : ℝ} (hs : 0 < s) (h : mean z f s ≠ 0) :
    (f s, deriv f s) ≠ 0 := by
  intro h1
  rw [Prod.mk_eq_zero] at h1
  have hE := Sol.unique hq hf (Sol.zero q) (real_mem hs) h1.1 (by rw [h1.2]; simp)
  refine h ?_
  have : (fun t : ℝ => exp (-(z / 2) * pt s t) * f (pt s t)) = fun _ => 0 := by
    funext t
    rw [hE (pt_mem hs t), mul_zero]
  unfold mean
  rw [this]; simp

theorem mean_shift (z : ℂ) (f : ℂ → ℂ) (s L : ℝ) : mean z (fun w => f (w + L)) s = exp (z * L / 2) * mean z f (s + L) := by
  have h : (fun t : ℝ => exp (-(z / 2) * pt s t) * f (pt s t + L)) = fun t : ℝ => exp (z * L / 2) * (exp (-(z / 2) * pt (s + L) t) * f (pt (s + L) t)) := by
    funext t
    have e : pt s t + L = pt (s + L) t := by unfold pt; push_cast; ring
    rw [e, ← mul_assoc, ← exp_add]
    congr 2
    rw [← e]; ring
  simp only [mean]
  rw [h, intervalIntegral.integral_const_mul]
  ring

theorem grows_shift {lam L : ℝ} {f : ℂ → ℂ} {B : ℂ} (h : GrowsLike lam 1 (fun w => f (w + L)) B) : GrowsLike lam (Real.exp (-L)) f B := by
  have h1 : Tendsto (fun x : ℝ => x - L) atTop atTop := tendsto_atTop_add_const_right _ (-L) tendsto_id
  refine (Tendsto.comp h h1).congr fun x => ?_
  have e : Real.exp (x - L) = Real.exp (-L) * Real.exp x := by rw [← Real.exp_add]; congr 1; ring
  simp only [Function.comp, e, one_mul]
  rw [ofReal_sub, sub_add_cancel]

theorem Sol.congr_coeff {q q' f : ℂ → ℂ} (hf : Sol q f) (h : ∀ w ∈ RH, q w = q' w) : Sol q' f := ⟨hf.1, fun w hw => by rw [hf.2 w hw, h w hw]⟩

/-- The solution in the coordinate of the right side. -/
theorem to_right {m n lam ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {E : ℂ} {f : ℂ → ℂ} (hf : Sol (qL m n lam ρ E) f) :
    Sol (qR m n lam ρ E) fun w => f (w + Real.log (1 / ρ)) := by
  have hL : 0 ≤ Real.log (1 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  exact (hf.translate (a := (Real.log (1 / ρ) : ℂ)) (by rwa [ofReal_re])).congr_coeff fun w hw => qR_eq m n lam h0 h1 E hw

theorem mult_shift {μ : ℂ} {f : ℂ → ℂ} (h : HasMultiplier μ f) {L : ℝ} (hL : 0 ≤ L) : HasMultiplier μ fun w => f (w + L) := fun w hw => by
  have := h (w + L) (by rw [add_re, ofReal_re]; linarith)
  simp only
  rw [← this]; congr 1; ring

/-- The trace at `ρ = 0`. -/
theorem TR_model {m : ℕ} {n lam : ℝ} {F : ℂ → ℂ → ℂ} {b : ℂ → ℂ} (h : LeftModel m n lam F b) {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0) :
    TR m n lam hs 0 (z ^ 2 / 4) = mu z + mu (-z) := by
  obtain ⟨h1, h2, h3, -⟩ := h.1 z hz
  obtain ⟨k1, k2, k3, -⟩ := h.1 (-z) (by simpa using hz)
  rw [neg_sq] at k1
  rw [neg_neg] at k2
  have hq := qL_diff m n lam 0 (z ^ 2 / 4)
  exact TR_eq hs k1 h1 k2 h2 (mu_ne hz) (ne_of_mean hq k1 hs (by rw [k3 s hs]; exact one_ne_zero)) (ne_of_mean hq h1 hs (by rw [h3 s hs]; exact one_ne_zero))

/-- The two solutions and their coefficients for one parameter `p`. -/
structure Pair (m : ℕ) (n lam ρ : ℝ) (E κ : ℂ) (f g : ℂ → ℂ) (βf βg γf γg : ℂ) : Prop where
  f_sol : Sol (qL m n lam ρ E) f
  g_sol : Sol (qL m n lam ρ E) g
  f_mult : HasMultiplier (mu κ) f
  g_mult : HasMultiplier (mu (-κ)) g
  f_ne : ∀ w ∈ RH, (f w, deriv f w) ≠ 0
  g_ne : ∀ w ∈ RH, (g w, deriv g w) ≠ 0
  f_sing : SingularAt m f βf
  g_sing : SingularAt m g βg
  f_grow : GrowsLike lam 1 (fun w => f (w + Real.log (1 / ρ))) γf
  g_grow : GrowsLike lam 1 (fun w => g (w + Real.log (1 / ρ))) γg

theorem exists_pair {m : ℕ} {n lam ρ : ℝ} {E κ : ℂ} (hκ : κ.im ≠ 0) (h0 : 0 < ρ) (h1 : ρ ≤ 1) {s : ℝ} (hs : 0 < s) (h : TR m n lam hs ρ E = mu κ + mu (-κ)) :
    ∃ f g βf βg γf γg, Pair m n lam ρ E κ f g βf βg γf γg := by
  have hq := qL_diff m n lam ρ E
  obtain ⟨f, f1, f2, f3⟩ := exists_multiplier hs (mu_ne_zero κ) (by rw [h, mu_neg])
  obtain ⟨g, g1, g2, g3⟩ := exists_multiplier (E := E) (ρ := ρ) (m := m) (n := n) (lam := lam) hs (mu_ne_zero (-κ)) (by rw [h, ← mu_neg, neg_neg, add_comm])
  have hsing : ∀ f, Sol (qL m n lam ρ E) f → ∃ β, SingularAt m f β := fun f hf => by
    obtain ⟨M, hM, hr⟩ := qL_rest m n lam ‖E‖
    obtain ⟨x, C, -, -, -, hst⟩ := left_stable m hM
    have hr' := (hr ρ E h0.le h1 le_rfl).1
    obtain ⟨β, -, hb, -⟩ := hst _ _ f f 0 le_rfl hr' hr' (by simp) hf hf
    exact ⟨β, hb⟩
  have hgrow : ∀ f, Sol (qL m n lam ρ E) f → ∃ γ, GrowsLike lam 1 (fun w => f (w + Real.log (1 / ρ))) γ := fun f hf => by
    obtain ⟨M, hM, hr⟩ := qR_bounds m n lam ‖E‖
    obtain ⟨x, C, -, -, hst⟩ := right_stable lam hM
    have hr' := (hr ρ E h0.le h1 le_rfl).1
    have hf' := to_right h0 h1 hf
    obtain ⟨β, -, hb, -⟩ := hst _ _ _ _ 0 le_rfl hr' hr' (by simp) hf' hf'
    exact ⟨β, hb⟩
  obtain ⟨βf, h2⟩ := hsing f f1
  obtain ⟨βg, h3⟩ := hsing g g1
  obtain ⟨γf, h4⟩ := hgrow f f1
  obtain ⟨γg, h5⟩ := hgrow g g1
  exact ⟨f, g, βf, βg, γf, γg, f1, g1, f2, g2, fun w hw => data_ne hq f1 (real_mem hs) hw f3, fun w hw => data_ne hq g1 (real_mem hs) hw g3, h2, h3, h4, h5⟩

/-- The mean of the translated solution on the right line in terms of the mean on the left line. -/
theorem mean_right {κ : ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (h : HasMultiplier (mu κ) f) {L s s' : ℝ} (hL : 0 ≤ L) (hs : 0 < s) (hs' : 0 < s') :
    mean κ (fun w => f (w + L)) s' = exp (κ * L / 2) * mean κ f s := by
  rw [mean_shift, mean_indep hf h (show 0 < s' + L by linarith) hs]

end PhaseRule.Connection
