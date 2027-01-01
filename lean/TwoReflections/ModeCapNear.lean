/-
"Two Reflections at Fixed Common Spin", for the quasi-mode: two derivatives of the solution at the high end near the cap, bounded uniformly in `p`.
-/
import TwoReflections.RightEnd

namespace TwoReflections.ModeCap

open Complex MeasureTheory Set Filter Topology Polynomial TwoReflections.Right TwoReflections.Right.Sph TwoReflections.Right.Alg

/-- `n` derivatives in `t`, all `Nice d`. -/
def Sm (d : ℝ) : ℕ → (ℝ → ℝ → ℝ → ℂ) → Prop
  | 0, f => Nice d f
  | n + 1, f => Nice d f ∧ ∃ f', (∀ t τ θ, HasDerivAt (fun t => f t τ θ) (f' t τ θ) t) ∧ Sm d n f'

variable {d e : ℝ}

lemma Sm.nice {n : ℕ} {f : ℝ → ℝ → ℝ → ℂ} (h : Sm d n f) : Nice d f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

lemma Sm.pred : ∀ {n : ℕ} {f : ℝ → ℝ → ℝ → ℂ}, Sm d (n + 1) f → Sm d n f
  | 0, _, h => h.1
  | _ + 1, _, ⟨h1, f', h2, h3⟩ => ⟨h1, f', h2, h3.pred⟩

lemma Sm.add : ∀ {n : ℕ} {f g : ℝ → ℝ → ℝ → ℂ}, Sm d n f → Sm d n g → Sm d n fun t τ θ => f t τ θ + g t τ θ
  | 0, _, _, h, h' => Nice.add h h'
  | _ + 1, _, _, ⟨h1, f', h2, h3⟩, ⟨k1, g', k2, k3⟩ => ⟨h1.add k1, _, fun t τ θ => (h2 t τ θ).fun_add (k2 t τ θ), h3.add k3⟩

lemma Sm.mul : ∀ {n : ℕ} {f g : ℝ → ℝ → ℝ → ℂ}, Sm d n f → Sm e n g → Sm (d + e) n fun t τ θ => f t τ θ * g t τ θ
  | 0, _, _, h, h' => Nice.mul h h'
  | n + 1, f, g, h, h' => by
    obtain ⟨h1, f', h2, h3⟩ := id h
    obtain ⟨k1, g', k2, k3⟩ := id h'
    exact ⟨h1.mul k1, _, fun t τ θ => (h2 t τ θ).fun_mul (k2 t τ θ), (h3.mul h'.pred).add (h.pred.mul k3)⟩

lemma sm_const (c : ℂ) : ∀ n, Sm 0 n fun _ _ _ => c
  | 0 => nice_const c
  | n + 1 => ⟨nice_const c, fun _ _ _ => 0, fun t _ _ => hasDerivAt_const t c, sm_const 0 n⟩

lemma sm_zero (d : ℝ) : ∀ n, Sm d n fun _ _ _ => 0
  | 0 => nice_zero d
  | n + 1 => ⟨nice_zero d, fun _ _ _ => 0, fun t _ _ => hasDerivAt_const t 0, sm_zero d n⟩

lemma Sm.const_mul {n : ℕ} {f : ℝ → ℝ → ℝ → ℂ} (h : Sm d n f) (c : ℂ) : Sm d n fun t τ θ => c * f t τ θ := by simpa using (sm_const c n).mul h

lemma Sm.sum {ι : Type*} {s : Finset ι} {n : ℕ} {f : ι → ℝ → ℝ → ℝ → ℂ} (h : ∀ i ∈ s, Sm d n (f i)) : Sm d n fun t τ θ => ∑ i ∈ s, f i t τ θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sm_zero d n
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma sm_va {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) : ∀ n, ∀ c : ℂ, Sm (1 / 2) n fun t τ θ => c * va sg t τ θ
  | 0, c => (nice_va sg hsg).const_mul c
  | n + 1, c => ⟨(nice_va sg hsg).const_mul c, fun t τ θ => (c / 2) * va sg t τ θ, fun t τ θ => ((va_t sg t τ θ).const_mul c).congr_deriv (by ring), sm_va hsg n _⟩

lemma sm_vb {sg : ℝ} (hsg : sg = 1 ∨ sg = -1) : ∀ n, ∀ c : ℂ, Sm (1 / 2) n fun t τ θ => c * vb sg t τ θ
  | 0, c => (nice_vb sg hsg).const_mul c
  | n + 1, c => ⟨(nice_vb sg hsg).const_mul c, fun t τ θ => (-c / 2) * vb sg t τ θ, fun t τ θ => ((vb_t sg t τ θ).const_mul c).congr_deriv (by ring), sm_vb hsg n _⟩

/-- All coefficients. -/
def SmP (d : ℝ) (n : ℕ) (f : ℝ → ℝ → ℝ → ℂ[X]) : Prop := ∀ m, Sm d n fun t τ θ => (f t τ θ).coeff m

lemma SmP.mul {n : ℕ} {f g : ℝ → ℝ → ℝ → ℂ[X]} (hf : SmP d n f) (hg : SmP e n g) : SmP (d + e) n fun t τ θ => f t τ θ * g t τ θ := fun m => by
  simp only [coeff_mul]
  exact Sm.sum fun i _ => (hf i.1).mul (hg i.2)

lemma SmP.pow {n : ℕ} {f : ℝ → ℝ → ℝ → ℂ[X]} (hf : SmP d n f) (m : ℕ) : SmP (m * d) n fun t τ θ => f t τ θ ^ m := by
  induction m with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact fun m => sm_const _ n
  | succ m ih =>
    simp only [pow_succ]
    rw [show ((m + 1 : ℕ) : ℝ) * d = m * d + d by push_cast; ring]
    exact ih.mul hf

lemma smP_kerS (al be n : ℕ) : SmP ((al + be) / 2) n (kerS al be) := by
  have hA : SmP (1 / 2) n fun t τ θ => fA (va 1 t τ θ) (vb 1 t τ θ) := fun m => by
    refine (congrArg (Sm (1 / 2) n) (funext fun t => funext fun τ => funext fun θ => ?_)).mpr
      ((sm_va (.inl rfl) n ((X + 1 : ℂ[X]).coeff m)).add (sm_vb (.inl rfl) n ((X - 1 : ℂ[X]).coeff m)))
    simp only [fA, Polynomial.coeff_add, coeff_C_mul]; ring
  have hB : SmP (1 / 2) n fun t τ θ => fB (va (-1) t τ θ) (vb (-1) t τ θ) := fun m => by
    refine (congrArg (Sm (1 / 2) n) (funext fun t => funext fun τ => funext fun θ => ?_)).mpr
      ((sm_vb (.inr rfl) n ((X + 1 : ℂ[X]).coeff m)).add (sm_va (.inr rfl) n (-(X - 1 : ℂ[X]).coeff m)))
    simp only [fB, Polynomial.coeff_sub, coeff_C_mul]; ring
  have := (hA.pow al).mul (hB.pow be)
  rw [show (al : ℝ) * (1 / 2) + be * (1 / 2) = (al + be) / 2 by ring] at this
  exact this

/-! ### The logarithmic derivative of `size` -/

noncomputable def szT (t τ θ : ℝ) : ℝ := 2 * (Real.sinh t * Real.cosh τ + Real.cosh t * Real.cos θ)

lemma size_der (t τ θ : ℝ) : HasDerivAt (fun t => size t τ θ) (szT t τ θ) t :=
  (((Real.hasDerivAt_cosh t).mul_const _).add ((Real.hasDerivAt_sinh t).mul_const _)).const_mul 2

lemma szT_der (t τ θ : ℝ) : HasDerivAt (fun t => szT t τ θ) (size t τ θ) t :=
  (((Real.hasDerivAt_sinh t).mul_const _).add ((Real.hasDerivAt_cosh t).mul_const _)).const_mul 2

noncomputable def rho (t τ θ : ℝ) : ℂ := ((szT t τ θ / size t τ θ : ℝ) : ℂ)

lemma norm_rho_le (t τ θ : ℝ) : ‖rho t τ θ‖ ≤ 1 := by
  rw [rho, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (size_pos t τ θ), div_le_one (size_pos t τ θ)]
  have h1 := Real.one_le_cosh τ
  have h2 := Real.cos_le_one θ
  have h3 := Real.neg_one_le_cos θ
  have h4 := mul_nonneg (Real.exp_pos t).le (show 0 ≤ Real.cosh τ + Real.cos θ by linarith)
  have h5 := mul_nonneg (Real.exp_pos (-t)).le (show 0 ≤ Real.cosh τ - Real.cos θ by linarith)
  rw [← Real.cosh_add_sinh] at h4
  rw [← Real.cosh_sub_sinh] at h5
  unfold szT size
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma nice_rho : Nice 0 rho := by
  refine ⟨?_, fun M => ⟨1, zero_le_one, fun t τ θ _ => by rw [Real.rpow_zero, mul_one]; exact norm_rho_le t τ θ⟩⟩
  refine continuous_ofReal.comp (Continuous.div ?_ continuous_size fun x => (size_pos _ _ _).ne')
  unfold szT; fun_prop

lemma rho_der (t τ θ : ℝ) : HasDerivAt (fun t => rho t τ θ) (1 - rho t τ θ ^ 2) t := by
  have h := size_pos t τ θ
  refine (((szT_der t τ θ).fun_div (size_der t τ θ) h.ne').ofReal_comp).congr_deriv ?_
  unfold rho
  norm_cast
  field_simp

/-- The derivative of the weighted function. -/
lemma wt_der {k : ℝ} {z : ℂ} {f f' : ℝ → ℝ → ℝ → ℂ} (h : ∀ t τ θ, HasDerivAt (fun t => f t τ θ) (f' t τ θ) t) (t τ θ : ℝ) :
    HasDerivAt (fun t => wt k z f t τ θ) (wt k z (fun t τ θ => f' t τ θ - z * (rho t τ θ * f t τ θ)) t τ θ) t := by
  have h0 := size_pos t τ θ
  have hN : (size t τ θ : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  refine (((h t τ θ).mul (cpow_der (size_der t τ θ).ofReal_comp h0 z)).const_mul (cexp (-(I * k * θ)))).congr_deriv ?_
  have e : (size t τ θ : ℂ) ^ (-(z + 1)) = (size t τ θ : ℂ) ^ (-z) * (size t τ θ : ℂ)⁻¹ := by rw [neg_add, cpow_add _ _ hN, cpow_neg_one]
  simp only [wt, rho]
  rw [e]; push_cast
  ring

/-- The bound of the integral of a weighted function. -/
lemma sph_wt_le {k C : ℝ} {z : ℂ} {f : ℝ → ℝ → ℝ → ℂ} (hC : 0 ≤ C) (hz : z.re = d + 1) {t : ℝ} (ht : |t| ≤ 1) (h : ∀ τ θ, ‖f t τ θ‖ ≤ C * size t τ θ ^ d) :
    ‖sph (wt k z f) t‖ ≤ C * Real.exp 1 * ∫ x : ℝ × ℝ, (1 + x.1 ^ 2)⁻¹ ∂mu := by
  refine norm_sph_le fun τ θ => ?_
  have hs := size_pos t τ θ
  rw [wt, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs, neg_re, hz, show -(I * k * θ) = ((-(k * θ) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
  calc _ ≤ C * size t τ θ ^ d * size t τ θ ^ (-(d + 1)) := by gcongr; exact h τ θ
    _ = C * (size t τ θ)⁻¹ := by rw [mul_assoc, ← Real.rpow_add hs, ← Real.rpow_neg_one]; ring_nf
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (size_inv_le ht τ θ) hC

/-- **Two derivatives near the cap.** -/
theorem sph_two {k Z : ℝ} (hZ : 0 ≤ Z) {f : ℝ → ℝ → ℝ → ℂ} (hf : Sm d 2 f) : ∃ K, 0 ≤ K ∧ ∀ z : ℂ, z.re = d + 1 → ‖z‖ ≤ Z → ∃ g g' : ℝ → ℂ,
    (∀ t, HasDerivAt (sph (wt k z f)) (g t) t) ∧ (∀ t, HasDerivAt g (g' t) t) ∧ ∀ t, |t| ≤ 1 → ‖sph (wt k z f) t‖ ≤ K ∧ ‖g t‖ ≤ K ∧ ‖g' t‖ ≤ K := by
  obtain ⟨n0, f1, d1, n1, f2, d2, n2⟩ := hf
  obtain ⟨K0, h0, b0⟩ := n0.2 1
  obtain ⟨K1, h1, b1⟩ := n1.2 1
  obtain ⟨K2, h2, b2⟩ := n2.2 1
  have hI : 0 ≤ ∫ x : ℝ × ℝ, (1 + x.1 ^ 2)⁻¹ ∂mu := integral_nonneg fun x => by positivity
  set C := K0 + (K1 + Z * K0) + (K2 + Z * (2 * K0 + K1) + Z * (K1 + Z * K0)) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C * Real.exp 1 * ∫ x : ℝ × ℝ, (1 + x.1 ^ 2)⁻¹ ∂mu, by positivity, fun z hz hzZ => ?_⟩
  let F1 : ℝ → ℝ → ℝ → ℂ := fun t τ θ => f1 t τ θ - z * (rho t τ θ * f t τ θ)
  let F1' : ℝ → ℝ → ℝ → ℂ := fun t τ θ => f2 t τ θ - z * ((1 - rho t τ θ ^ 2) * f t τ θ + rho t τ θ * f1 t τ θ)
  let F2 : ℝ → ℝ → ℝ → ℂ := fun t τ θ => F1' t τ θ - z * (rho t τ θ * F1 t τ θ)
  have rn : ∀ {u : ℝ → ℝ → ℝ → ℂ}, Nice d u → Nice d fun t τ θ => rho t τ θ * u t τ θ := fun h => by simpa using nice_rho.mul h
  have m1 : Nice d F1 := n1.sub ((rn n0).const_mul z)
  have m1' : Nice d F1' := by
    have h := n2.sub (((n0.sub (rn (rn n0))).add (rn n1)).const_mul z)
    refine (congrArg (Nice d) (funext fun t => funext fun τ => funext fun θ => ?_)).mpr h
    simp only [F1']; ring
  have m2 : Nice d F2 := m1'.sub ((rn m1).const_mul z)
  have w : ∀ {u : ℝ → ℝ → ℝ → ℂ}, Nice d u → Nice (-1) (wt k z u) := fun h => by
    have := h.wt k z; rwa [hz, show d - (d + 1) = -1 by ring] at this
  have D1 : ∀ t τ θ, HasDerivAt (fun t => F1 t τ θ) (F1' t τ θ) t := fun t τ θ =>
    ((d2 t τ θ).fun_sub (((rho_der t τ θ).fun_mul (d1 t τ θ)).const_mul z))
  refine ⟨sph (wt k z F1), sph (wt k z F2), hasDerivAt_sph (w n0) (w m1) (wt_der d1), hasDerivAt_sph (w m1) (w m2) (wt_der D1), fun t ht => ?_⟩
  have c0 := fun τ θ => b0 t τ θ ht
  have c1 := fun τ θ => b1 t τ θ ht
  have c2 := fun τ θ => b2 t τ θ ht
  have e0 : ∀ τ θ, 0 ≤ size t τ θ ^ d := fun τ θ => Real.rpow_nonneg (size_pos t τ θ).le _
  have zr : ∀ τ θ (v : ℂ) (B : ℝ), ‖v‖ ≤ B → ‖z * (rho t τ θ * v)‖ ≤ Z * B := fun τ θ v B hv => by
    rw [norm_mul, norm_mul]
    exact mul_le_mul hzZ ((mul_le_of_le_one_left (norm_nonneg _) (norm_rho_le t τ θ)).trans hv) (by positivity) hZ
  have p1 : ∀ τ θ, ‖F1 t τ θ‖ ≤ (K1 + Z * K0) * size t τ θ ^ d := fun τ θ => by
    refine (norm_sub_le _ _).trans ?_
    linarith [c1 τ θ, zr τ θ _ _ (c0 τ θ)]
  have p2 : ∀ τ θ, ‖F2 t τ θ‖ ≤ (K2 + Z * (2 * K0 + K1) + Z * (K1 + Z * K0)) * size t τ θ ^ d := fun τ θ => by
    have q1 := zr τ θ _ _ (p1 τ θ)
    have q2 := zr τ θ _ _ (c1 τ θ)
    have q3 : ‖rho t τ θ * f t τ θ‖ ≤ K0 * size t τ θ ^ d := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_rho_le t τ θ)).trans (c0 τ θ)
    have q4 := zr τ θ _ _ q3
    have q5 : ‖z * f t τ θ‖ ≤ Z * (K0 * size t τ θ ^ d) := by rw [norm_mul]; exact mul_le_mul hzZ (c0 τ θ) (norm_nonneg _) hZ
    have e : F2 t τ θ = f2 t τ θ - z * f t τ θ + z * (rho t τ θ * (rho t τ θ * f t τ θ)) - z * (rho t τ θ * f1 t τ θ) - z * (rho t τ θ * F1 t τ θ) := by simp only [F2, F1']; ring
    rw [e]
    have n1 := norm_sub_le (f2 t τ θ - z * f t τ θ + z * (rho t τ θ * (rho t τ θ * f t τ θ)) - z * (rho t τ θ * f1 t τ θ)) (z * (rho t τ θ * F1 t τ θ))
    have n2 := norm_sub_le (f2 t τ θ - z * f t τ θ + z * (rho t τ θ * (rho t τ θ * f t τ θ))) (z * (rho t τ θ * f1 t τ θ))
    have n3 := norm_add_le (f2 t τ θ - z * f t τ θ) (z * (rho t τ θ * (rho t τ θ * f t τ θ)))
    have n4 := norm_sub_le (f2 t τ θ) (z * f t τ θ)
    linarith [c2 τ θ]
  have r1 : 0 ≤ K1 + Z * K0 := by positivity
  have r2 : 0 ≤ K2 + Z * (2 * K0 + K1) + Z * (K1 + Z * K0) := by positivity
  exact ⟨sph_wt_le hC0 hz ht fun τ θ => (c0 τ θ).trans (mul_le_mul_of_nonneg_right (by linarith) (e0 τ θ)),
    sph_wt_le hC0 hz ht fun τ θ => (p1 τ θ).trans (mul_le_mul_of_nonneg_right (by linarith) (e0 τ θ)),
    sph_wt_le hC0 hz ht fun τ θ => (p2 τ θ).trans (mul_le_mul_of_nonneg_right (by linarith) (e0 τ θ))⟩

end TwoReflections.ModeCap
