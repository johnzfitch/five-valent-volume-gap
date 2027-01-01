/-
"Two Reflections at Fixed Common Spin", the high end, `J = r`: the conserved flux, `|α| = |β|`, and the relation between the solution and its conjugate (`CAP.md`, Section 3).
-/
import TwoReflections.RightZero

namespace TwoReflections.Right.Ode

open Complex Set Filter Topology ComplexConjugate

variable {S : ℕ} {k p : ℝ} {m m' : ℕ → ℝ → ℂ}

/-- `Re (conj x · y)`. -/
noncomputable def ee (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

theorem ee_comm (x y : ℂ) : ee x y = ee y x := by unfold ee; ring
theorem ee_self (x : ℂ) : ee x x = ‖x‖ ^ 2 := by rw [ee, ← Complex.normSq_eq_norm_sq, normSq_apply]

theorem ee_lin (x a b c : ℂ) (u q v w : ℝ) : ee x ((u + q * I) * a - v * b + w * c) = u * ee x a + q * (x.im * a.re - x.re * a.im) - v * ee x b + w * ee x c := by
  simp [ee]; ring

theorem hasDerivAt_tanh (t : ℝ) (ht : 0 < t) : HasDerivAt Real.tanh (Real.tanh t * ((Real.tanh t)⁻¹ - Real.tanh t)) t := by
  have hs := Real.sinh_pos_iff.2 ht
  have hc := Real.cosh_pos t
  have h2 := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) hc.ne'
  rw [show (fun y => Real.sinh y / Real.cosh y) = Real.tanh from funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm] at h2
  refine h2.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp

noncomputable def flx (S : ℕ) (m : ℕ → ℝ → ℂ) (t : ℝ) : ℝ := Real.tanh t * ∑ j ∈ Finset.range (S + 1), (S.choose j * (2 * j - S) : ℝ) * ‖m j t‖ ^ 2

theorem choose_down (S j : ℕ) : (S.choose j : ℝ) * (S - j) = S.choose (j + 1) * (j + 1) := by
  rcases le_or_gt j S with h | h
  · have := Nat.choose_succ_right_eq S j
    rw [← Nat.cast_sub h]; exact_mod_cast this.symm
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem BaseSol.flux (h : BaseSol S k p m m') {t : ℝ} (ht : 0 < t) : HasDerivAt (flx S m) 0 t := by
  have hT0 : Real.tanh t ≠ 0 := by rw [Real.tanh_eq_sinh_div_cosh]; exact (div_pos (Real.sinh_pos_iff.2 ht) (Real.cosh_pos t)).ne'
  have hd : HasDerivAt (fun t => ∑ j ∈ Finset.range (S + 1), (S.choose j * (2 * j - S) : ℝ) * ‖m j t‖ ^ 2)
      (∑ j ∈ Finset.range (S + 1), (S.choose j * (2 * j - S) : ℝ) * (2 * ee (m j t) (m' j t))) t := HasDerivAt.fun_sum fun j hj => by
    refine ((h.der j (by have := Finset.mem_range.1 hj; omega) t ht).norm_sq.const_mul _).congr_deriv ?_
    rw [Complex.inner, ee, mul_re, conj_re, conj_im]; ring
  refine ((hasDerivAt_tanh t ht).fun_mul hd).congr_deriv ?_
  set T := Real.tanh t
  set D := (T⁻¹ - T) / 2 with hD
  set κ := k * (Real.sinh t)⁻¹
  let A : ℕ → ℝ := fun j => S.choose j * j * ee (m j t) (m (j - 1) t)
  let E : ℕ → ℝ := fun j => S.choose j * (j * (j - 1)) * ee (m j t) (m (j - 2) t)
  have key : ∀ j ∈ Finset.range (S + 1), (S.choose j * (2 * j - S) : ℝ) * (D * ‖m j t‖ ^ 2 + ee (m j t) (m' j t)) =
      D * ((E (j + 2) + E (j + 1)) - (E (j + 1) + E j)) - κ * (A (j + 1) - A j) := fun j hj => by
    have hjS : j ≤ S := by have := Finset.mem_range.1 hj; omega
    have f1 : (j : ℝ) * ee (m j t) (m' j t) = j * ((T - (T + T⁻¹) / 2 * (S - j + 1)) * ee (m j t) (m j t) + p * ((m j t).im * (m j t).re - (m j t).re * (m j t).im) -
        ((j - 1) * D) * ee (m j t) (m (j - 2) t) + κ * ee (m j t) (m (j - 1) t)) := by
      rcases j with _ | j
      · simp
      · rw [← ee_lin, h.first j (S - (j + 1)) (by omega) t ht]
        congr 3 <;> (simp only [T, D, κ, Nat.add_sub_cancel]; push_cast [Nat.cast_sub hjS]; ring)
    have f2 : (S - j : ℝ) * ee (m j t) (m' j t) = (S - j) * ((T - (T + T⁻¹) / 2 * (j + 1)) * ee (m j t) (m j t) + (-p) * ((m j t).im * (m j t).re - (m j t).re * (m j t).im) -
        ((S - j - 1) * D) * ee (m j t) (m (j + 2) t) + κ * ee (m j t) (m (j + 1) t)) := by
      rcases hjS.lt_or_eq with hlt | rfl
      · rw [← ee_lin, h.second j (S - j - 1) (by omega) t ht]
        congr 3 <;> (simp only [T, D, κ]; push_cast [Nat.sub_sub, Nat.cast_sub (show j + 1 ≤ S by omega)]; ring)
      · simp
    have c1 := choose_down S j
    have c2 := choose_down S (j + 1)
    simp only [A, E, Nat.add_sub_cancel]
    rw [← ee_self, ee_comm (m (j + 2) t) (m j t), ee_comm (m (j + 1) t) (m j t)]
    push_cast at c2 ⊢
    linear_combination (S.choose j : ℝ) * f1 - (S.choose j : ℝ) * f2 + (D * (S - j - 1) * ee (m j t) (m (j + 2) t) - κ * ee (m j t) (m (j + 1) t)) * c1 +
      D * (j + 1) * ee (m j t) (m (j + 2) t) * c2
  have s1 := Finset.sum_congr rfl key
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_sub (fun j => E (j + 1) + E j), Finset.sum_range_sub A] at s1
  have z0 : A 0 = 0 := by simp [A]
  have z1 : A (S + 1) = 0 := by simp [A]
  have z2 : E 0 = 0 := by simp [E]
  have z3 : E 1 = 0 := by simp [E]
  have z4 : E (S + 1) = 0 := by simp [E]
  have z5 : E (S + 1 + 1) = 0 := by simp [E, Nat.choose_eq_zero_of_lt]
  simp only [z0, z1, z2, z3, z4, z5, zero_add] at s1
  have s2 : T * (T⁻¹ - T) * ∑ j ∈ Finset.range (S + 1), (S.choose j * (2 * j - S) : ℝ) * ‖m j t‖ ^ 2 +
      T * ∑ j ∈ Finset.range (S + 1), (S.choose j * (2 * j - S) : ℝ) * (2 * ee (m j t) (m' j t)) =
      2 * T * ∑ j ∈ Finset.range (S + 1), (S.choose j * (2 * j - S) : ℝ) * (D * ‖m j t‖ ^ 2 + ee (m j t) (m' j t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hD]; ring
  rw [s2, s1]; ring

/-- The flux vanishes for a solution that is bounded near `0`. -/
theorem BaseSol.flux_zero (h : BaseSol S k p m m') {K : ℝ} (hK : ∀ j ≤ S, ∀ t ∈ Ioc (0 : ℝ) 1, ‖m j t‖ ≤ K) {t : ℝ} (ht : 0 < t) : flx S m t = 0 := by
  have hc : ∀ s > 0, flx S m s = flx S m t := fun s hs =>
    (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun x hx => (h.flux hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hx]
        ext; simp [(h.flux hx).hasFDerivAt.fderiv]) hs ht
  have hT : Tendsto (fun s : ℝ => Real.tanh s * ∑ j ∈ Finset.range (S + 1), |(S.choose j * (2 * j - S) : ℝ)| * K ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : ContinuousAt Real.tanh 0 := by
      rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.continuousAt.div Real.continuous_cosh.continuousAt (Real.cosh_pos 0).ne'
    have h1 := ((this.tendsto.mono_left nhdsWithin_le_nhds : Tendsto Real.tanh (𝓝[>] 0) _)).mul_const (∑ j ∈ Finset.range (S + 1), |(S.choose j * (2 * j - S) : ℝ)| * K ^ 2)
    simpa using h1
  have h2 : ‖flx S m t‖ ≤ 0 := by
    refine ge_of_tendsto hT ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    have hT0 : 0 ≤ Real.tanh s := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact (div_pos (Real.sinh_pos_iff.2 hs.1) (Real.cosh_pos s)).le
    rw [← hc s hs.1, flx, norm_mul, Real.norm_of_nonneg hT0]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)) hT0
    rw [norm_mul, Real.norm_eq_abs, norm_pow, norm_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hK j (by have := Finset.mem_range.1 hj; omega) s hs) 2) (abs_nonneg _)
  exact norm_le_zero_iff.1 h2

theorem BaseSol.amp (h : BaseSol S k p m m') (hS : 1 ≤ S) {K : ℝ} (hK : ∀ j ≤ S, ∀ t ∈ Ioc (0 : ℝ) 1, ‖m j t‖ ≤ K) {α β : ℂ}
    (h0 : Tendsto (fun t => ‖m 0 t‖) atTop (𝓝 ‖α‖)) (h1 : Tendsto (fun t => ‖m S t‖) atTop (𝓝 ‖β‖)) (h2 : ∀ j, 0 < j → j < S → Tendsto (fun t => ‖m j t‖) atTop (𝓝 0)) :
    ‖α‖ = ‖β‖ := by
  have hT : Tendsto Real.tanh atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ Real.tendsto_exp_neg_atTop_nhds_zero)
    filter_upwards [eventually_ge_atTop 1] with t ht using (tanh_est ht).2.1
  let L : ℕ → ℝ := fun j => if j = 0 then ‖α‖ else if j = S then ‖β‖ else 0
  have lim : ∀ j ∈ Finset.range (S + 1), Tendsto (fun t => (S.choose j * (2 * j - S) : ℝ) * ‖m j t‖ ^ 2) atTop (𝓝 ((S.choose j * (2 * j - S) : ℝ) * L j ^ 2)) := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    refine Tendsto.const_mul _ (Tendsto.pow ?_ 2)
    simp only [L]
    split_ifs with a b
    · rw [a]; exact h0
    · rw [b]; exact h1
    · exact h2 j (by omega) (by omega)
  have l1 := hT.mul (tendsto_finsetSum _ lim)
  have l2 : Tendsto (flx S m) atTop (𝓝 0) := tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop 0] with t ht using (h.flux_zero hK ht).symm)
  have e := tendsto_nhds_unique l1 l2
  rw [one_mul, Finset.sum_range_succ, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) (fun j hj hj0 => by
    have := Finset.mem_range.1 hj
    simp only [L]; rw [ite_eq_right hj0, ite_eq_right (by omega)]; ring)] at e
  simp only [L, show S ≠ 0 by omega, ite_true, Nat.choose_zero_right, Nat.choose_self, ite_false] at e
  push_cast at e
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have e2 : (S : ℝ) * (‖β‖ ^ 2 - ‖α‖ ^ 2) = 0 := by linear_combination e
  have e3 : ‖β‖ ^ 2 - ‖α‖ ^ 2 = 0 := (mul_eq_zero.1 e2).resolve_left (by linarith)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)

/-- The conjugate solution, combined with the solution. -/
theorem BaseSol.comb (h : BaseSol S k p m m') (a b : ℂ) :
    BaseSol S k p (fun j t => a * m j t - b * conj (m (S - j) t)) (fun j t => a * m' j t - b * conj (m' (S - j) t)) := by
  have hc : ∀ f : ℝ → ℂ, ∀ f' t, HasDerivAt f f' t → HasDerivAt (fun t => conj (f t)) (conj f') t := fun f f' t h =>
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h)
  refine ⟨fun j hj t ht => ((h.der j hj t ht).const_mul a).sub ((hc _ _ _ (h.der (S - j) (Nat.sub_le _ _) t ht)).const_mul b), fun j i hj t ht => ?_, fun j i hj t ht => ?_⟩
  · have e1 := h.first j i hj t ht
    have e2 := congrArg conj (h.second i j (by omega) t ht)
    have n1 : S - (j + 1) = i := by omega
    have n2 : S - j = i + 1 := by omega
    have n3 : (j : ℂ) * conj (m (S - (j - 1)) t) = j * conj (m (i + 2) t) := by
      rcases j with _ | j
      · simp
      · rw [show S - (j + 1 - 1) = i + 2 by omega]
    simp only [map_sub, map_add, map_mul, map_div₀, conj_ofReal, conj_I, map_natCast, map_ofNat, map_one, map_inv₀, ofReal_inv] at e1 e2 ⊢
    rw [n1, n2, e1, e2]
    linear_combination (-b * ((Real.tanh t : ℂ)⁻¹ - Real.tanh t) / 2) * n3
  · have e1 := h.second j i hj t ht
    have e2 := congrArg conj (h.first i j (by omega) t ht)
    have n1 : S - j = i + 1 := by omega
    have n2 : S - (j + 1) = i := by omega
    have n3 : (i : ℂ) * conj (m (S - (j + 2)) t) = i * conj (m (i - 1) t) := by
      rcases i with _ | i
      · simp
      · rw [show S - (j + 2) = i + 1 - 1 by omega]
    simp only [map_sub, map_add, map_mul, map_div₀, conj_ofReal, conj_I, map_natCast, map_ofNat, map_one, map_inv₀, ofReal_inv] at e1 e2 ⊢
    rw [n1, n2, e1, e2]
    linear_combination (-b * ((Real.tanh t : ℂ)⁻¹ - Real.tanh t) / 2) * n3

/-- **The solution is a multiple of its conjugate.** -/
theorem BaseSol.phase (h : BaseSol S k p m m') (hS : 1 ≤ S) (hp : p ≠ 0) {K : ℝ} (hK : ∀ j ≤ S, ∀ t ∈ Ioc (0 : ℝ) 1, ‖m j t‖ ≤ K) {α β : ℂ}
    (h0 : Tendsto (fun t => m 0 t - α * cexp (-(I * p * t))) atTop (𝓝 0)) (h1 : Tendsto (fun t => m S t - β * cexp (I * p * t)) atTop (𝓝 0))
    (h2 : ∀ j, 0 < j → j < S → Tendsto (m j) atTop (𝓝 0)) :
    ‖α‖ = ‖β‖ ∧ ∀ t > 0, ∀ j ≤ S, conj β * m j t = α * conj (m (S - j) t) := by
  have n1 : ∀ t : ℝ, ‖cexp (I * p * t)‖ = 1 := fun t => by rw [mul_assoc, ← ofReal_mul]; exact norm_expI _
  have n2 : ∀ t : ℝ, ‖cexp (-(I * p * t))‖ = 1 := fun t => by
    rw [show -(I * p * t) = I * ((-(p * t) : ℝ) : ℂ) by push_cast; ring]; exact norm_expI _
  have nl : ∀ (f g : ℝ → ℂ) (γ : ℂ), (∀ t, ‖g t‖ = 1) → Tendsto (fun t => f t - γ * g t) atTop (𝓝 0) → Tendsto (fun t => ‖f t‖) atTop (𝓝 ‖γ‖) := fun f g γ hg hf => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hf))
    have := abs_norm_sub_norm_le (f t) (γ * g t)
    rwa [norm_mul, hg, mul_one] at this
  have hab : ‖α‖ = ‖β‖ := h.amp hS hK (nl _ _ _ n2 h0) (nl _ _ _ n1 h1) fun j a b => by simpa using (h2 j a b).norm
  have hab2 : conj β * β = α * conj α := by
    rw [mul_comm, mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq, hab]
  have ce : ∀ t : ℝ, conj (cexp (I * p * t)) = cexp (-(I * p * t)) := fun t => by
    rw [← exp_conj]; simp only [map_mul, conj_I, conj_ofReal]; ring_nf
  have ce' : ∀ t : ℝ, conj (cexp (-(I * p * t))) = cexp (I * p * t) := fun t => by rw [← ce, conj_conj]
  have cc0 : ∀ {f : ℝ → ℂ}, Tendsto f atTop (𝓝 0) → Tendsto (fun t => conj (f t)) atTop (𝓝 0) := fun {f} hf => by
    have := (Complex.continuous_conj.tendsto 0).comp hf
    rw [map_zero] at this; exact this
  refine ⟨hab, fun t ht j hj => ?_⟩
  have := (h.comb (conj β) α).zero hS hp ?_ ?_ t ht j hj
  · exact sub_eq_zero.1 this
  · have l := (h0.const_mul (conj β)).sub ((cc0 h1).const_mul α)
    rw [mul_zero, mul_zero, sub_zero] at l
    refine l.congr fun t => ?_
    simp only [map_sub, map_mul, ce, Nat.sub_zero]; ring
  · have l := (h1.const_mul (conj β)).sub ((cc0 h0).const_mul α)
    rw [mul_zero, mul_zero, sub_zero] at l
    refine l.congr fun t => ?_
    simp only [map_sub, map_mul, ce', Nat.sub_self]
    linear_combination (-cexp (I * p * t)) * hab2

end TwoReflections.Right.Ode
