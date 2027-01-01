/-
"Two Reflections at Fixed Common Spin", the high end, `J = r`: a solution of the two first-order equations without waves vanishes (`CAP.md`, Section 3).
-/
import TwoReflections.RightExpand

namespace TwoReflections.Right.Ode

open Complex Set Filter Topology

variable {S : ℕ} {k p : ℝ} {m m' : ℕ → ℝ → ℂ}

theorem tail_zero {f f' : ℝ → ℂ} {K t₁ : ℝ} (hd : ∀ t ≥ t₁, HasDerivAt f (f' t) t) (hK : ∀ t ≥ t₁, ‖f' t‖ ≤ K * Real.exp (-t)) (hK0 : 0 ≤ K)
    (h0 : Tendsto f atTop (𝓝 0)) {t : ℝ} (ht : t₁ ≤ t) : ‖f t‖ ≤ K * Real.exp (-t) := by
  rw [← norm_neg, ← zero_sub]
  refine le_of_tendsto ((h0.sub_const (f t)).norm) ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  have hB : ∀ x, HasDerivAt (fun x => K * (Real.exp (-t) - Real.exp (-x))) (K * Real.exp (-x)) x := fun x => by
    simpa using ((hasDerivAt_neg x).exp.const_sub (Real.exp (-t))).const_mul K
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := t) (b := u) (f := fun x => f x - f t) (f' := f') (B' := fun x => K * Real.exp (-x))
    (fun x hx => ((hd x (ht.trans hx.1)).continuousAt.sub continuousAt_const).continuousWithinAt) (fun x hx => ((hd x (ht.trans hx.1)).sub_const _).hasDerivWithinAt)
    (by simp) hB (fun x hx => hK x (ht.trans hx.1)) (right_mem_Icc.2 hu)
  refine this.trans ?_
  have := mul_nonneg hK0 (Real.exp_pos (-u)).le
  linarith

theorem BaseSol.far_zero (h : BaseSol S k p m m') (hS : 1 ≤ S) (hp : p ≠ 0) (h0 : Tendsto (m 0) atTop (𝓝 0)) (hS0 : Tendsto (m S) atTop (𝓝 0)) :
    ∃ t₁ ≥ 1, ∀ t ≥ t₁, ∀ j ≤ S, m j t = 0 := by
  have hc := cc_pos S k
  have hp' := abs_pos.2 hp
  have hlim : Tendsto (fun t : ℝ => (cc S k * (1 + 1 / |p|)) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (cc S k * (1 + 1 / |p|))
  obtain ⟨t₁, h12⟩ := eventually_atTop.1 ((hlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and (eventually_ge_atTop 1))
  have h1 : 1 ≤ t₁ := (h12 t₁ le_rfl).2
  have h2 : ∀ t ≥ t₁, cc S k * (1 + 1 / |p|) * Real.exp (-t) ≤ 1 / 2 := fun t ht => (h12 t ht).1
  refine ⟨t₁, h1, fun t ht j hj => ?_⟩
  -- one step
  have step : ∀ D : ℝ, (∀ t ≥ t₁, ∀ j ≤ S, ‖m j t‖ ≤ D) → ∀ t ≥ t₁, ∀ j ≤ S, ‖m j t‖ ≤ D / 2 := fun D hD t ht j hj => by
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD t ht 0 (Nat.zero_le _))
    have he := Real.exp_pos (-t)
    have small : cc S k * (1 + 1 / |p|) * Real.exp (-t) * D ≤ D / 2 := by have := mul_le_mul_of_nonneg_right (h2 t ht) hD0; linarith
    have hq : 0 ≤ cc S k * (1 / |p|) * Real.exp (-t) * D := by positivity
    have hq2 : 0 ≤ cc S k * Real.exp (-t) * D := by positivity
    have wave : ∀ j ≤ S, ∀ q : ℝ, Ode.lam S p j = I * q → Tendsto (m j) atTop (𝓝 0) → ‖m j t‖ ≤ D / 2 := fun j hj q hq' hz => by
      have en : ∀ t : ℝ, ‖cexp (-(I * q) * t)‖ = 1 := fun t => by
        rw [show -(I * q) * t = I * ((-(q * t) : ℝ) : ℂ) by push_cast; ring]; exact norm_expI _
      have := tail_zero (f := fun t => cexp (-(I * q) * t) * m j t) (K := cc S k * D) (t₁ := t₁)
        (fun t ht => twist (c := I * q) (h.der j hj t (lt_of_lt_of_le (by linarith) ht))) (fun t ht => by
          rw [norm_mul, en, one_mul, ← hq']; refine (h.res hS (h1.trans ht) (hD t ht) hj).trans_eq ?_; ring) (by positivity)
        (squeeze_zero_norm (fun t => by rw [norm_mul, en, one_mul]) (tendsto_zero_iff_norm_tendsto_zero.1 hz)) ht
      rw [norm_mul, en, one_mul] at this
      nlinarith
    rcases j with _ | j
    · exact wave 0 (Nat.zero_le _) (-p) (by simp [Ode.lam]) h0
    rcases eq_or_ne (j + 1) S with e | e
    · rw [e]; exact wave S le_rfl p (by simp [Ode.lam, show S ≠ 0 by omega]) hS0
    · have r1 := h.res_first (h1.trans ht) (hD t ht) (j := j) (i := S - (j + 1)) (by omega)
      have r2 := h.res_second (h1.trans ht) (hD t ht) (j := j + 1) (i := S - (j + 1) - 1) (by omega)
      have r3 : ‖(2 * (I * p) - (((S - (j + 1) : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ))) * m (j + 1) t‖ ≤ 2 * (cc S k * Real.exp (-t) * D) := by
        rw [show (2 * (I * p) - (((S - (j + 1) : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ))) * m (j + 1) t =
          (m' (j + 1) t - (-(I * p) - ((j + 1 : ℕ) : ℂ)) * m (j + 1) t) - (m' (j + 1) t - (I * p - ((S - (j + 1) : ℕ) : ℂ)) * m (j + 1) t) by ring]
        exact (norm_sub_le _ _).trans (by linarith)
      have r4 : 2 * |p| ≤ ‖(2 * (I * p) - (((S - (j + 1) : ℕ) : ℂ) - ((j + 1 : ℕ) : ℂ)))‖ := by
        refine le_trans ?_ (Complex.abs_im_le_norm _)
        simp [abs_mul]
      rw [norm_mul] at r3
      have r5 : |p| * ‖m (j + 1) t‖ ≤ cc S k * Real.exp (-t) * D := by
        have := (mul_le_mul_of_nonneg_right r4 (norm_nonneg (m (j + 1) t))).trans r3
        linarith
      have r6 : ‖m (j + 1) t‖ ≤ cc S k * (1 / |p|) * Real.exp (-t) * D := by
        rw [show cc S k * (1 / |p|) * Real.exp (-t) * D = cc S k * Real.exp (-t) * D / |p| by ring, le_div_iff₀ hp', mul_comm]; exact r5
      nlinarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ t ≥ t₁, ∀ j ≤ S, ‖m j t‖ ≤ D := ⟨_, fun t ht j hj =>
    h.bounded hS (B := ∑ j ∈ Finset.range (S + 1), ‖m j 1‖) (fun j hj => Finset.single_le_sum (f := fun j => ‖m j 1‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by omega))) (h1.trans ht) hj⟩
  have it : ∀ n : ℕ, ∀ t ≥ t₁, ∀ j ≤ S, ‖m j t‖ ≤ D * (1 / 2) ^ n := fun n => by
    induction n with
    | zero => simpa using hD
    | succ n ih => intro t ht j hj; refine (step _ ih t ht j hj).trans_eq ?_; rw [pow_succ]; ring
  have : ‖m j t‖ ≤ 0 := ge_of_tendsto' (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul D)
    fun n => it n t ht j hj
  exact norm_le_zero_iff.1 this

/-- A solution without waves vanishes. -/
theorem BaseSol.zero (h : BaseSol S k p m m') (hS : 1 ≤ S) (hp : p ≠ 0) (h0 : Tendsto (m 0) atTop (𝓝 0)) (hS0 : Tendsto (m S) atTop (𝓝 0)) :
    ∀ t > 0, ∀ j ≤ S, m j t = 0 := by
  obtain ⟨t₁, h1, hz⟩ := h.far_zero hS hp h0 hS0
  intro t₀ ht₀ j₀ hj₀
  rcases le_or_gt t₁ t₀ with h01 | h01
  · exact hz t₀ h01 j₀ hj₀
  have cT : ContinuousOn Real.tanh (Icc t₀ t₁) := by
    rw [show Real.tanh = fun t => Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.continuousOn.div Real.continuous_cosh.continuousOn fun t _ => (Real.cosh_pos t).ne'
  have hpos : ∀ t ∈ Icc t₀ t₁, 0 < Real.sinh t := fun t ht => Real.sinh_pos_iff.2 (ht₀.trans_le ht.1)
  have hTne : ∀ t ∈ Icc t₀ t₁, Real.tanh t ≠ 0 := fun t ht => by
    rw [Real.tanh_eq_sinh_div_cosh]; exact (div_pos (hpos t ht) (Real.cosh_pos t)).ne'
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn cT
  obtain ⟨A', hA'⟩ := isCompact_Icc.exists_bound_of_continuousOn (cT.inv₀ hTne)
  obtain ⟨A'', hA''⟩ := isCompact_Icc.exists_bound_of_continuousOn (Real.continuous_sinh.continuousOn.inv₀ fun t ht => (hpos t ht).ne')
  have t0m : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 h01.le
  have a0 : 0 ≤ A := (norm_nonneg _).trans (hA t₀ t0m)
  have a1 : 0 ≤ A' := (norm_nonneg _).trans (hA' t₀ t0m)
  have a2 : 0 ≤ A'' := (norm_nonneg _).trans (hA'' t₀ t0m)
  set Q := A + |p| + (A + A') * (S + 1) + S * (A' + A) + |k| * A'' with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have gen : ∀ (x y w : ℂ) (B : ℝ) (e : ℝ) (n₁ n₂ : ℕ), n₁ ≤ S → n₂ ≤ S → |e| = 1 → ‖x‖ ≤ B → (n₂ ≠ 0 → ‖y‖ ≤ B) → ‖w‖ ≤ B → ∀ t ∈ Icc t₀ t₁,
      ‖(Real.tanh t + e * (I * p) - (Real.tanh t + (Real.tanh t)⁻¹) / 2 * (n₁ + 1) : ℂ) * x - n₂ * ((Real.tanh t)⁻¹ - Real.tanh t) / 2 * y + k * (Real.sinh t)⁻¹ * w‖ ≤ Q * B :=
    fun x y w B e n₁ n₂ hn₁ hn₂ he hx hy hw t ht => by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans hx
    have b0 := hA t ht
    have b1 := hA' t ht
    have b2 := hA'' t ht
    simp only [Pi.inv_apply] at b1 b2
    have n1' : (n₁ : ℝ) ≤ S := by exact_mod_cast hn₁
    have n2' : (n₂ : ℝ) ≤ S := by exact_mod_cast hn₂
    have c0 : ‖(Real.tanh t : ℂ)‖ ≤ A := by rwa [norm_real]
    have c1 : ‖((Real.tanh t : ℝ) : ℂ)⁻¹‖ ≤ A' := by rw [← ofReal_inv, norm_real]; exact b1
    have c2 : ‖((Real.sinh t : ℝ) : ℂ)⁻¹‖ ≤ A'' := by rw [← ofReal_inv, norm_real]; exact b2
    simp only [ofReal_inv]
    generalize ((Real.tanh t : ℝ) : ℂ) = T at c0 c1 ⊢
    have d1 : ‖(T + e * (I * p) - (T + T⁻¹) / 2 * (n₁ + 1) : ℂ)‖ ≤ A + |p| + (A + A') * (S + 1) := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add c0 ?_)) ?_)
      · rw [norm_mul, norm_mul, norm_I, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, he]; simp
      · rw [norm_mul, norm_div, show ((n₁ : ℂ) + 1) = ((n₁ + 1 : ℕ) : ℂ) by push_cast; ring, norm_natCast]
        refine mul_le_mul ?_ (by push_cast; linarith) (by positivity) (by positivity)
        have := norm_add_le T T⁻¹
        rw [Complex.norm_ofNat]; linarith [norm_nonneg (T + T⁻¹)]
    have d2 : ‖(n₂ * (T⁻¹ - T) / 2 : ℂ) * y‖ ≤ S * (A' + A) * B := by
      rcases Nat.eq_zero_or_pos n₂ with h | h
      · subst h; simp; positivity
      · rw [norm_mul, norm_div, norm_mul, norm_natCast, Complex.norm_ofNat]
        refine mul_le_mul ?_ (hy h.ne') (norm_nonneg _) (by positivity)
        have h3 := norm_sub_le T⁻¹ T
        have h4 : (n₂ : ℝ) * ‖T⁻¹ - T‖ ≤ S * (A' + A) := mul_le_mul n2' (h3.trans (add_le_add c1 c0)) (norm_nonneg _) (by positivity)
        have h5 : 0 ≤ (n₂ : ℝ) * ‖T⁻¹ - T‖ := by positivity
        linarith
    have d3 : ‖(k * ((Real.sinh t : ℝ) : ℂ)⁻¹ : ℂ) * w‖ ≤ |k| * A'' * B := by
      rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left c2 (abs_nonneg _)) hw (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans (((add_le_add_left (norm_sub_le _ _)) _).trans ?_)
    have d4 := mul_le_mul d1 hx (norm_nonneg _) (by positivity)
    rw [← norm_mul] at d4
    rw [hQ]; nlinarith
  -- the energy
  let V : ℝ → ℝ := fun t => ∑ j ∈ Finset.range (S + 1), ‖m j t‖ ^ 2
  have hV : ∀ t > 0, HasDerivAt V (∑ j ∈ Finset.range (S + 1), 2 * inner ℝ (m j t) (m' j t)) t := fun t ht =>
    HasDerivAt.fun_sum fun j hj => (h.der j (by have := Finset.mem_range.1 hj; omega) t ht).norm_sq
  have hle : ∀ t j, j ≤ S → ‖m j t‖ ≤ √(V t) := fun t j hj => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun j => ‖m j t‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_range.2 (by omega)))
  have hV0 : ∀ t, 0 ≤ V t := fun t => Finset.sum_nonneg fun _ _ => by positivity
  have hm' : ∀ t ∈ Icc t₀ t₁, ∀ j ≤ S, ‖m' j t‖ ≤ Q * √(V t) := fun t ht j hj => by
    have tp : 0 < t := ht₀.trans_le ht.1
    rcases j with _ | j
    · rw [h.second 0 (S - 1) (by omega) t tp]
      have := gen (m 0 t) (m 2 t) (m 1 t) _ (-1) 0 (S - 1) (by omega) (by omega) (by simp) (hle t 0 (by omega)) (fun h => hle t 2 (by omega)) (hle t 1 hS) t ht
      convert this using 2; push_cast; ring_nf
    · rw [h.first j (S - (j + 1)) (by omega) t tp]
      have := gen (m (j + 1) t) (m (j - 1) t) (m j t) _ 1 (S - (j + 1)) j (by omega) (by omega) (by simp) (hle t _ hj) (fun _ => hle t _ (by omega)) (hle t _ (by omega)) t ht
      convert this using 2; push_cast; ring_nf
  set L := 2 * ((S + 1) * Q) with hL
  have hd : ∀ t ∈ Icc t₀ t₁, -(L * V t) ≤ ∑ j ∈ Finset.range (S + 1), 2 * inner ℝ (m j t) (m' j t) := fun t ht => by
    have e : -(L * V t) = ∑ _j ∈ Finset.range (S + 1), 2 * (-(Q * V t)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hL]; push_cast; ring
    rw [e]
    refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hj' : j ≤ S := by have := Finset.mem_range.1 hj; omega
    have g1 := mul_le_mul (hle t j hj') (hm' t ht j hj') (norm_nonneg _) (Real.sqrt_nonneg _)
    have g2 := Real.mul_self_sqrt (hV0 t)
    have g3 := neg_le_of_abs_le (abs_real_inner_le_norm (m j t) (m' j t))
    calc -(Q * V t) = -(√(V t) * (Q * √(V t))) := by linear_combination (Q : ℝ) * g2
      _ ≤ _ := by linarith
  have hE : ∀ t : ℝ, HasDerivAt (fun t => Real.exp (L * t)) (Real.exp (L * t) * L) t := fun t => by simpa using ((hasDerivAt_id t).const_mul L).exp
  have mono : MonotoneOn (fun t => V t * Real.exp (L * t)) (Icc t₀ t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => ((hV t (ht₀.trans_le ht.1)).mul (hE t)).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Icc] at ht
    · exact ((hV t (ht₀.trans ht.1)).mul (hE t)).differentiableAt.differentiableWithinAt
    · rw [((hV t (ht₀.trans ht.1)).fun_mul (hE t)).deriv]
      have := hd t (Ioo_subset_Icc_self ht)
      have := Real.exp_pos (L * t)
      nlinarith
  have e1 := mono t0m (right_mem_Icc.2 h01.le) h01.le
  have e2 : V t₁ = 0 := Finset.sum_eq_zero fun j hj => by rw [hz t₁ le_rfl j (by have := Finset.mem_range.1 hj; omega)]; simp
  simp only [e2, zero_mul] at e1
  have e3 : V t₀ ≤ 0 := nonpos_of_mul_nonpos_left e1 (Real.exp_pos _)
  have e4 := hle t₀ j₀ hj₀
  rw [le_antisymm e3 (hV0 _), Real.sqrt_zero] at e4
  exact norm_le_zero_iff.1 e4

end TwoReflections.Right.Ode
