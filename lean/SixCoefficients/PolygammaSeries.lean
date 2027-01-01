/-
Series for the digamma function `ψ = Γ' / Γ` on the positive reals and for all its derivatives, and the integrals
`ψ^(n)(y) - ψ^(n)(x) = (-1)^n ∫ t^n (e^{-xt} - e^{-yt}) / (1 - e^{-t}) dt` over `t > 0`.

* `psi_add_one`, `psi_add_nat`, `psi_monotoneOn`, `tendsto_psi_shift`;
* `hasSum_psi_sub`: `ψ(y) - ψ(x) = Σ_k (1 / (x + k) - 1 / (y + k))`;
* `hasSum_iteratedDeriv_psi`: `ψ^(n)(x) = Σ_k (-1)^(n+1) n! / (x + k)^(n+1)` for `n ≥ 1`;
* `hasSum_iteratedDeriv_psi_sub`: the difference of two values, for every `n ≥ 0`;
* `integral_pow_mul_exp`, `integrableOn_psiKernel`, `integral_psiKernel`: the integral form.
-/
import ConservedQuantity.Defs

namespace SixCoefficients

open ConservedQuantity Filter Topology Set MeasureTheory

/-! ### The functional equation and monotonicity -/

lemma differentiableAt_Gamma_of_pos {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ Real.Gamma x :=
  Real.differentiableAt_Gamma fun m => by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith

/-- `ψ(x + 1) = ψ(x) + 1 / x`. -/
theorem psi_add_one {x : ℝ} (hx : 0 < x) : psi (x + 1) = psi x + 1 / x := by
  have hG := (Real.Gamma_pos_of_pos hx).ne'
  have h1 : HasDerivAt (fun y : ℝ => Real.Gamma (y + 1)) (deriv Real.Gamma (x + 1)) x :=
    (differentiableAt_Gamma_of_pos (by linarith : 0 < x + 1)).hasDerivAt.comp_add_const x 1
  have h2 : HasDerivAt (fun y : ℝ => y * Real.Gamma y) (1 * Real.Gamma x + x * deriv Real.Gamma x) x :=
    (hasDerivAt_id x).mul (differentiableAt_Gamma_of_pos hx).hasDerivAt
  have h3 : (fun y : ℝ => Real.Gamma (y + 1)) =ᶠ[𝓝 x] fun y => y * Real.Gamma y := by
    filter_upwards [lt_mem_nhds hx] with y hy using Real.Gamma_add_one hy.ne'
  have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
  unfold psi
  rw [logDeriv_apply, logDeriv_apply, h4, Real.Gamma_add_one hx.ne']
  field_simp
  ring

theorem psi_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) :
    psi (x + n) = psi x + ∑ k ∈ Finset.range n, 1 / (x + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, Nat.cast_succ, ← add_assoc, psi_add_one (by positivity)]

/-- `ψ` is monotone on the positive reals. -/
theorem psi_monotoneOn : MonotoneOn psi (Ioi 0) := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (Real.log ∘ Real.Gamma) (psi x) x := fun x hx =>
    (differentiableAt_Gamma_of_pos hx).hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'
  have h := Real.convexOn_log_Gamma.monotoneOn_deriv fun x hx => (hd x hx).differentiableAt
  exact h.congr fun x hx => (hd x hx).deriv

lemma tendsto_psi_shift_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Tendsto (fun n : ℕ => psi (y + n) - psi (x + n)) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (y - x)
  have h0 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range m, 1 / (x + n + k)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.range m)]
    refine tendsto_finsetSum _ fun k _ => ?_
    refine (tendsto_const_nhds (x := (1 : ℝ))).div_atTop ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h0
  · exact sub_nonneg.2 (psi_monotoneOn (show 0 < x + n by positivity) (show 0 < y + n by have := hx.trans_le hxy; positivity) (by linarith))
  · have h1 : 0 < x + n := by positivity
    rw [sub_le_iff_le_add', ← psi_add_nat h1]
    exact psi_monotoneOn (show 0 < y + n by linarith) (show 0 < x + n + m by positivity) (by linarith)

/-- `ψ(y + n) - ψ(x + n) → 0`. -/
theorem tendsto_psi_shift {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n : ℕ => psi (y + n) - psi (x + n)) atTop (𝓝 0) := by
  rcases le_total x y with h | h
  · exact tendsto_psi_shift_of_le hx h
  · simpa using (tendsto_psi_shift_of_le hy h).neg

/-! ### The series -/

lemma summable_inv_add_pow {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    Summable fun k : ℕ => 1 / (x + k) ^ m := by
  have h := (Real.summable_one_div_nat_add_rpow x m).2 (by exact_mod_cast hm)
  refine h.congr fun k => ?_
  rw [abs_of_pos (by positivity), Real.rpow_natCast, add_comm]

lemma summable_inv_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Summable fun k : ℕ => 1 / (x + k) - 1 / (y + k) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => |y - x| * (1 / (min x y + k) ^ 2))
    ((summable_inv_add_pow (lt_min hx hy) le_rfl).mul_left _) fun k => ?_
  have h0 : 0 < min x y + k := by have := lt_min hx hy; positivity
  have h1 : min x y + k ≤ x + k := by linarith [min_le_left x y]
  have h2 : min x y + k ≤ y + k := by linarith [min_le_right x y]
  have e : 1 / (x + k) - 1 / (y + k) = (y - x) * (1 / ((x + k) * (y + k))) := by
    have := (h0.trans_le h1).ne'
    have := (h0.trans_le h2).ne'
    field_simp
    ring
  rw [e, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (one_div_nonneg.2 (mul_nonneg (h0.le.trans h1) (h0.le.trans h2))), sq]
  gcongr

/-- `ψ(y) - ψ(x) = Σ_k (1 / (x + k) - 1 / (y + k))`. -/
theorem hasSum_psi_sub {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun k : ℕ => 1 / (x + k) - 1 / (y + k)) (psi y - psi x) := by
  rw [(summable_inv_sub hx hy).hasSum_iff_tendsto_nat]
  have h := (tendsto_psi_shift hx hy).const_sub (psi y - psi x)
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  rw [psi_add_nat hx, psi_add_nat hy, Finset.sum_sub_distrib]
  ring

lemma hasDerivAt_inv_pow {x k : ℝ} (n : ℕ) (h : 0 < x + k) :
    HasDerivAt (fun z : ℝ => 1 / (z + k) ^ (n + 1)) (-(n + 1) * (1 / (x + k) ^ (n + 2))) x := by
  have h1 : HasDerivAt (fun z : ℝ => (z + k) ^ (n + 1)) ((n + 1 : ℕ) * (x + k) ^ n * 1) x := by
    exact ((hasDerivAt_id' x).add_const k).fun_pow (n + 1)
  have h2 := h1.fun_inv (by positivity)
  simp only [one_div]
  refine h2.congr_deriv ?_
  push_cast
  field_simp
  ring

/-- `ψ'(x) = Σ_k 1 / (x + k)^2`. -/
theorem hasDerivAt_psi {x : ℝ} (hx : 0 < x) : HasDerivAt psi (∑' k : ℕ, 1 / (x + k) ^ 2) x := by
  have ha : 0 < x / 2 := by linarith
  have h := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ) (g := fun (k : ℕ) (z : ℝ) => 1 / (x + k) - 1 / (z + k))
    (g' := fun (k : ℕ) z => 1 / (z + k) ^ 2) (u := fun k : ℕ => 1 / (x / 2 + k) ^ 2) (t := Ioi (x / 2)) (y₀ := x) (y := x)
    (summable_inv_add_pow ha le_rfl) isOpen_Ioi (convex_Ioi _).isPreconnected
    (fun k z hz => ?_) (fun k z hz => ?_) (by simp only [mem_Ioi]; linarith) (by simp) (by simp only [mem_Ioi]; linarith)
  · have e : psi =ᶠ[𝓝 x] fun z => psi x + ∑' k : ℕ, (1 / (x + k) - 1 / (z + k)) := by
      filter_upwards [lt_mem_nhds hx] with z hz
      rw [(hasSum_psi_sub hx hz).tsum_eq]; ring
    exact (h.const_add (psi x)).congr_of_eventuallyEq e
  · have hz' : 0 < z + k := by have : 0 < z := ha.trans hz; positivity
    have := (hasDerivAt_inv_pow 0 hz').const_sub (1 / (x + k))
    simpa using this
  · have h1 : 0 < x / 2 + k := by positivity
    have h2 : x / 2 + k ≤ z + k := by linarith [show x / 2 < z from hz]
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr

/-- The derivatives of `ψ` as sums, `n ≥ 1` written `n + 1`. -/
theorem iteratedDeriv_succ_psi (n : ℕ) : ∀ x : ℝ, 0 < x →
    iteratedDeriv (n + 1) psi x = ∑' k : ℕ, (-1) ^ n * (n + 1).factorial * (1 / (x + k) ^ (n + 2)) := by
  induction n with
  | zero =>
    intro x hx
    rw [zero_add, iteratedDeriv_one, (hasDerivAt_psi hx).deriv]
    simp
  | succ n ih =>
    intro x hx
    have ha : 0 < x / 2 := by linarith
    have h := hasDerivAt_tsum_of_isPreconnected (𝕜 := ℝ)
      (g := fun (k : ℕ) (z : ℝ) => (-1) ^ n * (n + 1).factorial * (1 / (z + k) ^ (n + 2)))
      (g' := fun (k : ℕ) z => (-1) ^ (n + 1) * (n + 2).factorial * (1 / (z + k) ^ (n + 3)))
      (u := fun k : ℕ => (n + 2).factorial * (1 / (x / 2 + k) ^ (n + 3))) (t := Ioi (x / 2)) (y₀ := x) (y := x)
      ((summable_inv_add_pow ha (by omega)).mul_left _) isOpen_Ioi (convex_Ioi _).isPreconnected
      (fun k z hz => ?_) (fun k z hz => ?_) (by simp only [mem_Ioi]; linarith)
      ((summable_inv_add_pow hx (by omega)).mul_left _) (by simp only [mem_Ioi]; linarith)
    · rw [iteratedDeriv_succ]
      have e : iteratedDeriv (n + 1) psi =ᶠ[𝓝 x]
          fun z => ∑' k : ℕ, (-1) ^ n * (n + 1).factorial * (1 / (z + k) ^ (n + 2)) := by
        filter_upwards [lt_mem_nhds hx] with z hz using ih z hz
      rw [e.deriv_eq, h.deriv]
    · have hz' : 0 < z + k := by have : 0 < z := ha.trans hz; positivity
      refine ((hasDerivAt_inv_pow (n + 1) hz').const_mul ((-1) ^ n * ((n + 1).factorial : ℝ))).congr_deriv ?_
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      ring
    · have h1 : 0 < x / 2 + k := by positivity
      have h2 : x / 2 + k ≤ z + k := by linarith [show x / 2 < z from hz]
      have h3 : 0 < z + k := h1.trans_le h2
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      gcongr

/-- `ψ^(n)(x) = Σ_k (-1)^(n+1) n! / (x + k)^(n+1)` for `n ≥ 1`. -/
theorem hasSum_iteratedDeriv_psi {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (-1) ^ (n + 1) * n.factorial * (1 / (x + k) ^ (n + 1))) (iteratedDeriv n psi x) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [iteratedDeriv_succ_psi m x hx]
  have h := ((summable_inv_add_pow hx (show 2 ≤ m + 2 by omega)).mul_left ((-1) ^ m * ((m + 1).factorial : ℝ))).hasSum
  convert h using 3
  ring

/-- `ψ^(n)(y) - ψ^(n)(x) = (-1)^n Σ_k n! (1 / (x + k)^(n+1) - 1 / (y + k)^(n+1))` for every `n ≥ 0`. -/
theorem hasSum_iteratedDeriv_psi_sub (n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    HasSum (fun k : ℕ => (n.factorial : ℝ) * (1 / (x + k) ^ (n + 1) - 1 / (y + k) ^ (n + 1)))
      ((-1) ^ n * (iteratedDeriv n psi y - iteratedDeriv n psi x)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hasSum_psi_sub hx hy
  · have h := ((hasSum_iteratedDeriv_psi hn hy).sub (hasSum_iteratedDeriv_psi hn hx)).mul_left ((-1) ^ n)
    refine h.congr_fun fun k => ?_
    have e : ((-1 : ℝ) ^ n) * (-1) ^ (n + 1) = -1 := by
      rw [← pow_add, show n + (n + 1) = 2 * n + 1 by ring, pow_succ, pow_mul]; norm_num
    linear_combination (-(n.factorial : ℝ) * (1 / (y + k) ^ (n + 1) - 1 / (x + k) ^ (n + 1))) * e

/-! ### The integral -/

lemma integral_pow_mul_exp (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ in Ioi 0, t ^ n * Real.exp (-(a * t)) = n.factorial * (1 / a ^ (n + 1)) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := a) (by positivity) ha
  rw [Real.Gamma_nat_eq_factorial] at h
  have e : (1 / a) ^ ((n : ℝ) + 1) = 1 / a ^ (n + 1) := by
    rw [← Nat.cast_succ, Real.rpow_natCast, one_div_pow]
  rw [e, mul_comm] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp

lemma integrableOn_pow_mul_exp (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(a * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := a)
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith) one_pos ha
  simpa using h

/-- The integrand `t^n (e^{-xt} - e^{-yt}) / (1 - e^{-t})`. -/
noncomputable def psiKernel (n : ℕ) (x y t : ℝ) : ℝ :=
  t ^ n * (Real.exp (-(x * t)) - Real.exp (-(y * t))) / (1 - Real.exp (-t))

lemma hasSum_psiKernel (n : ℕ) (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => t ^ n * Real.exp (-((x + k) * t)) - t ^ n * Real.exp (-((y + k) * t))) (psiKernel n x y t) := by
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos (-t)).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left
    (t ^ n * (Real.exp (-(x * t)) - Real.exp (-(y * t))))
  refine h.congr_fun fun k => ?_
  rw [← Real.exp_nat_mul, mul_sub, sub_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  ring_nf

lemma psiKernel_swap (n : ℕ) (x y t : ℝ) : psiKernel n y x t = -psiKernel n x y t := by
  unfold psiKernel; ring

lemma integrable_tsum {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : ℕ → α → ℝ} (hF : ∀ k, Integrable (F k) μ)
    (hs : Summable fun k => ∫ t, ‖F k t‖ ∂μ) : Integrable (fun t => ∑' k, F k t) μ := by
  have hlt : ∫⁻ t, ∑' k, ‖F k t‖ₑ ∂μ < ⊤ := by
    rw [lintegral_tsum fun k => (hF k).1.enorm]
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hF _)]
    exact hs.tsum_ofReal_lt_top
  have hae : ∀ᵐ t ∂μ, Summable fun k => F k t := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun k => (hF k).1.enorm) hlt.ne] with t ht
    refine Summable.of_norm ?_
    have h := ENNReal.summable_toReal ht.ne
    simpa using h
  refine ⟨?_, lt_of_le_of_lt (lintegral_mono fun t => ?_) hlt⟩
  · refine aestronglyMeasurable_of_tendsto_ae (u := atTop) (f := fun n t => ∑ k ∈ Finset.range n, F k t)
      (fun n => ?_) ?_
    · exact (integrable_finsetSum _ fun k _ => hF k).1
    · filter_upwards [hae] with t ht using ht.hasSum.tendsto_sum_nat
  · exact enorm_tsum_le_tsum_enorm

lemma psiKernel_aux (n : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    IntegrableOn (psiKernel n x y) (Ioi 0) ∧
      ∫ t in Ioi 0, psiKernel n x y t = (-1) ^ n * (iteratedDeriv n psi y - iteratedDeriv n psi x) := by
  have hy := hx.trans_le hxy
  set F : ℕ → ℝ → ℝ := fun k t => t ^ n * Real.exp (-((x + k) * t)) - t ^ n * Real.exp (-((y + k) * t)) with hF
  have hint : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k =>
    (integrableOn_pow_mul_exp n (by positivity)).sub (integrableOn_pow_mul_exp n (by positivity))
  have hval : ∀ k : ℕ, ∫ t in Ioi 0, F k t = n.factorial * (1 / (x + k) ^ (n + 1) - 1 / (y + k) ^ (n + 1)) := fun k => by
    rw [hF, integral_sub (integrableOn_pow_mul_exp n (by positivity)) (integrableOn_pow_mul_exp n (by positivity)),
      integral_pow_mul_exp n (by positivity), integral_pow_mul_exp n (by positivity)]
    ring
  have hnn : ∀ k, ∀ t ∈ Ioi (0 : ℝ), 0 ≤ F k t := fun k t ht => by
    have ht : 0 < t := ht
    refine sub_nonneg.2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    nlinarith
  have hsum := hasSum_iteratedDeriv_psi_sub n hx hy
  have hnorm : ∀ k, ∫ t in Ioi 0, ‖F k t‖ = ∫ t in Ioi 0, F k t := fun k =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => Real.norm_of_nonneg (hnn k t ht)
  have hsn : Summable fun k => ∫ t in Ioi 0, ‖F k t‖ := by
    simp_rw [hnorm, hval]
    exact hsum.summable
  have hae : (fun t => ∑' k, F k t) =ᵐ[volume.restrict (Ioi 0)] psiKernel n x y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hasSum_psiKernel n x y ht).tsum_eq
  constructor
  · exact (integrable_tsum hint hsn).congr hae
  · have h := hasSum_integral_of_summable_integral_norm hint hsn
    rw [integral_congr_ae hae] at h
    simp_rw [hval] at h
    exact h.unique hsum

theorem integrableOn_psiKernel (n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    IntegrableOn (psiKernel n x y) (Ioi 0) := by
  rcases le_total x y with h | h
  · exact (psiKernel_aux n hx h).1
  · rw [show psiKernel n x y = -psiKernel n y x from funext fun t => psiKernel_swap n y x t]
    exact (psiKernel_aux n hy h).1.neg

/-- `∫ t^n (e^{-xt} - e^{-yt}) / (1 - e^{-t}) dt = (-1)^n (ψ^(n)(y) - ψ^(n)(x))` over `t > 0`. -/
theorem integral_psiKernel (n : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ t in Ioi 0, psiKernel n x y t = (-1) ^ n * (iteratedDeriv n psi y - iteratedDeriv n psi x) := by
  rcases le_total x y with h | h
  · exact (psiKernel_aux n hx h).2
  · simp_rw [psiKernel_swap n y x]
    rw [integral_neg, (psiKernel_aux n hy h).2]
    ring

end SixCoefficients
