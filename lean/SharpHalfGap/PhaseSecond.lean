/-
"The Sharp Five-Valent Gap at Common Spin One Half", equation (7) (the quotient) as an inequality for
the least positive zero, and Section A.1: the family at spin one. The test vector is
`Y_i = sin(π H_i / (2 H_M))`.
-/
import SharpHalfGap.PhaseShoot
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace SharpHalfGap

open Matrix Finset Module.End VolumeGap

/-- **The quotient (7).** A lower bound for the positive zeros bounds the quotient from below. -/
theorem rayleigh {ρ μ : ℕ → ℝ} {M : ℕ} (hM : 0 < M) (hρ : ∀ i < M, 0 < ρ i) (hμ : ∀ i < M, 0 < μ i)
    {g : ℝ} (hg : 0 ≤ g) (h : ∀ w, 0 < w → sZ ρ μ w M = 0 → g ≤ w) {Y : ℕ → ℝ} (hY : Y 0 = 0) :
    g ^ 2 * ∑ i ∈ range M, μ i * Y (i + 1) ^ 2 ≤
      ∑ i ∈ range M, (Y (i + 1) - Y i) ^ 2 / ρ i := by
  have hH := jacobi_isHermitian (2 * M) (shLink ρ μ)
  have hgap : GapAtLeast (jacobi (2 * M) (shLink ρ μ)) g := by
    intro v hv h0
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [abs_of_neg hn]
      exact h _ (by linarith) ((chain_eigenvalue_iff hM hρ hμ).1
        (hasEigenvalue_neg (jacobi_bipartite _ _) hv))
    · rw [abs_of_pos hp]; exact h _ hp ((chain_eigenvalue_iff hM hρ hμ).1 hv)
  have hinj : Function.Injective (jacobi (2 * M) (shLink ρ μ)).mulVec := by
    refine injective_jacobi_even (even_two_mul M) fun k hk hodd => ?_
    obtain ⟨i, rfl⟩ := hodd
    have h1 := Real.sqrt_pos.2 (hρ i (by omega))
    have h2 := Real.sqrt_pos.2 (hμ i (by omega))
    rw [shLink_odd]; positivity
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun i => if i = 0 ∨ M < i then 0 else
    (-1) ^ i * (√(μ (i - 1)) * Y i) := ⟨_, rfl⟩
  have hz0 : z 0 = 0 := by rw [hz]; simp
  have hzb : ∀ i, 2 * M < 2 * i → z i = 0 := fun i hi => by
    rw [hz]; exact ite_eq_left (Or.inr (by omega))
  have hzs : ∀ i < M, z (i + 1) = (-1) ^ (i + 1) * (√(μ i) * Y (i + 1)) := fun i hi => by
    rw [hz]; exact ite_eq_right (by omega)
  have hs : ∀ i : ℕ, ((-1 : ℝ) ^ i) ^ 2 = 1 := fun i => by rw [← pow_mul, mul_comm, pow_mul]; simp
  have := hgap.le_sum_sq hH hinj hg (oddVec (2 * M) z)
  rw [sum_sq_oddVec _ _ hz0, sum_sq_jacobi_oddVec _ hz0 hzb, show 2 * M / 2 = M by omega,
    show (2 * M + 1) / 2 = M by omega, sum_range_succ', hz0, zero_pow two_ne_zero, add_zero] at this
  refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
  · congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [hzs i hi, mul_pow, hs, mul_pow, Real.sq_sqrt (hμ i hi).le, one_mul]
  · refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have a := Real.sqrt_pos.2 (hρ i hi)
    have b := Real.sqrt_pos.2 (hμ i hi)
    have a2 := Real.sq_sqrt (hρ i hi).le
    have e : shLink ρ μ (2 * i) * z i + shLink ρ μ (2 * i + 1) * z (i + 1) =
        (-1) ^ (i + 1) * ((Y (i + 1) - Y i) / √(ρ i)) := by
      rw [hzs i hi, shLink_odd]
      rcases i with _ | i
      · rw [hz0, hY]; field_simp; ring
      · have b' := Real.sqrt_pos.2 (hμ i (by omega))
        rw [show 2 * (i + 1) = 2 * i + 2 by ring, shLink_even, hzs i (by omega)]
        rw [pow_succ _ (i + 1)]
        field_simp
        ring
    rw [e, mul_pow, hs, one_mul, div_pow, a2]

/-! ### Trigonometric inequalities -/

/-- `(sin a - sin b)² ≤ (a - b) ∫_b^a cos²`. -/
lemma sin_sub_sq_le {a b : ℝ} (hab : b < a) : (Real.sin a - Real.sin b) ^ 2 ≤
    (a - b) * ((a - b) / 2 + (Real.sin (2 * a) - Real.sin (2 * b)) / 4) := by
  have h0 : 0 < a - b := sub_pos.2 hab
  obtain ⟨k, hk⟩ : ∃ k, k = (Real.sin a - Real.sin b) / (a - b) := ⟨_, rfl⟩
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x / 2 + Real.sin (2 * x) / 4 - 2 * k * Real.sin x + k ^ 2 * x)
      ((Real.cos x - k) ^ 2) x := fun x => by
    have h1 : HasDerivAt (fun x => Real.sin (2 * x)) (Real.cos (2 * x) * 2) x := by
      have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
      exact h2.sin
    refine ((((hasDerivAt_id x).div_const 2).add (h1.div_const 4)).sub
      ((Real.hasDerivAt_sin x).const_mul (2 * k)) |>.add ((hasDerivAt_id x).const_mul (k ^ 2))).congr_deriv ?_
    rw [Real.cos_two_mul]; ring
  have hm : Monotone fun x => x / 2 + Real.sin (2 * x) / 4 - 2 * k * Real.sin x + k ^ 2 * x :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]; positivity
  have h := hm hab.le
  dsimp only at h
  have hk' : k * (a - b) = Real.sin a - Real.sin b := by rw [hk]; field_simp
  have h2 : (Real.sin a - Real.sin b) * k ≤
      (a - b) / 2 + (Real.sin (2 * a) - Real.sin (2 * b)) / 4 := by
    have : k ^ 2 * (a - b) = k * (Real.sin a - Real.sin b) := by rw [← hk']; ring
    linarith
  calc _ = (a - b) * ((Real.sin a - Real.sin b) * k) := by rw [← hk']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h0.le

/-- `z cot z` decreases. -/
lemma mul_cot_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < Real.pi) :
    y * (Real.cos y / Real.sin y) ≤ x * (Real.cos x / Real.sin x) := by
  have hs : ∀ t ∈ Set.Ioo 0 Real.pi, 0 < Real.sin t := fun t ht => Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hd : ∀ t ∈ Set.Ioo 0 Real.pi, HasDerivAt (fun t => t * (Real.cos t / Real.sin t))
      ((Real.sin t * Real.cos t - t) / Real.sin t ^ 2) t := fun t ht => by
    have := (hs t ht).ne'
    refine ((hasDerivAt_id t).mul ((Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) this)).congr_deriv ?_
    have := Real.sin_sq_add_cos_sq t
    simp only [id, Pi.div_apply]
    field_simp
    linear_combination (-t) * this
  have ha : AntitoneOn (fun t => t * (Real.cos t / Real.sin t)) (Set.Ioo 0 Real.pi) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ioo] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo] at ht
      rw [(hd t ht).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
      have h1 := Real.sin_le ht.1.le
      have h2 := Real.cos_le_one t
      have h3 := (hs t ht).le
      nlinarith
  exact ha ⟨hx, hxy.trans_lt hy⟩ ⟨hx.trans_le hxy, hy⟩ hxy

/-! ### The harmonic mesh -/

/-- `H_n`. -/
noncomputable def hn (n : ℕ) : ℝ := ∑ j ∈ range n, 1 / ((j : ℝ) + 1)

@[simp] lemma hn_zero : hn 0 = 0 := by simp [hn]
lemma hn_succ (n : ℕ) : hn (n + 1) = hn n + 1 / ((n : ℝ) + 1) := by simp [hn, sum_range_succ]
lemma hn_eq (n : ℕ) : hn n = harmonic n := by simp [hn, harmonic]
lemma hn_mono {m n : ℕ} (h : m ≤ n) : hn m ≤ hn n :=
  monotone_nat_of_le_succ (fun n => by rw [hn_succ]; have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                                       linarith) h
lemma hn_pos {n : ℕ} (h : 0 < n) : 0 < hn n := by
  have h1 : hn (0 + 1) ≤ hn n := hn_mono h
  rw [hn_succ] at h1; simp at h1; linarith

/-- Abel's inequality: `∑ (s_{i+1} - s_i) k_i ≤ 0` for `s ≥ 0` with zero ends and `k` increasing. -/
lemma abel_nonpos {s k : ℕ → ℝ} {n : ℕ} (hs0 : s 0 = 0) (hs : ∀ i ≤ n, 0 ≤ s i)
    (hk : ∀ i, i + 1 < n → k i ≤ k (i + 1)) (hn0 : s n = 0) :
    ∑ i ∈ range n, (s (i + 1) - s i) * k i ≤ 0 := by
  have key : ∀ m, m + 1 ≤ n → ∑ i ∈ range (m + 1), (s (i + 1) - s i) * k i ≤ s (m + 1) * k m := by
    intro m
    induction m with
    | zero => intro _; simp [hs0]
    | succ m ih =>
      intro hm
      rw [sum_range_succ]
      have h1 := ih (by omega)
      have h2 := mul_le_mul_of_nonneg_left (hk m (by omega)) (hs (m + 1) (by omega))
      linarith
  rcases n with _ | n
  · simp
  · have := key n le_rfl
    rwa [hn0, zero_mul] at this

/-- The trapezoidal sum of `cos(π x / H)` on the harmonic mesh is not positive. -/
lemma trapezoid_cos {M : ℕ} (hM : 2 ≤ M) :
    ∑ i ∈ range M, 1 / ((i : ℝ) + 1) *
      (Real.cos (Real.pi * hn i / hn M) + Real.cos (Real.pi * hn (i + 1) / hn M)) ≤ 0 := by
  have hpi := Real.pi_pos
  have hH := hn_pos (show 0 < M by omega)
  have hH2 : 1 < hn M := by
    have := hn_mono hM
    rw [show (2 : ℕ) = 0 + 1 + 1 by rfl, hn_succ, hn_succ] at this
    norm_num at this; linarith
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun i : ℕ => Real.pi / (2 * hn M * ((i : ℝ) + 1)) := ⟨_, rfl⟩
  have hz0 : ∀ i, 0 < z i := fun i => by rw [hz]; positivity
  have hzp : ∀ i, z i < Real.pi := fun i => by
    rw [hz]
    refine (div_lt_iff₀ (by positivity)).2 (lt_mul_of_one_lt_right hpi ?_)
    nlinarith [i.cast_nonneg (α := ℝ)]
  have h := abel_nonpos (n := M) (s := fun i => Real.sin (Real.pi * hn i / hn M))
    (k := fun i => z i * (Real.cos (z i) / Real.sin (z i))) (by simp) (fun i hi => ?_) (fun i _ => ?_) ?_
  · have e : ∀ i ∈ range M, 1 / ((i : ℝ) + 1) *
        (Real.cos (Real.pi * hn i / hn M) + Real.cos (Real.pi * hn (i + 1) / hn M)) =
        2 * hn M / Real.pi * ((Real.sin (Real.pi * hn (i + 1) / hn M) -
          Real.sin (Real.pi * hn i / hn M)) * (z i * (Real.cos (z i) / Real.sin (z i)))) := by
      intro i _
      have hsz := Real.sin_pos_of_pos_of_lt_pi (hz0 i) (hzp i)
      have e1 : (Real.pi * hn (i + 1) / hn M - Real.pi * hn i / hn M) / 2 = z i := by
        rw [hn_succ, hz]; field_simp; ring
      have e2 : (Real.pi * hn i / hn M - Real.pi * hn (i + 1) / hn M) / 2 = -z i := by
        rw [← e1]; ring
      have e3 : z i = Real.pi / (2 * hn M) * (1 / ((i : ℝ) + 1)) := by rw [hz]; field_simp
      rw [Real.sin_sub_sin, Real.cos_add_cos, e1, e2, Real.cos_neg,
        add_comm (Real.pi * hn (i + 1) / hn M)]
      nth_rewrite 3 [e3]
      field_simp
    rw [sum_congr rfl e, ← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
  · refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
    · have : 0 ≤ hn i := by simpa using hn_mono i.zero_le
      positivity
    · rw [div_le_iff₀ hH]; exact mul_le_mul_of_nonneg_left (hn_mono hi) hpi.le
  · refine mul_cot_anti (hz0 _) ?_ (hzp _)
    rw [hz]; dsimp only
    refine div_le_div_of_nonneg_left hpi.le (by positivity) ?_
    push_cast; nlinarith
  · simp only [mul_div_assoc, div_self hH.ne', mul_one, Real.sin_pi]

/-- **Section A.1.** If `1/ρ_i ≤ i + 1` and `μ_i = (1/(i+1) + 1/(i+2))/2`, the least positive zero is
at most `π / (2 H_M)`. -/
theorem least_zero_le {ρ μ : ℕ → ℝ} {M : ℕ} (hM : 2 ≤ M) (hρ : ∀ i < M, 0 < ρ i)
    (hρ' : ∀ i < M, 1 / ρ i ≤ i + 1)
    (hμ : ∀ i < M, μ i = (1 / ((i : ℝ) + 1) + 1 / ((i : ℝ) + 2)) / 2) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ w, 0 < w → sZ ρ μ w M = 0 → g ≤ w) : g ≤ Real.pi / (2 * hn M) := by
  have hpi := Real.pi_pos
  have hH := hn_pos (show 0 < M by omega)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun i => Real.pi * hn i / (2 * hn M) := ⟨_, rfl⟩
  have ht0 : t 0 = 0 := by rw [ht]; simp
  have hstep : ∀ i, t (i + 1) - t i = Real.pi / (2 * hn M) * (1 / ((i : ℝ) + 1)) := fun i => by
    rw [ht]; dsimp only; rw [hn_succ]; field_simp; ring
  have hray := rayleigh (Y := fun i => Real.sin (t i)) (by omega) hρ
    (fun i hi => by rw [hμ i hi]; positivity) hg h (by simp [ht0])
  -- the numerator
  have hnum : ∑ i ∈ range M, (Real.sin (t (i + 1)) - Real.sin (t i)) ^ 2 / ρ i ≤
      (Real.pi / (2 * hn M)) ^ 2 * (hn M / 2) := by
    have h1 : ∀ i ∈ range M, (Real.sin (t (i + 1)) - Real.sin (t i)) ^ 2 / ρ i ≤
        Real.pi / (2 * hn M) * ((t (i + 1) / 2 + Real.sin (2 * t (i + 1)) / 4) -
          (t i / 2 + Real.sin (2 * t i) / 4)) := by
      intro i hi
      have hs := hstep i
      have hlt : t i < t (i + 1) := by
        have : 0 < t (i + 1) - t i := by rw [hs]; positivity
        linarith
      have h2 := sin_sub_sq_le hlt
      have h3 : 0 ≤ (t (i + 1) - t i) * ((t (i + 1) - t i) / 2 +
        (Real.sin (2 * t (i + 1)) - Real.sin (2 * t i)) / 4) := (sq_nonneg _).trans h2
      calc _ = (Real.sin (t (i + 1)) - Real.sin (t i)) ^ 2 * (1 / ρ i) := by ring
        _ ≤ ((t (i + 1) - t i) * ((t (i + 1) - t i) / 2 +
          (Real.sin (2 * t (i + 1)) - Real.sin (2 * t i)) / 4)) * (i + 1) :=
            mul_le_mul h2 (hρ' i (mem_range.1 hi)) (by have := hρ i (mem_range.1 hi); positivity) h3
        _ = ((i + 1) * (t (i + 1) - t i)) * ((t (i + 1) - t i) / 2 +
          (Real.sin (2 * t (i + 1)) - Real.sin (2 * t i)) / 4) := by ring
        _ = _ := by
          have : ((i : ℝ) + 1) * (t (i + 1) - t i) = Real.pi / (2 * hn M) := by rw [hs]; field_simp
          rw [this]; ring
    refine (sum_le_sum h1).trans (le_of_eq ?_)
    rw [← mul_sum, sum_range_sub (fun i => t i / 2 + Real.sin (2 * t i) / 4), ht0]
    have : 2 * t M = Real.pi := by rw [ht]; field_simp
    rw [this, Real.sin_pi, show t M = Real.pi / 2 by linarith]
    simp
    field_simp
  -- the denominator
  have hden : hn M / 2 ≤ ∑ i ∈ range M, μ i * Real.sin (t (i + 1)) ^ 2 := by
    have hT := trapezoid_cos hM
    have e : ∀ i, Real.cos (Real.pi * hn i / hn M) = 1 - 2 * Real.sin (t i) ^ 2 := fun i => by
      have : Real.pi * hn i / hn M = 2 * t i := by rw [ht]; field_simp
      rw [this, Real.cos_two_mul, Real.sin_sq]; ring
    simp only [e] at hT
    have h1 : ∑ i ∈ range M, 1 / ((i : ℝ) + 1) * (1 - 2 * Real.sin (t i) ^ 2 +
        (1 - 2 * Real.sin (t (i + 1)) ^ 2)) = 2 * hn M - 2 * (∑ i ∈ range M, 1 / ((i : ℝ) + 1) *
          Real.sin (t i) ^ 2 + ∑ i ∈ range M, 1 / ((i : ℝ) + 1) * Real.sin (t (i + 1)) ^ 2) := by
      rw [hn, ← sum_add_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have h2 : ∑ i ∈ range M, 1 / ((i : ℝ) + 1) * Real.sin (t i) ^ 2 ≤
        ∑ i ∈ range M, 1 / ((i : ℝ) + 2) * Real.sin (t (i + 1)) ^ 2 := by
      have a := sum_range_succ (fun i : ℕ => 1 / ((i : ℝ) + 1) * Real.sin (t i) ^ 2) M
      have b := sum_range_succ' (fun i : ℕ => 1 / ((i : ℝ) + 1) * Real.sin (t i) ^ 2) M
      have c : 0 ≤ 1 / ((M : ℝ) + 1) * Real.sin (t M) ^ 2 := by positivity
      have d : ∑ i ∈ range M, 1 / (((i + 1 : ℕ) : ℝ) + 1) * Real.sin (t (i + 1)) ^ 2 =
          ∑ i ∈ range M, 1 / ((i : ℝ) + 2) * Real.sin (t (i + 1)) ^ 2 :=
        sum_congr rfl fun i _ => by push_cast; congr 2; ring
      rw [d, ht0] at b
      simp at b a c d ⊢
      linarith
    have h3 : ∑ i ∈ range M, μ i * Real.sin (t (i + 1)) ^ 2 =
        (∑ i ∈ range M, 1 / ((i : ℝ) + 1) * Real.sin (t (i + 1)) ^ 2 +
          ∑ i ∈ range M, 1 / ((i : ℝ) + 2) * Real.sin (t (i + 1)) ^ 2) / 2 := by
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun i hi => by rw [hμ i (mem_range.1 hi)]; ring
    rw [h1] at hT
    rw [h3]; linarith
  have h4 := (mul_le_mul_of_nonneg_left hden (sq_nonneg g)).trans (hray.trans hnum)
  exact le_of_sq_le_sq (le_of_mul_le_mul_right h4 (by positivity)) (by positivity)

/-- `(M + 1) log M < M H_M`. -/
lemma log_lt_hn {M : ℕ} (hM : 2 ≤ M) : ((M : ℝ) + 1) * Real.log M < M * hn M := by
  have hM' : (0 : ℝ) < M := by positivity
  have h1 : 1 / 2 < hn M - Real.log M := by
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' M
    rw [Real.eulerMascheroniSeq', ite_eq_right (by omega), ← hn_eq] at h
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have h2 : Real.log M ≤ M / 2 := by
    have h3 : Real.log M = 2 * Real.log √M := by rw [Real.log_sqrt hM'.le]; ring
    have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hM')
    nlinarith [Real.sq_sqrt hM'.le, sq_nonneg (√(M : ℝ) - 2)]
  nlinarith

end SharpHalfGap
