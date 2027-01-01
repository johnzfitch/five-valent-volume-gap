/-
"The Three Pairings on One State" (`pairings.tex`), the wave: the limit of the scalar products of two explicit waves (`wave_limit`), after a choice of signs (`sgn`).
-/
import ThreePairings.WaveGrid
import ThreePairings.WaveRefl

namespace ThreePairings.Wave

open HalfStrip ConservedQuantity ConservedQuantity.Middle TwoReflections TwoReflections.Mode Finset Filter Topology MeasureTheory
open VolumeGap hiding ph ph_mul

/-- The integral of `e^{iθt}` from `0` to `c`. -/
noncomputable def itg (c θ : ℝ) : ℂ := ∫ t in (0 : ℝ)..c, Complex.exp ((θ * t : ℝ) * Complex.I)

lemma itg_pair (c θ : ℝ) : itg c θ + itg c (-θ) = 2 * ((∫ t in (0 : ℝ)..c, Real.cos (θ * t) : ℝ) : ℂ) := by
  unfold itg
  rw [← intervalIntegral.integral_add ((cont_exp θ).intervalIntegrable _ _) ((cont_exp (-θ)).intervalIntegrable _ _), ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Complex.ofReal_cos, Complex.two_cos]
  congr 2; push_cast; ring

/-- `e^{iπx}`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp ((Real.pi * x : ℝ) * Complex.I)

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma ee_neg (x : ℝ) : (starRingEnd ℂ) (ee x) = ee (-x) := by
  unfold ee; rw [← Complex.exp_conj]; congr 1; rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
lemma ee_nat (n : ℕ) : ee n = (-1) ^ n := by
  unfold ee
  rw [show ((Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I = n * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
lemma ee_neg_nat (n : ℕ) : ee (-n) = (-1) ^ n := by rw [← ee_neg, ee_nat, map_pow, map_neg, map_one]
lemma ee_two : ee 2 = 1 := by have := ee_nat 2; norm_num at this; exact this
lemma ee_neg_two : ee (-2) = 1 := by have := ee_neg_nat 2; norm_num at this; exact this

/-- The coefficients of the wave in the limit. -/
lemma coef_limit {S R : ℕ} {lam : ℤ} {a g : ℝ} (ha : Tendsto (Right.reflRight S lam R) (𝓝[>] 0) (𝓝 (a : ℂ))) {M p : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    (hp : ∀ᶠ b in atTop, 0 < p b) (hg : Tendsto (fun b => p b * Real.log (M b)) atTop (𝓝 (Real.pi * g))) :
    Tendsto (fun b => alphaW S R lam (p b) (M b)) atTop (𝓝 (a * ee g)) ∧ Tendsto (fun b => betaW (p b) (M b)) atTop (𝓝 (-ee (-g))) := by
  have hL := Real.tendsto_log_atTop.comp hM
  have p0 : Tendsto p atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hp⟩
    have h := hg.div_atTop hL
    refine h.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with b hb
    exact mul_div_cancel_right₀ _ (ne_of_gt hb)
  have e1 : ∀ s : ℝ, Tendsto (fun b => ph (s * p b) (Real.log (M b))) atTop (𝓝 (ee (-s * g))) := fun s => by
    have hc : Continuous fun x : ℝ => Complex.exp ((-s * x : ℝ) * Complex.I) := by fun_prop
    have h := (hc.tendsto _).comp hg
    have e : ee (-s * g) = Complex.exp ((-s * (Real.pi * g) : ℝ) * Complex.I) := by unfold ee; congr 2; push_cast; ring
    rw [e]
    refine h.congr fun b => ?_
    dsimp only [Function.comp]
    unfold ph; congr 1; push_cast; ring
  constructor
  · have h := (ha.comp p0).mul (e1 (-1))
    rw [neg_neg, one_mul] at h
    refine h.congr fun b => ?_
    unfold alphaW; rw [neg_one_mul]; rfl
  · have h := (e1 1).neg
    rw [neg_one_mul] at h
    refine h.congr fun b => ?_
    unfold betaW; rw [one_mul]

/-- The integral of the product along the cut `M ^ c`, divided by `log M`. -/
lemma lint_limit {M ω : ℕ → ℝ} {θ : ℝ} (hM : Tendsto M atTop atTop) (hω : Tendsto (fun b => ω b * Real.log (M b)) atTop (𝓝 θ)) (c : ℝ) :
    Tendsto (fun b => ((Real.log (M b))⁻¹ : ℝ) * lint (ω b) (M b ^ c)) atTop (𝓝 (itg c θ)) := by
  refine (((integral_cont c).tendsto θ).comp hω).congr' ?_
  filter_upwards [hM.eventually_gt_atTop 1] with b hb
  rw [lint_rpow _ hb, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.log_pos hb).ne', Complex.ofReal_one, one_mul]; rfl

/-- The sums over the columns. -/
lemma col_sums {S R R' : ℕ} (h : 0 < R ∧ R ≤ S ∧ R % 2 = S % 2) (h' : 0 < R' ∧ R' ≤ S ∧ R' % 2 = S % 2) (k : ℕ) :
    ∑ n ∈ range (S + 1), ((-1 : ℝ) ^ k) ^ n * (colN S R n * colN S R' n) = if R = R' ∧ Even k then kappa S R else 0 := by
  by_cases hne : R = R'
  · subst hne
    rcases Nat.even_or_odd k with hk | hk
    · rw [ite_eq_left ⟨rfl, hk⟩, hk.neg_one_pow]
      unfold kappa
      refine sum_congr rfl fun n _ => ?_
      unfold colN
      have : (√(S.choose n : ℝ))⁻¹ * (√(S.choose n))⁻¹ = (S.choose n : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      rw [one_pow, one_mul, div_eq_mul_inv, ← this]; ring
    · rw [ite_eq_right fun h1 => (Nat.not_even_iff_odd.2 hk) h1.2, hk.neg_one_pow, ← col_orth h.1 h.2.1 h.2.2]
      exact sum_congr rfl fun n _ => by ring
  · rw [ite_eq_right fun h1 => hne h1.1]
    refine col_orth_ne h.2.1 h.2.2 h'.2.1 h'.2.2 hne ?_ h.1
    rcases Nat.even_or_odd k with hk | hk
    · exact Or.inl hk.neg_one_pow
    · exact Or.inr hk.neg_one_pow

/-- The sign of the vector at the record `(R, j)` and the sign `(-1)^k` of the level: `a` is the reflection coefficient at zero. -/
noncomputable def sgn (a : ℝ) (δ j k : ℕ) : ℝ := (-1) ^ j * (if Even k then 1 else -(a * (-1) ^ δ))

lemma sgn_sq {a : ℝ} (ha : a = 1 ∨ a = -1) (δ j k : ℕ) : sgn a δ j k = 1 ∨ sgn a δ j k = -1 := by
  unfold sgn
  rcases neg_one_pow_eq_or ℝ j with h1 | h1 <;> rcases neg_one_pow_eq_or ℝ δ with h2 | h2 <;> rcases ha with rfl | rfl <;> split_ifs <;> simp [h1, h2]

/-- The normalised sum over the columns. -/
noncomputable def nsum (S R R' : ℕ) (lam : ℤ) (p p' M : ℝ) (k : ℕ) (c : ℝ) : ℂ :=
  (((√(2 * kappa S R * Real.log M))⁻¹ * (√(2 * kappa S R' * Real.log M))⁻¹ : ℝ) : ℂ) * ∑ n ∈ range (S + 1), ((((-1 : ℝ) ^ k) ^ n * (colN S R n * colN S R' n) : ℝ) : ℂ) *
    prodI p p' (alphaW S R lam p M) (betaW p M) (alphaW S R' lam p' M) (betaW p' M) ((-1) ^ n) (M ^ c)

/-- **The limit of the scalar products.** -/
theorem wave_limit {S R R' : ℕ} {lam : ℤ} (h : 0 < R ∧ R ≤ S ∧ R % 2 = S % 2) (h' : 0 < R' ∧ R' ≤ S ∧ R' % 2 = S % 2) {a : ℕ → ℝ} (ha1 : ∀ R, a R = 1 ∨ a R = -1)
    (ha : ∀ R, 0 < R → Tendsto (Right.reflRight S lam R) (𝓝[>] 0) (𝓝 (a R : ℂ))) {M p p' : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    (hp : ∀ᶠ b in atTop, 0 < p b) (hp' : ∀ᶠ b in atTop, 0 < p' b) (δ : ℕ → ℕ) (j j' : ℕ)
    (hg : Tendsto (fun b => p b * Real.log (M b)) atTop (𝓝 (Real.pi * (j + 1 - δ R / 2))))
    (hg' : Tendsto (fun b => p' b * Real.log (M b)) atTop (𝓝 (Real.pi * (j' + 1 - δ R' / 2)))) (k k' : ℕ) (c : ℝ) :
    Tendsto (fun b => ((sgn (a R) (δ R) j k * sgn (a R') (δ R') j' k' : ℝ) : ℂ) * nsum S R R' lam (p b) (p' b) (M b) (k + k') c) atTop
      (𝓝 ((if R = R' then ∫ t in (0 : ℝ)..c, Real.cos (Real.pi * ((-1) ^ k * (j + 1 - δ R / 2) - (-1) ^ k' * (j' + 1 - δ R' / 2)) * t) else 0 : ℝ) : ℂ)) := by
  have split : ∀ b, nsum S R R' lam (p b) (p' b) (M b) (k + k') c = (((√(2 * kappa S R * Real.log (M b)))⁻¹ * (√(2 * kappa S R' * Real.log (M b)))⁻¹ : ℝ) : ℂ) *
      (((if R = R' ∧ Even (k + k') then kappa S R else 0 : ℝ) : ℂ) * ((starRingEnd ℂ) (alphaW S R lam (p b) (M b)) * alphaW S R' lam (p' b) (M b) * lint (p b - p' b) (M b ^ c) +
        (starRingEnd ℂ) (betaW (p b) (M b)) * betaW (p' b) (M b) * lint (-(p b - p' b)) (M b ^ c)) +
      ((if R = R' ∧ Even (k + k' + 1) then kappa S R else 0 : ℝ) : ℂ) * ((starRingEnd ℂ) (alphaW S R lam (p b) (M b)) * betaW (p' b) (M b) * lint (p b + p' b) (M b ^ c) +
        (starRingEnd ℂ) (betaW (p b) (M b)) * alphaW S R' lam (p' b) (M b) * lint (-(p b + p' b)) (M b ^ c))) := fun b => by
    unfold nsum prodI
    rw [← col_sums h h' (k + k'), ← col_sums h h' (k + k' + 1)]
    congr 1
    push_cast
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [pow_succ, mul_pow]; ring
  by_cases hR : R = R'
  swap
  · simp only [split, ite_eq_right hR, ite_eq_right fun h1 : R = R' ∧ _ => hR h1.1]
    simp
  subst hR
  have hL := Real.tendsto_log_atTop.comp hM
  have hκ := kappa_pos S R
  obtain ⟨c1, c2⟩ := coef_limit (ha R h.1) hM hp hg
  obtain ⟨c1', c2'⟩ := coef_limit (ha R h.1) hM hp' hg'
  have conj {f : ℕ → ℂ} {z : ℂ} (hf : Tendsto f atTop (𝓝 z)) : Tendsto (fun b => (starRingEnd ℂ) (f b)) atTop (𝓝 ((starRingEnd ℂ) z)) := (Complex.continuous_conj.tendsto z).comp hf
  have norm : ∀ᶠ b in atTop, (√(2 * kappa S R * Real.log (M b)))⁻¹ * (√(2 * kappa S R * Real.log (M b)))⁻¹ * kappa S R = 1 / 2 * (Real.log (M b))⁻¹ := by
    filter_upwards [hL.eventually_gt_atTop 0] with b hb
    have hb' : 0 < Real.log (M b) := hb
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]; field_simp
  have haa : (a R : ℂ) * a R = 1 := by rcases ha1 R with h1 | h1 <;> rw [h1] <;> norm_num
  have sq : ∀ n : ℕ, ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  rcases Nat.even_or_odd (k + k') with hk | hk
  · -- equal signs
    have hodd : ¬ Even (k + k' + 1) := Nat.not_even_iff_odd.2 hk.add_one
    have w1 : Tendsto (fun b => (p b - p' b) * Real.log (M b)) atTop (𝓝 (Real.pi * (j - j'))) := by
      have := hg.sub hg'
      refine (this.congr fun b => by ring).trans_eq ?_
      congr 1; ring
    have w2 : Tendsto (fun b => -(p b - p' b) * Real.log (M b)) atTop (𝓝 (-(Real.pi * (j - j')))) := w1.neg.congr fun b => by ring
    have main := ((((conj c1).mul c1').mul (lint_limit hM w1 c)).add (((conj c2).mul c2').mul (lint_limit hM w2 c))).const_mul
      (((sgn (a R) (δ R) j k * sgn (a R) (δ R) j' k' : ℝ) : ℂ) * (1 / 2))
    have hs : ((sgn (a R) (δ R) j k * sgn (a R) (δ R) j' k' : ℝ) : ℂ) = (-1) ^ j * (-1) ^ j' := by
      unfold sgn
      have := sq (δ R)
      rcases Nat.even_or_odd k with h1 | h1
      · rw [ite_eq_left h1, ite_eq_left ((Nat.even_add.1 hk).1 h1)]; push_cast; ring
      · have h2 : ¬ Even k' := fun h3 => (Nat.not_even_iff_odd.2 h1) ((Nat.even_add.1 hk).2 h3)
        rw [ite_eq_right (Nat.not_even_iff_odd.2 h1), ite_eq_right h2]; push_cast
        linear_combination ((-1 : ℂ) ^ j * (-1) ^ j' * (a R * a R)) * this + ((-1 : ℂ) ^ j * (-1) ^ j') * haa
    have hcos : ∫ t in (0 : ℝ)..c, Real.cos (Real.pi * ((-1) ^ k * (j + 1 - δ R / 2) - (-1) ^ k' * (j' + 1 - δ R / 2)) * t) = ∫ t in (0 : ℝ)..c, Real.cos (Real.pi * (j - j') * t) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rcases Nat.even_or_odd k with h1 | h1
      · rw [h1.neg_one_pow, ((Nat.even_add.1 hk).1 h1).neg_one_pow]; congr 1; ring
      · have h2 : Odd k' := Nat.not_even_iff_odd.1 fun h3 => (Nat.not_even_iff_odd.2 h1) ((Nat.even_add.1 hk).2 h3)
        rw [h1.neg_one_pow, h2.neg_one_pow, ← Real.cos_neg]; congr 1; ring
    rw [ite_eq_left rfl, hcos]
    have lim : ((sgn (a R) (δ R) j k * sgn (a R) (δ R) j' k' : ℝ) : ℂ) * (1 / 2) * ((starRingEnd ℂ) (a R * ee (j + 1 - δ R / 2)) * (a R * ee (j' + 1 - δ R / 2)) * itg c (Real.pi * (j - j')) +
        (starRingEnd ℂ) (-ee (-(j + 1 - δ R / 2))) * -ee (-(j' + 1 - δ R / 2)) * itg c (-(Real.pi * (j - j')))) =
          ((∫ t in (0 : ℝ)..c, Real.cos (Real.pi * (j - j') * t) : ℝ) : ℂ) := by
      have q1 : ee (-(j + 1 - δ R / 2)) * ee (j' + 1 - δ R / 2) = (-1) ^ j * (-1) ^ j' := by
        rw [← ee_add, ← ee_neg_nat j, ← ee_nat j', ← ee_add]; congr 1; ring
      have q2 : ee (j + 1 - δ R / 2) * ee (-(j' + 1 - δ R / 2)) = (-1) ^ j * (-1) ^ j' := by
        rw [← ee_add, ← ee_nat j, ← ee_neg_nat j', ← ee_add]; congr 1; ring
      have q3 := itg_pair c (Real.pi * (j - j'))
      rw [hs, map_mul, map_neg, ee_neg, ee_neg, neg_neg, Complex.conj_ofReal]
      have q4 : ((a R : ℂ) * ee (-(j + 1 - δ R / 2))) * (a R * ee (j' + 1 - δ R / 2)) = (-1) ^ j * (-1) ^ j' := by linear_combination (a R * a R : ℂ) * q1 + ((-1 : ℂ) ^ j * (-1) ^ j') * haa
      rw [q4, neg_mul_neg, q2]
      linear_combination (1 / 2 * (((-1 : ℂ) ^ j * (-1) ^ j) * ((-1) ^ j' * (-1) ^ j'))) * q3 +
        (((∫ t in (0 : ℝ)..c, Real.cos (Real.pi * (j - j') * t) : ℝ) : ℂ)) * (((-1 : ℂ) ^ j' * (-1) ^ j') * sq j + sq j')
    rw [← lim]
    refine main.congr' ?_
    filter_upwards [norm] with b hb
    have hb' := congrArg (fun x : ℝ => (x : ℂ)) hb
    push_cast at hb'
    rw [split, ite_eq_left ⟨rfl, hk⟩, ite_eq_right fun h1 => hodd h1.2]
    push_cast
    linear_combination (-(sgn (a R) (δ R) j k * sgn (a R) (δ R) j' k' : ℂ) * ((starRingEnd ℂ) (alphaW S R lam (p b) (M b)) * alphaW S R lam (p' b) (M b) * lint (p b - p' b) (M b ^ c) +
        (starRingEnd ℂ) (betaW (p b) (M b)) * betaW (p' b) (M b) * lint (-(p b - p' b)) (M b ^ c))) * hb'
  · -- opposite signs
    have heven : Even (k + k' + 1) := hk.add_one
    have w1 : Tendsto (fun b => (p b + p' b) * Real.log (M b)) atTop (𝓝 (Real.pi * (j + j' + 2 - δ R))) := by
      have := hg.add hg'
      refine (this.congr fun b => by ring).trans_eq ?_
      congr 1; ring
    have w2 : Tendsto (fun b => -(p b + p' b) * Real.log (M b)) atTop (𝓝 (-(Real.pi * (j + j' + 2 - δ R)))) := w1.neg.congr fun b => by ring
    have main := ((((conj c1).mul c2').mul (lint_limit hM w1 c)).add (((conj c2).mul c1').mul (lint_limit hM w2 c))).const_mul
      (((sgn (a R) (δ R) j k * sgn (a R) (δ R) j' k' : ℝ) : ℂ) * (1 / 2))
    have hs : ((sgn (a R) (δ R) j k * sgn (a R) (δ R) j' k' : ℝ) : ℂ) = -((-1) ^ j * (-1) ^ j' * (a R * (-1) ^ δ R)) := by
      unfold sgn
      rcases Nat.even_or_odd k with h1 | h1
      · have h2 : ¬ Even k' := fun h3 => (Nat.not_even_iff_odd.2 hk) (h1.add h3)
        rw [ite_eq_left h1, ite_eq_right h2]; push_cast; ring
      · have h2 : Even k' := by by_contra h3; exact (Nat.not_even_iff_odd.2 hk) (h1.add_odd (Nat.not_even_iff_odd.1 h3))
        rw [ite_eq_right (Nat.not_even_iff_odd.2 h1), ite_eq_left h2]; push_cast; ring
    have hcos : ∫ t in (0 : ℝ)..c, Real.cos (Real.pi * ((-1) ^ k * (j + 1 - δ R / 2) - (-1) ^ k' * (j' + 1 - δ R / 2)) * t) = ∫ t in (0 : ℝ)..c, Real.cos (Real.pi * (j + j' + 2 - δ R) * t) := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rcases Nat.even_or_odd k with h1 | h1
      · have h2 : Odd k' := Nat.not_even_iff_odd.1 fun h3 => (Nat.not_even_iff_odd.2 hk) (h1.add h3)
        rw [h1.neg_one_pow, h2.neg_one_pow]; congr 1; ring
      · have h2 : Even k' := by by_contra h3; exact (Nat.not_even_iff_odd.2 hk) (h1.add_odd (Nat.not_even_iff_odd.1 h3))
        rw [h1.neg_one_pow, h2.neg_one_pow, ← Real.cos_neg]; congr 1; ring
    rw [ite_eq_left rfl, hcos]
    have lim : ((sgn (a R) (δ R) j k * sgn (a R) (δ R) j' k' : ℝ) : ℂ) * (1 / 2) * ((starRingEnd ℂ) (a R * ee (j + 1 - δ R / 2)) * -ee (-(j' + 1 - δ R / 2)) * itg c (Real.pi * (j + j' + 2 - δ R)) +
        (starRingEnd ℂ) (-ee (-(j + 1 - δ R / 2))) * (a R * ee (j' + 1 - δ R / 2)) * itg c (-(Real.pi * (j + j' + 2 - δ R)))) =
          ((∫ t in (0 : ℝ)..c, Real.cos (Real.pi * (j + j' + 2 - δ R) * t) : ℝ) : ℂ) := by
      have q1 : ee (-(j + 1 - δ R / 2)) * ee (-(j' + 1 - δ R / 2)) = (-1) ^ j * (-1) ^ j' * (-1) ^ δ R := by
        rw [← ee_add, ← ee_neg_nat j, ← ee_neg_nat j', ← ee_nat (δ R), ← ee_add, ← ee_add, ← mul_one (ee (-(j : ℝ) + -(j' : ℝ) + (δ R : ℝ))), ← ee_neg_two, ← ee_add]; congr 1; ring
      have q2 : ee (j + 1 - δ R / 2) * ee (j' + 1 - δ R / 2) = (-1) ^ j * (-1) ^ j' * (-1) ^ δ R := by
        rw [← ee_add, ← ee_nat j, ← ee_nat j', ← ee_neg_nat (δ R), ← ee_add, ← ee_add, ← mul_one (ee ((j : ℝ) + (j' : ℝ) + -(δ R : ℝ))), ← ee_two, ← ee_add]; congr 1; ring
      have q3 := itg_pair c (Real.pi * (j + j' + 2 - δ R))
      rw [hs, map_mul, map_neg, ee_neg, ee_neg, neg_neg, Complex.conj_ofReal]
      have q4 : ((a R : ℂ) * ee (-(j + 1 - δ R / 2))) * -ee (-(j' + 1 - δ R / 2)) = -(a R * ((-1) ^ j * (-1) ^ j' * (-1) ^ δ R)) := by linear_combination (-(a R) : ℂ) * q1
      have q5 : -ee (j + 1 - δ R / 2) * ((a R : ℂ) * ee (j' + 1 - δ R / 2)) = -(a R * ((-1) ^ j * (-1) ^ j' * (-1) ^ δ R)) := by linear_combination (-(a R) : ℂ) * q2
      rw [q4, q5]
      have big : ((-1 : ℂ) ^ j * (-1) ^ j' * (a R * (-1) ^ δ R)) * (a R * ((-1) ^ j * (-1) ^ j' * (-1) ^ δ R)) = 1 := by
        have e : ((-1 : ℂ) ^ j * (-1) ^ j' * (a R * (-1) ^ δ R)) * (a R * ((-1) ^ j * (-1) ^ j' * (-1) ^ δ R)) =
          ((-1 : ℂ) ^ j * (-1) ^ j) * ((-1) ^ j' * (-1) ^ j') * ((-1) ^ δ R * (-1) ^ δ R) * (a R * a R) := by ring
        rw [e, sq, sq, sq, haa]; norm_num
      linear_combination (1 / 2 * (itg c (Real.pi * (j + j' + 2 - δ R)) + itg c (-(Real.pi * (j + j' + 2 - δ R))))) * big + 1 / 2 * q3
    rw [← lim]
    refine main.congr' ?_
    filter_upwards [norm] with b hb
    have hb' := congrArg (fun x : ℝ => (x : ℂ)) hb
    push_cast at hb'
    rw [split, ite_eq_right fun h1 => (Nat.not_even_iff_odd.2 hk) h1.2, ite_eq_left ⟨rfl, heven⟩]
    push_cast
    linear_combination (-(sgn (a R) (δ R) j k * sgn (a R) (δ R) j' k' : ℂ) * ((starRingEnd ℂ) (alphaW S R lam (p b) (M b)) * betaW (p' b) (M b) * lint (p b + p' b) (M b ^ c) +
        (starRingEnd ℂ) (betaW (p b) (M b)) * alphaW S R lam (p' b) (M b) * lint (-(p b + p' b)) (M b ^ c))) * hb'

end ThreePairings.Wave
