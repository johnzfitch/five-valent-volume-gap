/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the standing waves are analytic in the energy, and the estimate against the free wave at `y = ∞`.
-/
import ZeroWaves.WaveFun

namespace ZeroWaves.Est

open Complex Set Filter Topology ZeroWaves.H ZeroWaves.Lift ZeroWaves.Fam ZeroWaves.Fun ZeroWaves.Coeff ZeroWaves.Ser MeasureTheory

variable {E : End} {R : ℕ} {θ : ℝ → ℝ}

theorem analytic (H : Good E R θ) {l} (hl : Rch l) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) :
    AnalyticAt ℝ (fun σ => Fs (pa E) R θ l σ (y, t)) σ ∧ AnalyticAt ℝ (fun σ => Gs (pa E) R θ l σ (y, t)) σ := by
  have h1 := KK_an H.pos H.hol H.gate hl (ok_rad hy) t σ
  have h2 := KK_an H.pos H.hol H.gate hl (ok_rad hy) (-t) σ
  exact ⟨analyticAt_const.mul ((h2.sub h1).div_const), analyticAt_const.mul ((h1.add h2).div_const)⟩

/-- The difference to the free family. -/
noncomputable def Del (E : End) (R : ℕ) (θ : ℝ → ℝ) (N : ℕ) (σ : ℝ) (l : List (ℂ × ℕ × ℕ)) (y t : ℝ) : ℝ :=
  iteratedDeriv N (fun s => KK (pa E) R θ l y t s - KK 0 R θ l y t s) σ

theorem cd0 (H : Good E R θ) {l} (hl : Rch l) (y t σ : ℝ) (N : ℕ) : ContDiffAt ℝ N (KK 0 R θ l y t) σ :=
  (KK_an H.pos H.hol gate_zero hl (ok_zero y) t σ).contDiffAt

theorem cda (H : Good E R θ) {l} (hl : Rch l) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) (N : ℕ) : ContDiffAt ℝ N (KK (pa E) R θ l y t) σ :=
  (KK_an H.pos H.hol H.gate hl (ok_rad hy) t σ).contDiffAt

theorem Del_t (H : Good E R θ) {l} (hl : Rch l) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) (N : ℕ) : HasDerivAt (Del E R θ N σ l y) (Del E R θ N σ (Dt l) y t) t := by
  have e : ∀ l, Rch l → ∀ t, Del E R θ N σ l y t = iteratedDeriv N (KK (pa E) R θ l y t) σ - iteratedDeriv N (KK 0 R θ l y t) σ := fun l hl t =>
    iteratedDeriv_sub (cda H hl hy t σ N) (cd0 H hl y t σ N)
  rw [e _ (.t hl), show Del E R θ N σ l y = _ from funext (e l hl)]
  exact (KK_t H.pos H.hol H.gate hl (ok_rad hy) t σ N).sub (KK_t H.pos H.hol gate_zero hl (ok_zero y) t σ N)

/-- The two components of the difference. -/
theorem diff_eq (H : Good E R θ) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) (N : ℕ) :
    iteratedDeriv N (fun s => Fs (pa E) R θ l0 s (y, t) - (freeWave R s (θ s)).1 (y, t)) σ = cst / 2 * (Del E R θ N σ l0 y (-t) - Del E R θ N σ l0 y t) ∧
    iteratedDeriv N (fun s => Gs (pa E) R θ l0 s (y, t) - (freeWave R s (θ s)).2 (y, t)) σ = cst / 2 * (Del E R θ N σ l0 y t + Del E R θ N σ l0 y (-t)) := by
  have hθ : DifferentiableAt ℝ θ 0 := (H.hol.analyticAt 0).differentiableAt
  have c : ∀ t, ContDiffAt ℝ N (fun s => KK (pa E) R θ l0 y t s - KK 0 R θ l0 y t s) σ := fun t => (cda H .base hy t σ N).sub (cd0 H .base y t σ N)
  constructor
  · simp_rw [← Fs0 R θ hθ]
    have : (fun s => Fs (pa E) R θ l0 s (y, t) - Fs 0 R θ l0 s (y, t)) =
        fun s => cst / 2 * (((fun s => KK (pa E) R θ l0 y (-t) s - KK 0 R θ l0 y (-t) s) - fun s => KK (pa E) R θ l0 y t s - KK 0 R θ l0 y t s) s) := by
      funext s; simp only [Fs, Pi.sub_apply]; ring
    rw [this]
    exact (iteratedDeriv_const_mul _ ((c _).sub (c _))).trans (congrArg _ (iteratedDeriv_sub (c _) (c _)))
  · simp_rw [← Gs0 R θ hθ]
    have : (fun s => Gs (pa E) R θ l0 s (y, t) - Gs 0 R θ l0 s (y, t)) =
        fun s => cst / 2 * (((fun s => KK (pa E) R θ l0 y t s - KK 0 R θ l0 y t s) + fun s => KK (pa E) R θ l0 y (-t) s - KK 0 R θ l0 y (-t) s) s) := by
      funext s; simp only [Gs, Pi.add_apply]; ring
    rw [this]
    exact (iteratedDeriv_const_mul _ ((c _).add (c _))).trans (congrArg _ (iteratedDeriv_add (c _) (c _)))

theorem sq_bound {x B : ℝ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

/-- Pointwise bounds of the difference and its derivative in the angle. -/
theorem point (H : Good E R θ) (N : ℕ) (S : ℝ) : ∃ C, 0 ≤ C ∧ ∀ σ ∈ Icc (-S) S, ∀ y ≥ 1, ∀ t,
    |iteratedDeriv N (fun s => Fs (pa E) R θ l0 s (y, t) - (freeWave R s (θ s)).1 (y, t)) σ| ≤ C * Real.exp (-(3 / 4 * y)) ∧
    |iteratedDeriv N (fun s => Gs (pa E) R θ l0 s (y, t) - (freeWave R s (θ s)).2 (y, t)) σ| ≤ C * Real.exp (-(3 / 4 * y)) ∧
    |dt (fun p => iteratedDeriv N (fun s => Fs (pa E) R θ l0 s p - (freeWave R s (θ s)).1 p) σ) (y, t)| ≤ C * Real.exp (-(3 / 4 * y)) ∧
    |dt (fun p => iteratedDeriv N (fun s => Gs (pa E) R θ l0 s p - (freeWave R s (θ s)).2 p) σ) (y, t)| ≤ C * Real.exp (-(3 / 4 * y)) := by
  have h1 : (1 : ℝ) ∈ E.rad := rad_pos one_pos
  obtain ⟨C, hC, b⟩ := Fam.bounds H.pos H.hol H.gate .base (ok_rad h1) N S
  obtain ⟨C', hC', b'⟩ := Fam.bounds H.pos H.hol H.gate (.t .base) (ok_rad h1) N S
  have hc : 0 ≤ cst := Real.sqrt_nonneg _
  refine ⟨cst * (C + C'), by positivity, fun σ hσ y hy t => ?_⟩
  have hyr := rad_up h1 hy
  have he : Real.exp (|y| / 4) * Real.exp (-y) = Real.exp (-(3 / 4 * y)) := by
    rw [abs_of_nonneg (by linarith), ← Real.exp_add]; congr 1; ring
  have d0 : ∀ t, |Del E R θ N σ l0 y t| ≤ (C + C') * Real.exp (-(3 / 4 * y)) := fun t => by
    have := (b y hy t σ hσ).2
    rw [he] at this
    exact this.trans (by gcongr; linarith)
  have d1 : ∀ t, |Del E R θ N σ (Dt l0) y t| ≤ (C + C') * Real.exp (-(3 / 4 * y)) := fun t => by
    have := (b' y hy t σ hσ).2
    rw [he] at this
    exact this.trans (by gcongr; linarith)
  have two : ∀ u v B : ℝ, |u| ≤ B → |v| ≤ B → |cst / 2 * (u - v)| ≤ cst * B ∧ |cst / 2 * (u + v)| ≤ cst * B := fun u v B hu hv => by
    have k1 := abs_sub u v
    have k2 := abs_add_le u v
    constructor <;> rw [abs_mul, abs_of_nonneg (by positivity)] <;> nlinarith
  have e1 : (fun t => iteratedDeriv N (fun s => Fs (pa E) R θ l0 s (y, t) - (freeWave R s (θ s)).1 (y, t)) σ) = fun t => cst / 2 * (Del E R θ N σ l0 y (-t) - Del E R θ N σ l0 y t) :=
    funext fun t => (diff_eq H hyr t σ N).1
  have e2 : (fun t => iteratedDeriv N (fun s => Gs (pa E) R θ l0 s (y, t) - (freeWave R s (θ s)).2 (y, t)) σ) = fun t => cst / 2 * (Del E R θ N σ l0 y t + Del E R θ N σ l0 y (-t)) :=
    funext fun t => (diff_eq H hyr t σ N).2
  have n1 := ((Del_t H .base hyr (-t) σ N).comp t (hasDerivAt_neg t))
  have g1 := ((n1.sub (Del_t H .base hyr t σ N)).const_mul (cst / 2)).deriv
  have g2 := (((Del_t H .base hyr t σ N).add n1).const_mul (cst / 2)).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(diff_eq H hyr t σ N).1, mul_assoc]; exact (two _ _ _ (d0 _) (d0 _)).1
  · rw [(diff_eq H hyr t σ N).2, mul_assoc]; exact (two _ _ _ (d0 _) (d0 _)).2
  · rw [dt]
    simp only
    rw [e1, show deriv (fun t => cst / 2 * (Del E R θ N σ l0 y (-t) - Del E R θ N σ l0 y t)) t = _ from g1, mul_assoc]
    exact (two _ _ _ (by rw [mul_neg_one, abs_neg]; exact d1 _) (d1 _)).1
  · rw [dt]
    simp only
    rw [e2, show deriv (fun t => cst / 2 * (Del E R θ N σ l0 y t + Del E R θ N σ l0 y (-t))) t = _ from g2, mul_assoc]
    exact (two _ _ _ (d1 _) (by rw [mul_neg_one, abs_neg]; exact d1 _)).2

/-- **The estimate at `y = ∞`.** -/
theorem norm (H : Good E R θ) (N : ℕ) (S : ℝ) : ∃ C, ∀ σ ∈ Icc (-S) S, ∀ y ≥ 1,
    sobolev (fun p => iteratedDeriv N (fun s => Fs (pa E) R θ l0 s p - (freeWave R s (θ s)).1 p) σ,
      fun p => iteratedDeriv N (fun s => Gs (pa E) R θ l0 s p - (freeWave R s (θ s)).2 p) σ) y ≤ C * Real.exp (-y) := by
  obtain ⟨C, hC, h⟩ := point H N S
  refine ⟨4 * C ^ 2 * Real.pi, fun σ hσ y hy => ?_⟩
  have he : (C * Real.exp (-(3 / 4 * y))) ^ 2 ≤ C ^ 2 * Real.exp (-y) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    gcongr; push_cast; linarith
  rw [sobolev]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (C := 4 * (C ^ 2 * Real.exp (-y))) (by simp) fun t _ => ?_).trans (le_of_eq ?_)
  · obtain ⟨a1, a2, a3, a4⟩ := h σ hσ y hy t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith [(sq_bound a1).trans he, (sq_bound a2).trans he, (sq_bound a3).trans he, (sq_bound a4).trans he]
  · rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le]; ring

/-- **The reflection of the energy.** -/
theorem reflect (H : Good E R θ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (h : ∀ s : ℝ, exp (θ s * I) * exp (θ (-s) * I) = ε) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) :
    Fs (pa E) R θ l0 (-σ) (y, t) = -ε * Fs (pa E) R θ l0 σ (y, t) ∧ Gs (pa E) R θ l0 (-σ) (y, t) = ε * Gs (pa E) R θ l0 σ (y, t) := by
  have hz : ∀ s : ℝ, zm R (-s : ℝ) = (starRingEnd ℂ) (zm R s) ∧ zp R (-s : ℝ) = (starRingEnd ℂ) (zp R s) := fun s => by
    constructor
    · rw [zm, zm, map_neg, map_add, map_mul, map_div₀, map_div₀, conj_natCast, conj_ofReal, conj_ofNat, conj_I]; push_cast; ring
    · rw [zp, zp, map_sub, map_mul, map_div₀, map_div₀, conj_natCast, conj_ofReal, conj_ofNat, conj_I]; push_cast; ring
  have hcc : ∀ z j, cc (pa E) ((starRingEnd ℂ) z) j = (starRingEnd ℂ) (cc (pa E) z j) := fun z j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => rw [cc_zero, cc_zero, map_one]
      | succ j =>
        rw [cc_succ, cc_succ, map_div₀, map_sum, den, den, map_mul, map_add, conj_natCast]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by rw [map_mul, conj_pa, ih i (Finset.mem_range.1 hi)]
  have key : ∀ s : ℝ, s ≠ 0 → KK (pa E) R θ l0 y t (-s) = ε * KK (pa E) R θ l0 y (-t) s := fun s hs => by
    have g : ∀ t, (HH (pa E) R (cx θ) l0 0 y t).re = 0 := H.gate y (ok_rad hy)
    rw [KK, KK, Cauchy.Lo_of_ne (fun ζ => HH (pa E) R (cx θ) l0 ζ y t) (neg_ne_zero.2 hs) (g t), Cauchy.Lo_of_ne (fun ζ => HH (pa E) R (cx θ) l0 ζ y (-t)) hs (g (-t))]
    have e : HH (pa E) R (cx θ) l0 (-s : ℝ) y t = ((-ε : ℝ) : ℂ) * (starRingEnd ℂ) (HH (pa E) R (cx θ) l0 s y (-t)) := by
      have x1 : ∀ s : ℝ, HH (pa E) R (cx θ) l0 s y t = exp (θ s * I) * Prod.TT R s (ee (pa E) R s) (cc (pa E) (zp R s)) y t := fun s => by
        simp [HH, l0, T1, lv, cx, mul_comm]
      have x2 : HH (pa E) R (cx θ) l0 s y (-t) = exp (θ s * I) * Prod.TT R s (ee (pa E) R s) (cc (pa E) (zp R s)) y (-t) := by
        simp [HH, l0, T1, lv, cx, mul_comm]
      have e1 : ee (pa E) R (-s : ℝ) = fun j => -(starRingEnd ℂ) (ee (pa E) R s j) := funext fun j => by
        rw [ee_eq j (Or.inl (by exact_mod_cast neg_ne_zero.2 hs)), ee_eq j (Or.inl (by exact_mod_cast hs)), (hz s).1, hcc, map_mul, conj_ofReal]; push_cast; ring
      have e2 : cc (pa E) (zp R (-s : ℝ)) = fun j => (starRingEnd ℂ) (cc (pa E) (zp R s) j) := funext fun j => by rw [(hz s).2, hcc]
      have p1 : Prod.pt y t = (starRingEnd ℂ) (Prod.pt y (-t)) := by simp [Prod.pt]
      have p2 : Prod.pc y t = (starRingEnd ℂ) (Prod.pc y (-t)) := by simp [Prod.pc]; ring
      have cp : ∀ (c : ℕ → ℂ) (z w : ℂ), Series.fn ((starRingEnd ℂ) z) (fun j => (starRingEnd ℂ) (c j)) ((starRingEnd ℂ) w) = (starRingEnd ℂ) (Series.fn z c w) := fun c z w => by
        rw [Series.fn, Series.fn, map_mul, ← exp_conj, PhaseRule.Connection.psum, PhaseRule.Connection.psum, conj_tsum]
        congr 1
        · congr 1; rw [map_mul, map_neg, map_div₀, conj_ofNat]
        · exact tsum_congr fun n => by rw [map_mul, map_pow, ← exp_conj, map_neg]
      have cn : ∀ (c : ℕ → ℂ) (z w : ℂ), Series.fn z (fun j => -c j) w = -Series.fn z c w := fun c z w => by
        simp only [Series.fn, PhaseRule.Connection.psum, neg_mul, tsum_neg, mul_neg]
      rw [x1, x2, Prod.TT, Prod.TT, e1, e2, cn, p1, p2, (hz s).1, (hz s).2, cp, cp, map_mul, map_mul, ← exp_conj, map_mul, conj_I, conj_ofReal]
      have h5 : exp (θ (-s) * I) = ε * exp (θ s * -I) := by
        have : exp (θ s * I) * exp (θ s * -I) = 1 := by rw [← exp_add, mul_neg, add_neg_cancel, exp_zero]
        rw [← h s]; linear_combination -exp (θ (-s) * I) * this
      rw [h5]; push_cast; ring
    rw [e, re_ofReal_mul, conj_re]; field_simp
  have key' : ∀ s : ℝ, KK (pa E) R θ l0 y t (-s) = ε * KK (pa E) R θ l0 y (-t) s := by
    have c1 : ∀ t, Continuous (KK (pa E) R θ l0 y t) := fun t => continuous_iff_continuousAt.2 fun s => (KK_an H.pos H.hol H.gate .base (ok_rad hy) t s).continuousAt
    exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) ((c1 t).comp continuous_neg) (continuous_const.mul (c1 (-t))) fun s hs => key s hs)
  have key2 : KK (pa E) R θ l0 y (-t) (-σ) = ε * KK (pa E) R θ l0 y t σ := by
    have h1 := key' (-σ)
    have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
    rw [neg_neg] at h1
    rw [h1, ← mul_assoc, hε2, one_mul]
  simp only [Fs, Gs]
  rw [key' σ, key2]
  constructor <;> ring

end ZeroWaves.Est
