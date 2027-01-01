/-
The left end, part 13: with `ε = 1 / cosh s` the products are smooth functions of `(ε, t)` for `|ε| < 1` and all real `t`. This gives the
smoothness for `s > 0` up to `t = 0` and `t = π`, and the rate `e^{-s}` of the convergence to the trace at `ε = 0`.
-/
import FreeEnd.LeftEndProd

namespace FreeEnd.LeftEnd

open Polynomial Set HalfStrip Filter Topology
open scoped ContDiff

/-- The domain `|ε| < 1`. -/
def Uu : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ univ

theorem isOpen_Uu : IsOpen Uu := isOpen_Ioo.prod isOpen_univ

theorem uu_pos {p : ℝ × ℝ} (h : p ∈ Uu) : 0 < 1 - p.1 * Real.cos p.2 ∧ 0 < 1 + p.1 * Real.cos p.2 := by
  have h3 : |p.1 * Real.cos p.2| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans_lt (abs_lt.2 h.1)
  have h4 := abs_lt.1 h3
  constructor <;> linarith [h4.1, h4.2]

/-- `√(ww)` in the coordinates `(ε, t)`. -/
noncomputable def ta (cl : Bool) (p : ℝ × ℝ) : ℝ :=
  if cl then Real.sin p.2 * √((1 - p.1 ^ 2) / ((1 - p.1 * Real.cos p.2) * (1 + p.1 * Real.cos p.2)))
  else √2 * Real.sin (p.2 / 2) * √((1 - p.1) / (1 - p.1 * Real.cos p.2))

/-- The products in the coordinates `(ε, t)`. -/
noncomputable def ph (cl : Bool) (j : ℕ) (p q : ℝ[X]) (r : ℝ × ℝ) : ℝ :=
  ta cl r ^ (2 * j + 1) * p.eval ((r.1 - Real.cos r.2) / (1 - r.1 * Real.cos r.2)) * q.eval ((r.1 + Real.cos r.2) / (1 + r.1 * Real.cos r.2))

theorem ph_smooth (cl : Bool) (j : ℕ) (p q : ℝ[X]) : ContDiffOn ℝ 2 (ph cl j p q) Uu := by
  intro r hr
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨h1, h2⟩ := uu_pos hr
  have h3 : 0 < 1 - r.1 := by linarith [hr.1.2]
  have h4 : 0 < 1 - r.1 ^ 2 := by nlinarith [hr.1.1, hr.1.2]
  have c1 : ContDiffAt ℝ 2 (fun r : ℝ × ℝ => 1 - r.1 * Real.cos r.2) r := by fun_prop
  have c2 : ContDiffAt ℝ 2 (fun r : ℝ × ℝ => 1 + r.1 * Real.cos r.2) r := by fun_prop
  have c3 : ContDiffAt ℝ 2 (ta cl) r := by
    cases cl
    · change ContDiffAt ℝ 2 (fun p : ℝ × ℝ => √2 * Real.sin (p.2 / 2) * √((1 - p.1) / (1 - p.1 * Real.cos p.2))) r
      refine ContDiffAt.mul (by fun_prop) (ContDiffAt.sqrt (ContDiffAt.div (by fun_prop) c1 h1.ne') (by positivity))
    · change ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Real.sin p.2 * √((1 - p.1 ^ 2) / ((1 - p.1 * Real.cos p.2) * (1 + p.1 * Real.cos p.2)))) r
      refine ContDiffAt.mul (by fun_prop) (ContDiffAt.sqrt (ContDiffAt.div (by fun_prop) (c1.mul c2) (by positivity)) (by positivity))
  have c4 : ContDiffAt ℝ 2 (fun r : ℝ × ℝ => (r.1 - Real.cos r.2) / (1 - r.1 * Real.cos r.2)) r := ContDiffAt.div (by fun_prop) c1 h1.ne'
  have c5 : ContDiffAt ℝ 2 (fun r : ℝ × ℝ => (r.1 + Real.cos r.2) / (1 + r.1 * Real.cos r.2)) r := ContDiffAt.div (by fun_prop) c2 h2.ne'
  have c6 : ∀ p : ℝ[X], ContDiff ℝ 2 fun x => p.eval x := fun p => by simpa using p.contDiff_aeval (𝕜 := ℝ) 2
  exact ((c3.pow _).mul ((c6 p).contDiffAt.comp r c4)).mul ((c6 q).contDiffAt.comp r c5)

theorem eps_mem {s : ℝ} (hs : 0 < s) : 1 / Real.cosh s ∈ Ioo (0 : ℝ) 1 := by
  have := Real.one_lt_cosh.2 hs.ne'
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; exact this⟩

theorem zz_eq_ph (cl : Bool) (j : ℕ) (p q : ℝ[X]) {s t : ℝ} (hs : 0 < s) (ht : t ∈ Icc 0 Real.pi) : zz' cl j p q (s, t) = ph cl j p q (1 / Real.cosh s, t) := by
  have hX := Real.one_lt_cosh.2 hs.ne'
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have a1 : 0 < Real.cosh s - Real.cos t := by linarith
  have a2 : 0 < Real.cosh s + Real.cos t := by linarith
  have hε := eps_mem hs
  have hU : ((1 / Real.cosh s, t) : ℝ × ℝ) ∈ Uu := ⟨⟨by linarith [hε.1], hε.2⟩, trivial⟩
  obtain ⟨b1, b2⟩ := uu_pos hU
  simp only at b1 b2
  have hX0 : 0 < Real.cosh s := by linarith
  have e1 : tX (s, t) = (1 / Real.cosh s - Real.cos t) / (1 - 1 / Real.cosh s * Real.cos t) := by
    have : 1 - 1 / Real.cosh s * Real.cos t = (Real.cosh s - Real.cos t) / Real.cosh s := by field_simp
    rw [this, tX]; field_simp
  have e2 : tY (s, t) = (1 / Real.cosh s + Real.cos t) / (1 + 1 / Real.cosh s * Real.cos t) := by
    have : 1 + 1 / Real.cosh s * Real.cos t = (Real.cosh s + Real.cos t) / Real.cosh s := by field_simp
    rw [this, tY]; field_simp
  have e3 : √(ww cl (s, t)) = ta cl (1 / Real.cosh s, t) := by
    have f1 : 1 - 1 / Real.cosh s * Real.cos t = (Real.cosh s - Real.cos t) / Real.cosh s := by field_simp
    have f2 : 1 + 1 / Real.cosh s * Real.cos t = (Real.cosh s + Real.cos t) / Real.cosh s := by field_simp
    have f3 : 0 < 1 - 1 / Real.cosh s := by linarith [hε.2]
    have f4 : 0 < 1 - (1 / Real.cosh s) ^ 2 := by nlinarith [hε.1, hε.2]
    have h0 : 0 ≤ ta cl (1 / Real.cosh s, t) := by
      cases cl
      · simp only [ta, Bool.false_eq_true, ite_false]
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t / 2) (by linarith [ht.1]) (by linarith [ht.1, ht.2])
        positivity
      · simp only [ta, ite_true]
        have := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
        positivity
    rw [show ww cl (s, t) = ta cl (1 / Real.cosh s, t) ^ 2 from ?_, Real.sqrt_sq h0]
    cases cl
    · simp only [ta, ww, Bool.false_eq_true, ite_false]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sin_sq_eq_half_sub, f1, show 2 * (t / 2) = t by ring]
      field_simp
    · simp only [ta, ww, ite_true]
      rw [mul_pow (Real.sin t), Real.sq_sqrt (by positivity), f1, f2, mul_pow, Real.sinh_sq]
      field_simp
  rw [zz', ph, e1, e2, e3]

theorem zz_smooth (cl : Bool) (j : ℕ) (p q : ℝ[X]) : ContDiffOn ℝ 2 (zz' cl j p q) (Ioi 0 ×ˢ Icc 0 Real.pi) := by
  have h1 : ContDiffOn ℝ 2 (fun r : ℝ × ℝ => ph cl j p q (1 / Real.cosh r.1, r.2)) (Ioi 0 ×ˢ Icc 0 Real.pi) := by
    refine (ph_smooth cl j p q).comp (ContDiff.contDiffOn ?_) fun r hr => ⟨⟨by linarith [(eps_mem hr.1).1], (eps_mem hr.1).2⟩, trivial⟩
    exact ContDiff.prodMk (ContDiff.div contDiff_const (Real.contDiff_cosh.comp contDiff_fst) fun r => (Real.cosh_pos _).ne') contDiff_snd
  exact h1.congr fun r hr => zz_eq_ph cl j p q hr.1 hr.2

/-- A `C¹` function on `|ε| < 1` is Lipschitz in `ε` on compact sets. -/
theorem rate_aux {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Uu) {e : ℝ} (he1 : e < 1) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Icc 0 e, ∀ t ∈ Icc 0 Real.pi, |g (x, t) - g (0, t)| ≤ C * x := by
  set K : Set (ℝ × ℝ) := Icc 0 e ×ˢ Icc 0 Real.pi with hK
  have hKU : K ⊆ Uu := fun p hp => ⟨⟨by linarith [hp.1.1], hp.1.2.trans_lt he1⟩, trivial⟩
  have hc : ContinuousOn (fderiv ℝ g) K := (hg.continuousOn_fderiv_of_isOpen isOpen_Uu le_rfl).mono hKU
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_bound_of_continuousOn hc
  refine ⟨|C|, abs_nonneg C, fun x hx t ht => ?_⟩
  have h0 : ((0, t) : ℝ × ℝ) ∈ K := ⟨⟨le_rfl, hx.1.trans hx.2⟩, ht⟩
  have h1 : ((x, t) : ℝ × ℝ) ∈ K := ⟨hx, ht⟩
  have := ((convex_Icc 0 e).prod (convex_Icc 0 Real.pi)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) (C := |C|)
    (fun p hp => (hg.differentiableOn one_ne_zero).differentiableAt (isOpen_Uu.mem_nhds (hKU hp))) (fun p hp => (hC p hp).trans (le_abs_self C)) h0 h1
  have e1 : ((x, t) : ℝ × ℝ) - (0, t) = (x, 0) := by ext <;> simp
  rw [e1, Prod.norm_mk, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_left (abs_nonneg x), abs_of_nonneg hx.1] at this
  exact this

/-- The trace at `s = ∞`. -/
noncomputable def tr (cl : Bool) (j : ℕ) (p q : ℝ[X]) (t : ℝ) : ℝ := ph cl j p q (0, t)

theorem tr_eq (cl : Bool) (j : ℕ) (p q : ℝ[X]) (t : ℝ) :
    tr cl j p q t = (if cl then Real.sin t else √2 * Real.sin (t / 2)) ^ (2 * j + 1) * p.eval (-Real.cos t) * q.eval (Real.cos t) := by
  cases cl <;> simp [tr, ph, ta]

/-- The convergence to the trace. -/
theorem zz_rate (cl : Bool) (j : ℕ) (p q : ℝ[X]) : ∃ C, 0 ≤ C ∧ ∀ s, 1 ≤ s →
    (∀ t ∈ Icc 0 Real.pi, |zz' cl j p q (s, t) - tr cl j p q t| ≤ C * Real.exp (-s)) ∧
    ∀ t ∈ Ioo 0 Real.pi, |deriv (fun x => zz' cl j p q (s, x)) t - deriv (tr cl j p q) t| ≤ C * Real.exp (-s) := by
  have hs := ph_smooth cl j p q
  have hd : ContDiffOn ℝ 1 (fun r => fderiv ℝ (ph cl j p q) r (0, 1)) Uu :=
    ((hs.fderiv_of_isOpen isOpen_Uu (by norm_num)).clm_apply contDiffOn_const)
  have he := eps_mem one_pos
  obtain ⟨C₁, h1, H1⟩ := rate_aux (hs.of_le (by norm_num)) he.2
  obtain ⟨C₂, h2, H2⟩ := rate_aux hd he.2
  have dt : ∀ x t, x ∈ Ioo (-1 : ℝ) 1 → HasDerivAt (fun t => ph cl j p q (x, t)) (fderiv ℝ (ph cl j p q) (x, t) (0, 1)) t := fun x t hx => by
    have a1 : HasFDerivAt (ph cl j p q) (fderiv ℝ (ph cl j p q) (x, t)) (x, t) :=
      ((hs.differentiableOn two_ne_zero).differentiableAt (isOpen_Uu.mem_nhds ⟨hx, trivial⟩)).hasFDerivAt
    exact a1.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  refine ⟨2 * (C₁ + C₂), by positivity, fun s hs1 => ?_⟩
  have hs0 : 0 < s := by linarith
  have hε := eps_mem hs0
  have hε1 : 1 / Real.cosh s ∈ Icc 0 (1 / Real.cosh 1) := ⟨hε.1.le, one_div_le_one_div_of_le (Real.cosh_pos _)
    (Real.cosh_le_cosh.2 (by rwa [abs_of_pos one_pos, abs_of_pos hs0]))⟩
  have hε2 : 1 / Real.cosh s ≤ 2 * Real.exp (-s) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.cosh_pos _) (Real.exp_pos _), Real.cosh_eq]
    linarith [Real.exp_pos (-s)]
  have hεU : 1 / Real.cosh s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2⟩
  have hE := Real.exp_pos (-s)
  constructor
  · intro t ht
    rw [zz_eq_ph cl j p q hs0 ht]
    refine (H1 _ hε1 t ht).trans ((mul_le_mul_of_nonneg_left hε2 h1).trans ?_)
    nlinarith [mul_nonneg h2 hE.le]
  · intro t ht
    have e1 : (fun x => zz' cl j p q (s, x)) =ᶠ[𝓝 t] fun x => ph cl j p q (1 / Real.cosh s, x) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      exact zz_eq_ph cl j p q hs0 (Ioo_subset_Icc_self hx)
    have e2 : deriv (tr cl j p q) t = fderiv ℝ (ph cl j p q) (0, t) (0, 1) := (dt 0 t (by norm_num)).deriv
    rw [e1.deriv_eq, (dt _ t hεU).deriv, e2]
    refine (H2 _ hε1 t (Ioo_subset_Icc_self ht)).trans ((mul_le_mul_of_nonneg_left hε2 h2).trans ?_)
    nlinarith [mul_nonneg h1 hE.le]

end FreeEnd.LeftEnd
