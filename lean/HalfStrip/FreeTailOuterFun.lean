/-
The outer part of a tail, 16: the identities for the cut-off multipliers: they commute with the equation, and the formula for the image of `∂_v Ψ`.
-/
import HalfStrip.FreeTailOuterTest

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ} {f k : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ}

/-- A smooth function which is `1/x` for `x ≥ r`. -/
theorem exists_inv {r : ℝ} (hr : 0 < r) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ∀ x, r ≤ x → ρ x = x⁻¹ := by
  refine ⟨fun x => Real.smoothTransition (2 * x / r - 1) * x⁻¹, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x hx => ?_⟩
  · rcases lt_or_ge x (r / 2) with hx | hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      rw [sub_nonpos, div_le_one hr]; linarith [mem_Iio.mp hy]
    · have hx0 : x ≠ 0 := (show 0 < x by linarith [half_pos hr]).ne'
      exact (Real.smoothTransition.contDiff.contDiffAt.comp x (by fun_prop)).mul (contDiffAt_inv ℝ hx0)
  · simp only; rw [Real.smoothTransition.one_of_one_le, one_mul]
    rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith

/-- The cut-off symbol as a smooth function of `(x, v)`, and `1/x` on its support. -/
structure Cutoff (c δ n : ℝ) (m : ℝ × ℝ → ℂ) (ρ : ℝ → ℝ) : Prop where
  sm : Sm m
  smρ : ContDiff ℝ ∞ ρ
  val : ∀ v ∈ Icc (-c) c, ∀ x, m (x, v) = if 0 < x then muc δ n (x ^ 2 + v ^ 2 - c ^ 2) else 0
  inv : ∀ v ∈ Ioo (-c) c, ∀ x : ℝ, (x : ℂ) * dv m (x, v) - (v : ℂ) * dx m (x, v) = 0
  on : ∀ v ∈ Icc (-c) c, ∀ x, m (x, v) ≠ 0 → 0 < x ∧ ρ =ᶠ[𝓝 x] fun x => x⁻¹

theorem exists_cutoff (c : ℝ) (hδ : 0 < δ) {n : ℝ} (hn : 0 < n) : ∃ m ρ, Cutoff c δ n m ρ := by
  obtain ⟨m, h1, h2, h3⟩ := exists_arc c 0 (contDiff_muc hδ hn) (η := 1 / n) (N := 2 * n) (by positivity) (muc_zero hn)
  have hr : 0 < √(1 / n) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨ρ, r1, r2⟩ := exists_inv (half_pos hr)
  have val : ∀ v ∈ Icc (-c) c, ∀ x, m (x, v) = if 0 < x then muc δ n (x ^ 2 + v ^ 2 - c ^ 2) else 0 := fun v hv x => by rw [h2 v hv x]; simp
  refine ⟨m, ρ, h1, r1, val, fun v hv x => ?_, fun v hv x hx => ?_⟩
  · have := h3 v hv x
    rw [ZS] at this
    simpa using this
  · rw [val v hv x] at hx
    have hx0 : 0 < x := by by_contra hh; rw [ite_eq_right hh] at hx; exact hx rfl
    rw [ite_eq_left hx0] at hx
    have hz : x ^ 2 + v ^ 2 - c ^ 2 ∈ Icc (1 / n) (2 * n) := by by_contra hh; exact hx (muc_zero hn _ hh)
    have : √(1 / n) ≤ x := Real.sqrt_le_iff.mpr ⟨hx0.le, by nlinarith [hz.1, hv.1, hv.2]⟩
    refine ⟨hx0, ?_⟩
    filter_upwards [Ioi_mem_nhds (show √(1 / n) / 2 < x by linarith)] with y hy using r2 y (le_of_lt hy)

theorem Cutoff.on' {n : ℝ} {m : ℝ × ℝ → ℂ} {ρ : ℝ → ℝ} (h : Cutoff c δ n m ρ) {v : ℝ} (hv : v ∈ Icc (-c) c) {x : ℝ} (hx : m (x, v) ≠ 0) :
    0 < x ∧ ρ x = x⁻¹ ∧ HasDerivAt ρ (-(x ^ 2)⁻¹) x := by
  obtain ⟨h1, h2⟩ := h.on v hv x hx
  exact ⟨h1, h2.eq_of_nhds, (hasDerivAt_inv h1.ne').congr_of_eventuallyEq h2⟩

/-- The symbols `m x^{-j} Ψ̂`. -/
noncomputable def cs (m : ℝ × ℝ → ℂ) (ρ : ℝ → ℝ) (j : ℕ) (Ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℂ := ((ρ q.1 : ℂ) ^ j * Ft Ψ q) * m q

variable {n : ℝ} {m : ℝ × ℝ → ℂ} {ρ : ℝ → ℝ}

theorem Cutoff.cs_sm (h : Cutoff c δ n m ρ) (hΨ : Tst c Ψ) (j : ℕ) : Sm (cs m ρ j Ψ) :=
  h.sm.mul (((Complex.ofRealCLM.contDiff.comp (h.smρ.comp contDiff_fst)).pow j).mul hΨ.ft_smooth)

theorem Cutoff.W_cs (h : Cutoff c δ n m ρ) (hn : 0 < n) (j : ℕ) (Ψ : ℝ × ℝ → ℝ) {v : ℝ} (hv : v ∈ Icc (-c) c) (U : ℝ) :
    W (cs m ρ j Ψ) (U, v) = mult (c ^ 2 - v ^ 2) (alp δ n (c ^ 2 - v ^ 2) j) (sl Ψ v) U := by
  have hb : 0 ≤ c ^ 2 - v ^ 2 := by nlinarith [hv.1, hv.2]
  rw [W, mult]; congr 1; ext x
  simp only [cs, multSym, Ft]
  have e : x ^ 2 + v ^ 2 - c ^ 2 = x ^ 2 - (c ^ 2 - v ^ 2) := by ring
  by_cases hx : √(c ^ 2 - v ^ 2) < x
  · have hx0 := (cv_arg (b := 0) le_rfl hx).2.2
    rw [ite_eq_left hx, alp, sub_add_cancel, Real.sqrt_sq hx0.le]
    by_cases hm : m (x, v) = 0
    · have := h.val v hv x
      rw [hm, ite_eq_left hx0, e] at this
      rw [hm, ← this]; simp
    · rw [(h.on' hv hm).2.1, h.val v hv x, ite_eq_left hx0, e]
      push_cast; rw [inv_pow]; ring
  · rw [ite_eq_right hx]
    have : m (x, v) = 0 := by
      rw [h.val v hv x]; split_ifs with hx0
      · refine muc_zero hn _ fun hh => ?_
        have h1 : x ^ 2 ≤ c ^ 2 - v ^ 2 := (Real.le_sqrt hx0.le hb).mp (not_lt.mp hx)
        have : 0 < 1 / n := by positivity
        linarith [hh.1]
      · rfl
    rw [this, mul_zero]

/-- The pairing on the band. -/
noncomputable def pr (c : ℝ) (g : ℝ × ℝ → ℝ) (H : ℝ × ℝ → ℂ) : ℂ := ∫ p in band c, (g p : ℂ) * H p

theorem int_f_W (hc : 0 < c) (hU : 1 ≤ U₀) (ht : IsTail c lam U₀ f k) {h : ℝ × ℝ → ℂ} (hh : Sm h) :
    Integrable (fun p => (f p : ℂ) * W h p) (volume.restrict (band c)) := by
  obtain ⟨C, _, hC⟩ := W_le_r2 hh
  exact int_of_r2 (tl_int_f0 hc hU ht) ht.meas (continuous_W hh).aestronglyMeasurable hC

theorem int_k_W (hc : 0 < c) (ht : IsTail c lam U₀ f k) {h : ℝ × ℝ → ℂ} (hh : Sm h) :
    Integrable (fun p => (k p : ℂ) * W h p) (volume.restrict (band c)) := by
  obtain ⟨C, _, hC⟩ := W_le_r2 hh
  exact int_of_r2 (tl_int_k hc ht) ht.meas' (continuous_W hh).aestronglyMeasurable hC

theorem pr_iter {g : ℝ × ℝ → ℝ} {H : ℝ × ℝ → ℂ} (h : Integrable (fun p => (g p : ℂ) * H p) (volume.restrict (band c))) :
    pr c g H = ∫ v in Ioo (-c) c, ∫ U, (g (U, v) : ℂ) * H (U, v) := by
  rw [pr, band_measure]; rw [band_measure] at h
  exact integral_prod_symm (fun p : ℝ × ℝ => (g p : ℂ) * H p) h

theorem int_sub' {g : ℝ × ℝ → ℝ} {H H' : ℝ × ℝ → ℂ} (h : Integrable (fun p => (g p : ℂ) * H p) (volume.restrict (band c)))
    (h' : Integrable (fun p => (g p : ℂ) * H' p) (volume.restrict (band c))) : Integrable (fun p => (g p : ℂ) * (H p - H' p)) (volume.restrict (band c)) := by
  exact (h.sub h').congr (ae_of_all _ fun p => by simp only [Pi.sub_apply]; ring)

theorem pr_sub {g : ℝ × ℝ → ℝ} {H H' : ℝ × ℝ → ℂ} (h : Integrable (fun p => (g p : ℂ) * H p) (volume.restrict (band c)))
    (h' : Integrable (fun p => (g p : ℂ) * H' p) (volume.restrict (band c))) : pr c g (fun p => H p - H' p) = pr c g H - pr c g H' := by
  simp only [pr, mul_sub]; exact integral_sub h h'

/-- Green's formula on the whole band. -/
theorem green_band (hc : 0 < c) (hU : 1 ≤ U₀) (ht : IsTail c lam U₀ f k) {h : ℝ × ℝ → ℂ} (hh : Sm h) (h0 : ∀ x, h (x, c) = 0) :
    pr c f (W (ZS lam h)) = pr c k (W h) := by
  have G := green hc hU ht hh (y := c) ⟨by linarith, le_rfl⟩
  have i1 := int_f_W hc hU ht (hh.ZS (lam := lam))
  have i2 := int_k_W hc ht hh
  have z : ∀ U, W (mU h) (U, c) = 0 := by
    intro U; rw [W, wv]; simp only [mU, h0, mul_zero, integral_zero]
  simp only [z, mul_zero, integral_zero] at G
  have e : ∫ v in Ioo (-c) c, ∫ U, ((f (U, v) : ℂ) * W (ZS lam h) (U, v) - (k (U, v) : ℂ) * W h (U, v)) = pr c f (W (ZS lam h)) - pr c k (W h) := by
    rw [pr, pr, ← integral_sub i1 i2]
    have i3 := i1.sub i2
    rw [band_measure] at i3 ⊢
    exact (integral_prod_symm _ i3).symm
  rw [e] at G
  exact (sub_eq_zero.mp G.symm)

theorem band_congr {g : ℝ × ℝ → ℝ} {H H' : ℝ × ℝ → ℂ} (h : ∀ p ∈ band c, H p = H' p) : pr c g H = pr c g H' :=
  setIntegral_congr_fun (measurableSet_band c) fun p hp => by simp only [h p hp]

/-- The transposed equation `4 Ψ_{Uv} - U v Ψ + λ Ψ`. -/
noncomputable def ZT (lam : ℝ) (Ψ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := (4 : ℝ) • dU (dV Ψ) + ((-1 : ℝ) • (fun q => q.1 * (q.2 * Ψ q)) + lam • Ψ)

theorem Tst.ZT (h : Tst c Ψ) : Tst c (ZT lam Ψ) := (h.dV.dU.smul _).add ((h.mulV.mulU.smul _).add (h.smul _))

theorem Tst.dx_ft (h : Tst c Ψ) (x v : ℝ) : dx (Ft Ψ) (x, v) = -(Complex.I / 2) * Ft (fun q => q.1 * Ψ q) (x, v) := by
  have h1 := (h.ft_smooth.differentiable (by simp) (x, v)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))
  exact h1.unique (h.ft_mulU x v)

theorem Tst.dv_ft (h : Tst c Ψ) (x v : ℝ) : dv (Ft Ψ) (x, v) = Ft (Outer.dV Ψ) (x, v) := by
  have h1 := (h.ft_smooth.differentiable (by simp) (x, v)).hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v x).prodMk (hasDerivAt_id v))
  exact h1.unique (h.ft_dV x v)

theorem Tst.ft_ZT (h : Tst c Ψ) (x v : ℝ) : Ft (Outer.ZT lam Ψ) (x, v) = 2 * Complex.I * (x * dv (Ft Ψ) (x, v) - v * dx (Ft Ψ) (x, v)) + lam * Ft Ψ (x, v) := by
  have i1 := ((h.dV.dU.smul 4).bdd v).integrable
  have i2 := ((h.mulV.mulU.smul (-1)).bdd v).integrable
  have i3 := ((h.smul lam).bdd v).integrable
  have e : ∀ U, sl (Outer.ZT lam Ψ) v U = sl ((4 : ℝ) • Outer.dU (Outer.dV Ψ)) v U + (sl ((-1 : ℝ) • (fun q => q.1 * (q.2 * Ψ q))) v U + sl (lam • Ψ) v U) := by
    intro U; simp only [sl, Outer.ZT, Pi.add_apply]; push_cast; ring
  have e1 : Ft (Outer.ZT lam Ψ) (x, v) = Ft ((4 : ℝ) • Outer.dU (Outer.dV Ψ)) (x, v) + (Ft ((-1 : ℝ) • (fun q => q.1 * (q.2 * Ψ q))) (x, v) + Ft (lam • Ψ) (x, v)) := by
    have i4 : Integrable fun U => sl ((-1 : ℝ) • (fun q => q.1 * (q.2 * Ψ q))) v U + sl (lam • Ψ) v U := i2.add i3
    simp only [Ft]; rw [← wv_add i2 i3, ← wv_add i1 i4]; congr 1; ext U; exact e U
  have s : ∀ (a : ℝ) (Θ : ℝ × ℝ → ℝ), Ft (a • Θ) (x, v) = a * Ft Θ (x, v) := by
    intro a Θ; simp only [Ft]; rw [← wv_const_mul]; congr 1; ext U; simp [sl]
  have s2 : Ft (fun q => q.1 * (q.2 * Ψ q)) (x, v) = v * Ft (fun q => q.1 * Ψ q) (x, v) := by
    simp only [Ft]; rw [← wv_const_mul]; congr 1; ext U; simp only [sl]; push_cast; ring
  rw [e1, s, s, s, s2, h.dV.ft_dU, h.dv_ft, h.dx_ft]
  push_cast
  linear_combination (-(v * Ft (fun q => q.1 * Ψ q) (x, v)) : ℂ) * Complex.I_sq

theorem Tst.ft_c (h : Tst c Ψ) (x : ℝ) : Ft Ψ (x, c) = 0 := by
  obtain ⟨ε, he, h1⟩ := h.van
  rw [Ft, wv]; simp only [sl, h1 _ c (by linarith), Complex.ofReal_zero, mul_zero, integral_zero]

theorem cont_dir {h : ℝ × ℝ → ℂ} (hh : ContDiff ℝ ∞ h) (x v : ℝ) : HasDerivAt (fun x => h (x, v)) (dx h (x, v)) x ∧ HasDerivAt (fun v => h (x, v)) (dv h (x, v)) v :=
  ⟨(hh.differentiable (by simp) (x, v)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x v)),
    (hh.differentiable (by simp) (x, v)).hasFDerivAt.comp_hasDerivAt v ((hasDerivAt_const v x).prodMk (hasDerivAt_id v))⟩

/-- The cut-off multiplier commutes with the equation. -/
theorem Cutoff.commute (h : Cutoff c δ n m ρ) (hc : 0 < c) (hU : 1 ≤ U₀) (ht : IsTail c lam U₀ f k) (hΨ : Tst c Ψ) :
    pr c f (W (cs m ρ 0 (ZT lam Ψ))) = pr c k (W (cs m ρ 0 Ψ)) := by
  have S := h.cs_sm hΨ 0
  rw [← green_band hc hU ht S fun x => by rw [cs, hΨ.ft_c]; simp]
  refine band_congr fun p hp => ?_
  rw [W, W]; congr 1; ext x
  have hv : p.2 ∈ Ioo (-c) c := hp.2
  have e0 : cs m ρ 0 Ψ = fun q => Ft Ψ q * m q := by ext q; simp [cs]
  have d1 := (S.hasDerivAt_x x p.2).unique (by rw [e0]; exact (cont_dir hΨ.ft_smooth x p.2).1.mul (cont_dir h.sm.cd x p.2).1)
  have d2 := (S.hasDerivAt_v x p.2).unique (by rw [e0]; exact (cont_dir hΨ.ft_smooth x p.2).2.mul (cont_dir h.sm.cd x p.2).2)
  rw [ZS, d1, d2]
  simp only [cs, pow_zero, one_mul, hΨ.ft_ZT]
  linear_combination (-2 * Complex.I * Ft Ψ (x, p.2)) * h.inv p.2 hv x

/-- The formula for the image of `∂_v Ψ`. -/
theorem Cutoff.deriv_id (h : Cutoff c δ n m ρ) (hc : 0 < c) (hU : 1 ≤ U₀) (ht : IsTail c lam U₀ f k) (hΨ : Tst c Ψ) :
    pr c f (W (cs m ρ 0 (dV Ψ))) = 1 / (2 * Complex.I) * (pr c k (W (cs m ρ 1 Ψ)) - lam * pr c f (W (cs m ρ 1 Ψ))) -
      Complex.I / 2 * pr c f (fun p => p.2 * W (cs m ρ 1 (fun q => q.1 * Ψ q)) p) - pr c f (fun p => p.2 * W (cs m ρ 2 Ψ) p) := by
  have S1 := h.cs_sm hΨ 1
  have S2 := h.cs_sm hΨ 2
  have S3 := h.cs_sm hΨ.mulU 1
  have Sq := S1.mul (contDiff_const (c := 1 / (2 * Complex.I)))
  have hs3 : Sm fun q : ℝ × ℝ => (q.2 : ℂ) * cs m ρ 1 (fun q => q.1 * Ψ q) q := S3.mul contDiff_snd'
  have hs2 : Sm fun q : ℝ × ℝ => (q.2 : ℂ) * cs m ρ 2 Ψ q := S2.mul contDiff_snd'
  have hs1 : Sm fun q : ℝ × ℝ => ((lam : ℂ) / (2 * Complex.I)) * cs m ρ 1 Ψ q := S1.mul contDiff_const
  have hs3' : Sm fun q : ℝ × ℝ => (Complex.I / 2) * ((q.2 : ℂ) * cs m ρ 1 (fun q => q.1 * Ψ q) q) := hs3.mul contDiff_const
  have key : ∀ p ∈ band c, W (cs m ρ 0 (dV Ψ)) p = ((W (ZS lam fun q => 1 / (2 * Complex.I) * cs m ρ 1 Ψ q) p - ((lam : ℂ) / (2 * Complex.I)) * W (cs m ρ 1 Ψ) p) -
      (Complex.I / 2) * (p.2 * W (cs m ρ 1 (fun q => q.1 * Ψ q)) p)) - p.2 * W (cs m ρ 2 Ψ) p := by
    intro p hp
    have hv : p.2 ∈ Ioo (-c) c := hp.2
    have hv' : p.2 ∈ Icc (-c) c := ⟨hv.1.le, hv.2.le⟩
    rw [← W_const_mul, ← W_mul_v (fun v => (v : ℂ)), ← W_mul_v (fun v => (v : ℂ)), ← W_const_mul, ← W_sub Sq.ZS hs1, ← W_sub (Sq.ZS.sub hs1) hs3',
      ← W_sub ((Sq.ZS.sub hs1).sub hs3') hs2]
    rw [W, W]; congr 1; ext x
    have hρ : HasDerivAt (fun x => ((ρ x : ℝ) : ℂ)) ((deriv ρ x : ℝ) : ℂ) x := ((h.smρ.differentiable (by simp) x).hasDerivAt).ofReal_comp
    have e0 : (fun x => 1 / (2 * Complex.I) * cs m ρ 1 Ψ (x, p.2)) = fun x => 1 / (2 * Complex.I) * (((ρ x : ℝ) : ℂ) * Ft Ψ (x, p.2) * m (x, p.2)) := by
      ext q; simp [cs]
    have e0' : (fun v => 1 / (2 * Complex.I) * cs m ρ 1 Ψ (x, v)) = fun v => 1 / (2 * Complex.I) * (((ρ x : ℝ) : ℂ) * Ft Ψ (x, v) * m (x, v)) := by
      ext q; simp [cs]
    have d1 := (Sq.hasDerivAt_x x p.2).unique (by
      rw [e0]; exact ((hρ.mul (cont_dir hΨ.ft_smooth x p.2).1).mul (cont_dir h.sm.cd x p.2).1).const_mul _)
    have d2 := (Sq.hasDerivAt_v x p.2).unique (by
      rw [e0']; exact (((cont_dir hΨ.ft_smooth x p.2).2.const_mul _).mul (cont_dir h.sm.cd x p.2).2).const_mul _)
    simp only [Pi.mul_apply] at d1
    rw [ZS, d1, d2, hΨ.dv_ft, hΨ.dx_ft]
    simp only [cs, pow_zero, one_mul, pow_one]
    have hI := Complex.I_ne_zero
    by_cases hm : m (x, p.2) = 0
    · have hi := h.inv p.2 hv x
      rw [hm]
      simp only [mul_zero, zero_add, sub_zero, add_zero]
      have : (2 : ℂ) * Complex.I * (x * (1 / (2 * Complex.I) * (ρ x * Ft Ψ (x, p.2) * dv m (x, p.2))) - p.2 * (1 / (2 * Complex.I) * (ρ x * Ft Ψ (x, p.2) * dx m (x, p.2)))) =
          ρ x * Ft Ψ (x, p.2) * (x * dv m (x, p.2) - p.2 * dx m (x, p.2)) := by field_simp
      rw [this, hi, mul_zero]
    · obtain ⟨x0, r1, r2⟩ := h.on' hv' hm
      have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast x0.ne'
      have hi := h.inv p.2 hv x
      have hi' : (x : ℂ) * dv m (x, p.2) = p.2 * dx m (x, p.2) := sub_eq_zero.mp hi
      rw [r1, r2.deriv]
      push_cast
      have h2 : dv m (x, p.2) = p.2 * dx m (x, p.2) / x := by rw [← hi']; field_simp
      rw [h2]
      field_simp
      ring_nf
  rw [band_congr key]
  have j1 := int_f_W hc hU ht (Sq.ZS (lam := lam))
  have j2 := int_f_W hc hU ht hs1
  have j3 := int_f_W hc hU ht hs3'
  have j4 := int_f_W hc hU ht hs2
  have G := green_band hc hU ht Sq fun x => by rw [cs, hΨ.ft_c]; simp
  have c1 : ∀ (g : ℝ × ℝ → ℝ) (a : ℂ) (H : ℝ × ℝ → ℂ), pr c g (fun p => a * H p) = a * pr c g H := by
    intro g a H; rw [pr, pr, ← integral_const_mul]; congr 1; ext p; ring
  have j2' : Integrable (fun p => (f p : ℂ) * (((lam : ℂ) / (2 * Complex.I)) * W (cs m ρ 1 Ψ) p)) (volume.restrict (band c)) := by
    simpa only [W_const_mul] using j2
  have j3' : Integrable (fun p : ℝ × ℝ => (f p : ℂ) * ((Complex.I / 2) * (p.2 * W (cs m ρ 1 (fun q => q.1 * Ψ q)) p))) (volume.restrict (band c)) := by
    simpa only [W_const_mul, W_mul_v (fun v => (v : ℂ))] using j3
  have j4' : Integrable (fun p : ℝ × ℝ => (f p : ℂ) * (p.2 * W (cs m ρ 2 Ψ) p)) (volume.restrict (band c)) := by
    simpa only [W_mul_v (fun v => (v : ℂ))] using j4
  have split : pr c f (fun p => ((W (ZS lam fun q => 1 / (2 * Complex.I) * cs m ρ 1 Ψ q) p - ((lam : ℂ) / (2 * Complex.I)) * W (cs m ρ 1 Ψ) p) -
      (Complex.I / 2) * (p.2 * W (cs m ρ 1 (fun q => q.1 * Ψ q)) p)) - p.2 * W (cs m ρ 2 Ψ) p) =
      ((pr c f (W (ZS lam fun q => 1 / (2 * Complex.I) * cs m ρ 1 Ψ q)) - pr c f (fun p => ((lam : ℂ) / (2 * Complex.I)) * W (cs m ρ 1 Ψ) p)) -
      pr c f (fun p => (Complex.I / 2) * (p.2 * W (cs m ρ 1 (fun q => q.1 * Ψ q)) p))) - pr c f (fun p => p.2 * W (cs m ρ 2 Ψ) p) := by
    rw [pr_sub (int_sub' (int_sub' j1 j2') j3') j4', pr_sub (int_sub' j1 j2') j3', pr_sub j1 j2']
  rw [split, c1, c1, G]
  have : W (fun q => 1 / (2 * Complex.I) * cs m ρ 1 Ψ q) = fun p => 1 / (2 * Complex.I) * W (cs m ρ 1 Ψ) p := funext fun p => W_const_mul _ _ p
  rw [this, c1]; ring

end HalfStrip.FreeTail.Outer
