/-
"Which Ends of the Strip Are Free?" (`uniform_gap/growth/strip/ends.tex`), Section 3, the right equation for even `λ = 2D ≥ 0`: two families
of decaying solutions without conditions at the walls. With `v = -cos t` the functions
`(v + ih)^D e^{-iUh/2} / h`, `h = √(Q - v²)`, solve the equation for `Q > 1`; the first family is their integral over `2 < Q < K`. The second is
`∫ (v - ih sin φ)^D e^{iUh sin φ / 2} (h cos φ)^{2N} dφ` over `|φ| < π / 2` with `h = √(K - v²)`. One integration by parts gives the decay.
-/
import FreeEnd.RightWaveSol

namespace FreeEnd.RightWave

open MeasureTheory Set intervalIntegral Complex

/-! ### The decay -/

/-- An oscillating integral is `O(1 / (1 + U))` if the phase factor can be integrated. -/
theorem decay {a b : ℝ} (hab : a ≤ b) {g H : ℝ → ℝ → ℂ} {e e' : ℝ → ℝ → ℝ → ℂ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2)
    (hH : ContDiff ℝ 1 fun p : ℝ × ℝ => H p.1 p.2) (he : ∀ U t x, ‖e U t x‖ = 1) (hd : ∀ U t x, HasDerivAt (e U t) (e' U t x) x)
    (hc : ∀ U t, Continuous (e' U t)) (hi : ∀ U t x, U * (g t x * e U t x) = H t x * e' U t x) :
    ∃ C : ℝ, ∀ U, 0 ≤ U → ∀ t ∈ Icc 0 Real.pi, |(∫ x in a..b, g t x * e U t x).re| ≤ C / √(1 + U) := by
  let H' : ℝ → ℝ → ℂ := fun t x => fderiv ℝ (fun p : ℝ × ℝ => H p.1 p.2) (t, x) (0, 1)
  have h1 : ∀ t x, HasDerivAt (H t) (H' t x) x := fun t x =>
    ((hH.differentiable one_ne_zero) (t, x)).hasFDerivAt.comp_hasDerivAt (f := fun x => (t, x)) x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have hH' : Continuous fun p : ℝ × ℝ => H' p.1 p.2 := (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn hH.continuous.continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn hH'.continuousOn
  have hle : ∀ {f : ℝ → ℂ} {C : ℝ}, (∀ x ∈ Icc a b, ‖f x‖ ≤ C) → ‖∫ x in a..b, f x‖ ≤ C * (b - a) := fun {f C} hf => by
    have := norm_integral_le_of_norm_le_const (a := a) (b := b) (f := f) (C := C) fun x hx => by
      rw [uIoc_of_le hab] at hx
      exact hf x ⟨hx.1.le, hx.2⟩
    rwa [abs_of_nonneg (by linarith)] at this
  refine ⟨C1 * (b - a) + (C2 + C2 + C3 * (b - a)), fun U hU t ht => ?_⟩
  set J := ∫ x in a..b, g t x * e U t x
  have b1 : ‖J‖ ≤ C1 * (b - a) := hle fun x hx => by rw [norm_mul, he, mul_one]; exact hC1 (t, x) ⟨ht, hx⟩
  have b2 : ‖(U : ℂ) * J‖ ≤ C2 + C2 + C3 * (b - a) := by
    have e1 : (U : ℂ) * J = H t b * e U t b - H t a * e U t a - ∫ x in a..b, H' t x * e U t x := by
      rw [← intervalIntegral.integral_const_mul, ← integral_mul_deriv_eq_deriv_mul (fun x _ => h1 t x) (fun x _ => hd U t x)
        ((hH'.comp (f := fun x : ℝ => (t, x)) (by fun_prop)).intervalIntegrable _ _) ((hc U t).intervalIntegrable _ _)]
      exact integral_congr fun x _ => hi U t x
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (hle fun x hx => ?_))
    · rw [norm_mul, he, mul_one]; exact hC2 (t, b) ⟨ht, hab, le_rfl⟩
    · rw [norm_mul, he, mul_one]; exact hC2 (t, a) ⟨ht, le_rfl, hab⟩
    · rw [norm_mul, he, mul_one]; exact hC3 (t, x) ⟨ht, hx⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg hU] at b2
  have h0 : 0 < 1 + U := by linarith
  have h2 : √(1 + U) ≤ 1 + U := Real.sqrt_le_iff.2 ⟨h0.le, by nlinarith⟩
  rw [le_div_iff₀ (Real.sqrt_pos.2 h0)]
  calc _ ≤ ‖J‖ * (1 + U) := mul_le_mul (abs_re_le_norm _) h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    _ ≤ _ := by linarith

/-! ### The height of a chord -/

theorem sub_cos_pos {q : ℝ} (hq : 1 < q) (t : ℝ) : 0 < q - Real.cos t ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]

theorem hasDerivAt_sqrt_t {q : ℝ} (hq : 1 < q) (t : ℝ) :
    HasDerivAt (fun s => √(q - Real.cos s ^ 2)) (Real.cos t * Real.sin t / √(q - Real.cos t ^ 2)) t := by
  refine ((((Real.hasDerivAt_cos t).pow 2).const_sub q).sqrt (sub_cos_pos hq t).ne').congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem contDiff_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {f : E → ℝ} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun p => (f p : ℂ) := ofRealCLM.contDiff.comp hf

/-! ### The first family -/

/-- The height for `Q = 2 + x²`. -/
noncomputable def hgt (t x : ℝ) : ℝ := √(2 + x ^ 2 - Real.cos t ^ 2)

theorem hgt_pos (t x : ℝ) : 0 < hgt t x := Real.sqrt_pos.2 (sub_cos_pos (by nlinarith [sq_nonneg x]) t)

theorem hgt_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) : ContDiff ℝ n fun p => hgt (f p) (g p) := by
  unfold hgt
  exact ContDiff.sqrt ((contDiff_const.add (hg.pow 2)).sub (hf.cos.pow 2)) fun p => (sub_cos_pos (by nlinarith [sq_nonneg (g p)]) _).ne'

/-- The amplitude of the first family. -/
noncomputable def sideAmp (D : ℕ) (t x : ℝ) : ℂ := -I * (((-Real.cos t : ℝ) : ℂ) + (hgt t x : ℝ) * I) ^ D * ((2 * x / hgt t x : ℝ) : ℂ)

/-- The phase factor of the first family. -/
noncomputable def sidePhase (u t x : ℝ) : ℂ := cexp (((-(u * hgt t x / 2) : ℝ) : ℂ) * I)

theorem sideAmp_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} (D : ℕ) {f g : E → ℝ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) : ContDiff ℝ n fun p => sideAmp D (f p) (g p) := by
  unfold sideAmp
  exact (contDiff_const.mul (((contDiff_ofReal hf.cos.neg).add ((contDiff_ofReal (hgt_contDiff hf hg)).mul contDiff_const)).pow D)).mul
    (contDiff_ofReal ((contDiff_const.mul hg).div (hgt_contDiff hf hg) fun p => (hgt_pos _ _).ne'))

theorem side_isRight (D : ℕ) (X : ℝ) : IsRight (2 * D) fun p => (∫ x in (0 : ℝ)..X, sideAmp D p.2 x * sidePhase p.1 p.2 x).re := by
  let L : ℝ → ℝ → ℝ → ℂ := fun u t x => -I * D * Real.sin t / hgt t x - I * u * Real.cos t * Real.sin t / (2 * hgt t x) -
    Real.cos t * Real.sin t / (hgt t x : ℂ) ^ 2
  have hh : ∀ t x, HasDerivAt (fun s => hgt s x) (Real.cos t * Real.sin t / hgt t x) t := fun t x =>
    hasDerivAt_sqrt_t (by nlinarith [sq_nonneg x]) t
  refine isRight_integral (F := fun u t x => sideAmp D t x * sidePhase u t x) (Ft := fun u t x => sideAmp D t x * sidePhase u t x * L u t x)
    (FUt := fun u t x => sideAmp D t x * sidePhase u t x * (-I * hgt t x / 2) * L u t x +
      sideAmp D t x * sidePhase u t x * (-(I * Real.cos t * Real.sin t / (2 * hgt t x)))) (G := fun _ _ _ => 0) ?_ (fun u t x => ?_)
    (fun u t x => ?_) (fun u t x => ?_) fun _ _ => rfl
  · refine (sideAmp_contDiff D (by fun_prop) (by fun_prop)).mul ?_
    unfold sidePhase
    exact ((contDiff_ofReal ((contDiff_fst.fst.mul (hgt_contDiff (by fun_prop) (by fun_prop))).div_const 2).neg).mul contDiff_const).cexp
  · have h0 : (hgt t x : ℂ) ≠ 0 := by exact_mod_cast (hgt_pos t x).ne'
    have h0' := (hgt_pos t x).ne'
    have hz : HasDerivAt (fun s => ((-Real.cos s : ℝ) : ℂ) + (hgt s x : ℝ) * I)
        (-I * Real.sin t / hgt t x * (((-Real.cos t : ℝ) : ℂ) + (hgt t x : ℝ) * I)) t := by
      refine ((Real.hasDerivAt_cos t).neg.ofReal_comp.add ((hh t x).ofReal_comp.mul_const I)).congr_deriv ?_
      push_cast
      field_simp
      linear_combination (sin t * hgt t x) * I_sq
    have hzD : HasDerivAt (fun s => (((-Real.cos s : ℝ) : ℂ) + (hgt s x : ℝ) * I) ^ D)
        (D * (-I * Real.sin t / hgt t x) * (((-Real.cos t : ℝ) : ℂ) + (hgt t x : ℝ) * I) ^ D) t := by
      refine (hz.pow D).congr_deriv ?_
      cases D with
      | zero => simp
      | succ D => rw [Nat.add_sub_cancel]; ring
    have hr := ((hasDerivAt_const t (2 * x)).div (hh t x) h0').ofReal_comp
    have he := (((((hh t x).const_mul u).div_const 2).neg.ofReal_comp).mul_const I).cexp
    refine (((hzD.const_mul (-I)).mul hr).mul he).congr_deriv ?_
    simp only [L, sideAmp, sidePhase, Pi.mul_apply, Pi.div_apply, Pi.neg_apply]
    push_cast
    field_simp
    ring
  · have he := ((((((hasDerivAt_id u).mul_const (hgt t x)).div_const 2).neg.ofReal_comp).mul_const I).cexp).const_mul (sideAmp D t x)
    have hl := (((((hasDerivAt_id u).ofReal_comp.const_mul I).mul_const (Real.cos t : ℂ)).mul_const (Real.sin t : ℂ)).div_const
      (2 * (hgt t x : ℂ))).const_sub (-I * D * Real.sin t / hgt t x) |>.sub_const (Real.cos t * Real.sin t / (hgt t x : ℂ) ^ 2)
    refine (he.mul hl).congr_deriv ?_
    simp only [L, sidePhase, id, Pi.neg_apply]
    push_cast
    ring
  · convert hasDerivAt_const x (0 : ℂ) using 1
    have h0 : (hgt t x : ℂ) ≠ 0 := by exact_mod_cast (hgt_pos t x).ne'
    simp only [L]
    push_cast
    field_simp
    ring_nf
    simp only [I_sq]
    ring

theorem side_mem (D : ℕ) {X : ℝ} (hX : 0 ≤ X) : (fun t => (∫ x in (0 : ℝ)..X, sideAmp D t x).re) ∈ sol (2 * D) False False := by
  refine ⟨_, side_isRight D X, False.elim, False.elim, fun t _ => by simp [sidePhase], ?_⟩
  have hx : ∀ t x, HasDerivAt (fun x => hgt t x) (x / hgt t x) x := fun t x => by
    refine (((((hasDerivAt_id x).pow 2).const_add 2).sub_const _).sqrt (sub_cos_pos (by simp only [Pi.pow_apply, id]; nlinarith [sq_nonneg x]) t).ne').congr_deriv ?_
    simp only [hgt, id, Pi.pow_apply]
    field_simp
    ring
  refine decay hX (e := sidePhase) (e' := fun u t x => sidePhase u t x * (((-(u * (x / hgt t x) / 2) : ℝ) : ℂ) * I))
    (H := fun t x => 4 * (((-Real.cos t : ℝ) : ℂ) + (hgt t x : ℝ) * I) ^ D) ?_ ?_ (fun u t x => ?_) (fun u t x => ?_) (fun u t => ?_)
    fun u t x => ?_
  · exact (sideAmp_contDiff (n := 0) D contDiff_fst contDiff_snd).continuous
  · exact contDiff_const.mul (((contDiff_ofReal contDiff_fst.cos.neg).add
      ((contDiff_ofReal (hgt_contDiff contDiff_fst contDiff_snd)).mul contDiff_const)).pow D)
  · exact norm_exp_ofReal_mul_I _
  · exact (((((hx t x).const_mul u).div_const 2).neg.ofReal_comp).mul_const I).cexp
  · have c := (hgt_contDiff (n := 0) (f := fun _ : ℝ => t) (g := fun x : ℝ => x) contDiff_const contDiff_id).continuous
    have c' : Continuous fun x => x / hgt t x := continuous_id.div c fun x => (hgt_pos t x).ne'
    unfold sidePhase
    fun_prop
  · have h0 : (hgt t x : ℂ) ≠ 0 := by exact_mod_cast (hgt_pos t x).ne'
    simp only [sideAmp]
    push_cast
    field_simp
    ring

/-! ### The second family -/

/-- The amplitude of the second family, `N = M + 1`. -/
noncomputable def diskAmp (K : ℝ) (D M : ℕ) (t x : ℝ) : ℂ :=
  (((-Real.cos t : ℝ) : ℂ) - (√(K - Real.cos t ^ 2) * Real.sin x : ℝ) * I) ^ D * (((K - Real.cos t ^ 2) ^ (M + 1) * Real.cos x ^ (2 * M + 2) : ℝ) : ℂ)

/-- The phase factor of the second family. -/
noncomputable def diskPhase (K u t x : ℝ) : ℂ := cexp (((u * (√(K - Real.cos t ^ 2) * Real.sin x) / 2 : ℝ) : ℂ) * I)

theorem sqrt_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {K : ℝ} (hK : 1 < K) {f : E → ℝ}
    (hf : ContDiff ℝ n f) : ContDiff ℝ n fun p => √(K - Real.cos (f p) ^ 2) :=
  ContDiff.sqrt (contDiff_const.sub (hf.cos.pow 2)) fun _ => (sub_cos_pos hK _).ne'

theorem diskAmp_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞} {K : ℝ} (hK : 1 < K) (D M : ℕ) {f g : E → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) : ContDiff ℝ n fun p => diskAmp K D M (f p) (g p) := by
  unfold diskAmp
  exact (((contDiff_ofReal hf.cos.neg).sub ((contDiff_ofReal ((sqrt_contDiff hK hf).mul hg.sin)).mul contDiff_const)).pow D).mul
    (contDiff_ofReal (((contDiff_const.sub (hf.cos.pow 2)).pow _).mul (hg.cos.pow _)))

theorem disk_isRight {K : ℝ} (hK : 1 < K) (D M : ℕ) :
    IsRight (2 * D) fun p => (∫ x in (-(Real.pi / 2))..(Real.pi / 2), diskAmp K D M p.2 x * diskPhase K p.1 p.2 x).re := by
  let h : ℝ → ℝ := fun t => √(K - Real.cos t ^ 2)
  let z : ℝ → ℝ → ℂ := fun t x => ((-Real.cos t : ℝ) : ℂ) - (h t * Real.sin x : ℝ) * I
  let m : ℝ → ℝ → ℂ := fun t x => (((K - Real.cos t ^ 2) ^ (M + 1) * Real.cos x ^ (2 * M + 2) : ℝ) : ℂ)
  let ht' : ℝ → ℝ := fun t => Real.cos t * Real.sin t / h t
  let B : ℝ → ℝ → ℝ → ℂ := fun u t x => D * z t x ^ (D - 1) * (Real.sin t - (ht' t * Real.sin x : ℝ) * I) * m t x +
    z t x ^ D * m t x * (I * u * ht' t * Real.sin x / 2 + 2 * (M + 1) * ht' t / h t)
  have hh : ∀ t, HasDerivAt h (ht' t) t := hasDerivAt_sqrt_t hK
  have hp : ∀ t, 0 < h t := fun t => Real.sqrt_pos.2 (sub_cos_pos hK t)
  have hs : ∀ t, h t ^ 2 = K - Real.cos t ^ 2 := fun t => Real.sq_sqrt (sub_cos_pos hK t).le
  refine isRight_integral (F := fun u t x => diskAmp K D M t x * diskPhase K u t x) (Ft := fun u t x => diskPhase K u t x * B u t x)
    (FUt := fun u t x => diskPhase K u t x * (I * h t * Real.sin x / 2) * B u t x + diskPhase K u t x *
      (z t x ^ D * m t x * (I * ht' t * Real.sin x / 2)))
    (G := fun u t x => -2 * I * ht' t * (z t x ^ D * (((K - Real.cos t ^ 2) ^ (M + 1) * Real.cos x ^ (2 * M + 3) : ℝ) : ℂ) *
      diskPhase K u t x)) ?_ (fun u t x => ?_) (fun u t x => ?_) (fun u t x => ?_) fun u t => ?_
  · refine (diskAmp_contDiff hK D M (by fun_prop) (by fun_prop)).mul ?_
    unfold diskPhase
    exact ((contDiff_ofReal ((contDiff_fst.fst.mul ((sqrt_contDiff hK (f := fun p : (ℝ × ℝ) × ℝ => p.1.2) (by fun_prop)).mul
      (by fun_prop))).div_const 2)).mul contDiff_const).cexp
  · have h0 := (hp t).ne'
    have h0' : (h t : ℂ) ≠ 0 := by exact_mod_cast h0
    have hz : HasDerivAt (fun s => z s x) (Real.sin t - (ht' t * Real.sin x : ℝ) * I) t := by
      refine ((Real.hasDerivAt_cos t).neg.ofReal_comp.sub ((((hh t).mul_const (Real.sin x)).ofReal_comp).mul_const I)).congr_deriv ?_
      push_cast
      ring
    have hm : HasDerivAt (fun s => m s x) (m t x * (2 * (M + 1) * ht' t / h t)) t := by
      refine ((((((Real.hasDerivAt_cos t).pow 2).const_sub K).pow (M + 1)).mul_const (Real.cos x ^ (2 * M + 2))).ofReal_comp).congr_deriv ?_
      have e : m t x * (2 * (M + 1) * ht' t / h t) = (((K - Real.cos t ^ 2) ^ (M + 1) * Real.cos x ^ (2 * M + 2) *
          (2 * (M + 1) * ht' t / h t) : ℝ) : ℂ) := by simp only [m]; push_cast; ring
      rw [e, ofReal_inj]
      simp only [Pi.pow_apply, ht', ← hs t, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
    have he := (((((hh t).mul_const (Real.sin x)).const_mul u).div_const 2).ofReal_comp.mul_const I).cexp
    refine (((hz.pow D).mul hm).mul he).congr_deriv ?_
    simp only [B, diskPhase, Pi.mul_apply, Pi.pow_apply]
    push_cast
    ring
  · have he := ((((hasDerivAt_id u).mul_const (h t * Real.sin x)).div_const 2).ofReal_comp.mul_const I).cexp
    have hb := (((((((hasDerivAt_id u).ofReal_comp.const_mul I).mul_const (ht' t : ℂ)).mul_const (Real.sin x : ℂ)).div_const 2).add_const
      (2 * (M + 1) * ht' t / h t : ℂ)).const_mul (z t x ^ D * m t x)).const_add
        (D * z t x ^ (D - 1) * (Real.sin t - (ht' t * Real.sin x : ℝ) * I) * m t x)
    refine (he.mul hb).congr_deriv ?_
    simp only [B, diskPhase, id, h]
    push_cast
    ring
  · have h0' : (h t : ℂ) ≠ 0 := by exact_mod_cast (hp t).ne'
    have hz : HasDerivAt (fun x => z t x) (-(h t * Real.cos x : ℝ) * I) x := by
      refine ((((Real.hasDerivAt_sin x).const_mul (h t)).ofReal_comp.mul_const I).const_sub ((-Real.cos t : ℝ) : ℂ)).congr_deriv ?_
      ring
    have hm := (((Real.hasDerivAt_cos x).pow (2 * M + 3)).const_mul ((K - Real.cos t ^ 2) ^ (M + 1))).ofReal_comp
    have he := ((((Real.hasDerivAt_sin x).const_mul (h t)).const_mul u).div_const 2).ofReal_comp.mul_const I |>.cexp
    refine ((((hz.pow D).mul hm).mul he).const_mul (-2 * I * ht' t)).congr_deriv ?_
    have hY : (D : ℂ) * z t x ^ (D - 1) * z t x = D * z t x ^ D := by
      cases D with
      | zero => simp
      | succ D => rw [Nat.add_sub_cancel]; ring
    have hZ : z t x = -Real.cos t - h t * Real.sin x * I := by simp only [z]; push_cast; ring
    have hT : (ht' t : ℂ) * h t = Real.cos t * Real.sin t := by simp only [ht']; push_cast; field_simp
    have hsc : (Real.sin x : ℂ) ^ 2 + (Real.cos x : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq x
    have hP : cexp (((u * (h t * Real.sin x) / 2 : ℝ) : ℂ) * I) = diskPhase K u t x := rfl
    simp only [B, m, diskAmp, Pi.mul_apply, Pi.pow_apply, hP]
    change _ = 4 * _ + _ * (z t x ^ D * _ * _)
    rw [show 2 * M + 3 - 1 = 2 * M + 2 by omega, pow_succ (Real.cos x) (2 * M + 2)]
    push_cast [← hs t]
    rw [← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin]
    generalize z t x ^ (D - 1) = Y at *
    generalize z t x ^ D = Z at *
    generalize diskPhase K u t x = P at *
    generalize (Real.cos x : ℂ) ^ (2 * M + 2) = T at *
    rw [hZ] at hY
    generalize (ht' t : ℂ) = w at *
    generalize (h t : ℂ) = r at *
    generalize (Real.sin x : ℂ) = s at *
    generalize (Real.cos x : ℂ) = c at *
    generalize (Real.sin t : ℂ) = S at *
    generalize (Real.cos t : ℂ) = v at *
    field_simp
    linear_combination T * P * ((8 * I ^ 2 * w * r * D * Y - 4 * I ^ 2 * w * r * Z * u) * hsc + (8 * I ^ 2 * D * Y - 4 * I ^ 2 * Z * u) * hT +
      (8 * v * S * D * Y - 4 * v * S * Z * u) * I_sq + 8 * S * hY)
  · simp

theorem disk_mem {K : ℝ} (hK : 1 < K) (D M : ℕ) :
    (fun t => (∫ x in (-(Real.pi / 2))..(Real.pi / 2), diskAmp K D M t x).re) ∈ sol (2 * D) False False := by
  refine ⟨_, disk_isRight hK D M, False.elim, False.elim, fun t _ => by simp [diskPhase], ?_⟩
  refine decay (by linarith [Real.pi_pos]) (e := diskPhase K)
    (e' := fun u t x => diskPhase K u t x * (((u * (√(K - Real.cos t ^ 2) * Real.cos x) / 2 : ℝ) : ℂ) * I))
    (H := fun t x => -2 * I * ((1 / √(K - Real.cos t ^ 2) : ℝ) : ℂ) * ((((-Real.cos t : ℝ) : ℂ) -
      (√(K - Real.cos t ^ 2) * Real.sin x : ℝ) * I) ^ D * (((K - Real.cos t ^ 2) ^ (M + 1) * Real.cos x ^ (2 * M + 1) : ℝ) : ℂ)))
    ?_ ?_ (fun u t x => ?_) (fun u t x => ?_) (fun u t => ?_) fun u t x => ?_
  · exact (diskAmp_contDiff (n := 0) hK D M contDiff_fst contDiff_snd).continuous
  · have h1 := sqrt_contDiff (n := 1) hK (f := fun p : ℝ × ℝ => p.1) contDiff_fst
    exact (contDiff_const.mul (contDiff_ofReal (contDiff_const.div h1 fun _ => (Real.sqrt_pos.2 (sub_cos_pos hK _)).ne'))).mul
      ((((contDiff_ofReal contDiff_fst.cos.neg).sub ((contDiff_ofReal (h1.mul contDiff_snd.sin)).mul contDiff_const)).pow D).mul
        (contDiff_ofReal (((contDiff_const.sub (contDiff_fst.cos.pow 2)).pow _).mul (contDiff_snd.cos.pow _))))
  · exact norm_exp_ofReal_mul_I _
  · exact ((((Real.hasDerivAt_sin x).const_mul _).const_mul u).div_const 2).ofReal_comp.mul_const I |>.cexp
  · unfold diskPhase
    fun_prop
  · have h0 : (√(K - Real.cos t ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (sub_cos_pos hK t)).ne'
    simp only [diskAmp]
    rw [pow_succ (Real.cos x) (2 * M + 1)]
    push_cast
    field_simp
    linear_combination (u * (K - cos (t : ℂ) ^ 2) ^ (M + 1) * cos (x : ℂ) ^ (2 * M + 2) * diskPhase K u t x *
      (-cos (t : ℂ) - √(K - Real.cos t ^ 2) * sin (x : ℂ) * I) ^ D) * I_sq

end FreeEnd.RightWave
