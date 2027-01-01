/-
"Four Outer Spins at Fixed Differences", Section 2: at an interior point the density of the samples tends to `F` and the density of their
images tends to `ℒ F`.
-/
import HalfStrip.SamplingOut

namespace HalfStrip.Sampling

open MeasureTheory Set Filter Topology SquareRootGrowth SquareRootGrowth.Trial VolumeGap UniformGap

/-- A sequence of spins with fixed differences, `a → ∞` and `K²/a → γ²`. -/
structure Sq (c : ℕ → Spins) (m n lam γ : ℝ) : Prop where
  par23 : ∀ k, ((c k).a₂ + (c k).a₃) % 2 = 0
  par : ∀ k, ((c k).S + (c k).a₂ + (c k).a₃ + (c k).a₄ + (c k).a₅) % 2 = 0
  m_eq : ∀ k, (c k).m = m
  n_eq : ∀ k, (c k).n = n
  b_eq : ∀ k, (c k).b = (c k).a - lam / 2
  γ0 : 0 < γ
  hS : Tendsto (fun k => (c k).S) atTop atTop
  ha : Tendsto (fun k => (c k).a) atTop atTop
  hka : Tendsto (fun k => kk (c k).S ^ 2 / (c k).a) atTop (𝓝 (γ ^ 2))

/-- The limit of a link at a label of order `K`. -/
lemma link_lim {K b t : ℕ → ℝ} {n ν γ : ℝ} (hγ : 0 < γ) (hK : Tendsto K atTop atTop) (hb : Tendsto b atTop atTop)
    (hKb : Tendsto (fun k => K k ^ 2 / b k) atTop (𝓝 (γ ^ 2))) (hν : 0 < ν) (ht : Tendsto (fun k => t k / K k) atTop (𝓝 ν)) :
    Tendsto (fun k => √(linkSq (b k) n (t k)) - b k / 2) atTop (𝓝 ((1 - 4 * n ^ 2) / (16 * (ν ^ 2 * γ ^ 2)) - ν ^ 2 * γ ^ 2 / 4)) := by
  have he := hb.inv_tendsto_atTop
  have hw : Tendsto (fun k => t k ^ 2 / b k) atTop (𝓝 (ν ^ 2 * γ ^ 2)) := by
    refine ((ht.pow 2).mul hKb).congr' ?_
    filter_upwards [hK.eventually_gt_atTop 0] with k hk
    field_simp
  have hw0 : 0 < ν ^ 2 * γ ^ 2 := by positivity
  have htt : Tendsto t atTop atTop := by
    refine (ht.pos_mul_atTop hν hK).congr' ?_
    filter_upwards [hK.eventually_gt_atTop 0] with k hk
    field_simp
  have htb : Tendsto (fun k => t k ^ 2 / b k * (b k)⁻¹) atTop (𝓝 0) := by
    have := hw.mul he; rwa [mul_zero] at this
  have hsq : ∀ᶠ k in atTop, 0 < b k ∧ 1 ≤ t k ∧ 0 ≤ linkSq (b k) n (t k) := by
    filter_upwards [hb.eventually_gt_atTop 0, htt.eventually_ge_atTop (1 + |n|), htb.eventually_lt_const one_pos] with k h1 h2 h3
    have h4 := abs_nonneg n
    rw [show t k ^ 2 / b k * (b k)⁻¹ = t k ^ 2 / b k ^ 2 by field_simp, div_lt_one (by positivity)] at h3
    refine ⟨h1, by linarith, div_nonneg (mul_nonneg (by linarith) ?_) (by nlinarith)⟩
    have := sq_abs n; nlinarith
  refine link_limit hb (Eventually.of_forall fun k => Real.sqrt_nonneg _) ?_
  have h : Tendsto (fun k => (1 - 4 * n ^ 2) / (4 * (4 * (t k ^ 2 / b k) - (b k)⁻¹)) -
      t k ^ 2 / b k * (t k ^ 2 / b k - n ^ 2 * (b k)⁻¹) / (4 * (t k ^ 2 / b k) - (b k)⁻¹)) atTop
      (𝓝 ((1 - 4 * n ^ 2) / (4 * (4 * (ν ^ 2 * γ ^ 2) - 0)) -
        ν ^ 2 * γ ^ 2 * (ν ^ 2 * γ ^ 2 - n ^ 2 * 0) / (4 * (ν ^ 2 * γ ^ 2) - 0))) := by
    have hd := (hw.const_mul 4).sub he
    refine (tendsto_const_nhds.div (hd.const_mul 4) ?_).sub ((hw.mul (hw.sub (he.const_mul _))).div hd ?_) <;>
      rw [sub_zero] <;> positivity
  refine (h.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [hsq] with k ⟨h1, h2, h3⟩
    have h4 : 0 < 4 * t k ^ 2 - 1 := by nlinarith
    have h5 : 4 * (t k ^ 2 / b k) - (b k)⁻¹ = (4 * t k ^ 2 - 1) / b k := by field_simp
    rw [Real.sq_sqrt h3, h5]
    unfold linkSq
    field_simp; ring
  · congr 1; field_simp; ring

section
variable {c : ℕ → Spins} {m n lam γ : ℝ} (hc : Sq c m n lam γ) {s t : ℝ}
include hc

/-- The label `ℓ` over `K`. -/
lemma lab_l (hs : 0 < s) (h0 : 0 < t) (hpi : t < Real.pi) (d : ℝ) :
    Tendsto (fun k => ((jx (kk (c k).S) s : ℝ) + iy (mm (c k).S) t + d) / kk (c k).S) atTop
      (𝓝 ((Real.cosh s - Real.cos t) / 2)) := by
  have hK := kk_tendsto hc.hS
  refine ((((jx_ratio hK hs).add (iy_kk hc.hS h0 hpi)).add (rinv_zero hK d)).congr fun k => ?_).trans (le_of_eq (by ring_nf))
  rw [add_div, add_div]

/-- The label `k` over `K`. -/
lemma lab_k (hs : 0 < s) (h0 : 0 < t) (hpi : t < Real.pi) (d : ℝ) :
    Tendsto (fun k => (((c k).S : ℝ) / 2 + jx (kk (c k).S) s - iy (mm (c k).S) t + d) / kk (c k).S) atTop
      (𝓝 ((Real.cosh s + Real.cos t) / 2)) := by
  have hK := kk_tendsto hc.hS
  refine ((((jx_ratio hK hs).sub (iy_kk hc.hS h0 hpi)).add (rinv_zero hK (d - 1 / 2))).const_add 1 |>.congr
    fun k => ?_).trans (le_of_eq (by ring_nf))
  have := kk_pos (c k).S
  rw [kk_two (c k).S]; field_simp; ring

lemma b_tendsto : Tendsto (fun k => (c k).b) atTop atTop := by
  simp_rw [hc.b_eq]
  exact tendsto_atTop_add_const_right _ _ hc.ha

lemma hkb : Tendsto (fun k => kk (c k).S ^ 2 / (c k).b) atTop (𝓝 (γ ^ 2)) := by
  have h := hc.hka.div ((hc.ha.inv_tendsto_atTop.const_mul (lam / 2)).const_sub 1) (by norm_num)
  rw [mul_zero, sub_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [hc.ha.eventually_gt_atTop 0, (b_tendsto hc).eventually_gt_atTop 0] with k h1 h2
  rw [hc.b_eq] at h2 ⊢
  simp only [Pi.div_apply, Pi.inv_apply]
  have : 1 - lam / 2 * (c k).a⁻¹ = ((c k).a - lam / 2) / (c k).a := by field_simp
  rw [this]; field_simp

/-- A bounded multiple of `K` is below `a` in the end. -/
lemma K_small (Y Z : ℝ) : ∀ᶠ k in atTop, Y * kk (c k).S + Z ≤ (c k).a := by
  have hK := kk_tendsto hc.hS
  have h := (hc.hka.mul (rinv_zero hK Y)).add (hc.ha.inv_tendsto_atTop.const_mul Z)
  rw [mul_zero, mul_zero, add_zero] at h
  filter_upwards [h.eventually_lt_const one_pos, hK.eventually_gt_atTop 0, hc.ha.eventually_gt_atTop 0] with k h1 h2 h3
  simp only [Pi.inv_apply] at h1
  rw [show kk (c k).S ^ 2 / (c k).a * (Y / kk (c k).S) + Z * (c k).a⁻¹ = (Y * kk (c k).S + Z) / (c k).a by field_simp,
    div_lt_one h3] at h1
  exact h1.le

/-- The site of a fixed interior point is in the grid in the end. -/
lemma sit_ev (hs : 0 < s) (h0 : 0 < t) (hpi : t < Real.pi) {ε : ℕ} (hε : ε ≤ 1) :
    ∀ᶠ k in atTop, sit (c k).S ε (jx (kk (c k).S) s) (iy (mm (c k).S) t) ∈ (c k).sites := by
  have hK := kk_tendsto hc.hS
  have c1 := Real.one_lt_cosh.2 hs.ne'
  have c2 := Real.cos_le_one t
  have c3 := Real.neg_one_le_cos t
  have hct : -1 < Real.cos t := by
    rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl hpi
  have pos : ∀ {f : ℕ → ℝ} {ν : ℝ}, 0 < ν → Tendsto (fun k => f k / kk (c k).S) atTop (𝓝 ν) → Tendsto f atTop atTop :=
    fun hν h => (h.pos_mul_atTop hν hK).congr' (by
      filter_upwards [hK.eventually_gt_atTop 0] with k hk; field_simp)
  have g1 := (pos (by linarith) (lab_l hc hs h0 hpi 0)).eventually_ge_atTop m
  have g2 := (pos (by linarith) (lab_k hc hs h0 hpi 0)).eventually_ge_atTop n
  have g3 := (lab_l hc hs h0 hpi 0).eventually_le_const (show _ < (Real.cosh s + 1) by linarith)
  have g4 := (lab_k hc hs h0 hpi 0).eventually_le_const (show _ < (Real.cosh s + 1) by linarith)
  have g5 := (((iy_kk hc.hS h0 hpi).add (rinv_zero hK 1))).eventually_lt_const (show _ < (1 : ℝ) by linarith)
  filter_upwards [g1, g2, g3, g4, g5, K_small hc (Real.cosh s + 1) (|lam| + 2)] with k g1 g2 g3 g4 g5 g6
  have hK0 := kk_pos (c k).S
  rw [div_le_iff₀ hK0] at g3 g4
  rw [← add_div, div_lt_one hK0] at g5
  have hS := kk_two (c k).S
  have g7 : (Real.cosh s + 1) * kk (c k).S + 2 ≤ (c k).b := by
    rw [hc.b_eq]; have := le_abs_self lam; have := abs_nonneg lam; linarith
  have g6' : (Real.cosh s + 1) * kk (c k).S + 2 ≤ (c k).a := by have := abs_nonneg lam; linarith
  rw [← hc.m_eq k] at g1; rw [← hc.n_eq k] at g2
  unfold Spins.m at g1; unfold Spins.n at g2; unfold Spins.a at g6'; unfold Spins.b at g7
  generalize jx (kk (c k).S) s = i at *
  generalize iy (mm (c k).S) t = l at *
  have g1' := abs_le.1 (show |((c k).a₂ : ℝ) - (c k).a₃| ≤ 2 * i + 2 * l by linarith)
  have g2' := abs_le.1 (show |((c k).a₄ : ℝ) - (c k).a₅| ≤ (c k).S + 2 * i - 2 * l by linarith)
  have p1 := hc.par23 k; have p2 := hc.par k
  have q1 : ((c k).a₂ : ℤ) - (c k).a₃ ≤ 2 * i + 2 * l := by exact_mod_cast g1'.2
  have q2 : ((c k).a₃ : ℤ) - (c k).a₂ ≤ 2 * i + 2 * l := by
    exact_mod_cast (show ((c k).a₃ : ℝ) - (c k).a₂ ≤ 2 * i + 2 * l by linarith)
  have q3 : (2 : ℤ) * i + 2 * l + 2 ≤ (c k).a₂ + (c k).a₃ := by
    exact_mod_cast (show (2 : ℝ) * i + 2 * l + 2 ≤ (c k).a₂ + (c k).a₃ by linarith)
  have q4 : ((c k).a₄ : ℤ) - (c k).a₅ ≤ (c k).S + 2 * i - 2 * l := by exact_mod_cast g2'.2
  have q5 : ((c k).a₅ : ℤ) - (c k).a₄ ≤ (c k).S + 2 * i - 2 * l := by
    exact_mod_cast (show ((c k).a₅ : ℝ) - (c k).a₄ ≤ (c k).S + 2 * i - 2 * l by linarith)
  have q6 : ((c k).S : ℤ) + 2 * i - 2 * l ≤ (c k).a₄ + (c k).a₅ := by
    exact_mod_cast (show ((c k).S : ℝ) + 2 * i - 2 * l ≤ (c k).a₄ + (c k).a₅ by linarith)
  have q7 : 2 * l + 1 < (c k).S := by exact_mod_cast (show 2 * (l : ℝ) + 1 < (c k).S by linarith)
  refine mem_gridSite.2 ?_
  simp only [sit]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨q4, q5, q6, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

variable {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hs : 0 < s) (h0 : 0 < t) (hpi : t < Real.pi)
include hF hs h0 hpi

/-- The values at the four corners. -/
lemma cv_lim : Tendsto (fun k => cv F (c k).S (jx (kk (c k).S) s) (iy (mm (c k).S) t)) atTop (𝓝 (F (s, t))) ∧
    Tendsto (fun k => cv F (c k).S (jx (kk (c k).S) s) (iy (mm (c k).S) t + 1)) atTop (𝓝 (F (s, t))) ∧
    Tendsto (fun k => cv F (c k).S (jx (kk (c k).S) s + 1) (iy (mm (c k).S) t)) atTop (𝓝 (F (s, t))) ∧
    Tendsto (fun k => cv F (c k).S (jx (kk (c k).S) s + 1) (iy (mm (c k).S) t + 1)) atTop (𝓝 (F (s, t))) := by
  obtain ⟨s1, s2⟩ := rs_tendsto (kk_tendsto hc.hS) hs
  obtain ⟨t1, t2⟩ := mt_tendsto (mm_tendsto hc.hS) h0 hpi
  exact ⟨corner_tendsto hF s1 t1, corner_tendsto hF s1 t2, corner_tendsto hF s2 t1, corner_tendsto hF s2 t2⟩

lemma srcV_lim : Tendsto (fun k => srcV F (c k) (jx (kk (c k).S) s) (iy (mm (c k).S) t)) atTop (𝓝 (F (s, t))) := by
  have h1 := (cv_lim hc hF hs h0 hpi).2.2.2.const_mul 2
  have h2 := (weight_lim hc.hS hs h0 hpi le_rfl).sqrt
  rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le] at h2
  have h := h1.div h2 two_ne_zero
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at h
  refine h.congr' ?_
  filter_upwards [sit_ev hc hs h0 hpi le_rfl] with k hk
  rw [srcV_eq hk, Dsq_src (src_col hk)]; rfl

lemma mixD_lim : Tendsto (fun k => mixD F (c k).S (jx (kk (c k).S) s) (iy (mm (c k).S) t) /
    ar (c k).S (jx (kk (c k).S) s) (iy (mm (c k).S) t)) atTop (𝓝 (trialST F s t)) := by
  obtain ⟨s1, s2⟩ := rs_tendsto (kk_tendsto hc.hS) hs
  obtain ⟨t1, t2⟩ := mt_tendsto (mm_tendsto hc.hS) h0 hpi
  have hl : ∀ k, iy (mm (c k).S) t < mm (c k).S := fun k => iy_lt (mm_pos _) h0 hpi
  choose z hz1 hz2 hz3 using fun k => mixD_mvt hF (i := jx (kk (c k).S) s) (hl k)
  have z1 : Tendsto (fun k => (z k).1) atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le s1 s2 (fun k => (hz1 k).1.le) fun k => (hz1 k).2.le
  have z2 : Tendsto (fun k => (z k).2) atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le t1 t2 (fun k => (hz2 k).1.le) fun k => (hz2 k).2.le
  have hG : Tendsto (fun k => trialST F (z k).1 (z k).2) atTop (𝓝 (trialST F s t)) :=
    ((trialST_continuous hF).tendsto (s, t)).comp (z1.prodMk_nhds z2)
  refine hG.congr fun k => ?_
  rw [hz3 k, mul_div_cancel_right₀ _ (ar_pos _ (hl k)).ne']

/-- The limit of the errors of the four links. -/
lemma errs_lim : Tendsto (fun k => errs F (c k) (jx (kk (c k).S) s) (iy (mm (c k).S) t)) atTop
    (𝓝 (2 * (((1 - 4 * m ^ 2) / (16 * (((Real.cosh s - Real.cos t) / 2) ^ 2 * γ ^ 2)) -
        ((Real.cosh s - Real.cos t) / 2) ^ 2 * γ ^ 2 / 4) -
      ((1 - 4 * n ^ 2) / (16 * (((Real.cosh s + Real.cos t) / 2) ^ 2 * γ ^ 2)) -
        ((Real.cosh s + Real.cos t) / 2) ^ 2 * γ ^ 2 / 4 - lam / 4)) * F (s, t))) := by
  have hK := kk_tendsto hc.hS
  have c1 := Real.one_lt_cosh.2 hs.ne'
  have c2 := Real.cos_le_one t
  have c3 := Real.neg_one_le_cos t
  obtain ⟨f00, f01, f10, f11⟩ := cv_lim hc hF hs h0 hpi
  have x : ∀ d : ℝ, _ := fun d => link_lim (n := m) hc.γ0 hK hc.ha hc.hka (by linarith) (lab_l hc hs h0 hpi d)
  have y : ∀ d : ℝ, _ := fun d =>
    (link_lim (n := n) hc.γ0 hK (b_tendsto hc) (hkb hc) (by linarith) (lab_k hc hs h0 hpi d)).sub_const (lam / 4)
  have h := ((((x 1).mul f11).add ((x 0).mul f00)).sub ((y 0).mul f01)).sub ((y 1).mul f10)
  refine (h.congr fun k => ?_).trans (le_of_eq (by congr 1; ring))
  unfold errs
  rw [hc.b_eq, hc.m_eq, hc.n_eq, add_zero, add_zero]
  ring

/-- The limit of the density of the images. -/
lemma outV_lim {closed : Prop} {δ X B M D Γ : ℝ} (hT : Test F closed δ X B M) (hR : ∀ᶠ k in atTop, Reg (c k) D δ X Γ)
    (hcl : ∀ k, (c k).S % 2 = 0 → closed) :
    Tendsto (fun k => outV F (c k) (jx (kk (c k).S) s) (iy (mm (c k).S) t)) atTop (𝓝 (stripL m n lam γ F (s, t))) := by
  have hsh := Real.sinh_pos_iff.2 hs
  have hsn := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have c1 := Real.one_lt_cosh.2 hs.ne'
  have c2 := Real.cos_le_one t
  have c3 := Real.neg_one_le_cos t
  have h2 := (weight_lim hc.hS hs h0 hpi (Nat.zero_le 1)).sqrt
  rw [show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq two_pos.le] at h2
  have h3 := (((errs_lim hc hF hs h0 hpi).const_mul 2).mul hc.hka).div (ar_limit hc.hS hs h0 hpi) (by positivity)
  have h := h2.mul ((mixD_lim hc hF hs h0 hpi).add h3)
  refine (h.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [sit_ev hc hs h0 hpi (Nat.zero_le 1), hR] with k hk hr
    have ha := a_pos (c k)
    have hK := kk_pos (c k).S
    have hA := ar_pos (jx (kk (c k).S) s) (iy_lt (mm_pos (c k).S) h0 hpi)
    rw [outV_eq hT hr (hcl k) hk, Dsq_out (out_col hk)]
    simp only [Pi.div_apply, add_zero]
    congr 2
    field_simp
  · congr 1
    have e : stripL m n lam γ F (s, t) = 2 * trialST F s t + potential m n lam γ (s, t) * F (s, t) := rfl
    rw [e]
    unfold potential
    dsimp only
    have h4 : Real.cosh s - Real.cos t ≠ 0 := by linarith
    have h5 : Real.cosh s + Real.cos t ≠ 0 := by linarith
    have h6 := hc.γ0.ne'
    field_simp
    ring

end

end HalfStrip.Sampling
