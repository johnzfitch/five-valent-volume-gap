/-
The right end, part 18: `right_dense`. A function orthogonal to all means on `(-∞, Y)` is zero.
-/
import PrescribedMean.RightPsi
import PrescribedMean.RightVolt
import PrescribedMean.RightAvg
import PrescribedMean.RightOdd
import PrescribedMean.RightNot

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {σ : ℝ} {k : ℕ} {φ : ℝ → ℝ} {Y : ℝ}

/-- The change of the base point. -/
theorem ZZ_base {γ : ℝ → ℝ} {c b : ℝ} (hc : 0 < c) (hγ : ContDiff ℝ (MM k) γ) (h1 : ∀ y ≤ c, γ y = 0) (hb : ∀ᶠ y in 𝓝 b, γ y = 0) (p : ℝ × ℝ) :
    ZZ σ k (iteratedDeriv (MM k) γ) 0 p = ZZ σ k (iteratedDeriv (MM k) γ) b p - (-1) ^ MM k * ∫ y in (0 : ℝ)..b, KK σ k (1 + (MM k : ℤ)) p y * γ y := by
  have hgc : Continuous (iteratedDeriv (MM k) γ) := hγ.continuous_iteratedDeriv _ le_rfl
  have hc1 : Continuous fun y => TT σ 1 0 k (uu p.1) (-Real.cos p.2) (xx p.1 - y) * iteratedDeriv (MM k) γ y :=
    ((continuous_TT k 1 0).comp (by fun_prop : Continuous fun y : ℝ => (uu p.1, -Real.cos p.2, xx p.1 - y))).mul hgc
  have h2 := ibp (σ := σ) (a := 0) (b := b) (by filter_upwards [Iio_mem_nhds hc] with y hy using h1 y (le_of_lt hy)) hb k (uu p.1) (-Real.cos p.2) (xx p.1) (MM k) 1 hγ
  simp only [KK]
  rw [← h2, ZZ, ZZ, ← intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable 0 b) (hc1.intervalIntegrable b (xx p.1))]
  ring

/-- For every `γ` with compact support in `(0, ∞)`. -/
def Orth (σ : ℝ) (k : ℕ) (φ : ℝ → ℝ) : Prop := ∀ (γ : ℝ → ℝ) (c X' : ℝ), 0 < c → ContDiff ℝ (MM k) γ → (∀ y ≤ c, γ y = 0) → (∀ y, X' ≤ y → γ y = 0) →
  ∫ p, ZZ σ k (iteratedDeriv (MM k) γ) 0 p * φ p.1 ∂μc = 0

/-- The first step: `Ψ = 0`. -/
theorem Psi_eq_zero (hσ : |σ| = 1) (hφ : MemLp φ 2 volume) (hφ0 : ∀ s, Y ≤ s → φ s = 0) (hO : Orth σ k φ) : ∀ y, 0 < y → Psi σ k φ (1 + (MM k : ℤ)) y = 0 := by
  have hφ0' : ∀ s, Y < s → φ s = 0 := fun s hs => hφ0 s hs.le
  have hη := xx_pos Y
  have hPc : Continuous (Psi σ k φ (1 + (MM k : ℤ))) := continuous_iff_continuousAt.2 fun y => (Psi_deriv hσ hφ hφ0' le_rfl y).continuousAt
  refine Psi_zero hσ hφ hφ0' hη ?_
  have h := isOpen_Ioo (a := 0) (b := xx Y) |>.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := Psi σ k φ (1 + (MM k : ℤ))) (hPc.locallyIntegrable.locallyIntegrableOn _)
    fun γ hγ hγc hγs => by
      obtain ⟨c, X', hc, hcX, hs⟩ : ∃ c X', 0 < c ∧ X' < xx Y ∧ tsupport γ ⊆ Icc c X' := by
        rcases (tsupport γ).eq_empty_or_nonempty with h0 | h0
        · exact ⟨1, 0, one_pos, hη, by rw [h0]; exact empty_subset _⟩
        · have h1 := hγc.isCompact.sInf_mem h0
          have h2 := hγc.isCompact.sSup_mem h0
          exact ⟨_, _, (hγs h1).1, (hγs h2).2, fun y hy => ⟨csInf_le hγc.isCompact.bddBelow hy, le_csSup hγc.isCompact.bddAbove hy⟩⟩
      have hγ' : ContDiff ℝ (MM k) γ := hγ.of_le (by exact_mod_cast le_top)
      have hc2 : 0 < c / 2 := by linarith
      have z1 : ∀ y ≤ c / 2, γ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => by linarith [(hs h).1]
      set X1 := (max X' 0 + xx Y) / 2 with hX1
      have hm : max X' 0 < xx Y := max_lt hcX hη
      have hX1Y : X1 < xx Y := by linarith
      have hX1' : max X' 0 < X1 := by linarith
      have z2 : ∀ y, X1 ≤ y → γ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => by linarith [(hs h).2, le_max_left X' 0]
      have z3 : ∀ᶠ y in 𝓝 X1, γ y = 0 := by
        filter_upwards [Ioi_mem_nhds hX1'] with y hy
        exact image_eq_zero_of_notMem_tsupport fun h => by linarith [(hs h).2, le_max_left X' 0, show max X' 0 < y from hy]
      have hX10 : 0 ≤ X1 := (le_max_right X' 0).trans hX1'.le
      obtain ⟨i1, e1⟩ := Psi_fubini (k := k) hσ hφ hφ0' hγ.continuous hX10 le_rfl
      have h0 := hO γ (c / 2) X1 hc2 hγ' z1 z2
      have e2 : ∀ p : ℝ × ℝ, ZZ σ k (iteratedDeriv (MM k) γ) 0 p * φ p.1 = -(-1) ^ MM k * ((∫ y in (0 : ℝ)..X1, KK σ k (1 + (MM k : ℤ)) p y * γ y) * φ p.1) := fun p => by
        by_cases hp : Y ≤ p.1
        · rw [hφ0 _ hp]; ring
        · have hx : X1 < xx p.1 := hX1Y.trans (xx_strict (not_le.1 hp))
          have : ZZ σ k (iteratedDeriv (MM k) γ) X1 p = 0 := by
            have z4 : ∀ y, X1 ≤ y → iteratedDeriv (MM k) γ y = 0 := fun y hy => iter_zero _ (by
              filter_upwards [Ioi_mem_nhds (hX1'.trans_le hy)] with z hz
              exact image_eq_zero_of_notMem_tsupport fun h => by linarith [(hs h).2, le_max_left X' 0, show max X' 0 < z from hz])
            rw [ZZ, z4 _ hx.le, intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => ?_, intervalIntegral.integral_zero]; · ring
            rw [uIcc_of_le hx.le] at hy
            simp only; rw [z4 y hy.1, mul_zero]
          rw [ZZ_base hc2 hγ' z1 z3 p, this]; ring
      simp only [e2] at h0
      rw [integral_const_mul, e1] at h0
      have h5 : ∫ y in (0 : ℝ)..X1, γ y * Psi σ k φ (1 + (MM k : ℤ)) y = 0 := (mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 (pow_ne_zero _ (by norm_num)))
      rw [← h5, intervalIntegral.integral_of_le hX10]
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have : γ y = 0 := by
        by_cases h : 0 < y
        · exact z2 y (not_lt.1 fun h' => hy ⟨h, h'.le⟩)
        · exact z1 y (by linarith [not_lt.1 h])
      rw [this, zero_mul]
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (g := fun _ => 0) ((ae_restrict_iff' measurableSet_Ioo).2 h) isOpen_Ioo hPc.continuousOn continuousOn_const

/-- The second step: the solutions that vanish for large `x`. -/
theorem orth_base (hσ : |σ| = 1) (hφ : MemLp φ 2 volume) (hφ0 : ∀ s, Y ≤ s → φ s = 0) (hO : Orth σ k φ) {γ : ℝ → ℝ} {c b : ℝ} (hc : 0 < c) (hb0 : 0 < b) (hγ : ContDiff ℝ (MM k) γ)
    (h1 : ∀ y ≤ c, γ y = 0) (hb : ∀ᶠ y in 𝓝 b, γ y = 0) (h2 : ∀ y, b ≤ y → γ y = 0) :
    Integrable (fun p => ZZ σ k (iteratedDeriv (MM k) γ) b p * φ p.1) μc ∧ ∫ p, ZZ σ k (iteratedDeriv (MM k) γ) b p * φ p.1 ∂μc = 0 := by
  have hφ0' : ∀ s, Y < s → φ s = 0 := fun s hs => hφ0 s hs.le
  obtain ⟨i1, e1⟩ := Psi_fubini (k := k) hσ hφ hφ0' hγ.continuous hb0.le le_rfl
  have e2 : ∫ y in (0 : ℝ)..b, γ y * Psi σ k φ (1 + (MM k : ℤ)) y = 0 := by
    rw [intervalIntegral.integral_of_le hb0.le]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    rw [Psi_eq_zero hσ hφ hφ0 hO y hy.1, mul_zero]
  have i2 : Integrable (fun p => ZZ σ k (iteratedDeriv (MM k) γ) 0 p * φ p.1) μc := (ZZ_memLp hσ hc hγ h1 h2).integrable_mul (memLp_fst hφ)
  have e3 : ∀ p : ℝ × ℝ, ZZ σ k (iteratedDeriv (MM k) γ) b p * φ p.1 = ZZ σ k (iteratedDeriv (MM k) γ) 0 p * φ p.1 +
      (-1) ^ MM k * ((∫ y in (0 : ℝ)..b, KK σ k (1 + (MM k : ℤ)) p y * γ y) * φ p.1) := fun p => by rw [ZZ_base hc hγ h1 hb p]; ring
  simp only [e3]
  refine ⟨i2.add (i1.const_mul _), ?_⟩
  rw [integral_add i2 (i1.const_mul _), hO γ c b hc hγ h1 h2, integral_const_mul, e1, e2]; ring

/-- A cut-off that is `0` for `y ≤ c` and `1` for `y ≥ d`. -/
theorem exists_cut_up {c d : ℝ} (hcd : c < d) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ y ≤ c, χ y = 0) ∧ ∀ y, d ≤ y → χ y = 1 := by
  obtain ⟨χ, -, h1, h2, h3, -, -⟩ := exists_cut
  have h0 : 0 < d - c := by linarith
  refine ⟨fun y => χ ((d - y) / (d - c)), h1.comp ((contDiff_const.sub contDiff_id).div_const _), fun y hy => h3 _ ?_, fun y hy => h2 _ ?_⟩
  · rw [le_div_iff₀ h0]; linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) h0.le

/-- The third step: `φ` is orthogonal to every continuous function with compact support. -/
theorem orth_all (hσ : |σ| = 1) (hφ : MemLp φ 2 volume) (hφ0 : ∀ s, Y ≤ s → φ s = 0) (hO : Orth σ k φ) {h : ℝ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) : ∫ s, φ s * h s = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, ∀ s ≤ a, h s = 0 := by
    obtain ⟨S, hS⟩ := hhc.isCompact.isBounded.exists_norm_le
    refine ⟨-|S| - 1, fun s hs => image_eq_zero_of_notMem_tsupport fun h' => ?_⟩
    have h3 := (abs_le.1 (hS s h')).1
    linarith [le_abs_self S]
  set c := xx Y with hc
  have hc0 : 0 < c := xx_pos Y
  set e := max (xx a) c + 1 with he
  have hce : c < e := by have := le_max_right (xx a) c; linarith
  have hae : xx a < e := by have := le_max_left (xx a) c; linarith
  -- the function of `x`
  let H : ℝ → ℝ := fun x => h (-(Real.log (8 * max x c) / 2))
  have hHc : Continuous H := by
    refine hh.comp (Continuous.neg (Continuous.div_const (Continuous.log (by fun_prop) fun x => ?_) _))
    have := le_max_right x c
    have : 0 < max x c := by linarith
    positivity
  have hHx : ∀ s, c ≤ xx s → H (xx s) = h s := fun s hs => by
    simp only [H]
    rw [max_eq_left hs, xx_eq, show 8 * (Real.exp (-2 * s) / 8) = Real.exp (-2 * s) by ring, Real.log_exp]
    congr 1; ring
  let φ0 : ℝ → ℝ := fun x => (co σ k (max x c))⁻¹ * H x
  have hφ0c : Continuous φ0 := (continuous_wt hσ hc0).mul hHc
  have hI : OrdConnected (Ici (e - 1)) := ordConnected_Ici
  have heI : e ∈ Ici (e - 1) := by simp
  have hφ0z : ∀ y ∈ Ici (e - 1), φ0 y = 0 := fun y hy => by
    have hy' : max (xx a) c ≤ y := by have : e - 1 ≤ y := hy; linarith
    obtain ⟨s, rfl⟩ := exists_xx (hc0.trans_le ((le_max_right _ _).trans hy'))
    simp only [φ0]
    rw [hHx s ((le_max_right _ _).trans hy'), ha s (le_of_xx ((le_max_left _ _).trans hy')), mul_zero]
  -- the bounds
  have hwp : Continuous fun q : ℝ × ℝ => (co σ k (max q.1 c))⁻¹ * pp σ k √(2 * q.1) (q.1 - q.2) :=
    ((continuous_wt hσ hc0).comp continuous_fst).mul ((continuous_pp σ k).comp (by fun_prop : Continuous fun q : ℝ × ℝ => (√(2 * q.1), q.1 - q.2)))
  obtain ⟨P, hP⟩ := ((isCompact_Icc (a := c) (b := e)).prod (isCompact_Icc (a := c) (b := e))).exists_bound_of_continuousOn hwp.continuousOn
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := c) (b := e)).exists_bound_of_continuousOn hφ0c.continuousOn
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := c) (b := e)).exists_bound_of_continuousOn (continuous_co σ k).continuousOn
  have hcI : c ∈ Icc c e := ⟨le_rfl, hce.le⟩
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP (c, c) ⟨hcI, hcI⟩)
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS c hcI)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA c hcI)
  have hst := stpn_le (σ := σ) (k := k) (c := c) (e := e) (φ := φ0) (I := Icc c e) ordConnected_Icc ⟨hce.le, le_rfl⟩ hP0 hS0 (fun x hx y hy => hP (x, y) ⟨hx, hy⟩) hS
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_cut_up (show c / 2 < 3 / 4 * c by linarith)
  -- the identity for the partial sums
  have key : ∀ N : ℕ, ∫ s, φ s * h s = ∫ s, φ s * (co σ k (xx s) * (stp σ k c e)^[N] φ0 (xx s)) := by
    intro N
    set G := neu σ k c e φ0 N with hG
    have hGc : Continuous G := continuous_neu hσ hc0 hφ0c N
    have hGz : ∀ y ∈ Ici (e - 1), G y = 0 := neu_zero hI heI hφ0z N
    let γ : ℝ → ℝ := fun y => χ y * (pr e)^[MM k] G y
    have hγ : ContDiff ℝ (MM k) γ := (hχ.of_le (by exact_mod_cast le_top)).mul (contDiff_prM hGc _)
    have g1 : ∀ y ≤ c / 2, γ y = 0 := fun y hy => by simp only [γ]; rw [hχ0 y hy, zero_mul]
    have g2 : ∀ y ∈ Ici (e - 1), γ y = 0 := fun y hy => by simp only [γ]; rw [prM_zero hI heI hGz _ y hy, mul_zero]
    have g3 : ∀ᶠ y in 𝓝 e, γ y = 0 := by filter_upwards [Ioi_mem_nhds (show e - 1 < e by linarith)] with y hy using g2 y (show e - 1 ≤ y from le_of_lt hy)
    obtain ⟨i1, e1⟩ := orth_base hσ hφ hφ0 hO (show 0 < c / 2 by linarith) (hc0.trans hce) hγ g1 g3 fun y hy => g2 y (show e - 1 ≤ y by linarith)
    set g := iteratedDeriv (MM k) γ
    have hgc : Continuous g := hγ.continuous_iteratedDeriv _ le_rfl
    have hgG : ∀ y, c ≤ y → g y = G y := fun y hy => iter_eq hGc _ (by filter_upwards [Ioi_mem_nhds (show 3 / 4 * c < y by linarith)] with z hz using hχ1 z (le_of_lt hz))
    have e2 : ∀ s, φ s * mn σ k g e (xx s) = φ s * h s - φ s * (co σ k (xx s) * (stp σ k c e)^[N] φ0 (xx s)) := fun s => by
      by_cases hs : Y ≤ s
      · rw [hφ0 s hs]; ring
      · have hx : c ≤ xx s := xx_anti (not_le.1 hs).le
        have e3 : mn σ k g e (xx s) = mn σ k G e (xx s) := by
          rw [mn, mn, hgG _ hx]; congr 1
          refine intervalIntegral.integral_congr fun y hy => ?_
          rw [hgG y ((ordConnected_Ici (a := c)).uIcc_subset (show e ∈ Ici c from hce.le) (show xx s ∈ Ici c from hx) hy)]
        have h4 : co σ k (xx s) * φ0 (xx s) = h s := by
          have := co_ne (k := k) hσ hc0 (xx s)
          simp only [φ0]; rw [hHx s hx, ← mul_assoc]
          rw [max_eq_left hx] at this ⊢
          rw [mul_inv_cancel₀ this, one_mul]
        rw [e3, hG, mn_neu hσ hc0 hφ0c N hx, h4]; ring
    have i3 : Integrable fun s => φ s * h s := hφ.integrable_mul (hh.memLp_of_hasCompactSupport (p := 2) hhc)
    have e4 : ∫ s, φ s * mn σ k g e (xx s) = 0 := by
      rw [μc_eq] at i1 e1
      rw [integral_prod _ i1] at e1
      rw [← e1]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only
      rw [integral_mul_const, mean_ZZ hgc]; ring
    have i4 : Integrable fun s => φ s * mn σ k g e (xx s) := by
      rw [μc_eq] at i1
      refine i1.integral_prod_left.congr (Eventually.of_forall fun s => ?_)
      simp only
      rw [integral_mul_const, mean_ZZ hgc]; ring
    have i5 : Integrable fun s => φ s * (co σ k (xx s) * (stp σ k c e)^[N] φ0 (xx s)) := by
      refine (i3.sub i4).congr (Eventually.of_forall fun s => ?_)
      simp only [Pi.sub_apply]; rw [e2 s]; ring
    simp only [e2] at e4
    rw [integral_sub i3 i5] at e4
    linarith
  -- the limit
  obtain ⟨a', ha'⟩ := exists_xx (hc0.trans hce)
  have hφi : Integrable ((Icc a' Y).indicator fun s => |φ s|) := (integrable_indicator_iff measurableSet_Icc).2 ((hφ.norm.restrict _).integrable one_le_two)
  have hbd : ∀ N : ℕ, |∫ s, φ s * h s| ≤ A * (S * ((P * (e - c)) ^ N / N.factorial)) * ∫ s, (Icc a' Y).indicator (fun s => |φ s|) s := by
    intro N
    have hq : 0 ≤ S * ((P * (e - c)) ^ N / N.factorial) := by have : 0 ≤ e - c := by linarith
                                                              positivity
    rw [key N, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hφi.const_mul _) (Eventually.of_forall fun s => ?_)
    rw [norm_mul, norm_mul, Real.norm_eq_abs]
    by_cases hs : s ∈ Icc a' Y
    · rw [indicator_of_mem hs]
      have hx : xx s ∈ Icc c e := ⟨xx_anti hs.2, ha' ▸ xx_anti hs.1⟩
      have h1 : |(stp σ k c e)^[N] φ0 (xx s)| ≤ S * ((P * (e - c)) ^ N / N.factorial) := by
        refine (hst N _ hx).trans ?_
        have : |xx s - e| ≤ e - c := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
        gcongr
      calc _ ≤ |φ s| * (A * (S * ((P * (e - c)) ^ N / N.factorial))) := by gcongr; exacts [hA _ hx, h1]
        _ = _ := by ring
    · rw [indicator_of_notMem hs, mul_zero]
      rcases not_and_or.1 hs with h1 | h1
      · have : e < xx s := ha' ▸ xx_strict (not_le.1 h1)
        rw [stpn_zero hI heI hφ0z N (xx s) (show e - 1 ≤ xx s by linarith)]; simp
      · rw [hφ0 s (not_le.1 h1).le]; simp
  have ht : Tendsto (fun N : ℕ => A * (S * ((P * (e - c)) ^ N / N.factorial)) * ∫ s, (Icc a' Y).indicator (fun s => |φ s|) s) atTop
      (𝓝 (A * (S * 0) * ∫ s, (Icc a' Y).indicator (fun s => |φ s|) s)) := (((FloorSemiring.tendsto_pow_div_factorial_atTop _).const_mul S).const_mul A).mul_const _
  rw [mul_zero, mul_zero, zero_mul] at ht
  exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto ht (Eventually.of_forall hbd)) (abs_nonneg _))

theorem exists_sign (k : ℤ) : ∃ (σ : ℤ) (n : ℕ), σ ^ 2 = 1 ∧ k = σ * n := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact ⟨1, n, by norm_num, by simp⟩
  · exact ⟨-1, n, by norm_num, by simp⟩

theorem abs_sign {σ : ℤ} (h : σ ^ 2 = 1) : |(σ : ℝ)| = 1 := by
  have h1 : (σ : ℝ) ^ 2 = 1 := by exact_mod_cast h
  rw [← sq_abs] at h1
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h1

/-- On `(-∞, Y)` at the right end the means are dense, and not everything. -/
theorem right_dense (k : ℤ) (Y : ℝ) : Dense (means (rightGraph (2 * k)) (Iio Y)) ∧ means (rightGraph (2 * k)) (Iio Y) ≠ univ := by
  refine ⟨?_, means_ne_univ k Y⟩
  obtain ⟨σ, n, hσ, rfl⟩ := exists_sign k
  rw [means_eq, Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  let φ : ℝ → ℝ := (Iio Y).indicator f
  have hφ : MemLp φ 2 volume := (memLp_indicator_iff_restrict measurableSet_Iio.nullMeasurableSet).2 (Lp.memLp f)
  have hφ0 : ∀ s, Y ≤ s → φ s = 0 := fun s hs => indicator_of_notMem (show s ∉ Iio Y from not_lt.2 hs) _
  have hO : Orth (σ : ℝ) n φ := fun γ c X' hc hγ h1 h2 => by
    have hm := ZZ_memLp (k := n) (abs_sign hσ) hc hγ h1 h2
    have hZ := ZZ_mem hσ (hγ.continuous_iteratedDeriv _ le_rfl) hm
    have e1 := pair_mean (av_mean (Iio Y) (hm.toLp _)) hφ fun s hs => hφ0 s (not_lt.1 hs)
    have e2 := (Submodule.mem_orthogonal _ _).1 hf _ ⟨_, hZ, rfl⟩
    have e3 : ∫ s in Iio Y, av (Iio Y) (hm.toLp _) s * φ s = 0 := by
      rw [L2.inner_def] at e2
      refine Eq.trans (integral_congr_ae ?_) e2
      filter_upwards [ae_restrict_mem measurableSet_Iio] with s hs
      simp only [φ]
      rw [indicator_of_mem hs]; simp [mul_comm]
    rw [e3] at e1
    have e4 : ∫ p, ZZ (σ : ℝ) n (iteratedDeriv (MM n) γ) 0 p * φ p.1 ∂μc = √Real.pi * ∫ p, (hm.toLp _) p * (φ p.1 / √Real.pi) ∂μc := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hm.coeFn_toLp] with p hp
      rw [hp]
      have : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
      field_simp
    rw [e4, e1, mul_zero]
  have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hφ.locallyIntegrable (by norm_num)) fun g hg hgc => by
    simpa [mul_comm] using orth_all (abs_sign hσ) hφ hφ0 hO hg.continuous hgc
  refine (Lp.eq_zero_iff_ae_eq_zero (f := f)).2 ((ae_restrict_iff' measurableSet_Iio).2 ?_)
  filter_upwards [h] with s hs hs'
  simpa [φ, indicator_of_mem hs'] using hs

end PrescribedMean.Right
